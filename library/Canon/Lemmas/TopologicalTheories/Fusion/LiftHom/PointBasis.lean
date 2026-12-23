/-
A point whose conjugates form a basis makes the lift an equivalence on 1-morphisms.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.UnitPointData
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Points whose conjugates form a basis

Let `U` be a faithful central homomorphism into `2Vect_G^ω`, let `a` be an endomorphism of the unit
with a unit `η`, and let `r : U a ⟶ U 1` see all endomorphisms of `a` and have conjugates that form
a basis of `U a ⟶ U 1`.  If the 2-morphisms `U f ⟶ U f'` are as many as the 2-morphisms from `f`
to the extension of `f'` by `a`, and images dominate, then the lift to the centre is an
equivalence on every category of 1-morphisms: the 2-morphisms are counted, so injectivity is
enough, and the sum of the conjugates is a multiple of the image of a retraction of `η`.

* `FarTopology.Fusion.isEquivalence_lift_of_basis`: the theorem.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

/-- Over an object with one summand the identity detects 2-morphisms. -/
theorem exists_comp_id_ne_zero {k : Type z} [Field k] {G : Type} {X : GradedTwoVect k G}
    (hX : Fintype.card X.ι = 1) {f g : X ⟶ X} {θ : f ⟶ g} (hθ : θ ≠ 0) :
    ∃ t : g ⟶ 𝟙 X, θ ≫ t ≠ 0 := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 hX
  obtain ⟨b, c, hbc⟩ : ∃ b c, θ.mat b c ≠ 0 := by
    by_contra h
    push Not at h
    exact hθ (hom₂_ext h)
  let t : g ⟶ 𝟙 X := ⟨fun c' _ => if c' = c then 1 else 0, fun c' i hne =>
    (hne ⟨(hx _).trans (hx _).symm, (hx _).trans (hx _).symm⟩).elim⟩
  refine ⟨t, fun h => hbc ?_⟩
  have hmat : (θ ≫ t).mat b x = θ.mat b c := by
    simp [t, comp_mat]
  rw [← hmat, h]
  rfl

/-- A compatible 2-morphism in the span of the conjugates of `r` is a multiple of their sum. -/
theorem exists_smul_sum_conj {k : Type z} [Field k] {G : Type} [Group G] [Fintype G]
    {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω} {b b' : GradedTwoVect k G}
    {h : TwoHalfBraiding (monoidal ω hω) b} {h' : TwoHalfBraiding (monoidal ω hω) b'}
    {F H : TwoHalfBraiding.Hom h h'} (hG : (Fintype.card G : k) ≠ 0) {r θ : F.hom ⟶ H.hom}
    (hθ : CellCompatible F.cell H.cell θ)
    (hmem : θ ∈ Submodule.span k (Set.range fun x => conj F H x r)) :
    ∃ c : k, θ = c • ∑ x, conj F H x r := by
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  refine ⟨(Fintype.card G : k)⁻¹ * ∑ x, l x, (average_eq_self hG hθ).symm.trans ?_⟩
  rw [average_apply, ← hl, mul_smul]
  refine congrArg ((Fintype.card G : k)⁻¹ • ·) ?_
  simp only [map_sum, map_smul, conj_conj]
  rw [Finset.sum_comm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.smul_sum]
  exact congrArg (l x • ·) (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl)

variable {k : Type z} [Field k] {G : Type} [Group G] [Fintype G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  {a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}

/-- The conjugates of a point. -/
abbrev pointConj (r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)) (x : G) :
    K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit) :=
  conj ((K.lift _ _).obj a) ((K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) x r

variable {K} (hK : K.toPseudofunctor.IsLinear k)
  (hfaith : ∀ (b b' : Z) (f f' : b ⟶ b'),
    Function.Injective fun φ : f ⟶ f' => K.map₂ φ)
  (r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit))
  (hli : LinearIndependent k (pointConj K r))
  (hspan : Submodule.span k (Set.range (pointConj K r)) = ⊤)

omit [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] in
include hspan in
/-- A compatible 2-morphism to the identity is a multiple of the sum of the conjugates. -/
theorem exists_smul_sum_of_compatible (hG : (Fintype.card G : k) ≠ 0)
    {θ : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)}
    (hθ : CellCompatible (K.cell a) (K.cell (𝟙 MZ.tensorUnit.unit)) θ) :
    ∃ c : k, θ = c • ∑ x, pointConj K r x :=
  exists_smul_sum_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
    (r := r) hG hθ (hspan.ge Submodule.mem_top)

include hK hfaith hspan in
/-- The sum of the conjugates is the image of a 2-morphism. -/
theorem exists_map_eq_of_compatible (hG : (Fintype.card G : k) ≠ 0) {η : 𝟙 _ ⟶ a}
    {retr : a ⟶ 𝟙 _} (hη : η ≫ retr = 𝟙 _) (h₀ : (𝟙 (𝟙 MZ.tensorUnit.unit) : _ ⟶ _) ≠ 0)
    (θ : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit))
    (hθ : CellCompatible (K.cell a) (K.cell (𝟙 MZ.tensorUnit.unit)) θ) :
    ∃ π, K.map₂ π = θ := by
  have := hK.additive MZ.tensorUnit.unit MZ.tensorUnit.unit
  have := hK.linear MZ.tensorUnit.unit MZ.tensorUnit.unit
  obtain ⟨c, hc⟩ := exists_smul_sum_of_compatible r hspan hG hθ
  obtain ⟨d, hd⟩ := exists_smul_sum_of_compatible r hspan hG (K.cell_map₂ retr)
  have hd₀ : d ≠ 0 := fun h => by
    rw [h, zero_smul] at hd
    refine h₀ (hfaith _ _ _ _ ?_)
    change K.map₂ (𝟙 _) = K.map₂ 0
    rw [← hη, K.map₂_comp, hd, Limits.comp_zero]
    exact ((K.toPseudofunctor.mapFunctor _ _).map_zero _ _).symm
  refine ⟨(c * d⁻¹) • retr, ?_⟩
  rw [show K.map₂ ((c * d⁻¹) • retr) = (c * d⁻¹) • K.map₂ retr from
    (K.toPseudofunctor.mapFunctor _ _).map_smul (c * d⁻¹) retr, hd, smul_smul, mul_assoc,
    inv_mul_cancel₀ hd₀, mul_one, hc]

omit [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] [Fintype G] in
variable (K a) in
/-- The 2-morphisms to the image of the identity resolve the identity. -/
theorem exists_resolution :
    ∃ (n : ℕ) (v : Fin n → (K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)))
      (s : Fin n → (K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map a)), ∑ i, v i ≫ s i = 𝟙 _ := by
  have : FiniteDimensional k (K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)) :=
    ((inferInstance : LocallyLinear k (GradedTwoVect k G)).homFinite _ _).finiteDimensional_hom _ _
  let B := Module.finBasis k (K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit))
  have hs := fun y => exists_dual_family B.linearIndependent (exists_smul_id_map_unit K) y
  choose s hs using hs
  refine ⟨_, B, s, sub_eq_zero.1 ?_⟩
  by_contra hne
  obtain ⟨t, ht⟩ := exists_comp_id_ne_zero (card_obj_unit K) hne
  have hall : ∀ t' : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit),
      (∑ x, B x ≫ s x - 𝟙 _) ≫ t' = 0 := fun t' => by
    have hmem : t' ∈ Submodule.span k (Set.range B) := B.span_eq.ge Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y, rfl⟩ := hu
      rw [Preadditive.sub_comp, Preadditive.sum_comp, Category.id_comp, sub_eq_zero,
        Finset.sum_eq_single y]
      · rw [Category.assoc, hs y y, if_pos rfl, Category.comp_id]
      · intro x _ hx
        rw [Category.assoc, hs x y, if_neg (Ne.symm hx), Limits.comp_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    | zero => exact Limits.comp_zero
    | add u v _ _ hu hv => rw [Preadditive.comp_add, hu, hv, add_zero]
    | smul l u _ hu => rw [Linear.comp_smul, hu, smul_zero]
  refine ht ?_
  have e := hall (t ≫ (K.mapId MZ.tensorUnit.unit).inv)
  rw [← Category.assoc] at e
  exact (cancel_mono (K.mapId MZ.tensorUnit.unit).inv).1 (e.trans Limits.zero_comp.symm)

omit r hli hspan in
include hK hfaith in
/-- A 2-morphism killed by the points of an extension is zero. -/
theorem eq_zero_of_extensionPoint (P : UnitPoint K)
    (hspanP : Submodule.span k (Set.range (pointConj K P.r)) = ⊤)
    {b b' : Z} {f f' : b ⟶ b'} {φ : f ⟶ P.extension f'}
    (hφ : K.map₂ φ ≫ P.extensionPoint f' = 0) : φ = 0 := by
  have := hK.additive b b'
  refine hfaith _ _ _ _ ?_
  refine Eq.trans ?_ ((K.toPseudofunctor.mapFunctor b b').map_zero _ _).symm
  have hx : ∀ x, K.map₂ φ ≫ mapLeft K f' (transport K (pointConj K P.r x) b') = 0 := fun x => by
    have h : Related (K.cell f) (K.cell f') (point x) (K.map₂ φ ≫ P.extensionPoint f')
        (K.map₂ φ ≫ mapLeft K f' (K.map₂ (twist₂ MZ (P.γ x) b') ≫ P.pointAt b') ≫
          K.map₂ (ρ_ f').hom) :=
      (Related.of_compatible (K.cell_map₂ φ) _).comp
        ((related_mapLeft K f' (P.related_pointAt x b')).comp
          (Related.of_compatible (K.cell_map₂ (ρ_ f').hom) _))
    rw [hφ] at h
    have h' := unique (F := (K.lift b b').obj f) (H := (K.lift b b').obj f') h
      (related_zero (F := (K.lift b b').obj f) (H := (K.lift b b').obj f') (point x))
    rw [show pointConj K P.r x = K.map₂ (P.γ x) ≫ P.r from P.conj_r x, transport_comp,
      transport_map₂]
    refine (cancel_mono
      (K.toPseudofunctor.map₂Iso (whiskerLeftIso f' (twistId MZ b') ≪≫ ρ_ f')).hom).1 ?_
    refine Eq.trans ?_ (h'.trans Limits.zero_comp.symm)
    change (_ ≫ _) ≫ K.map₂ (f' ◁ (twistId MZ b').hom ≫ (ρ_ f').hom) = _
    rw [UnitPoint.pointAt, ← Category.assoc (K.map₂ (twist₂ MZ _ _)),
      mapLeft_comp K f' _ (K.map₂ (twistId MZ b').hom), mapLeft_map₂ K f' (twistId MZ b').hom,
      K.map₂_comp]
    simp only [Category.assoc]
  obtain ⟨n, v, s, hs⟩ := exists_resolution K P.a
  let T : (K.map P.a ⟶ K.map P.a) →+ (K.map (P.extension f') ⟶ K.map (P.extension f')) :=
    AddMonoidHom.mk' (fun θ => mapLeft K f' (transport K θ b')) fun θ θ' => by
      rw [transport_add, mapLeft, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
        Preadditive.comp_add]
      rfl
  have hv : ∀ u : K.map P.a ⟶ K.map (𝟙 MZ.tensorUnit.unit),
      K.map₂ φ ≫ mapLeft K f' (transport K u b') = 0 := fun u => by
    obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
      (hspanP.ge (Submodule.mem_top (x := u)))
    let T' : (K.map P.a ⟶ K.map (𝟙 MZ.tensorUnit.unit)) →+
        (K.map (P.extension f') ⟶ K.map (f' ≫ twist MZ (𝟙 MZ.tensorUnit.unit) b')) :=
      AddMonoidHom.mk' (fun θ => mapLeft K f' (transport K θ b')) fun θ θ' => by
        rw [transport_add, mapLeft, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
          Preadditive.comp_add]
        rfl
    change K.map₂ φ ≫ T' (∑ x, l x • pointConj K P.r x) = 0
    rw [map_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [T', AddMonoidHom.mk'_apply]
    rw [show l x • pointConj K P.r x = pointConj K P.r x ≫ (l x • 𝟙 _) by
      rw [Linear.comp_smul, Category.comp_id], transport_comp, mapLeft_comp, ← Category.assoc, hx,
      Limits.zero_comp]
  calc K.map₂ φ = K.map₂ φ ≫ T (∑ i, v i ≫ s i) := by
        rw [hs]
        simp only [T, AddMonoidHom.mk'_apply, transport_id, mapLeft_id, Category.comp_id]
    _ = 0 := by
        rw [map_sum, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [T, AddMonoidHom.mk'_apply, transport_comp, mapLeft_comp]
        rw [← Category.assoc, hv, Limits.zero_comp]

omit r hli hspan in
include hK hfaith in
/-- **Counting makes the points see all 2-morphisms.** -/
theorem bijective_extensionPoint (P : UnitPoint K)
    (hspanP : Submodule.span k (Set.range (pointConj K P.r)) = ⊤)
    {b b' : Z} (f f' : b ⟶ b') [FiniteDimensional k (f ⟶ P.extension f')]
    [FiniteDimensional k (K.map f ⟶ K.map f')]
    (hdim : Module.finrank k (f ⟶ P.extension f') = Module.finrank k (K.map f ⟶ K.map f')) :
    Function.Bijective fun φ : f ⟶ P.extension f' => K.map₂ φ ≫ P.extensionPoint f' :=
  have hinj : Function.Injective (pointMap hK (P.extensionPoint f') f) :=
    (injective_iff_map_eq_zero _).2 fun _ hφ =>
      eq_zero_of_extensionPoint hK hfaith P hspanP hφ
  ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

include hK hfaith hli hspan in
/-- **A point whose conjugates form a basis makes the lift an equivalence on 1-morphisms.** -/
theorem isEquivalence_lift_of_basis (hMZ : MZ.IsLinear k) (hG : (Fintype.card G : k) ≠ 0)
    (η : 𝟙 _ ⟶ a) (retr : a ⟶ 𝟙 _) (hη : η ≫ retr = 𝟙 _)
    (h₀ : (𝟙 (𝟙 MZ.tensorUnit.unit) : _ ⟶ _) ≠ 0) (hr : K.map₂ η ≫ r = 𝟙 _)
    (h₁ : Function.Bijective fun φ : a ⟶ a => K.map₂ φ ≫ r)
    {b b' : Z} [IsIdempotentComplete (b ⟶ b')]
    (hdim : ∀ f f' : b ⟶ b', Module.finrank k (f ⟶ f' ≫ twist MZ a b') =
      Module.finrank k (K.map f ⟶ K.map f'))
    (hdom : ∀ t : K.obj b ⟶ K.obj b',
      ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t) :
    (K.lift b b').IsEquivalence := by
  let P := UnitPoint.ofBijective hK η retr r hη hr h₁
    (exists_map_eq_of_compatible hK hfaith r hspan hG hη h₀)
  have hfin : ∀ (f f' : b ⟶ b'), FiniteDimensional k (f ⟶ f') :=
    ((hMZ.toLocallyLinear).homFinite b b').finiteDimensional_hom
  have hfin' : ∀ (f f' : b ⟶ b'), FiniteDimensional k (K.map f ⟶ K.map f') := fun f f' =>
    ((inferInstance : LocallyLinear k (GradedTwoVect k G)).homFinite _ _).finiteDimensional_hom _ _
  have hbij := fun f f' : b ⟶ b' =>
    have := hfin f (P.extension f')
    have := hfin' f f'
    bijective_extensionPoint hK hfaith P hspan f f' (hdim f f')
  have hγ : LinearIndependent k P.γ := by
    refine LinearIndependent.of_comp (pointMap hK P.r P.a) ?_
    have e : (fun x : G => pointConj K r x) = pointMap hK P.r P.a ∘ P.γ :=
      funext fun x => P.conj_r x
    rw [← e]
    exact hli
  obtain ⟨s, hs⟩ := P.exists_dual hK h₁.1 hγ
  exact P.isEquivalence_lift hMZ hG hbij s hs hdom

end FarTopology.Fusion

end
