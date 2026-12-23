/-
Points on the image of an endomorphism of the unit that see all 2-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.TensorGalois
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The automorphisms and the dual of a point

When a point `r : U a ⟶ U 1` sees all 2-morphisms into `a`, its conjugates are given by unique
automorphisms of `a`, so that it is the point of a `UnitPoint` once the central 2-morphisms
`U a ⟶ U 1` come from the source; it has a dual as soon as these automorphisms are linearly
independent.

* `FarTopology.Fusion.UnitPoint.ofBijective`: the data from a point that sees everything.
* `FarTopology.Fusion.UnitPoint.exists_dual`: the dual point.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation

/-- A nonzero 2-morphism of graded 2-vector spaces has a nonzero composite with some 2-morphism
back. -/
theorem exists_comp_ne_zero {k : Type z} [Field k] {G : Type} {X Y : GradedTwoVect k G}
    {f g : X ⟶ Y} {θ : f ⟶ g} (hθ : θ ≠ 0) : ∃ s : g ⟶ f, s ≫ θ ≠ 0 := by
  obtain ⟨b, c, hbc⟩ : ∃ b c, θ.mat b c ≠ 0 := by
    by_contra h
    push Not at h
    exact hθ (hom₂_ext h)
  obtain ⟨h₁, h₂⟩ := θ.sameEnds hbc
  let s : g ⟶ f := ⟨fun c' b' => if c' = c ∧ b' = b then 1 else 0, fun c' b' hne => if_neg
    fun e => hne (by obtain ⟨rfl, rfl⟩ := e; exact ⟨h₁.symm, h₂.symm⟩)⟩
  refine ⟨s, fun h => hbc ?_⟩
  have hmat : (s ≫ θ).mat c c = θ.mat b c := by
    simp [s, comp_mat]
  rw [← hmat, h]
  rfl

/-- Linearly independent 2-morphisms into a 1-morphism with only scalar endomorphisms have dual
2-morphisms. -/
theorem exists_dual_family {k : Type z} [Field k] {G : Type} {X Y : GradedTwoVect k G}
    {f g : X ⟶ Y} {ι : Type} [Fintype ι] {φ : ι → (f ⟶ g)} (hφ : LinearIndependent k φ)
    (hline : ∀ θ : g ⟶ g, ∃ c : k, θ = c • 𝟙 g) (i : ι) :
    ∃ s : g ⟶ f, ∀ j, s ≫ φ j = if j = i then 𝟙 g else 0 := by
  have h1 : (𝟙 g : g ⟶ g) ≠ 0 := fun h =>
    hφ.ne_zero i ((Category.comp_id _).symm.trans (by rw [h, Limits.comp_zero]))
  let e : k ≃ₗ[k] (g ⟶ g) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (g ⟶ g) (𝟙 g))
    ⟨smul_left_injective k h1, fun θ => (hline θ).imp fun _ hc => hc.symm⟩
  let ev : (g ⟶ f) →ₗ[k] (ι → k) :=
    LinearMap.pi fun j => e.symm.toLinearMap ∘ₗ Linear.rightComp k _ (φ j)
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl
    have hsum : ∑ j, l (Pi.single j 1) • φ j = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := exists_comp_ne_zero hne
      refine ht (e.symm.injective ?_)
      rw [Preadditive.comp_sum, map_sum, map_zero]
      have := LinearMap.congr_fun hl t
      simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at this
      rw [pi_eq_sum_univ' (ev t), map_sum] at this
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      rw [Linear.comp_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    exact LinearMap.pi_ext' fun j => LinearMap.ext_ring
      (Fintype.linearIndependent_iff.1 hφ _ hsum j)
  obtain ⟨s, hs⟩ := hsurj (Pi.single i 1)
  refine ⟨s, fun j => e.symm.injective ((congrFun hs j).trans ?_)⟩
  by_cases hj : j = i
  · rw [if_pos hj, hj, Pi.single_eq_same]
    exact (e.symm_apply_eq.2 (one_smul k (𝟙 g)).symm).symm
  · rw [if_neg hj, Pi.single_eq_of_ne hj, map_zero]

/-- A 2-morphism with linearly independent conjugates into a 1-morphism with scalar endomorphisms
has a dual. -/
theorem exists_dual_conj {k : Type z} [Field k] {G : Type} [Group G] [Fintype G]
    {ω : (Fin 4 → G) → kˣ} {hω : IsNormalizedCocycle ω} {b b' : GradedTwoVect k G}
    {h : TwoHalfBraiding (monoidal ω hω) b} {h' : TwoHalfBraiding (monoidal ω hω) b'}
    (F H : TwoHalfBraiding.Hom h h') (r : H.hom ⟶ F.hom)
    (hr : LinearIndependent k fun x => conj H F x r)
    (hline : ∀ θ : F.hom ⟶ F.hom, ∃ c : k, θ = c • 𝟙 F.hom) :
    ∃ s : F.hom ⟶ H.hom, ∀ x, conj F H x s ≫ r = if x = 1 then 𝟙 F.hom else 0 := by
  obtain ⟨s, hs⟩ := exists_dual_family hr hline 1
  refine ⟨s, fun x => ?_⟩
  rw [conj_comp_eq, hs x⁻¹]
  by_cases hx : x = 1
  · subst hx
    rw [if_pos inv_one, if_pos rfl, conj_one]
  · rw [if_neg (fun h => hx (inv_eq_one.1 h)), if_neg hx, map_zero]

variable {k : Type z} [Field k] {G : Type} [Group G] [Fintype G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  (hK : K.toPseudofunctor.IsLinear k)

/-- The composite with a point, as a linear map. -/
def pointMap {b d : Z} {a e : b ⟶ d} (r : K.map a ⟶ K.map e) (f : b ⟶ d) :
    (f ⟶ a) →ₗ[k] (K.map f ⟶ K.map e) where
  toFun φ := K.map₂ φ ≫ r
  map_add' φ ψ := by
    have := hK.additive b d
    rw [show K.map₂ (φ + ψ) = K.map₂ φ + K.map₂ ψ from
      (K.toPseudofunctor.mapFunctor b d).map_add, Preadditive.add_comp]
  map_smul' c φ := by
    have := hK.additive b d
    have := hK.linear b d
    rw [show K.map₂ (c • φ) = c • K.map₂ φ from
      (K.toPseudofunctor.mapFunctor b d).map_smul c φ, Linear.smul_comp]
    rfl

variable {a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} (η : 𝟙 _ ⟶ a) (retr : a ⟶ 𝟙 _)
  (r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit))

/-- The automorphism that gives a conjugate of a point. -/
def pointAut (h₁ : Function.Bijective fun φ : a ⟶ a => K.map₂ φ ≫ r) (x : G) : a ⟶ a :=
  (h₁.2 (conj ((K.lift _ _).obj a) ((K.lift _ _).obj (𝟙 _)) x r)).choose

omit [Fintype G] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] in
/-- The automorphism gives the conjugate. -/
theorem map_pointAut_comp (h₁ : Function.Bijective fun φ : a ⟶ a => K.map₂ φ ≫ r) (x : G) :
    K.map₂ (pointAut r h₁ x) ≫ r = conj ((K.lift _ _).obj a) ((K.lift _ _).obj (𝟙 _)) x r :=
  (h₁.2 _).choose_spec

/-- **A point that sees everything gives data on the unit.** -/
def UnitPoint.ofBijective (η_retr : η ≫ retr = 𝟙 _) (η_r : K.map₂ η ≫ r = 𝟙 _)
    (h₁ : Function.Bijective fun φ : a ⟶ a => K.map₂ φ ≫ r)
    (hfull : ∀ θ : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit),
      CellCompatible (K.cell a) (K.cell (𝟙 MZ.tensorUnit.unit)) θ → ∃ π, K.map₂ π = θ) :
    UnitPoint K where
  a := a
  η := η
  retr := retr
  η_retr := η_retr
  γ := pointAut r h₁
  r := r
  η_r := η_r
  related_r x := by
    rw [map_pointAut_comp]
    exact related_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 _)) x r
  π := (hfull (∑ x, conj ((K.lift _ _).obj a) ((K.lift _ _).obj (𝟙 _)) x r)
    (cellCompatible_sum_conj ((K.lift _ _).obj a) ((K.lift _ _).obj (𝟙 _)) r)).choose
  sum_γ := h₁.1 (by
    show K.map₂ (∑ x, pointAut r h₁ x) ≫ r = K.map₂ (_ ≫ η) ≫ r
    rw [K.map₂_comp, Category.assoc, η_r, Category.comp_id]
    refine (map_sum (pointMap hK r a) (pointAut r h₁) Finset.univ).trans ?_
    refine (Finset.sum_congr rfl fun x _ => map_pointAut_comp r h₁ x).trans ?_
    exact (hfull _ (cellCompatible_sum_conj ((K.lift _ _).obj a) ((K.lift _ _).obj (𝟙 _))
      r)).choose_spec.symm)

omit [Fintype G] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] in
variable (K) in
/-- The image of the unit has one summand. -/
theorem card_obj_unit : Fintype.card (K.obj MZ.tensorUnit.unit).ι = 1 := by
  have h₀ : Simple (𝟙 (unitObj k G)) :=
    @simple_id_of_unique k _ G (unitObj k G) (inferInstanceAs (Unique Unit))
  have hs : Simple (𝟙 (K.obj MZ.tensorUnit.unit)) :=
    @Reduction.simple_id_of_equivalent _ _ _ _ _ h₀
      ⟨K.ι.inv, K.ι.hom, ⟨K.ι.counit.symm⟩, ⟨K.ι.unit.symm⟩⟩
  exact card_of_simple_id _ hs

omit [Fintype G] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] in
variable (K) in
/-- The image of the identity of the unit has only scalar endomorphisms. -/
theorem exists_smul_id_map_unit
    (θ : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map (𝟙 MZ.tensorUnit.unit)) :
    ∃ c : k, θ = c • 𝟙 _ := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 (card_obj_unit K)
  let e := K.mapId MZ.tensorUnit.unit
  let ψ := e.inv ≫ θ ≫ e.hom
  refine ⟨ψ.mat x x, ?_⟩
  have hψ : ψ = ψ.mat x x • 𝟙 (𝟙 (K.obj MZ.tensorUnit.unit)) := by
    refine hom₂_ext fun i j => ?_
    rw [smul_mat, hx i, hx j, id_mat, if_pos rfl, mul_one]
  calc θ = e.hom ≫ ψ ≫ e.inv := by simp [ψ]
    _ = _ := by
      rw [hψ, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id, ← hψ]

variable (P : UnitPoint K)

omit [∀ a b : Z, Linear k (a ⟶ b)] in
/-- The conjugates of the point. -/
theorem UnitPoint.conj_r (x : G) :
    conj ((K.lift _ _).obj P.a) ((K.lift _ _).obj (𝟙 _)) x P.r = K.map₂ (P.γ x) ≫ P.r :=
  unique (F := (K.lift _ _).obj P.a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
    (related_conj (F := (K.lift _ _).obj P.a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) x P.r)
    (P.related_r x)

include hK in
/-- **A point with independent conjugates has a dual.** -/
theorem UnitPoint.exists_dual (h₁ : Function.Injective fun φ : P.a ⟶ P.a => K.map₂ φ ≫ P.r)
    (hli : LinearIndependent k P.γ) :
    ∃ s : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map P.a, ∀ x : G,
      conj ((K.lift _ _).obj (𝟙 _)) ((K.lift _ _).obj P.a) x s ≫ P.r =
        if x = 1 then 𝟙 _ else 0 := by
  refine exists_dual_conj ((K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) ((K.lift _ _).obj P.a)
    P.r ?_ (exists_smul_id_map_unit K)
  have h := hli.map' (pointMap hK P.r P.a) (LinearMap.ker_eq_bot.2 h₁)
  have e : (fun x : G => conj ((K.lift _ _).obj P.a)
      ((K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) x P.r) = pointMap hK P.r P.a ∘ P.γ :=
    funext fun x => P.conj_r x
  rw [e]
  exact h

end FarTopology.Fusion

end
