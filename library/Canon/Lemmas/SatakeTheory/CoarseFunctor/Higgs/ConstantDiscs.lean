import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DualSeries
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Thickenings

/-!
# The disc around a point that moves is constant

A point of a curve over the dual numbers moves with its disc.  In a coordinate that moves with the
point the cover of the curve by the disc and the complement of the point is the product of the cover
for the closed fibre with the dual numbers.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.exists_hom_thick`: a constant cover maps to one that moves if
  the discs are constant.
* `SatakeTheory.CoarseFunctor.exists_thick_hom`: the case of the cover at a point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData (testHom_comp testHom_id)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

section Dual

variable {A B R : CommAlgCat.{u} k} {f : A ⟶ B} {e : B} (he : e * e = 0)

/-- A map to a fibre product with the dual numbers is an isomorphism if it is one on functions. -/
theorem isIso_of_bijective_dualLift {T T' S : Over (Spec (CommRingCat.of k))} {t₀ : T' ⟶ T}
    {d : T' ⟶ testScheme (dual R)} {d₀ : T ⟶ testScheme R}
    (ht₀ : IsPullback t₀ d d₀ (testHom (dualι R))) {r : R ⟶ A} (u : T ⟶ testScheme A) [IsIso u]
    (hu : u ≫ testHom r = d₀) {t : S ⟶ T'} (w : S ⟶ testScheme B) [IsIso w]
    (ht : t ≫ t₀ ≫ u = w ≫ testHom f) {q : dual R ⟶ B} (hq : q.hom DualNumber.eps = e)
    (hr : r ≫ f = dualι R ≫ q) (ht' : t ≫ d = w ≫ testHom q)
    (h : Function.Bijective (dualLift f e he).hom) : IsIso t := by
  have h₁ : dualMap r ≫ dualLift f e he = q := by
    refine dual_hom_ext ?_ ?_
    · rw [dualι_dualMap_assoc, dualι_dualLift, hr]
    · exact ((congrArg (dualLift f e he).hom (dualMap_eps r)).trans
        (dualLift_eps f e he)).trans hq.symm
  let j := dualPoint r (t₀ ≫ u) d (by rw [Category.assoc, hu, ht₀.w])
  have h₂ : t ≫ j = w ≫ testHom (dualLift f e he) := by
    refine dualPoint_hom_ext r ?_ ?_
    · rw [Category.assoc, dualPoint_dualι, ht, Category.assoc, ← testHom_comp, dualι_dualLift]
    · rw [Category.assoc, dualPoint_dualMap, ht', Category.assoc, ← testHom_comp, h₁]
  have : IsIso j := isIso_dualPoint ht₀ r u hu
  have : IsIso (testHom (dualLift f e he)) :=
    PointFibre.isIso_algHomEquivSpec (AlgEquiv.ofBijective _ h)
  have : IsIso (t ≫ j) := by
    rw [h₂]
    infer_instance
  exact IsIso.of_isIso_comp_right t j

end Dual

section Cover

variable {X : Over (Spec (CommRingCat.of k))} {R A B : CommAlgCat.{u} k}
  {C : DiscCover (X ⊗ testScheme R)} {C' : DiscCover (X ⊗ testScheme (dual R))}
  (φ : DiscCover.Hom (X ◁ testHom (dualι R)) C' C) {f : A ⟶ B} {e : B} (he : e * e = 0)
  {r : R ⟶ A} {q : dual R ⟶ B} (hq : q.hom DualNumber.eps = e) (hr : r ≫ f = dualι R ≫ q)
  (h : Function.Bijective (dualLift f e he).hom)

include hq hr h in
theorem DiscCover.isIso_toThick_punctured {u : C.punctured ⟶ testScheme A} (_ : IsIso u)
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R)) {w : C'.punctured ⟶ testScheme B}
    (_ : IsIso w) (hw : w ≫ testHom q = C'.puncι ≫ snd X (testScheme (dual R)))
    (hφ : φ.punctured ≫ u = w ≫ testHom f) : IsIso φ.toThick.punctured := by
  refine isIso_of_bijective_dualLift he (isPullback_comp_snd C.isPullback_thickFst_punctured) u hu w
    ?_ hq hr ?_ h
  · rw [← Category.assoc, Hom.lift_punctured_fst, hφ]
  · rw [hw, Hom.punctured_comp_puncι_assoc, whiskerLeft_snd, testHom_id, Category.comp_id]

include hq hr h in
theorem DiscCover.isIso_toThick_disc {u : C.disc ⟶ testScheme A} (_ : IsIso u)
    (hu : u ≫ testHom r = C.discι ≫ snd X (testScheme R)) {w : C'.disc ⟶ testScheme B}
    (_ : IsIso w) (hw : w ≫ testHom q = C'.discι ≫ snd X (testScheme (dual R)))
    (hφ : φ.disc ≫ u = w ≫ testHom f) : IsIso φ.toThick.disc := by
  have h₁ : IsPullback C.thickFst.disc C.thick.discι C.discι (X ◁ testHom (dualι R)) :=
    IsPullback.of_hasPullback _ _
  have h₂ : φ.toThick.disc ≫ C.thickFst.disc = φ.disc := pullback.lift_fst _ _ _
  refine isIso_of_bijective_dualLift he (isPullback_comp_snd h₁) u hu w ?_ hq hr ?_ h
  · rw [← Category.assoc, h₂, hφ]
  · rw [hw, ← Category.assoc, φ.toThick.disc_comp, Category.assoc, whiskerLeft_snd, testHom_id,
      Category.comp_id]

variable {φ} in
/-- **The constant cover maps to one that moves** if its discs are the constant ones. -/
theorem DiscCover.exists_hom_thick (hd : IsIso φ.toThick.disc) (hp : IsIso φ.toThick.punctured)
    (hr : Set.range C.thick.offι.left ⊆ Set.range C'.offι.left)
    (i : Hom (X ◁ testHom (dualπ R)) C C') (hi : i.punctured ≫ φ.punctured = 𝟙 _) :
    ∃ m : Hom (𝟙 _) C.thick C', C.closed.punctured ≫ m.punctured = i.punctured ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))} (γ : C.thick.punctured ⟶ Z),
        m.punctured ≫ φ.toThick.punctured ≫ γ = γ := by
  have h₁ : X ◁ testHom (𝟙 (dual R)) = 𝟙 _ := by simp [testHom]
  obtain ⟨m, -, hm⟩ := DiscCover.exists_hom (C' := C.thick) (C := C') (𝟙 _) (inv φ.toThick.disc)
    (inv φ.toThick.punctured)
    (by rw [IsIso.inv_comp_eq, ← Category.assoc, φ.toThick.disc_comp, h₁, Category.comp_id,
      Category.comp_id])
    (by rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv,
      φ.toThick.punctured_comp_toDisc])
    (by rwa [Category.comp_id])
  refine ⟨m, ?_, fun γ ↦ by rw [hm, IsIso.inv_hom_id_assoc]⟩
  rw [hm, IsIso.comp_inv_eq]
  refine punctured_hom_ext ?_ ?_
  · rw [closed_comp_thickFst.2, Category.assoc, Hom.lift_punctured_fst, hi]
  · rw [Hom.punctured_comp_puncι, Category.assoc, Hom.punctured_comp_puncι, h₁, Category.comp_id,
      i.punctured_comp_puncι]

end Cover

variable {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s) {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) {x' : testScheme (dual R) ⟶ X} (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V)

/-- The discs around a point that moves map to each other. -/
theorem exists_hom_pointCover (h : testHom (dualπ R) ≫ x' = x) : ∃ (a : R)
    (f : DiscCover.Hom (X ◁ testHom (dualι R)) (pointCover hx' hV hs) (pointCover hx hV hs))
    (i : DiscCover.Hom (X ◁ testHom (dualπ R)) (pointCover hx hV hs) (pointCover hx' hV hs)),
    f.disc = testHom (moveSeries a) ∧ f.punctured = testHom (moveLaurent a) ∧
      i.disc = discOverMap (dualπ R) ∧ i.punctured = puncturedDiscOverMap (dualπ R) := by
  have hv (b) : (dualπ R).hom (curveValue x' hx' b) = curveValue x hx b := map_curveValue h hx' hx b
  let a : R := (show DualNumber R from curveValue x' hx' s).snd
  have hc : curveValue x' hx' s = (dualι R).hom (curveValue x hx s) + TrivSqZeroExt.inr a :=
    TrivSqZeroExt.ext (by simp [← hv]) (by simp [a])
  have h₁ (b) : curveValue x' hx' b - (dualι R).hom (curveValue x hx b) ∈
      RingHom.ker (dualπ R).hom :=
    RingHom.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (hv b)))
  have h₂ : PowerSeries.C ((dualι R).hom (curveValue x hx s)) + (moveSeries a).hom PowerSeries.X =
      PowerSeries.C (curveValue x' hx' s) + PowerSeries.X := by
    rw [hc, moveSeries_X, map_add, add_right_comm, ← add_assoc]
  have h₃ (b) : curveValue x hx b - (dualπ R).hom (curveValue x' hx' b) ∈ (⊥ : Ideal R) := by
    rw [hv, sub_self]
    exact zero_mem _
  have h₄ (c) : PowerSeries.mapAlgHom (dualπ R).hom (PowerSeries.C c) =
      PowerSeries.C ((dualπ R).hom c) :=
    (PowerSeries.mapAlgHom_apply _ _).trans (PowerSeries.map_C _ c)
  have h₅ : PowerSeries.C ((dualπ R).hom (curveValue x' hx' s)) +
      PowerSeries.mapAlgHom (dualπ R).hom PowerSeries.X =
        PowerSeries.C (curveValue x hx s) + PowerSeries.X := by
    rw [hv, PowerSeries.mapAlgHom_apply, PowerSeries.map_X]
  obtain ⟨f, hf, hf'⟩ := exists_pointCover_hom hV hs hx hx' (dualι R)
    ⟨2, TrivSqZeroExt.kerIdeal_sq R R⟩ h₁ (moveSeries a).hom (moveLaurent a).hom
    (congrArg CommAlgCat.Hom.hom (moveLaurent_comp a)) (moveSeries_C a) h₂
  obtain ⟨i, hi, hi'⟩ := exists_pointCover_hom hV hs hx' hx (dualπ R) ⟨1, pow_one _⟩ h₃
    (PowerSeries.mapAlgHom (dualπ R).hom) (LaurentSeries.mapCoeffAlgHom (dualπ R).hom)
    (ofPowerSeriesAlgHom_mapAlgHom k (dualπ R)) h₄ h₅
  exact ⟨a, f, i, hf, hf', hi, hi'⟩

/-- The complement of a point that moves does not move. -/
theorem range_thick_offι_subset (h : testHom (dualπ R) ≫ x' = x) :
    Set.range (pointCover hx hV hs).thick.offι.left ⊆
      Set.range (pointCover hx' hV hs).offι.left := by
  let J : Ideal (dual R : Type u) := RingHom.ker (dualπ R).hom
  let q : dual R ⟶ .of k ((dual R : Type u) ⧸ J) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)
  have hq : testHom q ≫ testHom (dualι R) ≫ x = testHom q ≫ x' := by
    have h₁ : dualπ R ≫ dualι R ≫ q = q :=
      CommAlgCat.hom_ext (AlgHom.ext fun z ↦ Ideal.Quotient.eq.2
        ((map_sub (dualπ R).hom _ _).trans (sub_self _)))
    rw [← h, ← Category.assoc, ← Category.assoc, ← testHom_comp, ← testHom_comp, ← Category.assoc,
      Category.assoc, h₁]
  rintro _ ⟨z, rfl⟩
  refine (Set.ext_iff.1 (Scheme.Opens.range_ι (graphsComplementOpens
    (PointFibre.pointTuple (onePoint x')))) _).2 ?_
  refine (preimage_graphsComplementOpens_onePoint (dualι R)
    (J := J) ⟨2, TrivSqZeroExt.kerIdeal_sq R R⟩ hq).le ?_
  have h₂ : (pointCover hx hV hs).offι.left ((pointCover hx hV hs).thickFst.off.left z) =
      (X ◁ testHom (dualι R)).left ((pointCover hx hV hs).thick.offι.left z) :=
    congrArg (fun f ↦ f.left z) (pointCover hx hV hs).thickFst.off_comp
  exact (congrArg (· ∈ graphsComplementOpens (PointFibre.pointTuple (onePoint x))) h₂).mp
    ((pointCover hx hV hs).thickFst.off.left z).2

variable {hV hs hx hx'} in
/-- The disc and the punctured disc around a point that moves are constant. -/
theorem isIso_toThick_pointCover {a : R}
    {φ : DiscCover.Hom (X ◁ testHom (dualι R)) (pointCover hx' hV hs) (pointCover hx hV hs)}
    (hφ : φ.disc = testHom (moveSeries a)) (hφ' : φ.punctured = testHom (moveLaurent a)) :
    IsIso φ.toThick.disc ∧ IsIso φ.toThick.punctured := by
  constructor
  · exact DiscCover.isIso_toThick_disc φ (C_eps_mul_C_eps R) (r := CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k R (R : Type u)⟦X⟧)) (q := CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k (dual R) (dual R : Type u)⟦X⟧)) rfl
      (CommAlgCat.hom_ext (AlgHom.ext (moveSeries_C a)))
      (bijective_dualLift_powerSeries (moveSeries_comp_eq a))
      (IsIso.id _) ((Category.id_comp _).trans (pointCover_discι_snd hx hV hs).symm) (IsIso.id _)
      ((Category.id_comp _).trans (pointCover_discι_snd hx' hV hs).symm)
      ((Category.comp_id _).trans (hφ.trans (Category.id_comp _).symm))
  · exact DiscCover.isIso_toThick_punctured φ (laurentConst_eps_mul_eps R) rfl
      (laurentConst_comp_moveLaurent a) (bijective_dualLift_laurentSeries (moveLaurent_comp_eq a))
      (IsIso.id _) (pointCover_puncι_snd hV hs hx) (IsIso.id _) (pointCover_puncι_snd hV hs hx')
      ((Category.comp_id _).trans (hφ'.trans (Category.id_comp _).symm))

/-- **The disc around a point that moves is the constant one**, in a coordinate that moves. -/
theorem exists_thick_hom {H : Type u} [CommRing H] [HopfAlgebra k H]
    (h : testHom (dualπ R) ≫ x' = x) :
    ∃ m : DiscCover.Hom (𝟙 _) (pointCover hx hV hs).thick (pointCover hx' hV hs),
      (pointCover hx hV hs).closed.punctured ≫ m.punctured = puncturedDiscOverMap (dualπ R) ∧
      ∀ v : tangentSpace k H (R : Type u)⸨X⸩, m.punctured ≫ groupPoint
        (smallPoint (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι R).hom))
          (laurentConst_eps_mul_eps R) v) =
        DiscCover.loop (laurentConst R) (𝟙 _) (pointCover_puncι_snd hV hs hx) v := by
  obtain ⟨a, φ, i, hφ, hφ', -, hi⟩ := exists_hom_pointCover hV hs hx hx' h
  obtain ⟨h₁, h₂⟩ := isIso_toThick_pointCover hφ hφ'
  obtain ⟨m, hm, hm'⟩ := DiscCover.exists_hom_thick h₁ h₂ (range_thick_offι_subset hV hs hx hx' h) i
    ((congrArg₂ (· ≫ ·) hi hφ').trans (puncturedDiscOverMap_moveLaurent a))
  refine ⟨m, hm.trans hi, fun v ↦ Eq.trans (congrArg (m.punctured ≫ ·) ?_) (hm' _)⟩
  rw [← smallPoint_moveLaurent a v]
  exact ((DiscCover.toThick_comp_loop (moveLaurent a) (laurentConst_eps_mul_eps R) φ
    (laurentConst R) (pointCover_puncι_snd hV hs hx) rfl (laurentConst_comp_moveLaurent a)
      (w := 𝟙 _) ((Category.comp_id _).trans (hφ'.trans (Category.id_comp _).symm))
        (pointCover_puncι_snd hV hs hx') v).trans (Category.id_comp _)).symm

end SatakeTheory.CoarseFunctor
