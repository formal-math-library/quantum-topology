/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Values
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CupReading

/-!
# Classes of odd degree

The affine Grassmannian of a connected reductive group has no cohomology in odd degrees, so that
classes of odd degree on its levels act as zero.

## Main results

* `SatakeTheory.ActsAlong.of_even`: it suffices to read the action of classes of even degree.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake DerivedCategory TopologicalSpace

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  smooth_latticeAmbient isProper_latticeAmbient

/-- The inverse image of zero is zero. -/
theorem IsInverseImage.eq_zero {k : Type u} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] {Z : Set X.left}
    {hZ : IsClosed Z} {f : Y ⟶ X} [Smooth f.left] {a : ℕ}
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    {t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K (a : ℤ)}
    (h : IsInverseImage f (0 : closedCohomology X hZ a) t y) : y = 0 := by
  obtain ⟨r, -, rfl⟩ := h
  rw [show toConstantComplex X hZ ≫ (0 : closedCohomology X hZ a) = 0 from comp_zero]
  simp [pullbackClass]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {ρ : MatrixRealisation k H} {a : ℕ}

include hG P in
/-- The part of a level of the affine Grassmannian has no cohomology in odd degrees. -/
theorem subsingleton_closedCohomology_part (ha : Odd a) (n : ℕ) : Subsingleton
    (closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) := by
  obtain ⟨hfin, hrank⟩ := finrank_closedCohomology_part hG P (ρ := ρ) (a := a) n
  refine Module.finrank_zero_iff.1 (hrank.trans ?_)
  rw [Set.eq_empty_of_forall_notMem (s := {l : Λ →+ ℤ | _}) fun l hl => ?_, Set.ncard_empty]
  exact Int.not_even_iff_odd.2 ((Int.odd_coe_nat a).2 ha) (hl.2 ▸ even_two_mul _)

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) {P}

include hG hγ in
/-- Classes of odd degree act as zero. -/
theorem IsActionOf.eq_zero_of_odd {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (h : IsActionOf ρ γ P x η) (ha : Odd a) : η = 0 := by
  have := fun n => subsingleton_closedCohomology_part hG P (ρ := ρ) ha n
  have hx : (0 : k) • x = x := funext fun n => Subsingleton.elim _ _
  have h' := (isActionOf_iff P).1 h
  have h₀ := h'.smul (0 : k)
  rw [← map_smul, hx, zero_smul] at h₀
  exact h'.unique hγ h₀

section Acts

variable {R : Over (Spec (CommRingCat.of k))} [Smooth R.hom] {Z : Closeds R.left}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  {t : (singleFunctor _ 0).obj (structureModule R) ⟶ K} (ht : IsConstantComplex Z t)
  {M : SheafOfModules.{u} (differentialOperatorSheaf R)} (hM : IsHolonomicDModule M)
  (hZ : ∀ V : R.left.Opens, Disjoint (V : Set R.left) Z → IsZeroOn M V) {V : Type*}
  {n : ℕ} {f : R ⟶ ρ.latticeAmbient n k} [Smooth f.left]
  {W : V → ∀ n, Ext (structureModule R) M n}
  {T : (ρ.cohomology P γ ⟶ ρ.cohomology P γ) → V → V}

include hG hγ ht hM hZ in
/-- **It suffices to read the action of classes of even degree.** -/
theorem ActsAlong.of_even (hT : ∀ v, W (T 0 v) = 0)
    (h : ∀ {a : ℕ}, Even a → ∀ {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ},
      IsActionOf ρ γ P x η →
      ∀ {z : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) K (a : ℤ)},
        IsInverseImage f (x n) t z → ∀ v, IsFamilyCup t z (W v) (W (T η v))) :
    ActsAlong P t f W T := by
  intro a x η hη z hz v
  obtain ha | ha := Nat.even_or_odd a
  · exact h ha hη hz v
  · have := subsingleton_closedCohomology_part hG P (ρ := ρ) ha n
    rw [Subsingleton.elim (x n) 0] at hz
    rw [hη.eq_zero_of_odd hG hγ ha, hT, hz.eq_zero]
    exact IsFamilyCup.zero_class fun n => (ht.2 _ (holonomicOn_single hM hZ n) _).exists

end Acts

end SatakeTheory

end
