import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Rescale
import Canon.Lemmas.SatakeTheory.PairAtlas.PointedCover

/-!
# Deep cocharacters

A line bundle on a curve has no first cohomology after a twist by a large multiple of a point. So a
torus bundle has twists at a point for which the lines of the positive roots have no first
cohomology.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.exists_surjective_lineDifference`: twists of lines.
* `SatakeTheory.HeckeSlices.exists_deep`: twists of torus bundles.
-/

noncomputable section

universe u

open TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCurve

open BunUnipotent

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- The line bundle given by a unit on the overlap. -/
private def line (u : C.Aˣ) : C.Bundle k :=
  (Bundle.trivial C k).rescale 1
    (u.map (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A))

/-- Lines without first cohomology. -/
private theorem surjective_lineDifference {u : C.Aˣ} (h : Function.Surjective (line u).cech) :
    Function.Surjective
      (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) (u : C.A)) := fun r ↦ by
  obtain ⟨⟨(a : k ⊗[k] C.A₀), (b : k ⊗[k] C.A₁)⟩, hr⟩ := h ((1 : k) ⊗ₜ[k] r)
  have hi {A : Type u} [CommRing A] [Algebra k A] (i : A →ₐ[k] C.A) (x : k ⊗[k] A) :
      Algebra.TensorProduct.lid k C.A (Algebra.TensorProduct.map (.id k k) i x) =
        i (Algebra.TensorProduct.lid k A x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul c x => simp
  refine ⟨(Algebra.TensorProduct.lid k C.A₀ a, -Algebra.TensorProduct.lid k C.A₁ b), ?_⟩
  have h₁ := congrArg (Algebra.TensorProduct.lid k C.A) (show 1 * C.res₀ k a +
    (1 : k) ⊗ₜ[k] (u : C.A) * C.res₁ k b = (1 : k) ⊗ₜ[k] r from hr)
  simpa [lineDifference, hi] using h₁

variable [IsAlgClosed k]

/-- Zeros of a function make a line larger. -/
private theorem euler_line_lt {s : C.A₁} (hs : ¬IsUnit s) {σ : C.Aˣ} (hσ : σ = C.i₁ s) (u : C.Aˣ) :
    (line u).euler < (line (u * σ⁻¹)).euler := by
  let f : Bundle.Hom (line u) (line (u * σ⁻¹)) :=
    { map₀ := .id
      map₁ := LinearMap.lsmul (k ⊗[k] C.A₁) (k ⊗[k] C.A₁) (1 ⊗ₜ s)
      map := .id
      map_ι₀ _ := rfl
      map_ι₁ (p : k ⊗[k] C.A₁) := by
        change (1 : k) ⊗ₜ[k] (u : C.A) * C.res₁ k p =
          (1 : k) ⊗ₜ[k] (↑(u * σ⁻¹) : C.A) * C.res₁ k (1 ⊗ₜ s * p)
        rw [map_mul, ← mul_assoc]
        congr 1
        simp [← hσ] }
  have hf : Function.Injective f.map := fun _ _ h ↦ h
  have := f.finite_coker_map₀ hf
  have := f.finite_coker_map₁ hf
  have := f.finite_coker_map hf
  have h := Bundle.euler_eq_add _ _ f hf
  have h₀ : Subsingleton ((line (u * σ⁻¹)).M ⧸ LinearMap.range (f.map.restrictScalars k)) :=
    Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 fun x ↦ ⟨x, rfl⟩)
  have h₁ : Nontrivial ((line (u * σ⁻¹)).M₁ ⧸ LinearMap.range (f.map₁.restrictScalars k)) := by
    refine Submodule.Quotient.nontrivial_iff.2 fun h ↦ hs ?_
    obtain ⟨(x : k ⊗[k] C.A₁), hx⟩ := LinearMap.range_eq_top.1 h (1 : k ⊗[k] C.A₁)
    have := congrArg (Algebra.TensorProduct.lid k C.A₁) (show 1 ⊗ₜ s * x = 1 from hx)
    exact IsUnit.of_mul_eq_one _ (by simpa using this)
  have h₂ := Module.finrank_pos (R := k)
    (M := (line (u * σ⁻¹)).M₁ ⧸ LinearMap.range (f.map₁.restrictScalars k))
  rw [Module.finrank_zero_of_subsingleton (R := k)
    (M := (line (u * σ⁻¹)).M ⧸ LinearMap.range (f.map.restrictScalars k))] at h
  omega

/-- **Lines have no first cohomology** after a twist by a large multiple of a divisor. -/
theorem exists_surjective_lineDifference {s : C.A₁} (hs : ¬IsUnit s) {σ : C.Aˣ}
    (hσ : σ = C.i₁ s) (u : C.Aˣ) : ∃ N : ℤ, ∀ n ≥ N, Function.Surjective
      (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) ↑(u * σ ^ (-n))) := by
  have h (n : ℕ) : (line u).euler + n ≤ (line (u * σ ^ (-n : ℤ))).euler := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := euler_line_lt hs hσ (u * σ ^ (-n : ℤ))
      rw [mul_assoc, ← zpow_neg_one, ← zpow_add] at h
      push_cast
      rw [neg_add]
      omega
  refine ⟨((Bundle.trivial C k).h1 - (line u).euler).toNat + 1, fun n hn ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  have := h n
  exact surjective_lineDifference (Bundle.h1_eq_zero_iff.1
    (Bundle.h1_eq_zero_of_lt_euler (by omega)))

end ClassicalLanglands.Picard.TwoChartCurve

namespace SatakeTheory.HeckeSlices

open AlgebraicGeometry BunUnipotent CategoryTheory HopfAlgebra
open ClassicalLanglands.Picard LanglandsStatement

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (.of k k) ⟶ X} (D : PointedCover x)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Deep cocharacters**: after a twist by a large dominant cocharacter the lines of the positive
roots have no first cohomology. -/
theorem exists_deep (hG : IsReductive k H) (P : BorelTorus k H Λ) (t : Multiplicative Λ →* D.R)
    (m : ℤ) : ∃ μ : Λ →+ ℤ, P.IsDominant μ ∧ (∀ β ∈ P.positiveRoots, m ≤ μ β) ∧
      ∀ β ∈ P.positiveRoots, Function.Surjective (lineDifference D.a₀ D.a₁
        ((t * D.power (-μ)) (Multiplicative.ofAdd β))) := by
  classical
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨ρ, -, hρ, -⟩ := P.exists_isPositiveGrading_height hG
  have hs : ¬IsUnit (show D.toTwoChartCurve.A₁ from D.coordinate) := fun h ↦ by
    have h₁ := D.le_preimage (Set.mem_univ (IsLocalRing.closedPoint k))
    exact (D.notMem_basicOpen_iff _ h₁).2 ⟨_, rfl⟩ ((X.left.basicOpen_of_isUnit h).ge h₁)
  choose N hN using fun β : Λ ↦ TwoChartCurve.exists_surjective_lineDifference
    (C := D.toTwoChartCurve) hs (σ := D.isUnit_coordinate.unit) rfl
      (t.toHomUnits (Multiplicative.ofAdd β))
  obtain ⟨M, hM⟩ := (P.finite_positiveRoots.image N).bddAbove
  let n := max (max M m) 0
  have h (β) (hβ : β ∈ P.positiveRoots) : n ≤ (n • ρ) β :=
    le_mul_of_one_le_right (le_max_right _ _) (hρ β hβ).1
  exact ⟨n • ρ, fun β hβ ↦ (le_max_right _ _).trans (h β hβ),
    fun β hβ ↦ ((le_max_right _ _).trans (le_max_left _ _)).trans (h β hβ), fun β hβ ↦ hN β _
      ((hM ⟨β, hβ, rfl⟩).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (h β hβ)))⟩

end SatakeTheory.HeckeSlices
