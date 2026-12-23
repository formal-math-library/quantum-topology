/-
The signature of the point with its positive orientation is one, and no other integer.
-/
import Canon.Manifold.Signature
import Canon.Lemmas.Manifold.SignaturePoint
import Canon.Lemmas.Inertia.QuadraticForm
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The signature of a point

* `Manifold.isSignature_iff_exists_sigPos_sub_sigNeg`: an integer is a signature of an oriented
  manifold exactly when it is `sigPos Q - sigNeg Q` for the intersection form `Q` of a
  fundamental cycle.
* `Manifold.IsFundamentalCycle.eq_single_of_subsingleton`: on a one-point manifold oriented by
  its empty basis, every fundamental cycle is the point with coefficient `1`.
* `Manifold.isSignature_euclidean_zero_iff`: the point `ℝ⁰`, oriented by its empty basis, has
  signature `1` and no other.
-/

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

namespace Manifold

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Orientation J W} {k : ℕ} {s : ℤ}

/-- An integer is a signature of an oriented manifold exactly when it is `sigPos Q - sigNeg Q`
for the intersection form `Q` of a fundamental cycle. -/
theorem isSignature_iff_exists_sigPos_sub_sigNeg :
    IsSignature k o s ↔ ∃ (z : singularChain W (2 * k + 2 * k))
      (Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))),
      IsFundamentalCycle o z ∧
        (∀ φ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k), Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) ∧
        s = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := by
  unfold IsSignature
  simp only [QuadraticForm.exists_basis_inertia_iff]

/-- A manifold with a signature of index `k` has dimension `2 * k + 2 * k`. -/
theorem IsSignature.finrank_eq_add (h : IsSignature k o s) : finrank ℝ E = 2 * k + 2 * k := by
  obtain ⟨z, Q, hz, -, -⟩ := h
  exact hz.1

end General

section Point

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]

/-- On a one-point manifold, oriented by its empty basis, every fundamental cycle is the point
with coefficient `1`. -/
theorem IsFundamentalCycle.eq_single_of_subsingleton {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (p : (TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌) {z : singularChain E 0}
    (h : IsFundamentalCycle (Orientation.ofModel 𝓘(ℝ, E) b.orientation) z) :
    z = Finsupp.single p 1 := by
  have hsub : Subsingleton ((TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌) :=
    ⟨fun _ _ => SingularSimplex.ext_toMap fun _ => Subsingleton.elim _ _⟩
  obtain ⟨-, -, h3⟩ := h
  obtain ⟨a, b', t₀, τ, w, u, c, -, hor, -, -, -, hu, hw⟩ :=
    h3 (0 : E) BoundarylessManifold.isInteriorPoint
  have hc : c = 1 := by
    rcases hor with ⟨-, hc⟩ | ⟨hb, -⟩
    · exact hc
    · exfalso
      have hfin : finrank ℝ E = 0 := finrank_zero_of_subsingleton
      have hbb : b' = b := Basis.eq_of_apply_eq fun i => absurd i.2 (by omega)
      rw [hbb] at hb
      exact Module.Ray.ne_neg_self _ hb
  have hu0 : u = 0 := by
    obtain ⟨u', rfl⟩ := hu
    have hempty : IsEmpty ((TopCat.toSSet.obj (TopCat.of ({(0 : E)}ᶜ : Set E))) _⦋0⦌) := by
      refine ⟨fun s => ?_⟩
      exact (SingularSimplex.toMap s (stdSimplex.vertex 0)).2 (Subsingleton.elim _ _)
    rw [Subsingleton.elim u' 0, map_zero]
  have hw0 : singularChainBoundary E (0 + 1) w = 0 := by
    have hz : singularChainBoundary E (0 + 1) = 0 := by
      refine Finsupp.lhom_ext fun s k => ?_
      have hδ : (TopCat.toSSet.obj (TopCat.of E)).δ (1 : Fin 2) s =
          (TopCat.toSSet.obj (TopCat.of E)).δ (0 : Fin 2) s := Subsingleton.elim _ _
      simp [singularChainBoundary, Fin.sum_univ_two, hδ]
    rw [hz, LinearMap.zero_apply]
  rw [hw0, hu0, hc, sub_zero, eq_comm, sub_eq_zero] at hw
  rw [hw, Subsingleton.elim τ p]

/-- **The signature of a point.**  The point `ℝ⁰` with its positive orientation, that of the
empty basis, has signature `1` and no other. -/
theorem isSignature_euclidean_zero_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (s : ℤ) : IsSignature 0 (Orientation.ofModel (𝓡 0) b.orientation) s ↔ s = 1 := by
  have hS : (𝓡 0).boundary (EuclideanSpace ℝ (Fin 0)) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  let p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
      (ContinuousMap.const _ 0)
  constructor
  · intro h
    obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
    have hz' := hz.eq_single_of_subsingleton p
    refine sigPos_sub_sigNeg_eq_one_of_subsingleton hS p Q fun φ => ?_
    rw [hQ, hz', Finsupp.linearCombination_single, one_smul]
    exact cochainCup_zero_zero_apply φ.1 φ.1 _
  · rintro rfl
    obtain ⟨Q, hQ⟩ := exists_quadraticForm_mk_eq_mul_self
      ((𝓡 0).boundary (EuclideanSpace ℝ (Fin 0))) p
    refine isSignature_iff_exists_sigPos_sub_sigNeg.2
      ⟨Finsupp.single p 1, Q, isFundamentalCycle_single_of_subsingleton b p, fun φ => ?_,
        (sigPos_sub_sigNeg_eq_one_of_subsingleton hS p Q hQ).symm⟩
    rw [hQ, Finsupp.linearCombination_single, one_smul]
    exact (cochainCup_zero_zero_apply φ.1 φ.1 p).symm

end Point

end Manifold
