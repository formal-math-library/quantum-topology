/-
Graded bases of the real homology of the three-sphere.
-/
import Canon.Lemmas.HomologyOrientation.Scaling
import Canon.Lemmas.Manifold.PointDual
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.SphereTopology

/-!
# Graded bases of the real homology of the three-sphere

The real homology of `S³` is of dimension one in the degrees `0` and `3` and vanishes in the
other degrees, so a graded basis of it consists of a multiple of the class of a point and a
non-zero class of degree three.

## Main results

* `AlgebraicTopology.card_basis_sphereThree`: the numbers of vectors of a graded basis.
* `AlgebraicTopology.exists_gradedBasis_sphereThree`: a graded basis formed by the class of a
  point and a given non-zero class of degree three.
* `AlgebraicTopology.HomologyOrientation.IsPositive.sphereThree_of_smul`,
  `AlgebraicTopology.HomologyOrientation.IsPositive.sphereThree_neg_of_smul`: the homology
  orientation determined by `(a [pt], b v)` is that of `([pt], v)` when `a b > 0`, and the
  opposite one when `a b < 0`.
* `Manifold.exists_dual_zero_of_apply_eq`: on a closed oriented manifold, the class `b [M]` is
  the cap product of the constant cocycle `b`, which takes the value `a b` on the class
  `a [pt]`, with a fundamental cycle.
-/

open CategoryTheory Module

noncomputable section

namespace AlgebraicTopology

/-- The three-sphere is path-connected. -/
instance pathConnectedSpace_sphereThree :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  EuclideanSpace.pathConnectedSpace_sphere 2

/-- The third real homology of the three-sphere is of dimension one. -/
theorem finrank_homology_three_sphereThree :
    finrank ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) 3).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) = 1 := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℝ)
    (ModuleCat.of ℝ (ULift.{0} ℝ)) (d := 3) (by norm_num)
  exact e.finrank_eq.trans ((ULift.moduleEquiv (R := ℝ) (M := ℝ)).finrank_eq.trans
    (finrank_self ℝ))

/-- A graded basis of the real homology of the three-sphere has one vector in the degrees `0`
and `3` and no vector in the other degrees. -/
theorem card_basis_sphereThree {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) :
    k 0 = 1 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 1 ∧ ∀ n, k (n + 4) = 0 := by
  have hz : ∀ i, i ≠ 0 → i ≠ 3 → k i = 0 := fun i hi hi3 => by
    have := subsingleton_singularHomology_sphere (R := ℝ) (M := ModuleCat.of ℝ (ULift.{0} ℝ))
      (k := i) (d := 3) hi hi3
    have h1 := (Module.finrank_eq_card_basis (h i)).symm.trans
      (Module.finrank_zero_of_subsingleton (R := ℝ)
        (M := ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
            (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
    simpa using h1
  refine ⟨?_, hz 1 (by norm_num) (by norm_num), hz 2 (by norm_num) (by norm_num), ?_,
    fun n => hz (n + 4) (by omega) (by omega)⟩
  · have h1 := (Module.finrank_eq_card_basis (h 0)).symm.trans (Module.finrank_eq_card_basis
      (pointClassBasisOfPathConnected ℝ (Fin 1)
        (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    simpa using h1
  · have h1 := (Module.finrank_eq_card_basis (h 3)).symm.trans finrank_homology_three_sphereThree
    simpa using h1

/-- The real homology of the three-sphere has a graded basis formed by the class of a given
point and a given non-zero class of degree three. -/
theorem exists_gradedBasis_sphereThree
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {v : ((singularHomologyFunctor (ModuleCat.{0} ℝ) 3).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))} (hv : v ≠ 0) :
    ∃ (k : ℕ → ℕ)
      (h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
        (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))),
      (∀ j, h 0 j = pointClass ℝ x₀) ∧ (∀ j, h 3 j = v) ∧ {i | k i ≠ 0}.Finite := by
  have hli : LinearIndependent ℝ (fun _ : Fin 1 => v) :=
    linearIndependent_unique_iff.2 hv
  refine ⟨fun n => match n with
    | 0 => 1
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | _ + 4 => 0, fun n => match n with
    | 0 => pointClassBasisOfPathConnected ℝ (Fin 1) x₀
    | 1 =>
      have := subsingleton_singularHomology_sphere (R := ℝ)
        (M := ModuleCat.of ℝ (ULift.{0} ℝ)) (k := 1) (d := 3) (by norm_num) (by norm_num)
      Module.Basis.empty _
    | 2 =>
      have := subsingleton_singularHomology_sphere (R := ℝ)
        (M := ModuleCat.of ℝ (ULift.{0} ℝ)) (k := 2) (d := 3) (by norm_num) (by norm_num)
      Module.Basis.empty _
    | 3 => basisOfLinearIndependentOfCardEqFinrank hli
        (by rw [finrank_homology_three_sphereThree]; rfl)
    | m + 4 =>
      have := subsingleton_singularHomology_sphere (R := ℝ)
        (M := ModuleCat.of ℝ (ULift.{0} ℝ)) (k := m + 4) (d := 3) (by omega) (by omega)
      Module.Basis.empty _, fun j => ?_, fun j => ?_, ?_⟩
  · exact pointClassBasisOfPathConnected_apply ℝ (Fin 1) x₀ j
  · show (basisOfLinearIndependentOfCardEqFinrank hli _) j = v
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  · refine (Set.finite_lt_nat 4).subset fun i hi => ?_
    by_contra hge
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hge)
    exact hi (by rw [Nat.add_comm])

namespace HomologyOrientation

variable {k k' : ℕ → ℕ}
  {h : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
    (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))}
  {h' : ∀ i, Module.Basis (Fin (k' i)) ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj
    (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))}
  {ω : HomologyOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {v : ((singularHomologyFunctor (ModuleCat.{0} ℝ) 3).obj
    (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))} {a b : ℝ}

/-- Two graded bases `([pt], v)` and `(a [pt], b v)` of the real homology of the three-sphere
are related by multiplying two vectors of different degrees by `a` and `b`. -/
theorem sphereThree_smul_smul_aux (h0 : ∀ j, h 0 j = pointClass ℝ x₀) (h3 : ∀ j, h 3 j = v)
    (h0' : ∀ j, h' 0 j = a • pointClass ℝ x₀) (h3' : ∀ j, h' 3 j = b • v) :
    ∃ (e : k' = k) (j₀ : Fin (k 0)) (j₃ : Fin (k 3)),
      (e ▸ h') 0 j₀ = a • h 0 j₀ ∧ (e ▸ h') 3 j₃ = b • h 3 j₃ ∧
        ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨0, j₀⟩ → x ≠ ⟨3, j₃⟩ → (e ▸ h') x.1 x.2 = h x.1 x.2 := by
  obtain rfl : k' = k := card_eq_of_bases h' h
  obtain ⟨hk0, hk1, hk2, hk3, hk4⟩ := card_basis_sphereThree h
  have hs0 : Subsingleton (Fin (k' 0)) := by rw [hk0]; infer_instance
  have hs3 : Subsingleton (Fin (k' 3)) := by rw [hk3]; infer_instance
  refine ⟨rfl, ⟨0, by omega⟩, ⟨0, by omega⟩, ?_, ?_, ?_⟩
  · exact (h0' _).trans (congrArg _ (h0 _).symm)
  · exact (h3' _).trans (congrArg _ (h3 _).symm)
  · rintro ⟨i, j⟩ hne0 hne3
    match i, j, hne0, hne3 with
    | 0, j, hne0, _ => exact absurd (by rw [Subsingleton.elim j ⟨0, by omega⟩]) hne0
    | 1, j, _, _ => exact (Fin.cast hk1 j).elim0
    | 2, j, _, _ => exact (Fin.cast hk2 j).elim0
    | 3, j, _, hne3 => exact absurd (by rw [Subsingleton.elim j ⟨0, by omega⟩]) hne3
    | n + 4, j, _, _ => exact (Fin.cast (hk4 n) j).elim0

/-- On the three-sphere, if the graded basis `([pt], v)` determines the homology orientation
`ω` and `a b > 0`, then the graded basis `(a [pt], b v)` determines `ω`. -/
theorem IsPositive.sphereThree_of_smul (hω : ω.IsPositive h)
    (h0 : ∀ j, h 0 j = pointClass ℝ x₀) (h3 : ∀ j, h 3 j = v) (hab : 0 < a * b)
    (h0' : ∀ j, h' 0 j = a • pointClass ℝ x₀) (h3' : ∀ j, h' 3 j = b • v) :
    ω.IsPositive h' := by
  obtain ⟨rfl, j₀, j₃, e0, e3, hoff⟩ := sphereThree_smul_smul_aux h0 h3 h0' h3'
  exact hω.of_smul_smul (by norm_num) j₀ j₃ hab e0 e3 hoff

/-- On the three-sphere, if the graded basis `([pt], v)` determines the homology orientation
`ω` and `a b < 0`, then the graded basis `(a [pt], b v)` determines the opposite homology
orientation `-ω`. -/
theorem IsPositive.sphereThree_neg_of_smul (hω : ω.IsPositive h)
    (h0 : ∀ j, h 0 j = pointClass ℝ x₀) (h3 : ∀ j, h 3 j = v) (hab : a * b < 0)
    (h0' : ∀ j, h' 0 j = a • pointClass ℝ x₀) (h3' : ∀ j, h' 3 j = b • v) :
    (-ω).IsPositive h' := by
  obtain ⟨rfl, j₀, j₃, e0, e3, hoff⟩ := sphereThree_smul_smul_aux h0 h3 h0' h3'
  exact hω.neg_of_smul_smul (by norm_num) j₀ j₃ hab e0 e3 hoff

end HomologyOrientation

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology
open scoped Manifold Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a closed oriented manifold of dimension `d + 1` with a fundamental cycle `μ₀` and a
point `x₀`: the class `b [μ₀]` is the cap product of the class of the constant cocycle `b` with
a fundamental cycle, and this cocycle takes the value `a b` on the class `a [x₀]`.  Stated for
families with one member, `x j = a [x₀]` and `y j = b [μ₀]`, with the cap product spelled out
with chains. -/
theorem exists_dual_zero_of_apply_eq [BoundarylessManifold I M] {o : Orientation I M} {d : ℕ}
    {μ₀ : singularChain M (d + 1)} (hμ₀ : IsFundamentalCycle o μ₀) (x₀ : M) {a b : ℝ}
    {m : ℕ} (hm : m = 1)
    {x : Fin m → (singularChainComplexB ℝ M).homology 0}
    {y : Fin m → (singularChainComplexB ℝ M).homology (d + 1)}
    (hx : ∀ j, x j = a • pointClass ℝ x₀)
    (hy : ∀ j, y j = b • cycleClass ℝ (singularChainComplexB ℝ M) (d + 1)
      (singularChainToReal M (d + 1) μ₀)) :
    ∃ (μ : singularChain M (d + 1 + 0)) (β : Fin m → singularCocyclesB ℝ M ℝ 0),
      IsFundamentalCycle o μ ∧
      (∀ j, ∃ c : (singularChainComplexB ℝ M).cycles (d + 1),
        ((singularChainComplexB ℝ M).homologyπ (d + 1)).hom c = y j ∧
          ∀ φ : singularCochain M ℝ (d + 1),
            singularChainEval ℝ (d + 1) φ
                (((singularChainComplexB ℝ M).iCycles (d + 1)).hom c) =
              Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (d + 1) 0 φ
                (β j : singularCochain M ℝ 0)) μ) ∧
      ∀ i j, singularCohomologyB.kronecker ℝ M ℝ 0 (Submodule.Quotient.mk (β j)) (x i) =
        if i = j then a * b else 0 := by
  subst hm
  refine ⟨μ₀, fun _ => constCocycle M b, hμ₀, fun j => ?_, fun i j => ?_⟩
  · rw [hy]
    exact exists_cycles_eval_eq_cup_of_const (μ := μ₀) hμ₀.isCycle_singularChainToReal
      (constCocycle M b : singularCochain M ℝ 0) b fun _ => rfl
  · rw [if_pos (Subsingleton.elim i j), hx]
    have h3 := (singularCohomologyB.kronecker ℝ M ℝ 0
      (Submodule.Quotient.mk (constCocycle M b))).map_smul a (pointClass ℝ x₀)
    have h4 := singularCohomologyB.kronecker_mk_pointClass ℝ (constCocycle M b) x₀
    refine (h3.trans (congrArg _ h4)).trans ?_
    rw [constCocycle_apply, smul_eq_mul]

end Manifold
