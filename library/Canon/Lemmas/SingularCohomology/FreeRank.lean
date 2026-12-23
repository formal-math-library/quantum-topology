/-
The rank of integral cohomology when the integral homology is finitely generated.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The rank of integral cohomology

For a space with finitely generated integral homology the Kronecker pairing
`H^n(X; ℤ) → Hom (H_n(X), ℤ)` is onto and has a torsion kernel.  Hence the rank of `H^n(X; ℤ)`
is the dimension of `H^n(X; ℚ)`; in particular this holds for compact manifolds.

## Main results

* `AlgebraicTopology.exists_zsmul_eq_zero_of_kronecker_eq_zero`: the kernel is torsion.
* `AlgebraicTopology.IsHomologyFinite.finrank_singularCohomologyB_int`: the comparison of ranks.
* `AlgebraicTopology.finrank_singularCohomologyB_int_of_compactSpace`: the case of a manifold.
-/

open CategoryTheory Simplicial Opposite Module

noncomputable section

/-- An additive map of abelian groups as a linear map, whatever the module structures over the
integers. -/
def AddMonoidHom.toIntLinear {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {_ : Module ℤ A} {_ : Module ℤ B} (f : A →+ B) : A →ₗ[ℤ] B :=
  { f with map_smul' := fun k a => map_intCast_smul f ℤ ℤ k a }

/-- On the kernel of a map into a free module, a map on the kernel of a surjection onto a
finitely generated module extends to the whole module after multiplication by some scalar. -/
theorem LinearMap.exists_smul_extends_of_finite {R C F H A : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup C] [Module R C] [AddCommGroup F] [Module R F]
    [Module.Free R F] [AddCommGroup H] [Module R H] [Module.Finite R H] [AddCommGroup A]
    [Module R A] (g : C →ₗ[R] F) (π : LinearMap.ker g →ₗ[R] H) (hπ : Function.Surjective π)
    (l : LinearMap.ker π →ₗ[R] A) :
    ∃ m : R, m ≠ 0 ∧ ∃ e : C →ₗ[R] A, ∀ z : LinearMap.ker π, e z.1.1 = m • l z := by
  set T := Submodule.torsion R H
  obtain ⟨m, hann, hm⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := R) (M := H))
  have hmT : ∀ t ∈ T, m • t = 0 := fun t ht =>
    congrArg Subtype.val (Submodule.mem_annihilator.1 hann ⟨t, ht⟩ Submodule.mem_top)
  have : Module.Free R (H ⧸ T) := Module.free_of_finite_type_torsion_free'
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (T.mkQ ∘ₗ π) LinearMap.id
    (T.mkQ_surjective.comp hπ)
  let r : LinearMap.ker g →ₗ[R] LinearMap.ker g := LinearMap.id - σ ∘ₗ T.mkQ ∘ₗ π
  have hr : ∀ z, π (r z) ∈ T := fun z => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [sub_eq_zero]
    exact (LinearMap.congr_fun hσ (T.mkQ (π z))).symm
  let k : LinearMap.ker g →ₗ[R] LinearMap.ker π := (m • r).codRestrict _ fun z => by
    rw [LinearMap.mem_ker, LinearMap.smul_apply, map_smul, hmT _ (hr z)]
  obtain ⟨e, he⟩ := g.exists_comp_subtype_eq_of_free (l ∘ₗ k)
  refine ⟨m, nonZeroDivisors.ne_zero hm, e, fun z => ?_⟩
  refine (LinearMap.congr_fun he z.1).trans ?_
  rw [LinearMap.comp_apply, ← map_smul]
  congr 1
  apply Subtype.ext
  simp [k, r, LinearMap.mem_ker.1 z.2]

/-- The rank of the homomorphisms to the ring on a finitely generated module over a principal
ideal domain. -/
theorem Module.finrank_linearMap_of_isPrincipalIdealRing (R H : Type*) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup H] [Module R H] [Module.Finite R H] :
    finrank R (H →ₗ[R] R) = finrank R H := by
  have : Module.Free R (H ⧸ Submodule.torsion R H) := Module.free_of_finite_type_torsion_free'
  have e : ((H ⧸ Submodule.torsion R H) →ₗ[R] R) ≃ₗ[R] (H →ₗ[R] R) :=
    LinearEquiv.ofBijective (LinearMap.lcomp R R (Submodule.torsion R H).mkQ)
      ⟨fun f g h => Submodule.linearMap_qext _ h, fun f =>
        ⟨(Submodule.torsion R H).liftQ f fun x hx => by
          obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
          rw [LinearMap.mem_ker]
          have h : (a : R) • f x = 0 := (map_smul f (a : R) x).symm.trans
            ((congrArg f ha).trans (map_zero f))
          exact (smul_eq_zero.1 h).resolve_left (nonZeroDivisors.ne_zero a.2),
          LinearMap.ext fun _ => rfl⟩⟩
  rw [← e.finrank_eq, Module.finrank_linearMap_self,
    finrank_quotient_eq_of_le_torsion le_rfl]

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- **The kernel of the Kronecker pairing is torsion** when the homology in the degree below is
finitely generated. -/
theorem exists_zsmul_eq_zero_of_kronecker_eq_zero
    (hfin : Module.Finite ℤ ((singularChainComplexB ℤ X).homology n))
    {c : singularCohomologyB ℤ X ℤ (n + 1)} (hc : singularCohomologyB.kronecker ℤ X ℤ (n + 1) c = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  set e : singularChain X (n + 1) →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ (φ : singularCochain X ℤ (n + 1))
  -- the cochain vanishes on cycles
  have he : ∀ w, singularChainBoundary X (n + 1) w = 0 → e w = 0 := fun w hw => by
    have h := isCycle_singularChainLinearEquivFinsupp_symm w hw
    have h1 := LinearMap.congr_fun hc (cycleClass ℤ (singularChainComplexB ℤ X) (n + 1)
      ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm w))
    rw [cycleClass_of_isCycle ℤ (n + 1) _ h] at h1
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (singularCohomologyB.kronecker_mk_homologyπ ℤ φ _).symm
    exact (singularChainEval_symm_apply _ w).symm.trans
      (congrArg (singularChainEval ℤ (n + 1) φ.1) (iCycles_moduleCatCyclesIso_inv ℤ (n + 1) _ h).symm)
  let π₀ : LinearMap.ker (singularChainBoundary X n) →+
      (singularChainComplexB ℤ X).homology n :=
    AddMonoidHom.mk' (fun z => cycleClass ℤ (singularChainComplexB ℤ X) n
        ((singularChainLinearEquivFinsupp ℤ X n).symm z.1)) fun z z' => by
      simp only [Submodule.coe_add, map_add]
      exact cycleClass_add ℤ n _ _ (isCycle_singularChainLinearEquivFinsupp_symm z.1 z.2)
        (isCycle_singularChainLinearEquivFinsupp_symm z'.1 z'.2)
  have hker : ∀ z, π₀ z = 0 ↔ ∃ w, singularChainBoundary X (n + 1) w = z.1 := fun z => by
    have h := cycleClass_symm_eq_iff z.1 0 z.2 (map_zero _)
    rw [map_zero, cycleClass_zero, sub_zero] at h
    exact h
  have hπ : Function.Surjective π₀ := fun y => by
    obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ n y
    exact ⟨⟨singularChainLinearEquivFinsupp ℤ X n x,
      singularChainBoundary_eq_zero_of_isCycle x hx⟩, congrArg
        (cycleClass ℤ (singularChainComplexB ℤ X) n) (LinearEquiv.symm_apply_apply _ x)⟩
  let π : LinearMap.ker (singularChainBoundary X n) →ₗ[ℤ]
      (singularChainComplexB ℤ X).homology n := π₀.toIntLinear
  choose w hw using fun z : LinearMap.ker π => (hker z.1).1 z.2
  let l₀ : LinearMap.ker π →+ ℤ := AddMonoidHom.mk' (fun z => e (w z)) fun z z' => by
    rw [← sub_eq_zero, ← map_add, ← map_sub]
    refine he _ ?_
    rw [map_sub, map_add, hw, hw, hw]
    exact sub_self _
  let l : LinearMap.ker π →ₗ[ℤ] ℤ := l₀.toIntLinear
  obtain ⟨m, hm, g, hg⟩ := LinearMap.exists_smul_extends_of_finite
    (singularChainBoundary X n) π hπ l
  refine ⟨m, hm, ?_⟩
  rw [← singularCohomologyB.mk_zsmul, singularCohomologyB.mk_eq_zero_iff,
    mem_singularCoboundaries_succ_iff]
  refine ⟨cochainOfLinearMap g, funext fun τ => ?_⟩
  rw [singularCoboundary_cochainOfLinearMap_apply]
  have hz : singularChainBoundary X (n + 1) (Finsupp.single τ 1) ∈
      LinearMap.ker (singularChainBoundary X n) := by
    rw [LinearMap.mem_ker]
    cases n with
    | zero => rfl
    | succ k => exact singularChainBoundary_singularChainBoundary _ _
  have hb : (⟨_, hz⟩ : LinearMap.ker (singularChainBoundary X n)) ∈ LinearMap.ker π :=
    (hker _).2 ⟨_, rfl⟩
  refine (hg ⟨⟨_, hz⟩, hb⟩).trans ?_
  have h1 : e (w ⟨⟨_, hz⟩, hb⟩) = e (Finsupp.single τ 1) := by
    rw [← sub_eq_zero, ← map_sub]
    exact he _ (by rw [map_sub, hw, sub_self])
  show m • e (w ⟨⟨_, hz⟩, hb⟩) = _
  rw [h1]
  simp [e]

/-- **The rank of integral cohomology** of a space with finitely generated homology is the
dimension of its rational cohomology. -/
theorem IsHomologyFinite.finrank_singularCohomologyB_int {N : ℕ} (h : IsHomologyFinite X N)
    (n : ℕ) :
    finrank ℤ (singularCohomologyB ℤ X ℤ (n + 1)) =
      finrank ℚ (singularCohomologyB ℚ X ℚ (n + 1)) := by
  set K := LinearMap.ker (singularCohomologyB.kronecker ℤ X ℤ (n + 1))
  have hK : K ≤ Submodule.torsion ℤ _ := fun c hc => by
    obtain ⟨m, hm, hmc⟩ := exists_zsmul_eq_zero_of_kronecker_eq_zero (h.1 n) hc
    exact (Submodule.mem_torsion_iff c).2 ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, hmc⟩
  have hsurj : Function.Surjective (singularCohomologyB.kronecker ℤ X ℤ (n + 1)) := fun ψ => by
    obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq ψ
    exact ⟨Submodule.Quotient.mk φ, hφ⟩
  have := h.1 (n + 1)
  rw [← finrank_quotient_eq_of_le_torsion hK,
    (LinearMap.quotKerEquivOfSurjective _ hsurj).finrank_eq, Module.finrank_linearMap_of_isPrincipalIdealRing ℤ _,
    h.finrank_singularCohomologyB_rat]
  exact (toNat_bettiNumber (n + 1) X).symm

/-- **The rank of the integral cohomology of a compact manifold**, possibly with boundary, is the
dimension of its rational cohomology. -/
theorem finrank_singularCohomologyB_int_of_compactSpace {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [CompactSpace M] (n : ℕ) :
    finrank ℤ (singularCohomologyB ℤ M ℤ (n + 1)) =
      finrank ℚ (singularCohomologyB ℚ M ℚ (n + 1)) :=
  let ⟨_, hN⟩ := exists_isHomologyFinite_of_compactSpace I M
  hN.finrank_singularCohomologyB_int n

end AlgebraicTopology

end
