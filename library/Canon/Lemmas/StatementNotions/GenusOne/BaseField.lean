/-
Vector fields that keep a lattice of rank one act on its base locus.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpHorizontal
import Canon.Lemmas.StatementNotions.GenusOne.BaseLocus
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Vector fields and the base locus

A derivation of the function field that keeps the base ring, its maximal ideal, the space of the
linear forms and the lattice, the last two up to a factor, acts on the forms of each degree that
trivialise the lattice.  So the linear vector field that it gives on the polynomials keeps those
that define the base locus.

## Main results

* `StatementNotions.GenusOne.mkDerivation_mem`
-/

open IsLocalRing MvPolynomial

namespace StatementNotions.GenusOne

variable {R K k ι : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Field k]
  [Algebra k R] [Algebra k K] [IsScalarTower k R K] [Fintype ι] {x : ι → K} {D : Submodule R K}

/-- **Vector fields act on the equations of the base locus.** -/
theorem mkDerivation_mem (ξ : Derivation k K K)
    (hR : ∀ r : R, ∃ r' : R, ξ (algebraMap R K r) = algebraMap R K r')
    (hR' : ∀ r ∈ maximalIdeal R, ∃ r' ∈ maximalIdeal R,
      ξ (algebraMap R K r) = algebraMap R K r') {A : Matrix ι ι k} {θ η : K}
    (hx : ∀ j, ξ (x j) = ∑ l, A j l • x l + θ * x j) (hD : ∀ d ∈ D, ξ d + η * d ∈ D) {n : ℕ}
    {f : MvPolynomial ι k} (hf : f.IsHomogeneous n)
    (h : aeval x f ∈
      traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n) :
    (mkDerivation k (fun j ↦ ∑ l, A j l • (X l : MvPolynomial ι k)) f).IsHomogeneous n ∧
      aeval x (mkDerivation k (fun j ↦ ∑ l, A j l • (X l : MvPolynomial ι k)) f) ∈
        traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n := by
  have hL : mkDerivation k (fun j ↦ ∑ l, A j l • (X l : MvPolynomial ι k)) f =
      ∑ j, pderiv j f * ∑ l, A j l • X l := by
    conv_lhs => rw [← aeval_X_left_apply f, derivation_aeval]
    simp
  rw [hL]
  set M := Submodule.span R (Set.range x)
  have hr (r : R) (m : K) : ξ (r • m) = r • ξ m + ξ (algebraMap R K r) * m := by
    rw [Algebra.smul_def, Algebra.smul_def, ξ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm m]
  have h1 {m} (hm : m ∈ M) : ξ m - θ * m ∈ M := by
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j, rfl⟩ := hm
      rw [hx, add_sub_cancel_right]
      exact sum_mem fun l _ ↦ M.smul_of_tower_mem _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb =>
      convert! add_mem ha hb using 1
      rw [map_add]
      ring
    | smul r a ha' ha =>
      obtain ⟨r', hr'⟩ := hR r
      convert! add_mem (M.smul_mem r ha) (M.smul_mem r' ha') using 1
      rw [hr, hr', smul_sub, Algebra.smul_def r', mul_smul_comm]
      ring
  have hn (n : ℕ) {m} (hm : m ∈ M ^ n) : ξ m - n * θ * m ∈ M ^ n := by
    induction n generalizing m with
    | zero =>
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero M ▸ hm)
      obtain ⟨r', hr'⟩ := hR r
      simp [hr', Submodule.mem_one]
    | succ n ih =>
      rw [pow_succ] at hm ⊢
      induction hm using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        convert! add_mem (Submodule.mul_mem_mul (ih ha) hb) (Submodule.mul_mem_mul ha (h1 hb))
          using 1
        rw [ξ.leibniz, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      | add a _ b _ ha hb =>
        convert! add_mem ha hb using 1
        rw [map_add]
        ring
  have hT {m} (hm : m ∈ traceForms R x D n) : ξ m - n * θ * m ∈ traceForms R x D n := by
    induction hm using Submodule.mul_induction_on' with
    | mem_mul_mem l hl d hd =>
      have hl' : ξ l - n * θ * l - η * l ∈ M ^ n / D :=
        Submodule.mem_div_iff_forall_mul_mem.2 fun d hd ↦ by
          convert! sub_mem (hn n (Submodule.mem_div_iff_forall_mul_mem.1 hl d hd))
            (Submodule.mem_div_iff_forall_mul_mem.1 hl _ (hD d hd)) using 1
          rw [ξ.leibniz, smul_eq_mul, smul_eq_mul]
          ring
      convert! add_mem (Submodule.mul_mem_mul hl' hd) (Submodule.mul_mem_mul hl (hD d hd)) using 1
      rw [ξ.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    | add a _ b _ ha hb =>
      convert! add_mem ha hb using 1
      rw [map_add]
      ring
  have hm {m} (hm : m ∈ maximalIdeal R • M ^ n) : ξ m - n * θ * m ∈ maximalIdeal R • M ^ n := by
    induction hm using Submodule.smul_induction_on' with
    | smul r hr₀ m hm =>
      obtain ⟨r', hr₁, hr'⟩ := hR' r hr₀
      convert! add_mem (Submodule.smul_mem_smul hr₀ (hn n hm)) (Submodule.smul_mem_smul hr₁ hm)
        using 1
      rw [hr, hr', smul_sub, Algebra.smul_def r', mul_smul_comm]
      ring
    | add a _ b _ ha hb =>
      convert! add_mem ha hb using 1
      rw [map_add]
      ring
  constructor
  · refine .sum _ _ _ fun j _ ↦ ?_
    obtain _ | n := n
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
      rw [hf, pderiv_C, zero_mul]
      exact isHomogeneous_zero ..
    · exact (hf.pderiv (i := j)).mul (.sum _ _ _ fun l _ ↦
        (smul_eq_C_mul (X l) (A j l)).symm ▸ (isHomogeneous_X k l).C_mul _)
  · have he : aeval x (∑ j, pderiv j f * ∑ l, A j l • X l) =
        ξ (aeval x f) - n * θ * aeval x f := by
      have h := congrArg (aeval x) hf.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_natCast, nsmul_eq_mul] at h
      simp only [derivation_aeval, hx, map_sum, map_mul, map_smul, aeval_X, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      rw [mul_right_comm, ← h, Finset.sum_mul, eq_sub_iff_add_eq]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [he]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
    rw [← hab]
    convert! Submodule.add_mem_sup (hT ha) (hm hb) using 1
    rw [map_add]
    ring

end StatementNotions.GenusOne
