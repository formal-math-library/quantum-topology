import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Gauss pairing of chains of curves

A chain is a formal integral combination of curves parametrised by the unit interval. The Gauss
integral extends to chains bilinearly. For two disjoint chains without boundary it lies in a fixed
discrete subgroup of the reals, so it does not change along a deformation through such chains.

## Main statements

* `Canon.ChainLinking.exists_int_mul_pairing`: a fixed multiple of the pairing is an integer.
* `Canon.ChainLinking.pairing_eq_of_homotopy`: the pairing is constant along deformations.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Canon.ChainLinking

/-- Euclidean three-space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A formal integral combination of curves. -/
abbrev Chain := (ℝ → V) →₀ ℤ

/-- The end of a curve minus its start. -/
def boundary : Chain →ₗ[ℤ] (V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun γ => Finsupp.single (γ 1) 1 - Finsupp.single (γ 0) 1

/-- The Gauss integral, extended to chains bilinearly. -/
def pairing : Chain →ₗ[ℤ] Chain →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun γ => Finsupp.linearCombination ℤ (gaussLinkingIntegral γ)

/-- The chain of indexed curves with multiplicities. -/
def family {ι : Type*} [Fintype ι] (m : ι → ℤ) (γ : ι → ℝ → V) : Chain :=
  ∑ i, Finsupp.single (γ i) (m i)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma boundary_family (m : ι → ℤ) (γ : ι → ℝ → V) :
    boundary (family m γ) =
      ∑ i, m i • (Finsupp.single (γ i 1) (1 : ℤ) - Finsupp.single (γ i 0) 1) := by
  simp [boundary, family]

lemma pairing_family (m : ι → ℤ) (γ : ι → ℝ → V) (n : κ → ℤ) (δ : κ → ℝ → V) :
    pairing (family m γ) (family n δ) =
      ∑ i, ∑ j, (m i : ℝ) * n j * gaussLinkingIntegral (γ i) (δ j) := by
  simp only [pairing, family, map_sum, Finsupp.linearCombination_single, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

/-! ### Reparametrisations -/

variable {γ δ : ℝ → V}

/-- The Gauss integral of disjoint curves does not depend on their order. -/
lemma gauss_comm (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ) (hne : ∀ s t, γ s ≠ δ t) :
    gaussLinkingIntegral δ γ = gaussLinkingIntegral γ δ := by
  have hc := GaussIntegral.continuous_density hγ hδ hne
  have hi : IntegrableOn (uncurry fun t s => GaussIntegral.density γ δ s t)
      (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hd : ∀ s t, GaussIntegral.density δ γ t s = GaussIntegral.density γ δ s t := fun s t => by
    rw [GaussIntegral.density, GaussIntegral.density, norm_sub_rev]
    congr 1
    simp [Matrix.det_fin_three]
    ring
  rw [gaussLinkingIntegral_eq_density, gaussLinkingIntegral_eq_density,
    intervalIntegral_intervalIntegral_swap hi]
  simp only [hd]

lemma density_of_eq {γ' : ℝ → V} {s s' t c : ℝ} (h : γ s = γ' s')
    (h' : deriv γ s = c • deriv γ' s') :
    GaussIntegral.density γ δ s t = c * GaussIntegral.density γ' δ s' t := by
  simp only [GaussIntegral.density, h, h', Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma continuous_density_left (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ)
    (hne : ∀ s t, γ s ≠ δ t) (t : ℝ) : Continuous fun s => GaussIntegral.density γ δ s t := by
  simpa [Function.comp_def] using (GaussIntegral.continuous_density hγ hδ hne).comp
    (g := fun z : ℝ × ℝ => GaussIntegral.density γ δ z.2 z.1)
    ((continuous_const (y := t)).prodMk continuous_id)

/-- Reversing a curve changes the sign of the Gauss integral. -/
lemma gauss_reverse :
    gaussLinkingIntegral (fun s => γ (1 - s)) δ = -gaussLinkingIntegral γ δ := by
  rw [gaussLinkingIntegral_eq_density, gaussLinkingIntegral_eq_density, ← mul_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hd : ∀ s, GaussIntegral.density (fun s => γ (1 - s)) δ s t =
      -GaussIntegral.density γ δ (1 - s) t := fun s => by
    rw [← neg_one_mul (GaussIntegral.density γ δ (1 - s) t)]
    exact density_of_eq rfl (by rw [deriv_comp_const_sub]; simp)
  simp only [hd, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
    (fun s => GaussIntegral.density γ δ s t), sub_self, sub_zero]

/-! ### Curves run one after the other -/

/-- A change of time that rests near `0` and near `1`. -/
def flat (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

lemma contDiff_flat : ContDiff ℝ 1 flat :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma flat_of_le {t : ℝ} (h : t ≤ 1 / 3) : flat t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma flat_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : flat t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma flat_mem_Icc (t : ℝ) : flat t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The curves `p j` one after the other, `N` in a period. -/
def concat (N : ℕ) (p : ℤ → ℝ → V) (t : ℝ) : V := p ⌊N * t⌋ (flat (Int.fract (N * t)))

section Concat

variable {N : ℕ} {p : ℤ → ℝ → V}

lemma periodic_concat (hp : ∀ j, p (j + N) = p j) : Periodic (concat N p) 1 := fun t => by
  have h : (N : ℝ) * (t + 1) = N * t + ((N : ℤ) : ℝ) := by push_cast; ring
  simp only [concat, h, Int.floor_add_intCast, Int.fract_add_intCast, hp]

lemma concat_eq (hj : ∀ j, p j 1 = p (j + 1) 0) {j : ℤ} {t : ℝ}
    (ht : (N : ℝ) * t ∈ Ioo ((j : ℝ) - 1 / 3) (j + 4 / 3)) :
    concat N p t = p j (flat (N * t - j)) := by
  obtain ⟨h1, h2⟩ := ht
  rcases lt_or_ge ((N : ℝ) * t) j with h | h
  · have hf : ⌊(N : ℝ) * t⌋ = j - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [concat, Int.fract, hf, flat_of_ge (by push_cast; linarith), hj, sub_add_cancel,
      flat_of_le (by linarith)]
  rcases lt_or_ge ((N : ℝ) * t) (j + 1) with h' | h'
  · have hf : ⌊(N : ℝ) * t⌋ = j := Int.floor_eq_iff.2 ⟨h, h'⟩
    rw [concat, Int.fract, hf]
  · have hf : ⌊(N : ℝ) * t⌋ = j + 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [concat, Int.fract, hf, flat_of_le (by push_cast; linarith), flat_of_ge (by linarith), hj]

lemma contDiff_concat (hc : ∀ j, ContDiff ℝ 1 (p j)) (hj : ∀ j, p j 1 = p (j + 1) 0) :
    ContDiff ℝ 1 (concat N p) := contDiff_iff_contDiffAt.2 fun t => by
  set j := ⌊(N : ℝ) * t⌋
  have h1 := Int.floor_le ((N : ℝ) * t)
  have h2 := Int.lt_floor_add_one ((N : ℝ) * t)
  refine ((hc j).comp (contDiff_flat.comp (by fun_prop))).contDiffAt.congr_of_eventuallyEq
    (f := fun t : ℝ => p j (flat ((N : ℝ) * t - j))) ?_
  filter_upwards [(isOpen_Ioo.preimage (continuous_const.mul continuous_id)).mem_nhds
    (show (N : ℝ) * t ∈ Ioo ((j : ℝ) - 1 / 3) (j + 4 / 3) from ⟨by linarith, by linarith⟩)]
    with x hx
  exact concat_eq hj hx

lemma range_concat_subset : range (concat N p) ⊆ ⋃ j, range (p j) := by
  rintro _ ⟨t, rfl⟩
  exact mem_iUnion.2 ⟨_, mem_range_self _⟩

/-- The Gauss integral with curves run one after the other is the sum of theirs. -/
lemma gauss_concat (hN : 0 < N) (hc : ∀ j, ContDiff ℝ 1 (p j)) (hj : ∀ j, p j 1 = p (j + 1) 0)
    (hδ : ContDiff ℝ 1 δ) (hne : ∀ j s t, p j s ≠ δ t) :
    gaussLinkingIntegral (concat N p) δ =
      ∑ j ∈ Finset.range N, gaussLinkingIntegral (p (j : ℤ)) δ := by
  have hcc := contDiff_concat (N := N) hc hj
  have hne' : ∀ s t, concat N p s ≠ δ t := fun s t => hne _ _ _
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  simp only [gaussLinkingIntegral_eq_density, ← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_finsetSum fun (j : ℕ) _ =>
    (GaussIntegral.continuous_inner_integral (hc j) hδ (hne j)).intervalIntegrable 0 1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := N)
    (a := fun j : ℕ => (j : ℝ) / N) (f := fun s => GaussIntegral.density (concat N p) δ s t)
    fun j _ => (continuous_density_left hcc hδ hne' t).intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_div, div_self hNr.ne'] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  set q : ℝ → V := p j ∘ flat
  have hq : ∀ x, ((N : ℝ) * x) ∈ Ioo ((j : ℝ) - 1 / 3) (j + 4 / 3) →
      GaussIntegral.density (concat N p) δ x t =
        N * GaussIntegral.density q δ (N * x - j) t := fun x hx => by
    refine density_of_eq (by simpa [q] using concat_eq (j := (j : ℤ)) hj (by simpa using hx)) ?_
    have he : concat N p =ᶠ[𝓝 x] fun y => q (N * y - j) := by
      filter_upwards [(isOpen_Ioo.preimage (continuous_const.mul continuous_id)).mem_nhds hx]
        with y hy
      simpa [q] using concat_eq (j := (j : ℤ)) hj (by simpa using hy)
    rw [he.deriv_eq]
    exact (((hc j).comp contDiff_flat).differentiable one_ne_zero _).hasDerivAt.scomp x
      (((hasDerivAt_id x).const_mul (N : ℝ)).sub_const (j : ℝ)) |>.deriv.trans (by simp [q])
  rw [intervalIntegral.integral_congr fun x hx => hq x ?_, intervalIntegral.integral_const_mul,
    ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_sub (fun s => GaussIntegral.density q δ s t)]
  · have hr : ∀ s, GaussIntegral.density q δ s t =
        ((fun x => GaussIntegral.density (p j) δ x t) ∘ flat) s * deriv flat s := fun s => by
      rw [Function.comp_apply, mul_comm]
      exact density_of_eq rfl (deriv.scomp s ((hc j).differentiable one_ne_zero _)
        (contDiff_flat.differentiable one_ne_zero _))
    rw [Nat.cast_succ, mul_div_cancel₀ _ hNr.ne', mul_div_cancel₀ _ hNr.ne', sub_self,
      add_sub_cancel_left]
    simp only [hr]
    rw [intervalIntegral.integral_comp_mul_deriv
      (g := fun x => GaussIntegral.density (p j) δ x t)
      (fun s _ => (contDiff_flat.differentiable one_ne_zero s).hasDerivAt)
      (contDiff_flat.continuous_deriv le_rfl).continuousOn
      (continuous_density_left (hc j) hδ (hne j) t), flat_of_le (by norm_num),
      flat_of_ge (by norm_num)]
  · rw [uIcc_of_le (by gcongr; simp)] at hx
    obtain ⟨l, u⟩ := hx
    rw [div_le_iff₀ hNr] at l
    rw [le_div_iff₀ hNr] at u
    push_cast at u
    constructor <;> nlinarith

end Concat

/-! ### Cycles -/

/-- The number of loops that a family of cycles is cut into. -/
def period (m : ι → ℤ) : ℕ := Nat.factorial (∑ i, (m i).natAbs)

lemma period_pos (m : ι → ℤ) : 0 < period m := Nat.factorial_pos _

variable {m : ι → ℤ} {γs : ι → ℝ → V}

/-- A cycle times its period is a sum of loops. -/
lemma exists_loops (hm : boundary (family m γs) = 0) (hc : ∀ i, ContDiff ℝ 1 (γs i)) :
    ∃ (n : ℕ) (L : Fin n → ℝ → V), (∀ k, ContDiff ℝ 1 (L k)) ∧ (∀ k, Periodic (L k) 1) ∧
      (∀ k, range (L k) ⊆ ⋃ i, range (γs i)) ∧
      ∀ (f : V → V) (δ : ℝ → V), ContDiff ℝ 1 f → ContDiff ℝ 1 δ →
        (∀ i s t, f (γs i s) ≠ δ t) →
          (period m : ℝ) * ∑ i, (m i : ℝ) * gaussLinkingIntegral (f ∘ γs i) δ =
            ∑ k, gaussLinkingIntegral (f ∘ L k) δ := by
  classical
  let piece : (Σ i, Fin (m i).natAbs) → ℝ → V := fun k =>
    if 0 < m k.1 then γs k.1 else fun s => γs k.1 (1 - s)
  have hpc : ∀ k, ContDiff ℝ 1 (piece k) := fun k => by
    simp only [piece]; split
    exacts [hc _, (hc _).comp (by fun_prop)]
  have hpr : ∀ k, range (piece k) ⊆ range (γs k.1) := fun k => by
    simp only [piece]; split
    exacts [subset_rfl, range_comp_subset_range _ _]
  have hsgn : ∀ i, ∀ f : (ℝ → V) → ℝ, (∀ η, f (fun s => η (1 - s)) = -f η) →
      ∑ l : Fin (m i).natAbs, f (piece ⟨i, l⟩) = m i * f (γs i) := fun i f hf => by
    simp only [piece]
    split_ifs with h
    · simp [Nat.cast_natAbs, abs_of_pos h]
    · simp [hf, Nat.cast_natAbs, abs_of_nonpos (not_lt.1 h)]
  have hfib : ∀ p : V, Fintype.card {k // piece k 1 = p} = Fintype.card {k // piece k 0 = p} :=
    fun p => by
    have h := DFunLike.congr_fun hm p
    simp only [boundary_family, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, Finsupp.single_apply] at h
    have h' : (∑ k, ((if piece k 1 = p then (1 : ℤ) else 0) -
        if piece k 0 = p then 1 else 0) : ℤ) = 0 := by
      refine Eq.trans ?_ h
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < m i
      · simp only [piece, if_pos hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [Int.natAbs_of_nonneg hi.le]
      · simp only [piece, if_neg hi, sub_self, sub_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Int.ofNat_natAbs_of_nonpos (not_lt.1 hi)]
        ring
    rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_boole, Finset.sum_boole] at h'
    simpa [Fintype.card_subtype] using h'
  let π : Equiv.Perm (Σ i, Fin (m i).natAbs) :=
    Equiv.ofFiberEquiv (f := fun k => piece k 1) (g := fun k => piece k 0)
      fun p => Fintype.equivOfCardEq (hfib p)
  have hπ : ∀ k, piece (π k) 0 = piece k 1 :=
    Equiv.ofFiberEquiv_map (f := fun k => piece k 1) (g := fun k => piece k 0) _
  have hper : π ^ period m = 1 := by
    have := pow_card_eq_one (x := π)
    simpa [Fintype.card_perm, period] using this
  let e := Fintype.equivFin (Σ i, Fin (m i).natAbs)
  let p : (Σ i, Fin (m i).natAbs) → ℤ → ℝ → V := fun k j => piece ((π ^ j) k)
  have hj : ∀ k j, p k j 1 = p k (j + 1) 0 := fun k j => by
    simp only [p, add_comm j 1, zpow_one_add, Equiv.Perm.mul_apply, hπ]
  have hpp : ∀ k j, p k (j + period m) = p k j := fun k j => by
    simp [p, zpow_add, hper]
  refine ⟨_, fun k => concat (period m) (p (e.symm k)),
    fun k => contDiff_concat (fun j => hpc _) (hj _), fun k => periodic_concat (hpp _),
    fun k => range_concat_subset.trans (iUnion_subset fun j =>
      (hpr _).trans (subset_iUnion (fun i => range (γs i)) _)), fun f δ hf hδ hne => ?_⟩
  have hne' : ∀ k s t, (f ∘ piece k) s ≠ δ t := fun k s t => by
    obtain ⟨s', hs⟩ := hpr k (mem_range_self s)
    rw [Function.comp_apply, ← hs]
    exact hne _ _ _
  have hloop : ∀ k, gaussLinkingIntegral (f ∘ concat (period m) (p k)) δ =
      ∑ j ∈ Finset.range (period m), gaussLinkingIntegral (f ∘ p k (j : ℤ)) δ := fun k =>
    gauss_concat (period_pos m) (p := fun j => f ∘ p k j) (fun j => hf.comp (hpc _))
      (fun j => congrArg f (hj k j)) hδ fun j => hne' _
  rw [Equiv.sum_comp e.symm (fun k => gaussLinkingIntegral (f ∘ concat (period m) (p k)) δ),
    Finset.sum_congr rfl fun k _ => hloop k, Finset.sum_comm,
    Finset.sum_congr rfl fun (j : ℕ) _ =>
      Equiv.sum_comp (π ^ (j : ℤ)) (fun k => gaussLinkingIntegral (f ∘ piece k) δ),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Fintype.sum_sigma]
  congr 1
  exact (Finset.sum_congr rfl fun i _ =>
    hsgn i (fun η => gaussLinkingIntegral (f ∘ η) δ) fun η =>
      gauss_reverse (γ := f ∘ η)).symm

/-- The period multiples of two cycles pair like loops that lie on them, also after a map of
space. -/
lemma exists_loops_pairing {n : κ → ℤ} {δs : κ → ℝ → V}
    (hm : boundary (family m γs) = 0) (hn : boundary (family n δs) = 0)
    (hc : ∀ i, ContDiff ℝ 1 (γs i)) (hd : ∀ j, ContDiff ℝ 1 (δs j))
    (hne : ∀ i j s t, γs i s ≠ δs j t) :
    ∃ (a b : ℕ) (L : Fin a → ℝ → V) (M : Fin b → ℝ → V), (∀ k l, AreDisjointLoops (L k) (M l)) ∧
      ∀ f : V → V, ContDiff ℝ 1 f → Injective f →
        (period m : ℝ) * period n * pairing (family m (fun i => f ∘ γs i))
          (family n fun j => f ∘ δs j) = ∑ k, ∑ l, gaussLinkingIntegral (f ∘ L k) (f ∘ M l) := by
  obtain ⟨a, L, hL, hLp, hLr, hLs⟩ := exists_loops hm hc
  obtain ⟨b, M, hM, hMp, hMr, hMs⟩ := exists_loops hn hd
  have hne₁ : ∀ k i s t, δs i s ≠ L k t := fun k i s t => by
    obtain ⟨i', s', hs⟩ := mem_iUnion.1 (hLr k (mem_range_self t))
    rw [← hs]
    exact (hne i' i s' s).symm
  have hdis : ∀ k l, AreDisjointLoops (L k) (M l) := fun k l => by
    refine ⟨hL k, hM l, hLp k, hMp l, fun s t => ?_⟩
    obtain ⟨i, t', ht⟩ := mem_iUnion.1 (hMr l (mem_range_self t))
    rw [← ht]
    exact (hne₁ k i t' s).symm
  refine ⟨a, b, L, M, hdis, fun f hf hi => ?_⟩
  calc (period m : ℝ) * period n * pairing (family m fun i => f ∘ γs i) (family n fun j => f ∘ δs j)
      = (period n : ℝ) * ∑ j, (n j : ℝ) * ((period m : ℝ) *
          ∑ i, (m i : ℝ) * gaussLinkingIntegral (f ∘ γs i) (f ∘ δs j)) := by
        simp only [pairing_family, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ k, (period n : ℝ) *
          ∑ j, (n j : ℝ) * gaussLinkingIntegral (f ∘ δs j) (f ∘ L k) := by
        simp only [hLs f _ hf (hf.comp (hd _)) fun i s t e => hne i _ s t (hi e),
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        rw [gauss_comm (hf.comp (hd j)) (hf.comp (hL k)) fun s t e => hne₁ k j s t (hi e)]
    _ = ∑ k, ∑ l, gaussLinkingIntegral (f ∘ M l) (f ∘ L k) :=
        Finset.sum_congr rfl fun k _ =>
          hMs f _ hf (hf.comp (hL k)) fun j s t e => hne₁ k j s t (hi e)
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        gauss_comm (hf.comp (hL k)) (hf.comp (hM l)) fun s t e => (hdis k l).apply_ne s t (hi e)

/-- A fixed multiple of the pairing of two disjoint cycles is an integer. -/
theorem exists_int_mul_pairing {n : κ → ℤ} {δs : κ → ℝ → V}
    (hm : boundary (family m γs) = 0) (hn : boundary (family n δs) = 0)
    (hc : ∀ i, ContDiff ℝ 1 (γs i)) (hd : ∀ j, ContDiff ℝ 1 (δs j))
    (hne : ∀ i j s t, γs i s ≠ δs j t) :
    ∃ k : ℤ, (period m : ℝ) * period n * pairing (family m γs) (family n δs) = k := by
  obtain ⟨a, b, L, M, hdis, hsum⟩ := exists_loops_pairing hm hn hc hd hne
  choose z hz using fun k l => (hdis k l).exists_int_gaussLinkingIntegral
  refine ⟨∑ k, ∑ l, z k l, ?_⟩
  push_cast
  simp only [← hz]
  exact hsum id contDiff_id injective_id

/-- The pairing is constant along a deformation of two cycles through disjoint cycles. -/
theorem pairing_eq_of_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {m : ι → ℤ} {n : κ → ℤ} {Γ : X → ι → ℝ → V} {Δ : X → κ → ℝ → V}
    (hΓ : ∀ i, Continuous fun p : X × ℝ => Γ p.1 i p.2)
    (hΓ' : ∀ i, Continuous fun p : X × ℝ => deriv (Γ p.1 i) p.2)
    (hΔ : ∀ j, Continuous fun p : X × ℝ => Δ p.1 j p.2)
    (hΔ' : ∀ j, Continuous fun p : X × ℝ => deriv (Δ p.1 j) p.2)
    (hc : ∀ x i, ContDiff ℝ 1 (Γ x i)) (hd : ∀ x j, ContDiff ℝ 1 (Δ x j))
    (hm : ∀ x, boundary (family m (Γ x)) = 0) (hn : ∀ x, boundary (family n (Δ x)) = 0)
    (hne : ∀ x i j s t, Γ x i s ≠ Δ x j t) (x y : X) :
    pairing (family m (Γ x)) (family n (Δ x)) = pairing (family m (Γ y)) (family n (Δ y)) := by
  choose k hk using fun x => exists_int_mul_pairing (hm x) (hn x) (hc x) (hd x) (hne x)
  have hcont : ∀ i j, Continuous fun x => gaussLinkingIntegral (Γ x i) (Δ x j) := fun i j => by
    have hd : Continuous fun p : (X × ℝ) × ℝ =>
        GaussIntegral.density (Γ p.1.1 i) (Δ p.1.1 j) p.2 p.1.2 := by
      have h1 : Continuous fun p : (X × ℝ) × ℝ => deriv (Γ p.1.1 i) p.2 :=
        (hΓ' i).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h2 : Continuous fun p : (X × ℝ) × ℝ => deriv (Δ p.1.1 j) p.1.2 :=
        (hΔ' j).comp continuous_fst
      have h3 : Continuous fun p : (X × ℝ) × ℝ => Γ p.1.1 i p.2 :=
        (hΓ i).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h4 : Continuous fun p : (X × ℝ) × ℝ => Δ p.1.1 j p.1.2 :=
        (hΔ j).comp continuous_fst
      simp only [GaussIntegral.density, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
      refine Continuous.div (by fun_prop) ((h3.sub h4).norm.pow 3) fun p => ?_
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne _ _ _ _ _)))
    have hinner : Continuous fun p : X × ℝ =>
        ∫ s in (0 : ℝ)..1, GaussIntegral.density (Γ p.1 i) (Δ p.1 j) s p.2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : X × ℝ) s => GaussIntegral.density (Γ p.1 i) (Δ p.1 j) s p.2) hd 0 1
    simp only [gaussLinkingIntegral_eq_density]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => ∫ s in (0 : ℝ)..1, GaussIntegral.density (Γ x i) (Δ x j) s t)
      hinner 0 1).const_mul _
  have hK : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    simp only [Function.comp_def, ← hk, pairing_family]
    fun_prop
  have hxy := hk x
  rw [PreconnectedSpace.constant ‹_› hK (x := x) (y := y), ← hk y] at hxy
  exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 (period_pos m).ne')
    (Nat.cast_ne_zero.2 (period_pos n).ne')) hxy

end Canon.ChainLinking
