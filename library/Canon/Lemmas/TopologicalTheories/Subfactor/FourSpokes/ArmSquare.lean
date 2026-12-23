import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.MatchedArms
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.OneLeafBranchInequality

/-!
# The square at a stable quadruple point with three children

Let both principal graphs be chains up to depth `n - 1`, with weights `u`, `v` at the last two
depths, and have three simple branches at depth `n`, each with an edge up, the graph stable at
`n`. The square at the branch point is a unitary matrix on `u` and the weights `w i` of the
branches: the squared moduli are `w i w j / v ^ 2` off the diagonal, and `1 / v ^ 2` and
`(w i ^ 2 - v (d w i - v)) / v ^ 2` on it.

## Main results

* `FarTopology.Subf.exists_rows_of_arms`: the rows, from the parts off the ideal.
* `FarTopology.Subf.exists_unitary_of_arms`: the unitary matrix in a lattice.
-/

open LambdaLattice Subfactor.Gap GapArithmetic SmallIndexSubfactors
open scoped ComplexConjugate

namespace FarTopology.Subf

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- **The rows at a branch point.** Branches of weights `w i` of both graphs behind chains that
end with weight `v` after `u`, the parts off the ideal pairing to `δ i j`, give three orthonormal
rows with squared moduli `u w i / v ^ 2` and `(w i w j - v δ i j) / v ^ 2`, when the latter are
positive in the row `i₀`. -/
theorem exists_rows_of_arms {k : ℕ} {u v : ℝ} {W : Fin 3 → ℝ} {δ : Fin 3 → Fin 3 → ℝ}
    (hu0 : 0 < u) (hv0 : 0 < v) (hW0 : ∀ i, 0 < W i) {i₀ : Fin 3}
    (hδ : ∀ j, v * δ i₀ j < W i₀ * W j)
    {ν F : 𝔄} (hν : L.IsChainTop (k + 2 - 1) ν)
    (hνm : IsMinimalProjection (L.alg 0 (k + 1)) ν)
    (hFd : L.IsDualChainTop (k + 2 - 1) F) {p s : Fin 3 → 𝔄}
    (pair : ∀ i j, IsBranchPair L (k + 2) ν F (p i) (s j))
    (hporth : ∀ i l, i ≠ l → p i * p l = 0)
    (tν : L.tr ν = ((v / L.modulus ^ (k + 1) : ℝ) : ℂ))
    (tF : L.tr F = ((v / L.modulus ^ (k + 1) : ℝ) : ℂ))
    (tp : ∀ i, L.tr (p i) = ((W i / L.modulus ^ (k + 2) : ℝ) : ℂ))
    (ts : ∀ i, L.tr (s i) = ((W i / L.modulus ^ (k + 2) : ℝ) : ℂ))
    (hoff : ∀ i j, L.tr ((p i - L.wenzl (k + 2) ν (p i)) * (s j - L.wenzl 1 ν (s j))) =
      ((δ i j / L.modulus ^ (k + 3) : ℝ) : ℂ))
    (hsum : ∑ j, s j = F - ((u * L.modulus / v : ℝ) : ℂ) • (F * L.e (k + 2) * F)) :
    ∃ M : Fin 3 → Fin 4 → ℂ, (∀ i l, ∑ j, M i j * conj (M l j) = if i = l then 1 else 0) ∧
      (∀ i, M i 0 = ((√u * √(W i) / v : ℝ) : ℂ)) ∧
      ∀ i j, Complex.normSq (M i j.succ) = (W i * W j - v * δ i j) / v ^ 2 := by
  classical
  have hd := L.modulus_pos
  set d := L.modulus with hddef
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  set π : Fin 3 → 𝔄 := fun i => L.wenzl (k + 2) ν (p i) with hπdef
  set ρ : Fin 3 → 𝔄 := fun j => L.wenzl 1 ν (s j) with hρdef
  have hW : ∀ i, L.IsWenzlCorner (k + 2 + 1) ν (p i) (π i) := fun i =>
    (pair i 0).wenzlCorner (n := k + 2) (by omega)
  have hW' : ∀ j, L.IsWenzlCorner (k + 2 + 1) ν (s j) (ρ j) := fun j =>
    (pair 0 j).wenzlCorner_left (n := k + 2) (by omega)
  set m : ℝ := v / d ^ (k + 3) with hmdef
  have hm0 : 0 < m := by positivity
  have tm : (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν = (m : ℂ) := by
    rw [tν, hmdef, ← hddef]
    push_cast
    field_simp
    ring
  have hover : ∀ i j,
      L.tr (π i * ρ j) = (((W i * W j - v * δ i j) / v ^ 2 : ℝ) : ℂ) * m := by
    intro i j
    rw [show L.tr (π i * ρ j) = _ from tr_wenzl_mul_wenzl (by omega) (pair i j), hoff, tp, ts, tF,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      hmdef]
    congr 1
    field_simp
    ring
  -- the row of the chain
  have he : ∀ i, L.tr (π i * (ν * L.e (k + 2))) = ((W i / (d * v) : ℝ) : ℂ) * m := by
    intro i
    rw [tr_wenzl_mul_e L (by omega) hν hνm.2.2.1 (pair i 0).r_mem (pair i 0).r_proj
      (pair i 0).r_ne ((pair i 0).r_mul_pred (by omega)), tp, hmdef, ← hddef]
    have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv0.ne'
    push_cast
    field_simp
    ring
  have horth : ∀ i l, i ≠ l → π i * π l = 0 := fun i l hil => by
    calc π i * π l = π i * p i * (p l * π l) := by rw [(hW i).mul_right, (hW l).mul_left]
      _ = π i * (p i * p l) * π l := by simp only [mul_assoc]
      _ = 0 := by rw [hporth i l hil, mul_zero, zero_mul]
  have hmid : ∀ i j, π i * ρ j = π i * s j := fun i j => by
    have := congrArg star ((pair i j).s_sub_mul (by omega) _ (hW i).mem_ideal)
    rw [star_mul, (hW i).minimal.2.1.isSelfAdjoint.star_eq, star_sub,
      (pair i j).s_proj.isSelfAdjoint.star_eq, (hW' j).minimal.2.1.isSelfAdjoint.star_eq,
      star_zero, mul_sub, sub_eq_zero] at this
    exact this.symm
  have hS : (∑ i, π i) * (∑ j, ρ j + ((u * d / v : ℝ) : ℂ) • (ν * L.e (k + 2))) * (∑ i, π i) =
      ∑ i, π i := by
    have hPρ : (∑ i, π i) * ∑ j, ρ j = (∑ i, π i) * ∑ j, s j := by
      simp only [Finset.sum_mul, Finset.mul_sum, hmid]
    have hπF : ∀ i, π i * F = π i := fun i => by
      rw [← (hW i).mul_right, mul_assoc, ((pair i 0).below (by omega)).1]
    have hπν : ∀ i, π i * ν = π i := fun i => by
      rw [← (hW i).mul_right, mul_assoc, hν.mul_eq_of_forall ((pair i 0).r_mul_pred (by omega))]
    have hTF : (∑ i, π i) * F = ∑ i, π i := by simp only [Finset.sum_mul, hπF]
    have hTν : (∑ i, π i) * ν = ∑ i, π i := by simp only [Finset.sum_mul, hπν]
    have hTs : star (∑ i, π i) = ∑ i, π i := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => (hW i).minimal.2.1.isSelfAdjoint.star_eq
    have hFT : F * (∑ i, π i) = ∑ i, π i := by
      have := congrArg star hTF
      rwa [star_mul, hTs, hFd.proj.isSelfAdjoint.star_eq] at this
    have hTT : (∑ i, π i) * (∑ i, π i) = ∑ i, π i := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_eq_single i
        (fun l _ hl => horth l i hl) (fun h => absurd (Finset.mem_univ i) h)).trans
        (hW i).minimal.2.1.isIdempotentElem.eq
    have e : (∑ i, π i) * (F * L.e (k + 2) * F) * (∑ i, π i) =
        (∑ i, π i) * (ν * L.e (k + 2)) * (∑ i, π i) := by
      calc (∑ i, π i) * (F * L.e (k + 2) * F) * (∑ i, π i)
          = (∑ i, π i) * F * L.e (k + 2) * (F * ∑ i, π i) := by simp only [mul_assoc]
        _ = _ := by rw [hTF, hFT, ← mul_assoc (∑ i, π i) ν, hTν]
    rw [mul_add, hPρ, hsum, mul_sub, hTF, add_mul, sub_mul, hTT, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, e, sub_add_cancel]
  have tE : L.tr (ν * L.e (k + 2)) = (m : ℂ) := by
    rw [L.tr_mul_e (by omega) (L.mem_alg_zero_of_le (by omega) hνm.1), ← tm]
  obtain ⟨M, hM, hM0, hMs⟩ := exists_rows_of_square L.tr L.tr_mul_comm
    (fun i => (hW i).minimal) (fun j => (hW' j).minimal)
    (L.isMinimalProjection_mul_e (k + 1) hνm) hm0.ne' (fun i => (hW i).tr_eq.trans tm)
    (fun j => (hW' j).tr_eq.trans tm) tE (κ := u * d / v) (by positivity)
    (e := fun i => W i / (d * v)) (fun i => div_pos (hW0 i) (by positivity)) he horth hover
    (i₀ := i₀) (fun j => div_pos (sub_pos.2 (hδ j)) (pow_pos hv0 2))
    hS
  refine ⟨M, hM, fun i => ?_, hMs⟩
  have hW := hW0 i
  rw [hM0, show u * d / v * (W i / (d * v)) = (√u * √(W i) / v) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt hu0.le, Real.sq_sqrt hW.le]
    field_simp, Real.sqrt_sq (by positivity)]

/-- **The unitary matrix of the square.** -/
theorem exists_unitary_of_arms (hst : L.IsStandard) {k : ℕ} {c₁ : ℕ → L.PrincipalVertex}
    {c₂ : ℕ → L.dual.PrincipalVertex} (hc₁ : L.wgraph.IsChainOf (k + 2) c₁)
    (hc₂ : L.dual.wgraph.IsChainOf (k + 2) c₂) {V : Fin 3 → L.PrincipalVertex}
    {V' : Fin 3 → L.dual.PrincipalVertex} (hV : Function.Injective V)
    (hV' : Function.Injective V') (hlev : ∀ w, L.wgraph.depth w = k + 2 ↔ ∃ i, V i = w)
    (hlev' : ∀ w, L.dual.wgraph.depth w = k + 2 ↔ ∃ i, V' i = w)
    (hdown : ∀ i, L.wgraph.adj (c₁ (k + 1)) (V i) = 1)
    (hdown' : ∀ i, L.dual.wgraph.adj (c₂ (k + 1)) (V' i) = 1)
    (hup : ∀ i, ∃ y, L.wgraph.depth y = k + 2 + 1 ∧ L.wgraph.adj (V i) y ≠ 0)
    (hup' : ∀ i, ∃ y, L.dual.wgraph.depth y = k + 2 + 1 ∧ L.dual.wgraph.adj (V' i) y ≠ 0)
    (hs : IsStableDepth L.wgraph (k + 2)) {w : Fin 4 → ℝ}
    (hw : w = Fin.cons (cheb L.modulus k) fun i => L.wgraph.wt (V i)) {v : ℝ}
    (hv : v = cheb L.modulus (k + 1))
    (hpos : ∀ i, v * (L.modulus * L.wgraph.wt (V i) - v) < L.wgraph.wt (V i) ^ 2) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 4) ℂ,
      (∀ i j, i ≠ j → Complex.normSq (U i j) = w i * w j / v ^ 2) ∧
      Complex.normSq (U 0 0) = 1 / v ^ 2 ∧ ∀ i : Fin 3, Complex.normSq (U i.succ i.succ) =
        (L.wgraph.wt (V i) ^ 2 - v * (L.modulus * L.wgraph.wt (V i) - v)) / v ^ 2 := by
  classical
  subst hw hv
  have g₁ := L.isGraded_wgraph hst
  have g₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  obtain ⟨σ, hσw, hoff⟩ := exists_matched_arms L hst hc₁ hc₂ hV hV' hlev hlev' hdown hdown'
    hup hup' hs
  set d := L.modulus with hddef
  set v := cheb d (k + 1) with hvdef
  set u := cheb d k with hudef
  have hu0 : 0 < u := (g₁.wt_pos (c₁ k)).trans_eq (g₁.wt_chain_eq_cheb hc₁ k (by omega))
  have hv0 : 0 < v := (g₁.wt_pos (c₁ (k + 1))).trans_eq
    (g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega))
  have hVd : ∀ i, L.wgraph.depth (V i) = k + 1 + 1 := fun i => (hlev _).2 ⟨i, rfl⟩
  have htop := g₁.up_chain_top hc₁
  rw [WGraph.up, (hc₁.1 (k + 1) (by omega)).1, show L.wgraph.level (k + 1 + 1) =
      Finset.univ.image V by ext w; simp [g₁.mem_level, hlev],
    Finset.sum_image fun i _ j _ h => hV h, Fin.sum_univ_three, hdown, hdown, hdown,
    g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega), g₁.wt_chain_eq_cheb hc₁ k (by omega)] at htop
  simp only [Nat.cast_one, one_mul, ← hudef, ← hvdef] at htop
  have hfP := isBranchFamily_out hc₁ hV hlev hdown
  have hinj : Function.Injective (V' ∘ σ) := hV'.comp σ.injective
  have hl₂ : ∀ w, L.dual.wgraph.depth w = k + 1 + 1 ↔ ∃ i, (V' ∘ σ) i = w := fun w => by
    rw [hlev']
    exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩
  have hfQ := isBranchFamily_coe_out hc₂ hinj hl₂ fun i => hdown' (σ i)
  have hνm := (L.isMinimalProjection_out (c₁ (k + 1)) (hc₁.1 (k + 1) (by omega)).1).1
  have hFd := IsChainTop.isDualChainTop L
    (L.dual.isChainTop_of_isChainOf hc₂ (by omega : k + 1 < k + 2))
  obtain ⟨M, hM, hM0, hMs⟩ := exists_rows_of_arms L (u := u) (v := v)
    (W := fun i => L.wgraph.wt (V i))
    (δ := fun i j => if i = j then d * L.wgraph.wt (V i) - v else 0) (i₀ := 0) hu0 hv0
    (fun i => g₁.wt_pos _) (fun j => by
      split_ifs with h
      · rw [← h, ← sq]; exact hpos 0
      · rw [mul_zero]; exact mul_pos (g₁.wt_pos _) (g₁.wt_pos _))
    (ν := (c₁ (k + 1)).2.out.1) (F := ((c₂ (k + 1)).2.out.1 : 𝔄))
    (L.isChainTop_of_isChainOf hc₁ (by omega : k + 1 < k + 2)) hνm hFd
    (fun i j => IsBranchFamily.isBranchPair (L.isChainTop_of_isChainOf hc₁ (by omega)) hFd
      hfP hfQ i j)
    hfP.orth (by rw [L.tr_out_of_isChainOf g₁ hc₁ (by omega)])
    (by rw [L.tr_coe_out_of_isChainOf g₂ hc₂ (by omega : k + 1 < k + 2)])
    (fun i => by rw [L.tr_out_eq_traceWeight, show (V i).1 = k + 2 from hVd i]; rfl)
    (fun i => by
      rw [L.tr_coe_out_eq_traceWeight,
        show ((V' ∘ σ) i).1 = k + 2 from (hlev' _).2 ⟨σ i, rfl⟩, ← hσw i]
      rfl)
    hoff (sum_coe_branches L g₂ hc₂ hinj hl₂ fun i => hdown' (σ i))
  have hM0' : ∀ i, Complex.normSq (M i 0) = u * L.wgraph.wt (V i) / v ^ 2 := fun i => by
    rw [hM0, Complex.normSq_ofReal, ← _root_.sq, div_pow, mul_pow, Real.sq_sqrt hu0.le,
      Real.sq_sqrt (g₁.wt_pos _).le]
  obtain ⟨z, -, hz⟩ := exists_fourth_row one_pos M (by simpa using hM)
  have hdiag : ∀ j, Complex.normSq (z j) + ∑ i, Complex.normSq (M i j) = 1 := fun j => by
    have := hz j j
    simp only [if_true, ← Complex.normSq_eq_conj_mul_self] at this
    exact_mod_cast this
  have hz0 : Complex.normSq (z 0) = 1 / v ^ 2 := by
    have h := hdiag 0
    rw [Fin.sum_univ_three, hM0', hM0', hM0'] at h
    field_simp at h ⊢
    linear_combination h - u * htop + cheb_cassini d k
  have hzs : ∀ j : Fin 3, Complex.normSq (z j.succ) = u * L.wgraph.wt (V j) / v ^ 2 := fun j => by
    have h := hdiag j.succ
    simp only [hMs, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [Fin.sum_univ_three] at h
    field_simp at h ⊢
    linear_combination h - L.wgraph.wt (V j) * htop
  refine ⟨Matrix.of (Fin.cons z M), ?_, ?_, by simpa using hz0, fun i => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext j l
    have := hz j l
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fin.sum_univ_succ (n := 3),
      Fin.cons_zero, Fin.cons_succ, Matrix.one_apply, ← starRingEnd_apply]
    simpa [apply_ite] using this
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hzs j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa [mul_comm] using hM0' i
      | succ j => simp [hMs, show i ≠ j from fun h => hij (congrArg Fin.succ h)]
  · simp [hMs]
    ring

end FarTopology.Subf
