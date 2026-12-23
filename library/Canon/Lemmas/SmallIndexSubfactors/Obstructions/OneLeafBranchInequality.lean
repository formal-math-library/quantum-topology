import Canon.Lemmas.SmallIndexSubfactors.Obstructions.MatchedBranches
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleUnitary
import Canon.Lemmas.Subfactor.Gap.TpoAlgebra

/-!
# The square at a stable quadruple point with one univalent branch

Let both principal graphs be chains up to depth `n - 1`, with weights `u`, `v` at the last two
depths, and have three simple branches at depth `n`, of weights `b`, `p`, `q`, the first
univalent, and let the graph be stable at `n`. The rows of the square at the branch point have the
squared moduli of the products of these weights, save that on the diagonal the branches with
children leave `ρ ^ 2 = p ^ 2 - v (d p - v)`. Two orthogonal rows, and two orthogonal columns of
the completed matrix, give the inequalities `u ≤ b + ρ p + ρ q` and `p ≤ b + ρ q + 1`.

## Main results

* `SmallIndexSubfactors.oneLeaf_square_le`: the inequalities for three rows.
* `SmallIndexSubfactors.branch_le_of_oneLeaf_pair`: the inequalities in a lattice.
-/

open LambdaLattice Subfactor.Gap GapArithmetic
open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- Of four numbers that sum to zero the first is at most the others in absolute value. -/
theorem norm_le_of_sum_four_eq_zero {a b c e : ℂ} (h : a + b + c + e = 0) :
    ‖a‖ ≤ ‖b‖ + ‖c‖ + ‖e‖ := by
  rw [show a = -(b + c + e) by linear_combination h, norm_neg]
  exact norm_add₃_le

/-- **The inequalities of the square.** -/
theorem oneLeaf_square_le {u b p q v ρp ρq : ℝ} (hu0 : 0 < u) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hv : 0 < v) (hρp : 0 ≤ ρp) (hρq : 0 ≤ ρq)
    (hu : v ^ 2 - u * (b + p + q) = 1) (hcol : v ^ 2 - q * (u + b + p) = ρq ^ 2)
    {M : Fin 3 → Fin 4 → ℂ} (hM : ∀ i k, ∑ j, M i j * conj (M k j) = if i = k then 1 else 0)
    (hM0 : ∀ i, Complex.normSq (M i 0) = u * ![b, p, q] i / v ^ 2)
    (hMs : ∀ i j, Complex.normSq (M i j.succ) =
      (if i = j then ![b ^ 2, ρp ^ 2, ρq ^ 2] i else ![b, p, q] i * ![b, p, q] j) / v ^ 2) :
    u ≤ b + ρp + ρq ∧ p ≤ b + ρq + 1 := by
  have hn : ∀ (z : ℂ) (c : ℝ), Complex.normSq z = c ^ 2 / v ^ 2 → 0 ≤ c → ‖z‖ = c / v :=
    fun z c h hc => by
      rw [Complex.norm_def, h, ← div_pow, Real.sqrt_sq (div_nonneg hc hv.le)]
  have hsp := Real.sq_sqrt hp.le
  have hsq := Real.sq_sqrt hq.le
  have hsu := Real.sq_sqrt hu0.le
  have hsb := Real.sq_sqrt hb.le
  have b0 : ‖M 0 0‖ = √u * √b / v := hn _ _ (by rw [hM0, mul_pow, hsu, hsb]; rfl) (by positivity)
  have p0 : ‖M 1 0‖ = √u * √p / v := hn _ _ (by rw [hM0, mul_pow, hsu, hsp]; rfl) (by positivity)
  have q0 : ‖M 2 0‖ = √u * √q / v := hn _ _ (by rw [hM0, mul_pow, hsu, hsq]; rfl) (by positivity)
  have pb : ‖M 1 1‖ = √p * √b / v := hn _ _ (by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, hMs, mul_pow, hsp, hsb]; rfl) (by positivity)
  have qb : ‖M 2 1‖ = √q * √b / v := hn _ _ (by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, hMs, mul_pow, hsq, hsb]; rfl) (by positivity)
  have pp : ‖M 1 2‖ = ρp / v := hn _ _ (by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, hMs]; rfl) hρp
  have qp : ‖M 2 2‖ = √q * √p / v := hn _ _ (by
    rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, hMs, mul_pow, hsq, hsp]; rfl) (by positivity)
  have bq : ‖M 0 3‖ = √b * √q / v := hn _ _ (by
    rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hMs, mul_pow, hsb, hsq]; rfl) (by positivity)
  have pq : ‖M 1 3‖ = √p * √q / v := hn _ _ (by
    rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hMs, mul_pow, hsp, hsq]; rfl) (by positivity)
  have qq : ‖M 2 3‖ = ρq / v := hn _ _ (by
    rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hMs]; rfl) hρq
  refine ⟨?_, ?_⟩
  · have h0 := hM 1 2
    rw [if_neg (by decide), Fin.sum_univ_four] at h0
    have h := norm_le_of_sum_four_eq_zero h0
    simp only [norm_mul, Complex.norm_conj, p0, q0, pb, qb, pp, qp, pq, qq] at h
    have hc : 0 < √p * √q / v ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hc
    calc √p * √q / v ^ 2 * u = √u * √p / v * (√u * √q / v) := by
          field_simp; linear_combination -hsu
      _ ≤ _ := h
      _ = √p * √q / v ^ 2 * (b + ρp + ρq) := by
          field_simp; linear_combination hsb
  · obtain ⟨w, -, hw⟩ := exists_fourth_row one_pos M (by simpa using hM)
    have hdiag : ∀ j, Complex.normSq (w j) + ∑ i, Complex.normSq (M i j) = 1 := fun j => by
      have := hw j j
      simp only [if_true, ← Complex.normSq_eq_conj_mul_self] at this
      exact_mod_cast this
    have w0 : ‖w 0‖ = 1 / v := hn _ _ (by
      have h := hdiag 0
      simp only [Fin.sum_univ_three, hM0] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      field_simp at h ⊢
      linarith) zero_le_one
    have w3 : ‖w 3‖ = √u * √q / v := hn _ _ (by
      have h := hdiag 3
      rw [Fin.sum_univ_three, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hMs, hMs, hMs] at h
      simp at h
      rw [mul_pow, hsu, hsq]
      field_simp at h ⊢
      linarith) (by positivity)
    have h0 := hw 0 3
    rw [if_neg (by decide), Fin.sum_univ_three] at h0
    have h := norm_le_of_sum_four_eq_zero
      (show conj (M 1 0) * M 1 3 + conj (M 0 0) * M 0 3 + conj (M 2 0) * M 2 3 + conj (w 0) * w 3 =
        0 by linear_combination h0)
    simp only [norm_mul, Complex.norm_conj, b0, p0, q0, bq, pq, qq, w0, w3] at h
    have hc : 0 < √u * √q / v ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hc
    calc √u * √q / v ^ 2 * p = √u * √p / v * (√p * √q / v) := by
          field_simp; linear_combination -hsp
      _ ≤ _ := h
      _ = √u * √q / v ^ 2 * (b + ρq + 1) := by
          field_simp; linear_combination hsb

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The inequalities at a stable quadruple point with one univalent branch on both sides.** -/
theorem branch_le_of_oneLeaf_pair (hst : L.IsStandard) {k : ℕ} {c₁ : ℕ → L.PrincipalVertex}
    {c₂ : ℕ → L.dual.PrincipalVertex} (hc₁ : L.wgraph.IsChainOf (k + 2) c₁)
    (hc₂ : L.dual.wgraph.IsChainOf (k + 2) c₂) {V : Fin 3 → L.PrincipalVertex}
    {V' : Fin 3 → L.dual.PrincipalVertex} (hV : Function.Injective V)
    (hV' : Function.Injective V') (hlev : ∀ w, L.wgraph.depth w = k + 2 ↔ ∃ i, V i = w)
    (hlev' : ∀ w, L.dual.wgraph.depth w = k + 2 ↔ ∃ i, V' i = w)
    (hdown : ∀ i, L.wgraph.adj (c₁ (k + 1)) (V i) = 1)
    (hdown' : ∀ i, L.dual.wgraph.adj (c₂ (k + 1)) (V' i) = 1)
    (hB : ∀ y, L.wgraph.depth y = k + 2 + 1 → L.wgraph.adj (V 0) y = 0)
    (hB' : ∀ y, L.dual.wgraph.depth y = k + 2 + 1 → L.dual.wgraph.adj (V' 0) y = 0)
    (hup : ∀ i, i ≠ 0 → ∃ y, L.wgraph.depth y = k + 2 + 1 ∧ L.wgraph.adj (V i) y ≠ 0)
    (hup' : ∀ i, i ≠ 0 → ∃ y, L.dual.wgraph.depth y = k + 2 + 1 ∧ L.dual.wgraph.adj (V' i) y ≠ 0)
    (hs : IsStableDepth L.wgraph (k + 2)) {ρp ρq : ℝ} (hρp : 0 ≤ ρp) (hρq : 0 ≤ ρq)
    (hp : ρp ^ 2 = L.wgraph.wt (V 1) ^ 2 -
      cheb L.modulus (k + 1) * (L.modulus * L.wgraph.wt (V 1) - cheb L.modulus (k + 1)))
    (hq : ρq ^ 2 = L.wgraph.wt (V 2) ^ 2 -
      cheb L.modulus (k + 1) * (L.modulus * L.wgraph.wt (V 2) - cheb L.modulus (k + 1))) :
    L.modulus * cheb L.modulus k ≤ cheb L.modulus (k + 1) + L.modulus * (ρp + ρq) ∧
      L.modulus * L.wgraph.wt (V 1) ≤ cheb L.modulus (k + 1) + L.modulus * (ρq + 1) := by
  classical
  have g₁ := L.isGraded_wgraph hst
  have g₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have hd := L.modulus_pos
  obtain ⟨σ, hσw, hoff⟩ := exists_matched_branches L hst hc₁ hc₂ hV hV' hlev hlev' hdown hdown'
    hB hB' hup hup' hs
  set d := L.modulus with hddef
  set v := cheb d (k + 1) with hvdef
  set u := cheb d k with hudef
  have hu0 : 0 < u := (g₁.wt_pos (c₁ k)).trans_eq (g₁.wt_chain_eq_cheb hc₁ k (by omega))
  have hv0 : 0 < v := (g₁.wt_pos (c₁ (k + 1))).trans_eq
    (g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega))
  have hVd : ∀ i, L.wgraph.depth (V i) = k + 1 + 1 := fun i => (hlev _).2 ⟨i, rfl⟩
  have hleaf : d * L.wgraph.wt (V 0) = v := by
    have := g₁.up_add_sum_level (hVd 0)
    rw [(g₁.up_eq_zero_iff _).2 fun z hz => hB z (by rw [hz, hVd]),
      g₁.level_eq_of_isChainOf hc₁ (by omega), Finset.sum_singleton, g₁.adj_comm, hdown,
      Nat.cast_one, one_mul, zero_add, g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega)] at this
    exact this.symm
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
  obtain ⟨M, hM, hM0, hMs⟩ := exists_rows_of_branches L (u := u) (v := v)
    (W := fun i => L.wgraph.wt (V i))
    (δ := fun i j => if i = j then d * L.wgraph.wt (V i) - v else 0) (i₀ := 0) hu0 hv0
    (fun i => g₁.wt_pos _) (fun j => by split_ifs <;> simp [hleaf])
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
  obtain ⟨h1, h2⟩ := oneLeaf_square_le (b := L.wgraph.wt (V 0)) (p := L.wgraph.wt (V 1))
    (q := L.wgraph.wt (V 2)) hu0 (g₁.wt_pos _) (g₁.wt_pos _) (g₁.wt_pos _) hv0 hρp hρq
    (by linear_combination cheb_cassini d k - u * htop)
    (by linear_combination -hq - L.wgraph.wt (V 2) * htop) hM
    (fun i => by rw [hM0']; fin_cases i <;> rfl) (fun i j => by
      rw [hMs]
      congr 1
      fin_cases i <;> fin_cases j <;> simp [hp, hq, hleaf] <;> ring)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hd.le,
    mul_le_mul_of_nonneg_left h2 hd.le]

end SmallIndexSubfactors
