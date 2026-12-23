import Canon.Lemmas.SmallIndexSubfactors.Obstructions.BranchRows
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.NoInfiniteTail
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleUnitary
import Canon.Lemmas.Subfactor.Gap.ChainWeight
import Canon.Lemmas.Subfactor.Gap.TpoAlgebra

/-!
# Quadruple points with two univalent branches

Let both principal graphs of a standard λ-lattice be chains up to depth `n ≥ 2`, each with three
vertices at depth `n`, two of them univalent. The third then has the weight of the vertex two
depths below it. In the square at the branch point the corners of the branches and the
projection `ν e n` give three rows of a unitary matrix, and `eq_of_quadruple_rows` applies.

## Main results

* `SmallIndexSubfactors.wt_eq_of_quadruple_two_univalent`: the weight of the third branch.
-/

open LambdaLattice Subfactor.Gap GapArithmetic
open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The square of two branch families of three at level `k + 2` with the traces of a quadruple
point with two univalent branches. -/
private theorem eq_of_branch_families {k : ℕ} {u a x v : ℝ} (hu0 : 0 < u) (ha0 : 0 < a)
    (hx0 : 0 < x) (hv0 : 0 < v) (hB : L.modulus * x = v) (hv₁ : v ^ 2 = x * (a + u + 2 * x))
    (hv₂ : v ^ 2 = 1 + u * (a + 2 * x)) (hlt : x ^ 2 < u * a) {ν F : 𝔄}
    (hν : L.IsChainTop (k + 2 - 1) ν) (hνm : IsMinimalProjection (L.alg 0 (k + 1)) ν)
    (hFd : L.IsDualChainTop (k + 2 - 1) F) {p s : Fin 3 → 𝔄}
    (pair : ∀ i j, IsBranchPair L (k + 2) ν F (p i) (s j))
    (hporth : ∀ i l, i ≠ l → p i * p l = 0)
    (tν : L.tr ν = ((v / L.modulus ^ (k + 1) : ℝ) : ℂ))
    (tF : L.tr F = ((v / L.modulus ^ (k + 1) : ℝ) : ℂ))
    (tp : ∀ i, L.tr (p i) = ((![a, x, x] i / L.modulus ^ (k + 2) : ℝ) : ℂ))
    (ts : ∀ i, L.tr (s i) = ((![a, x, x] i / L.modulus ^ (k + 2) : ℝ) : ℂ))
    (hsum : ∑ j, s j = F - ((u * L.modulus / v : ℝ) : ℂ) • (F * L.e (k + 2) * F)) : a = u := by
  have hd := L.modulus_pos
  have W0 : ∀ i, 0 < (![a, x, x] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> assumption
  -- the parts of the leaves off the ideal vanish
  have hleaf : ((x / L.modulus ^ (k + 2) : ℝ) : ℂ) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr ν := by
    rw [tν, ← hB]
    have hdc : (L.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
    push_cast
    field_simp
    ring
  set δ : Fin 3 → Fin 3 → ℝ := fun i j => if i = 0 ∧ j = 0 then
    L.modulus ^ (k + 3) * (L.tr ((p 0 - L.wenzl (k + 2) ν (p 0)) *
      (s 0 - L.wenzl 1 ν (s 0)))).re else 0 with hδ
  have hoff : ∀ i j, L.tr ((p i - L.wenzl (k + 2) ν (p i)) * (s j - L.wenzl 1 ν (s j))) =
      ((δ i j / L.modulus ^ (k + 3) : ℝ) : ℂ) := by
    intro i j
    have W := (pair i j).wenzlCorner (n := k + 2) (by omega)
    have W' := (pair i j).wenzlCorner_left (n := k + 2) (by omega)
    by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij
      obtain ⟨t, -, ht⟩ := exists_tr_mul_eq_of_isStarProjection (L := L)
        (IsStarProjection.sub_of_mul_eq_left W.minimal.2.1 (pair 0 0).r_proj W.mul_right)
        (IsStarProjection.sub_of_mul_eq_left W'.minimal.2.1 (pair 0 0).s_proj W'.mul_right)
      rw [hδ, ht]
      simp [hd.ne']
    · rw [hδ]
      simp only [if_neg hij, zero_div, Complex.ofReal_zero]
      rcases not_and_or.1 hij with h | h
      · rw [eq_of_tr_eq_of_mul_eq L (pair i j).r_proj W.minimal.2.1 W.mul_left (by
          rw [W.tr_eq, tp, show (![a, x, x] : Fin 3 → ℝ) i = x by fin_cases i <;> simp at h ⊢,
            hleaf]), sub_self, zero_mul, map_zero]
      · rw [eq_of_tr_eq_of_mul_eq L (pair i j).s_proj W'.minimal.2.1 W'.mul_left (by
          rw [W'.tr_eq, ts, show (![a, x, x] : Fin 3 → ℝ) j = x by fin_cases j <;> simp at h ⊢,
            hleaf]), sub_self, mul_zero, map_zero]
  obtain ⟨M, hM, hM0, hMs⟩ := exists_rows_of_branches L (W := ![a, x, x]) (i₀ := 1) hu0 hv0 W0
    (fun j => if_neg fun h => absurd h.1 (by decide)) hν hνm hFd pair hporth tν tF tp ts hoff hsum
  -- the rows times `v`
  have hv2 : ∀ i j, Complex.normSq ((v : ℂ) * M i j.succ) =
      ![a, x, x] i * ![a, x, x] j - v * δ i j := fun i j => by
    rw [map_mul, hMs, Complex.normSq_ofReal]
    field_simp
  have hv0' : ∀ i, (v : ℂ) * M i 0 = ((√u * √((![a, x, x] : Fin 3 → ℝ) i) : ℝ) : ℂ) := fun i => by
    rw [hM0, ← Complex.ofReal_mul, mul_div_cancel₀ _ hv0.ne']
  refine eq_of_quadruple_rows (Real.sqrt_pos.2 hu0) (Real.sqrt_pos.2 ha0) (Real.sqrt_pos.2 hx0)
    hv0 (Real.sq_sqrt hu0.le) (Real.sq_sqrt ha0.le) (Real.sq_sqrt hx0.le) hv₁ hv₂ hlt
    (fun i j => (v : ℂ) * M i j) (fun i l => ?_) (hv0' 0) (hv0' 1) (hv0' 2)
    ((hv2 0 1).trans ?_) ((hv2 0 2).trans ?_) ((hv2 1 0).trans ?_) ((hv2 2 0).trans ?_)
    ((hv2 1 1).trans ?_) ((hv2 1 2).trans ?_) ((hv2 2 1).trans ?_) ((hv2 2 2).trans ?_)
  · simp only [map_mul, Complex.conj_ofReal]
    rw [Finset.sum_congr rfl fun j _ =>
      show (v : ℂ) * M i j * (v * conj (M l j)) = (v : ℂ) ^ 2 * (M i j * conj (M l j)) by ring,
      ← Finset.mul_sum, hM i l]
    split_ifs <;> push_cast <;> ring
  all_goals simp [hδ] <;> ring

/-- **Quadruple points with two univalent branches.** Let both graphs of a standard λ-lattice be
chains up to depth `n ≥ 2` and have three vertices there, each joined to the end of the chain by
one edge, two of them with the weight of a univalent one. Then the third of the first graph has
the weight of the vertex of depth `n - 2`. -/
theorem wt_eq_of_quadruple_two_univalent (hst : L.IsStandard) {n : ℕ} (hn : 2 ≤ n)
    {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
    (hc₁ : L.wgraph.IsChainOf n c₁) (hc₂ : L.dual.wgraph.IsChainOf n c₂)
    {P B C : L.PrincipalVertex} {P' B' C' : L.dual.PrincipalVertex}
    (hPB : P ≠ B) (hPC : P ≠ C) (hBC : B ≠ C) (hPB' : P' ≠ B') (hPC' : P' ≠ C') (hBC' : B' ≠ C')
    (hlev₁ : ∀ w, L.wgraph.depth w = n ↔ w = P ∨ w = B ∨ w = C)
    (hlev₂ : ∀ w, L.dual.wgraph.depth w = n ↔ w = P' ∨ w = B' ∨ w = C')
    (hadj₁ : ∀ w, L.wgraph.depth w = n → L.wgraph.adj (c₁ (n - 1)) w = 1)
    (hadj₂ : ∀ w, L.dual.wgraph.depth w = n → L.dual.wgraph.adj (c₂ (n - 1)) w = 1)
    (hB : L.modulus * L.wgraph.wt B = L.wgraph.wt (c₁ (n - 1)))
    (hC : L.modulus * L.wgraph.wt C = L.wgraph.wt (c₁ (n - 1)))
    (hB' : L.modulus * L.dual.wgraph.wt B' = L.dual.wgraph.wt (c₂ (n - 1)))
    (hC' : L.modulus * L.dual.wgraph.wt C' = L.dual.wgraph.wt (c₂ (n - 1))) :
    L.wgraph.wt P = L.wgraph.wt (c₁ (n - 2)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at hadj₁ hadj₂ hB hC hB' hC'
  rw [show k + 2 - 2 = k by omega]
  have g₁ := L.isGraded_wgraph hst
  have g₂ : L.dual.wgraph.IsGraded L.modulus := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have hd := L.modulus_pos
  rw [g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega)] at hB hC
  rw [g₂.wt_chain_eq_cheb hc₂ (k + 1) (by omega)] at hB' hC'
  rw [g₁.wt_chain_eq_cheb hc₁ k (by omega)]
  set d := L.modulus with hddef
  set v := cheb d (k + 1) with hvdef
  set u := cheb d k with hudef
  set a := L.wgraph.wt P with hadef
  set x := L.wgraph.wt B with hxdef
  have hx0 : 0 < x := g₁.wt_pos B
  have ha0 : 0 < a := g₁.wt_pos P
  have hu0 : 0 < u := (g₁.wt_pos (c₁ k)).trans_eq (g₁.wt_chain_eq_cheb hc₁ k (by omega))
  have hv0 : 0 < v := (g₁.wt_pos (c₁ (k + 1))).trans_eq
    (g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega))
  have hxC : L.wgraph.wt C = x := mul_left_cancel₀ hd.ne' (hC.trans hB.symm)
  have hxB' : L.dual.wgraph.wt B' = x := mul_left_cancel₀ hd.ne' (hB'.trans hB.symm)
  have hxC' : L.dual.wgraph.wt C' = x := mul_left_cancel₀ hd.ne' (hC'.trans hB.symm)
  -- the eigenvector equations
  have hlv₁ : L.wgraph.level (k + 1 + 1) = {P, B, C} := by
    ext w
    simp [g₁.mem_level, hlev₁]
  have hlv₂ : L.dual.wgraph.level (k + 1 + 1) = {P', B', C'} := by
    ext w
    simp [g₂.mem_level, hlev₂]
  have htop₁ := g₁.up_chain_top hc₁
  rw [WGraph.up, (hc₁.1 (k + 1) (by omega)).1, hlv₁, Finset.sum_insert (by simp [hPB, hPC]),
    Finset.sum_insert (by simp [hBC]), Finset.sum_singleton, hadj₁ P ((hlev₁ P).2 (.inl rfl)),
    hadj₁ B ((hlev₁ B).2 (.inr (.inl rfl))), hadj₁ C ((hlev₁ C).2 (.inr (.inr rfl))), hxC,
    g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega), g₁.wt_chain_eq_cheb hc₁ k (by omega)] at htop₁
  have htop₂ := g₂.up_chain_top hc₂
  rw [WGraph.up, (hc₂.1 (k + 1) (by omega)).1, hlv₂, Finset.sum_insert (by simp [hPB', hPC']),
    Finset.sum_insert (by simp [hBC']), Finset.sum_singleton,
    hadj₂ P' ((hlev₂ P').2 (.inl rfl)), hadj₂ B' ((hlev₂ B').2 (.inr (.inl rfl))),
    hadj₂ C' ((hlev₂ C').2 (.inr (.inr rfl))), hxB', hxC',
    g₂.wt_chain_eq_cheb hc₂ (k + 1) (by omega), g₂.wt_chain_eq_cheb hc₂ k (by omega)] at htop₂
  simp only [Nat.cast_one, one_mul, ← hudef, ← hvdef, ← hadef, ← hxdef] at htop₁ htop₂
  have hP' : L.dual.wgraph.wt P' = a := by linarith
  have hv₁ : v ^ 2 = x * (a + u + 2 * x) := by linear_combination (-x) * htop₁ - v * hB
  have hv₂ : v ^ 2 = 1 + u * (a + 2 * x) := by
    linear_combination cheb_cassini d k - u * htop₁
  by_contra hau
  have hxa : x ≤ a := by
    have h := g₁.sum_adj_mul_wt_le P {c₁ (k + 1)}
    rw [Finset.sum_singleton, g₁.adj_comm, hadj₁ P ((hlev₁ P).2 (.inl rfl)), Nat.cast_one, one_mul,
      g₁.wt_chain_eq_cheb hc₁ (k + 1) (by omega), ← hvdef, ← hB] at h
    exact le_of_mul_le_mul_left h hd
  have hxu : x ≤ u := by
    refine le_of_mul_le_mul_left ?_ hd
    rw [hB]
    rcases k with _ | j
    · rw [hvdef, hudef, cheb_zero, cheb_one, mul_one]
    · have := (g₁.wt_pos (c₁ j)).trans_eq (g₁.wt_chain_eq_cheb hc₁ j (by omega))
      rw [hvdef, hudef, cheb_add_two]
      linarith
  have hlt : x ^ 2 < u * a := by
    rcases lt_or_eq_of_le hxa with h | h
    · nlinarith
    · rcases lt_or_eq_of_le hxu with h' | h'
      · nlinarith
      · exact absurd (h.symm.trans h') hau
  -- the branches
  have hinj₁ : Function.Injective ![P, B, C] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hinj₂ : Function.Injective ![P', B', C'] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hl₁ : ∀ w, L.wgraph.depth w = k + 1 + 1 ↔ ∃ i, ![P, B, C] i = w := fun w => by
    simp [hlev₁, Fin.exists_fin_succ, eq_comm]
  have hl₂ : ∀ w, L.dual.wgraph.depth w = k + 1 + 1 ↔ ∃ i, ![P', B', C'] i = w := fun w => by
    simp [hlev₂, Fin.exists_fin_succ, eq_comm]
  have hfP := isBranchFamily_out hc₁ hinj₁ hl₁ fun i => hadj₁ _ ((hl₁ _).2 ⟨i, rfl⟩)
  have hfQ := isBranchFamily_coe_out hc₂ hinj₂ hl₂ fun i => hadj₂ _ ((hl₂ _).2 ⟨i, rfl⟩)
  set p : Fin 3 → 𝔄 := fun i => (![P, B, C] i).2.out.1 with hpdef
  set s : Fin 3 → 𝔄 := fun j => ((![P', B', C'] j).2.out.1 : 𝔄) with hsdef
  -- the ends of the chains
  have hνd : (c₁ (k + 1)).1 = k + 1 := (hc₁.1 (k + 1) (by omega)).1
  have hνm := (L.isMinimalProjection_out (c₁ (k + 1)) hνd).1
  set ν : 𝔄 := (c₁ (k + 1)).2.out.1 with hνdef
  have hν : L.IsChainTop (k + 2 - 1) ν := L.isChainTop_of_isChainOf hc₁ (by omega)
  have hF : L.dual.IsChainTop (k + 1) (c₂ (k + 1)).2.out.1 :=
    L.dual.isChainTop_of_isChainOf hc₂ (by omega)
  have hFd := IsChainTop.isDualChainTop L hF
  set F : 𝔄 := ((c₂ (k + 1)).2.out.1 : 𝔄) with hFdef
  have pair : ∀ i j, IsBranchPair L (k + 2) ν F (p i) (s j) := fun i j =>
    IsBranchFamily.isBranchPair hν hFd hfP hfQ i j
  -- the traces
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have tν : L.tr ν = ((v / d ^ (k + 1) : ℝ) : ℂ) := by
    rw [hνdef, L.tr_out_of_isChainOf g₁ hc₁ (by omega)]
  have tF : L.tr F = ((v / d ^ (k + 1) : ℝ) : ℂ) := by
    rw [hFdef, L.tr_coe_out_of_isChainOf g₂ hc₂ (by omega)]
  set W : Fin 3 → ℝ := ![a, x, x] with hWdef
  have tp : ∀ i, L.tr (p i) = ((W i / d ^ (k + 2) : ℝ) : ℂ) := by
    have key : ∀ z : L.PrincipalVertex, L.wgraph.depth z = k + 2 →
        L.tr z.2.out.1 = ((L.wgraph.wt z / d ^ (k + 2) : ℝ) : ℂ) := fun z hz => by
      rw [L.tr_out_eq_traceWeight, show z.1 = k + 2 from hz]
      rfl
    intro i
    rw [hpdef]
    fin_cases i
    · exact key P ((hlev₁ P).2 (.inl rfl))
    · exact key B ((hlev₁ B).2 (.inr (.inl rfl)))
    · exact (key C ((hlev₁ C).2 (.inr (.inr rfl)))).trans (by rw [hxC]; rfl)
  have ts : ∀ i, L.tr (s i) = ((W i / d ^ (k + 2) : ℝ) : ℂ) := by
    have key : ∀ z : L.dual.PrincipalVertex, L.dual.wgraph.depth z = k + 2 → ∀ c,
        L.dual.wgraph.wt z = c → L.tr (z.2.out.1 : 𝔄) = ((c / d ^ (k + 2) : ℝ) : ℂ) := by
      rintro z hz _ rfl
      rw [L.tr_coe_out_eq_traceWeight, show z.1 = k + 2 from hz]
      rfl
    intro i
    rw [hsdef]
    fin_cases i
    · exact key P' ((hlev₂ P').2 (.inl rfl)) a hP'
    · exact key B' ((hlev₂ B').2 (.inr (.inl rfl))) x hxB'
    · exact key C' ((hlev₂ C').2 (.inr (.inr rfl))) x hxC'
  have hsum := sum_coe_branches L g₂ hc₂ hinj₂ hl₂ fun i => hadj₂ _ ((hl₂ _).2 ⟨i, rfl⟩)
  exact hau <| eq_of_branch_families L hu0 ha0 hx0 hv0 hB hv₁ hv₂ hlt hν hνm hFd pair hfP.orth
    tν tF tp ts hsum

end SmallIndexSubfactors
