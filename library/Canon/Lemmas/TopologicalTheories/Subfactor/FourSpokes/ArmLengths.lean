import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.ArmLevels
import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.ArmSquare
import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.SideModuli
import Canon.Lemmas.TopologicalTheories.Subfactor.FourSpokes.SquareInequalities
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The arms at a stable quadruple point with three continuing branches

Let both principal graphs of a standard λ-lattice with `5 < d ^ 2 ≤ 21 / 4` be chains up to depth
`k + 1` with three simple branches at depth `k + 2`, each continuing, and stable there. By Popa's
stability the branches are finite paths; with the chain they are four sides whose ratios add up
to `d ^ 2` and satisfy the inequalities of the branch square, so a cyclotomic `d ^ 2` leaves the
graphs `4442` and `3333`.

## Main results

* `FarTopology.Subf.exists_stable_arms`: the arms of one graph.
* `FarTopology.Subf.card_level_of_quadruple`: the numbers of vertices at the depths of both graphs.
-/

open GapArithmetic LambdaLattice Subfactor.Gap SmallIndexSubfactors

namespace FarTopology.Subf

/-- **The arms of one graph.** Above stable depths the three continuing branches at the end of a
chain are paths with `l i` edges, and with the chain their ratios add up to `d ^ 2`. -/
theorem exists_stable_arms {V : Type*} {G : WGraph V} {d : ℝ} (g : G.IsGraded d) (hd : 2 < d)
    {k N : ℕ} (hs : ∀ l, k + 2 ≤ l → IsStableDepth G l) (hN : ∀ v, G.depth v < N) {c : ℕ → V}
    (hc : G.IsChainOf (k + 2) c) {A : Fin 3 → V} (hA : Function.Injective A)
    (hlev : ∀ w, G.depth w = k + 2 ↔ ∃ i, A i = w) (hdown : ∀ i, G.adj (c (k + 1)) (A i) = 1)
    (hup : ∀ i, ∃ y, G.depth y = k + 2 + 1 ∧ G.adj (A i) y ≠ 0) :
    ∃ (l : Fin 3 → ℕ) (e : Fin 3 → ℝ), (∀ i, 1 ≤ l i ∧ 0 < e i ∧
      cheb d (k + 1) = cheb d (l i + 1) * e i ∧ G.wt (A i) = cheb d (l i) * e i) ∧
      d * cheb d k / cheb d (k + 1) + ∑ i, d * cheb d (l i) / cheb d (l i + 1) = d ^ 2 ∧
      ∀ j, (G.level (k + 2 + j)).card = (Finset.univ.filter fun i => j ≤ l i).card := by
  classical
  obtain ⟨hpos, -⟩ := strictMono_cheb_ratio hd
  have hdep : ∀ i, G.depth (A i) = k + 1 + 1 := fun i => (hlev _).2 ⟨i, rfl⟩
  have hwc := g.wt_chain_eq_cheb hc (k + 1) (by omega)
  have hupA : ∀ i, G.up (A i) = d * G.wt (A i) - cheb d (k + 1) := fun i => by
    refine up_spoke_vertex g (k := k + 1) (hdep i) ?_
    rw [g.level_eq_of_isChainOf hc (by omega), Finset.sum_singleton, g.adj_comm, hdown i,
      Nat.cast_one, one_mul, hwc]
  have harm : ∀ i, ∃ l e, 1 ≤ l ∧ 0 < e ∧ cheb d (k + 1) = cheb d (l + 1) * e ∧
      G.wt (A i) = cheb d l * e := fun i => by
    obtain ⟨l, e, he, hle, hlw⟩ := exists_arm g hs hN (by omega) (hc.1 (k + 1) (by omega)).1
      (hdep i) (hdown i) fun z hz _ => (hc.1 (k + 1) (by omega)).2 z hz
    rw [hwc] at hle
    refine ⟨l, e, Nat.pos_of_ne_zero fun h0 => ?_, one_pos.trans_le he, hle, hlw⟩
    obtain ⟨y, hy, hyi⟩ := hup i
    have h := hupA i
    subst h0
    rw [hlw, hle, cheb_zero, zero_add, cheb_one, one_mul, sub_self] at h
    exact hyi ((g.up_eq_zero_iff _).1 h y (by rw [hy, hdep i]))
  choose l e hl he hle hlw using harm
  refine ⟨l, e, fun i => ⟨hl i, he i, hle i, hlw i⟩, ?_, fun j =>
    card_level_of_arms g hd hs hA hlev he hlw (fun i => by rw [hupA, hlw i, hle i]) j⟩
  have htop := g.up_chain_top hc
  rw [WGraph.up, (hc.1 (k + 1) (by omega)).1, show G.level (k + 1 + 1) = Finset.univ.image A by
      ext w; simp [g.mem_level, hlev],
    Finset.sum_image fun i _ i' _ h => hA h, Fin.sum_univ_three, hdown, hdown, hdown,
    hwc, g.wt_chain_eq_cheb hc k (by omega)] at htop
  simp only [Nat.cast_one, one_mul] at htop
  refine mul_right_cancel₀ (hpos (k + 1)).ne' ?_
  have hr : ∀ i, d * cheb d (l i) / cheb d (l i + 1) * cheb d (k + 1) = d * G.wt (A i) :=
    fun i => by
      rw [hlw i, hle i]
      field_simp [(hpos (l i + 1)).ne']
  rw [Fin.sum_univ_three, add_mul, add_mul, add_mul, hr, hr, hr,
    div_mul_cancel₀ _ (hpos _).ne']
  linear_combination d * htop

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The depths of the two graphs.** Three continuing simple branches with a stable step behind
chains with `k + 1` edges leave `k = 1` with arms `3, 3, 3`, `k = 2` with arms `2, 2, 2`, and
`k = 3` with arms `1, 3, 3`, in both graphs. -/
theorem card_level_of_quadruple (hst : L.IsStandard) (h5 : 5 < L.modulus ^ 2)
    (h21 : L.modulus ^ 2 ≤ 21 / 4)
    (hcyc : L.HasFiniteDepth → ((L.modulus ^ 2 : ℝ) : ℂ) ∈ maxCyclotomic ℂ) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (k + 2) c) (hc' : L.dual.wgraph.IsChainOf (k + 2) c')
    {A : Fin 3 → L.PrincipalVertex} {A' : Fin 3 → L.dual.PrincipalVertex}
    (hA : Function.Injective A) (hA' : Function.Injective A')
    (hlev : ∀ w, L.wgraph.depth w = k + 2 ↔ ∃ i, A i = w)
    (hlev' : ∀ w, L.dual.wgraph.depth w = k + 2 ↔ ∃ i, A' i = w)
    (hdown : ∀ i, L.wgraph.adj (c (k + 1)) (A i) = 1)
    (hdown' : ∀ i, L.dual.wgraph.adj (c' (k + 1)) (A' i) = 1)
    (hup : ∀ i, ∃ y, L.wgraph.depth y = k + 2 + 1 ∧ L.wgraph.adj (A i) y ≠ 0)
    (hup' : ∀ i, ∃ y, L.dual.wgraph.depth y = k + 2 + 1 ∧ L.dual.wgraph.adj (A' i) y ≠ 0)
    (hs : IsStableDepth L.wgraph (k + 2)) (hs' : IsStableDepth L.dual.wgraph (k + 2)) :
    ∃ P ∈ [(1, [3, 3, 3, 3]), (2, [3, 3, 3]), (3, [3, 3, 2, 2])], P.1 = k ∧
      ∀ j, (L.wgraph.level (k + 2 + j)).card = P.2.getD j 0 ∧
        (L.dual.wgraph.level (k + 2 + j)).card = P.2.getD j 0 := by
  classical
  have hd : 2 < L.modulus := by nlinarith [L.modulus_pos]
  set d := L.modulus with hddef
  have g : L.wgraph.IsGraded d := L.isGraded_wgraph hst
  have g' : L.dual.wgraph.IsGraded d := by
    have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
    rwa [L.dual_modulus] at this
  have hnot : ¬ L.wgraph.IsChain (k + 2 + 1) := fun ⟨e, he⟩ => by
    have h := fun i => (he.1 (k + 2) (by omega)).2 (A i) ((hlev _).2 ⟨i, rfl⟩)
    exact absurd (hA ((h 0).trans (h 1).symm)) (by decide)
  obtain ⟨p, hp, hp1, hroot, hall, hfin, -⟩ :=
    popa_stability hst hd (by omega) le_rfl ⟨c, hc⟩ hnot hs hs'
  obtain ⟨N, hN⟩ := exists_bound_depth g hp hp1 hroot (hall (k + 2) le_rfl).1
    (hall (k + 2) le_rfl).2.1
  obtain ⟨N', hN'⟩ := exists_bound_depth g' hp hp1 hroot (hall (k + 2) le_rfl).2.2.1
    (hall (k + 2) le_rfl).2.2.2
  obtain ⟨l, e, harm, hsum, hcard⟩ :=
    exists_stable_arms g hd (fun j hj => (hall j hj).1) hN hc hA hlev hdown hup
  obtain ⟨l', e', harm', -, hcard'⟩ :=
    exists_stable_arms g' hd (fun j hj => (hall j hj).2.2.1) hN' hc' hA' hlev' hdown' hup'
  obtain ⟨hpos, hmono⟩ := strictMono_cheb_ratio hd
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ j, r j = d * cheb d j / cheb d (j + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, ∀ j, s j = d / cheb d (j + 1) := ⟨_, fun _ => rfl⟩
  -- the dual arms have the same lengths
  obtain ⟨π, hπ, -⟩ := exists_matched_arms L hst hc hc' hA hA' hlev hlev' hdown hdown' hup hup' hs
  have hl' : ∀ i, l' (π i) = l i := fun i => by
    obtain ⟨-, -, h1, h2⟩ := harm i
    obtain ⟨-, -, h1', h2'⟩ := harm' (π i)
    refine hmono.injective (show d * cheb d (l' (π i)) / cheb d (l' (π i) + 1) =
      d * cheb d (l i) / cheb d (l i + 1) from ?_)
    rw [div_eq_div_iff (hpos _).ne' (hpos _).ne']
    refine mul_right_cancel₀ (hpos (k + 1)).ne' ?_
    have h := hπ i
    rw [h2, h2'] at h
    calc _ = d * (cheb d (l' (π i)) * e' (π i)) * cheb d (l' (π i) + 1) * cheb d (l i + 1) := by
          rw [h1']; ring
      _ = _ := by rw [h, h1]; ring
  have hcard'' : ∀ j, (L.dual.wgraph.level (k + 2 + j)).card =
      (Finset.univ.filter fun i => j ≤ l i).card := fun j => by
    rw [hcard']
    refine Finset.card_equiv π.symm fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hl' (π.symm i), Equiv.apply_symm_apply]
  -- the square
  have hv := hpos (k + 1)
  have hcas : ∀ i, e i ^ 2 = L.wgraph.wt (A i) ^ 2 -
      cheb d (k + 1) * (d * L.wgraph.wt (A i) - cheb d (k + 1)) := fun i => by
    obtain ⟨-, -, h1, h2⟩ := harm i
    rw [h1, h2]
    linear_combination -e i ^ 2 * cheb_cassini d (l i)
  obtain ⟨U, hU, hoff, hU0, hUd⟩ := exists_unitary_of_arms L hst hc hc' hA hA' hlev hlev' hdown
    hdown' hup hup' hs rfl rfl fun i => by nlinarith [hcas i, pow_pos (harm i).2.1 2]
  set f : Fin 4 → ℕ := Fin.cons k l with hf
  have hrw : ∀ i : Fin 4, r (f i) * cheb d (k + 1) =
      d * (Fin.cons (cheb d k) (fun i => L.wgraph.wt (A i)) : Fin 4 → ℝ) i := by
    intro i
    rw [hr]
    induction i using Fin.cases with
    | zero => simp only [hf, Fin.cons_zero]; rw [div_mul_cancel₀ _ hv.ne']
    | succ i =>
      obtain ⟨-, -, h1, h2⟩ := harm i
      simp only [hf, Fin.cons_succ]
      rw [h1, h2]
      field_simp [(hpos (l i + 1)).ne']
  have hr0 : ∀ j, 0 < r j := fun j => by rw [hr]; exact div_pos (mul_pos (by linarith) (hpos _)) (hpos _)
  have hs0 : ∀ j, 0 ≤ s j := fun j => by rw [hsdef]; exact (div_pos (by linarith) (hpos _)).le
  have hoff' : ∀ i j, i ≠ j → Complex.normSq (U i j) = r (f i) * r (f j) / d ^ 2 :=
    fun i j hij => by
      rw [hoff i j hij, div_eq_div_iff (pow_ne_zero 2 hv.ne') (by positivity)]
      linear_combination (-(r (f j) * cheb d (k + 1))) * hrw i -
        d * (Fin.cons (cheb d k) (fun i => L.wgraph.wt (A i)) : Fin 4 → ℝ) i * hrw j
  have hdiag : ∀ i, Complex.normSq (U i i) = s (f i) ^ 2 / d ^ 2 := by
    intro i
    rw [hsdef]
    induction i using Fin.cases with
    | zero => rw [hU0]; simp only [hf, Fin.cons_zero, ← hddef]; field_simp
    | succ i =>
      obtain ⟨-, -, h1, -⟩ := harm i
      have := (hpos (l i + 1)).ne'
      rw [hUd, ← hcas, h1]
      simp only [hf, Fin.cons_succ]
      field_simp [(harm i).2.1.ne']
  have hrow : ∀ i, s (f i) ^ 2 + r (f i) * (d ^ 2 - r (f i)) = d ^ 2 := fun i => by
    have := (hpos (f i + 1)).ne'
    rw [hr, hsdef]
    field_simp
    linear_combination -cheb_cassini d (f i)
  have hsum4 : ∑ i, r (f i) = d ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [hf, Fin.cons_zero, Fin.cons_succ, hr]
    exact hsum
  have hone : ∀ j, 1 ≤ r j := fun j => by
    refine le_trans (le_of_eq ?_) ((hr j).symm ▸ (hr 0).symm ▸ hmono.monotone (Nat.zero_le j))
    rw [hr, cheb_zero, zero_add, cheb_one, mul_one, div_self (by linarith : d ≠ 0)]
  have hf1 : ∀ i, 1 ≤ f i := fun i => by
    induction i using Fin.cases with
    | zero => simpa [hf] using hk
    | succ i => simpa [hf] using (harm i).1
  have hs1 : ∀ i, s (f i) < 1 := fun i => by
    rw [hsdef, div_lt_one (hpos _)]
    calc d < cheb d 2 := by rw [cheb_two]; nlinarith
      _ ≤ cheb d (f i + 1) := monotone_nat_of_le_succ (f := fun j => cheb d (j + 1))
            (fun j => (cheb_pos_and_le_succ hd.le (j + 1)).2) (hf1 i)
  -- the sides in increasing order
  set σ := Tuple.sort f with hσ
  have hm : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hX : (0 : ℝ) < d ^ 2 := by positivity
  have hsumσ : r (f (σ 0)) + r (f (σ 1)) + r (f (σ 2)) + r (f (σ 3)) = d ^ 2 := by
    rw [← hsum4, ← Equiv.sum_comp σ, Fin.sum_univ_four]
  have hsides := sides_of_cyclotomic hd h5 (hcyc hfin) hr hsumσ (sides_of_square hd h5 h21 hr
    hsdef (hf1 _) (hm (show (0 : Fin 4) ≤ 1 by decide)) (hm (show (1 : Fin 4) ≤ 2 by decide))
    (hm (show (2 : Fin 4) ≤ 3 by decide)) hsumσ ?_ ?_ ?_)
  rotate_left
  · have h := mul_le_of_square hU hX (fun i => (hr0 (f i)).le) (fun i => hs0 (f i)) hoff' hdiag
      ((Equiv.swap (0 : Fin 4) 2).trans ((Equiv.swap (1 : Fin 4) 3).trans σ))
    simp [Equiv.swap_apply_def] at h
    linarith
  · intro hab hne
    exact sq_sub_le_of_square hU hX (fun i => hr0 (f i)) (fun i => hs0 (f i)) hoff' hdiag hrow
      hsum4 σ (by rw [hab]) (by rw [hab]) hne
      (by linarith [hs1 (σ 0), hone (f (σ 2)), hone (f (σ 3))])
  · intro hbc hne
    have h := sq_sub_le_of_square hU hX (fun i => hr0 (f i)) (fun i => hs0 (f i)) hoff' hdiag
      hrow hsum4 ((Equiv.swap (0 : Fin 4) 1).trans ((Equiv.swap (0 : Fin 4) 2).trans σ))
      (by simp [Equiv.swap_apply_def, hbc]) (by simp [Equiv.swap_apply_def, hbc])
      (by simpa [Equiv.swap_apply_def] using hne)
      (by simp [Equiv.swap_apply_def]; linarith [hs1 (σ 1), hone (f (σ 0)), hone (f (σ 3))])
    simpa [Equiv.swap_apply_def] using h
  -- the lengths
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hsides
  have hall4 : ∀ P : ℕ → Prop, P (f (σ 0)) → P (f (σ 1)) → P (f (σ 2)) → P (f (σ 3)) →
      ∀ i, P (f i) := fun P h0 h1 h2 h3 i => by
    rw [← σ.apply_symm_apply i]
    generalize σ.symm i = j
    fin_cases j <;> assumption
  have hfsum : k + l 0 + l 1 + l 2 = f (σ 0) + f (σ 1) + f (σ 2) + f (σ 3) := by
    have h := Equiv.sum_comp σ f
    rw [Fin.sum_univ_four, Fin.sum_univ_succ, Fin.sum_univ_three] at h
    simp only [hf, Fin.cons_zero, Fin.cons_succ] at h ⊢
    omega
  have hvals : (k = 1 ∧ ∀ i, l i = 3) ∨ (k = 2 ∧ ∀ i, l i = 2) ∨
      (k = 3 ∧ (∀ i, l i = 1 ∨ l i = 3) ∧ l 0 + l 1 + l 2 = 7) := by
    rcases hsides with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩
    · have h := hall4 (fun x => x = 1 ∨ x = 3) (.inl a0) (.inr a1) (.inr a2) (.inr a3)
      have h0 : k = 1 ∨ k = 3 := h 0
      have hi : ∀ i, l i = 1 ∨ l i = 3 := fun i => h i.succ
      rcases h0 with h0 | h0
      · refine .inl ⟨h0, fun i => ?_⟩
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          rcases hi 0 with h0' | h0' <;> rcases hi 1 with h1' | h1' <;>
            rcases hi 2 with h2' | h2' <;> omega
      · exact .inr (.inr ⟨h0, hi, by omega⟩)
    · have h := hall4 (· = 2) a0 a1 a2 a3
      exact .inr (.inl ⟨h 0, fun i => h i.succ⟩)
  have hcount : ∀ j, (Finset.univ.filter fun i => j ≤ l i).card =
      (if j ≤ l 0 then 1 else 0) + (if j ≤ l 1 then 1 else 0) + (if j ≤ l 2 then 1 else 0) :=
    fun j => by rw [Finset.card_filter, Fin.sum_univ_three]
  rcases hvals with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, h7⟩
  · refine ⟨(1, [3, 3, 3, 3]), by simp, rfl, fun j => ?_⟩
    rw [hcard, hcard'', hcount, h, h, h]
    rcases j with - | - | - | - | j <;> simp
  · refine ⟨(2, [3, 3, 3]), by simp, rfl, fun j => ?_⟩
    rw [hcard, hcard'', hcount, h, h, h]
    rcases j with - | - | - | j <;> simp
  · refine ⟨(3, [3, 3, 2, 2]), by simp, rfl, fun j => ?_⟩
    rw [hcard, hcard'', hcount]
    rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;>
      rw [h0, h1, h2] at h7 ⊢ <;> rcases j with - | - | - | - | j <;> simp at h7 ⊢

end FarTopology.Subf
