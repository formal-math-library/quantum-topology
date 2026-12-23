import Canon.Lemmas.SmallIndexSubfactors.Enumeration.AssociativityLattice
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleSquare
import Canon.PrincipalGraph.IndexBelowFive

/-!
# The two graphs `2221` determine the square

A standard λ-lattice of modulus `√((5 + √21) / 2)` both of whose principal graphs are `2221` is
matched with `q2221Graded`: the depths and the weights follow from the adjacency, and duality can
only exchange the two arms of length two, in the same way at all depths because the twisted edges
commute with the edges.

## Main results

* `SmallIndexSubfactors.q2221_exists_isShapeMatching`.
-/

open Subfactor.Gap PointedGraph

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice Enumeration GradedSquare

/-- The weights of the vertices of `2221`. -/
private def q2221Weight : Fin 8 → ℝ :=
  ![1, q2221Modulus, q2221Centre, q2221Modulus, 1, q2221Modulus, 1, q2221Centre / q2221Modulus]

/-- The depths of the vertices of `2221`. -/
private def depth8 : Fin 8 → ℕ := ![0, 1, 2, 3, 4, 3, 4, 3]

/-- The exchange of the two arms of length two. -/
private def flipArms (b : Bool) : Fin 8 → Fin 8 :=
  if b then ![0, 1, 2, 5, 6, 3, 4, 7] else id

/-- The twisted edges given by the three permutations that duality induces. -/
private def twist8 (κ π ρ : Bool) (c a : Fin 8) : ℕ :=
  if depth8 c % 2 = 1 ∧ depth8 a % 2 = 0 then izumi2221.adj (flipArms κ c) (flipArms π a)
  else if depth8 c % 2 = 0 ∧ depth8 a % 2 = 1 then izumi2221.adj (flipArms ρ c) (flipArms κ a)
  else 0

/-- The vertices of a row of the square as vertices of `2221`. -/
private def rowLabel : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := Sum.elim ![0, 2, 4, 6] ![1, 3, 5, 7]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 3, .inr 3]
  left_inv := by decide
  right_inv := by decide

/-- Commuting twisted edges are, up to the exchange of the arms, those of the square. -/
private theorem twist8_eq_side : ∀ κ π ρ : Bool,
    (∀ c a, ∑ b, twist8 κ π ρ c b * izumi2221.adj b a =
      ∑ b, izumi2221.adj c b * twist8 κ π ρ b a) →
    ∃ σ, ∀ a c, twist8 κ π ρ (flipArms σ (rowLabel c)) (rowLabel a) =
      if crossRel q2221Graded.left q2221Graded.right a c = true then 1 else 0 := by
  decide +kernel

/-- The arms are exchanged by an automorphism that keeps depths and weights. -/
private theorem flipArms_facts : ∀ (b : Bool) (a c : Fin 8),
    izumi2221.adj (flipArms b a) (flipArms b c) = izumi2221.adj a c ∧
      depth8 (flipArms b a) = depth8 a ∧ flipArms b (flipArms b a) = a := by
  decide +kernel

/-- The exchange of the arms keeps the weights. -/
private theorem q2221Weight_flipArms (b : Bool) (a : Fin 8) :
    q2221Weight (flipArms b a) = q2221Weight a := by
  cases b <;> fin_cases a <;> rfl

/-- An injective map that keeps depths and weights exchanges arms, at each parity. -/
private theorem exists_flipArms {Φ : Fin 8 → Fin 8} (hΦ : Function.Injective Φ)
    (hdep : ∀ a, depth8 (Φ a) = depth8 a) (hwt : ∀ a, q2221Weight (Φ a) = q2221Weight a) :
    ∃ bo be, ∀ a, Φ a = if depth8 a % 2 = 1 then flipArms bo a else flipArms be a := by
  have h7 : ∀ a, depth8 a = 3 → q2221Weight a ≠ q2221Weight 7 → a = 3 ∨ a = 5 := by
    intro a h hw
    rcases (show ∀ a, depth8 a = 3 → a = 3 ∨ a = 5 ∨ a = 7 by decide) a h with h | h | h
    exacts [.inl h, .inr h, absurd (congrArg q2221Weight h) hw]
  have hne : q2221Weight 7 ≠ q2221Weight 3 := q2221_short_ne
  have h35 : ∀ a, a = 3 ∨ a = 5 → Φ a = 3 ∨ Φ a = 5 := by
    rintro a (rfl | rfl)
    · exact h7 _ (hdep 3) (by rw [hwt]; exact hne.symm)
    · exact h7 _ (hdep 5) (by rw [hwt]; exact hne.symm)
  have hrest : Φ 0 = 0 ∧ Φ 1 = 1 ∧ Φ 2 = 2 ∧ Φ 7 = 7 ∧ (Φ 4 = 4 ∨ Φ 4 = 6) ∧
      (Φ 6 = 4 ∨ Φ 6 = 6) := by
    have key : ∀ a, (depth8 a = 0 → a = 0) ∧ (depth8 a = 1 → a = 1) ∧ (depth8 a = 2 → a = 2) ∧
        (depth8 a = 3 → a = 3 ∨ a = 5 ∨ a = 7) ∧ (depth8 a = 4 → a = 4 ∨ a = 6) := by decide
    refine ⟨(key _).1 (hdep 0), (key _).2.1 (hdep 1), (key _).2.2.1 (hdep 2), ?_,
      (key _).2.2.2.2 (hdep 4), (key _).2.2.2.2 (hdep 6)⟩
    rcases (key _).2.2.2.1 (hdep 7) with h | h | h
    · exact absurd ((hwt 7).symm.trans (congrArg q2221Weight h)) hne
    · exact absurd ((hwt 7).symm.trans (congrArg q2221Weight h)) hne
    · exact h
  obtain ⟨h0, h1, h2, h7', h4, h6⟩ := hrest
  refine ⟨decide (Φ 3 = 5), decide (Φ 4 = 6), fun a => ?_⟩
  have h3 := h35 3 (.inl rfl)
  have h5 := h35 5 (.inr rfl)
  have i35 : Φ 3 ≠ Φ 5 := fun h => absurd (hΦ h) (by decide)
  have i46 : Φ 4 ≠ Φ 6 := fun h => absurd (hΦ h) (by decide)
  fin_cases a <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;>
    simp_all [depth8, flipArms]

variable {V : Type*} {G : WGraph V} {e : Fin 8 ≃ V}

/-- The depths of a graded graph of the shape `2221`. -/
private theorem depth_eq_of_graded (hG : G.IsGraded q2221Modulus)
    (hb : e 0 = G.base) (hadj : ∀ a b, G.adj (e a) (e b) = izumi2221.adj a b) (a : Fin 8) :
    G.depth (e a) = depth8 a := by
  have par : ∀ a, G.depth (e a) ≠ 0 →
      ∃ b, izumi2221.adj b a ≠ 0 ∧ G.depth (e b) + 1 = G.depth (e a) := by
    intro a ha
    obtain ⟨u, hu, hu'⟩ := hG.exists_parent _ ha
    obtain ⟨b, rfl⟩ := e.surjective u
    exact ⟨b, hadj b a ▸ hu', hu⟩
  have pos : ∀ a, a ≠ 0 → G.depth (e a) ≠ 0 := fun a ha h =>
    ha (e.injective ((hG.eq_base _ h).trans hb.symm))
  have n : ∀ a b, izumi2221.adj b a ≠ 0 → (a, b) ∈ ([(1, 0), (1, 2), (2, 1), (2, 3), (2, 5), (2, 7),
      (3, 2), (3, 4), (4, 3), (5, 2), (5, 6), (6, 5), (7, 2), (0, 1)] : List (Fin 8 × Fin 8)) := by
    decide +kernel
  have d0 : G.depth (e 0) = 0 := hb ▸ hG.depth_base
  obtain ⟨b1, k1, p1⟩ := par 1 (pos 1 (by decide))
  obtain ⟨b2, k2, p2⟩ := par 2 (pos 2 (by decide))
  obtain ⟨b3, k3, p3⟩ := par 3 (pos 3 (by decide))
  obtain ⟨b4, k4, p4⟩ := par 4 (pos 4 (by decide))
  obtain ⟨b5, k5, p5⟩ := par 5 (pos 5 (by decide))
  obtain ⟨b6, k6, p6⟩ := par 6 (pos 6 (by decide))
  obtain ⟨b7, k7, p7⟩ := par 7 (pos 7 (by decide))
  replace k1 := n _ _ k1
  replace k2 := n _ _ k2
  replace k3 := n _ _ k3
  replace k4 := n _ _ k4
  replace k5 := n _ _ k5
  replace k6 := n _ _ k6
  replace k7 := n _ _ k7
  simp only [Fin.isValue, List.mem_cons, Prod.mk.injEq, true_and, Fin.reduceEq, false_and,
    one_ne_zero, List.not_mem_nil, or_self, or_false, false_or] at k1 k2 k3 k4 k5 k6 k7
  subst k4 k6 k7
  rcases k1 with rfl | rfl <;> rcases k3 with rfl | rfl <;> rcases k5 with rfl | rfl <;>
    rcases k2 with rfl | rfl | rfl | rfl <;>
    fin_cases a <;> simp [depth8] <;> omega

/-- The weights of a graded graph of the shape `2221`. -/
private theorem wt_eq_of_graded (hG : G.IsGraded q2221Modulus) (hb : e 0 = G.base)
    (hadj : ∀ a b, G.adj (e a) (e b) = izumi2221.adj a b) (a : Fin 8) :
    G.wt (e a) = q2221Weight a := by
  have eig : ∀ a, ∑ b, (izumi2221.adj a b : ℝ) * G.wt (e b) = q2221Modulus * G.wt (e a) := by
    intro a
    rw [← hG.eigen (e a) (Finset.univ.map e.toEmbedding) fun w _ => Finset.mem_map_equiv.2
      (Finset.mem_univ _), Finset.sum_map]
    simp [hadj]
  obtain ⟨hd, hd4, -⟩ := q2221Modulus_spec
  have w0 : G.wt (e 0) = 1 := hb ▸ hG.wt_base
  have e0 := eig 0
  have e1 := eig 1
  have e3 := eig 3
  have e4 := eig 4
  have e5 := eig 5
  have e6 := eig 6
  have e7 := eig 7
  simp [Fin.sum_univ_eight, izumi2221, ofSimpleGraph, SimpleGraph.adjMatrix_apply, w0]
    at e0 e1 e3 e4 e5 e6 e7
  have hc : q2221Centre = q2221Modulus ^ 2 - 1 := rfl
  have hg : q2221Centre ≠ 0 := q2221Centre_pos.ne'
  rw [e0] at e1
  have w2 : G.wt (e 2) = q2221Centre := by rw [hc]; linarith
  rw [w2, e4] at e3
  rw [w2, e6] at e5
  rw [w2] at e7
  have w4 : G.wt (e 4) = 1 := mul_left_cancel₀ hg (by rw [hc] at e3 ⊢; linarith)
  have w6 : G.wt (e 6) = 1 := mul_left_cancel₀ hg (by rw [hc] at e5 ⊢; linarith)
  have w7 : G.wt (e 7) = q2221Centre / q2221Modulus := by
    rw [e7]; field_simp
  fin_cases a <;> simp [q2221Weight, w0, e0, w2, e4, w4, e6, w6, w7]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The involution of a row in the labels of `2221` exchanges the two arms or fixes them. -/
private theorem exists_flipArms_depthDual (hst : L.IsStandard) (e : Fin 8 ≃ L.PrincipalVertex)
    (hdep : ∀ a, L.wgraph.depth (e a) = depth8 a) (hwt : ∀ a, L.wgraph.wt (e a) = q2221Weight a) :
    ∃ π, ∀ a, depth8 a % 2 = 0 → ∀ (n : ℕ) (h : L.wgraph.depth (e a) = n),
      (depthDual L hst n ⟨e a, h⟩).1 = e (flipArms π a) := by
  let F : L.PrincipalVertex → L.PrincipalVertex := fun v =>
    (depthDual L hst (L.wgraph.depth v) ⟨v, rfl⟩).1
  have hF : ∀ n (w : {v : L.PrincipalVertex // v.1 = n}), (depthDual L hst n w).1 = F w.1 := by
    rintro n ⟨v, hv⟩
    subst hv
    rfl
  have hFF : ∀ v, F (F v) = v := fun v => by
    have h := (depthDual L hst (L.wgraph.depth v) ⟨v, rfl⟩).2
    rw [← hF _ (depthDual L hst (L.wgraph.depth v) ⟨v, rfl⟩), depthDual_depthDual]
  have hΦ : Function.Injective fun a => e.symm (F (e a)) := fun a b h =>
    e.injective ((Function.LeftInverse.injective hFF) (e.symm.injective h))
  obtain ⟨bo, be, hb⟩ := exists_flipArms hΦ
    (fun a => by
      rw [← hdep, ← hdep, e.apply_symm_apply]
      exact (depthDual L hst _ ⟨e a, rfl⟩).2)
    (fun a => by
      rw [← hwt, ← hwt, e.apply_symm_apply]
      exact traceWeight_depthDual hst _ _)
  refine ⟨be, fun a ha n h => ?_⟩
  have := hb a
  rw [if_neg (by omega), Equiv.symm_apply_eq] at this
  rw [hF]
  exact this

/-- **A λ-lattice with two graphs `2221` is matched with the square.** -/
theorem q2221_exists_isShapeMatching (hst : L.IsStandard) (hd : L.modulus = q2221Modulus)
    (h : izumi2221.Isomorphic L.principalGraph)
    (h' : izumi2221.Isomorphic L.dual.principalGraph) :
    ∃ f g, IsShapeMatching L q2221Graded.topShape q2221Graded.bottomShape q2221Graded.sideShape
      f g := by
  classical
  obtain ⟨e, hb, hadj⟩ := h
  obtain ⟨e', hb', hadj'⟩ := h'
  have hst' := L.dual_isStandard hst
  have hG : L.wgraph.IsGraded q2221Modulus := hd ▸ L.isGraded_wgraph hst
  have hG' : L.dual.wgraph.IsGraded q2221Modulus :=
    (L.dual_modulus.trans hd) ▸ L.dual.isGraded_wgraph hst'
  have hdep := depth_eq_of_graded (G := L.wgraph) hG hb hadj
  have hdep' := depth_eq_of_graded (G := L.dual.wgraph) hG' hb' hadj'
  have hwt := wt_eq_of_graded (G := L.wgraph) hG hb hadj
  have hwt' := wt_eq_of_graded (G := L.dual.wgraph) hG' hb' hadj'
  obtain ⟨π, hπ⟩ := exists_flipArms_depthDual hst e hdep hwt
  obtain ⟨ρ, hρ⟩ := exists_flipArms_depthDual hst' e' hdep' hwt'
  -- the odd depths
  let Φ : Fin 8 → Fin 8 := fun a => if ha : Odd (depth8 a) then
    e'.symm ((depthMatching L hst).across _ ha ⟨e a, hdep a⟩).1 else a
  have hΦd : ∀ a, depth8 (Φ a) = depth8 a := fun a => by
    simp only [Φ]
    split_ifs with ha
    · rw [← hdep', e'.apply_symm_apply]
      exact ((depthMatching L hst).across _ ha ⟨e a, hdep a⟩).2
    · rfl
  have hΦ : Function.Injective Φ := by
    intro a b hab
    have hd : depth8 a = depth8 b := by rw [← hΦd a, hab, hΦd]
    simp only [Φ] at hab
    split_ifs at hab with ha hb hb
    · have h1 := e'.symm.injective hab
      have key : ∀ (n m : ℕ) (hn : Odd n) (hm : Odd m) v w, n = m →
          ((depthMatching L hst).across n hn v).1 = ((depthMatching L hst).across m hm w).1 →
            v.1 = w.1 := by
        rintro n m hn hm v w rfl hvw
        exact congrArg Subtype.val (((depthMatching L hst).across n hn).injective (Subtype.ext hvw))
      exact e.injective (key _ _ ha hb _ _ hd h1)
    · exact absurd (hd ▸ ha) hb
    · exact absurd (hd ▸ hb) ha
    · exact hab
  obtain ⟨κ, be, hκ⟩ := exists_flipArms hΦ hΦd fun a => by
    simp only [Φ]
    split_ifs with ha
    · rw [← hwt', e'.apply_symm_apply, ← hwt]
      exact wt_depthMatching_across hst ha ⟨e a, hdep a⟩
    · rfl
  have hacross : ∀ a (ha : Odd (depth8 a)),
      ((depthMatching L hst).across _ ha ⟨e a, hdep a⟩).1 = e' (flipArms κ a) := by
    intro a ha
    have := hκ a
    rw [if_pos (Nat.odd_iff.1 ha)] at this
    simp only [Φ, dif_pos ha, Equiv.symm_apply_eq] at this
    exact this
  have hT : ∀ c a, twistedAdj L (e' c) (e a) = twist8 κ π ρ c a := by
    intro c a
    unfold twist8
    split_ifs with h₁ h₂
    · have hc : Odd (depth8 c) := Nat.odd_iff.2 h₁.1
      have hcc : depth8 (flipArms κ c) = depth8 c := (flipArms_facts κ c c).2.1
      have hs : ((depthMatching L hst).across _ hc).symm ⟨e' c, hdep' c⟩ =
          ⟨e (flipArms κ c), (hdep _).trans hcc⟩ := by
        rw [Equiv.symm_apply_eq]
        refine Subtype.ext ?_
        have key : ∀ (n : ℕ) (hn : Odd n) (hx : L.wgraph.depth (e (flipArms κ c)) = n),
            ((depthMatching L hst).across n hn ⟨e (flipArms κ c), hx⟩).1 =
              e' (flipArms κ (flipArms κ c)) := by
          intro n hn hx
          obtain rfl : depth8 (flipArms κ c) = n := (hdep _).symm.trans hx
          exact hacross _ hn
        rw [key _ hc, (flipArms_facts κ c c).2.2]
      rw [twistedAdj_eq_adj_matching hst hc (Nat.even_iff.2 h₁.2) ⟨_, hdep' c⟩ ⟨_, hdep a⟩, hs,
        show ((depthMatching L hst).left (depth8 a) ⟨e a, hdep a⟩).1 = e (flipArms π a) from
          hπ a h₁.2 _ _]
      exact hadj _ _
    · have ha : Odd (depth8 a) := Nat.odd_iff.2 h₂.2
      rw [twistedAdj_eq_dual_adj_matching hst (Nat.even_iff.2 h₂.1) ha ⟨_, hdep' c⟩ ⟨_, hdep a⟩,
        show ((depthMatching L hst).right (depth8 c) ⟨e' c, hdep' c⟩).1 = e' (flipArms ρ c) from
          hρ c h₂.1 _ _, hacross a ha]
      exact hadj' _ _
    · refine twistedAdj_eq_zero L ?_ ?_
      · have h1 : (e a).1 = depth8 a := hdep a
        have h2 : (e' c).1 = depth8 c := hdep' c
        omega
      · have h1 : (e a).1 = depth8 a := hdep a
        have h2 : (e' c).1 = depth8 c := hdep' c
        omega
  obtain ⟨σ, hσ⟩ := twist8_eq_side κ π ρ fun c a => by
    have key := sum_twistedAdj_mul_adj_eq L (e' c) (e a) (Finset.univ.map e.toEmbedding)
      (fun w _ => Finset.mem_map_equiv.2 (Finset.mem_univ _)) (Finset.univ.map e'.toEmbedding)
      (fun w _ => Finset.mem_map_equiv.2 (Finset.mem_univ _))
    rw [Finset.sum_map, Finset.sum_map] at key
    simpa only [Equiv.coe_toEmbedding, hT, show ∀ b, L.wgraph.adj (e b) (e a) =
      izumi2221.adj b a from fun b => hadj b a, show ∀ b, L.dual.wgraph.adj (e' c) (e' b) =
      izumi2221.adj c b from fun b => hadj' c b] using key
  let τ : Fin 8 ≃ Fin 8 := ⟨flipArms σ, flipArms σ, fun a => (flipArms_facts σ a a).2.2,
    fun a => (flipArms_facts σ a a).2.2⟩
  have hlab : ∀ a, depth8 (rowLabel a) = Sum.elim q2221Graded.dX q2221Graded.dY a ∧
      (∀ b, izumi2221.adj (rowLabel a) (rowLabel b) =
        if crossRel q2221Graded.top (fun y x => q2221Graded.top x y) a b = true then 1 else 0) ∧
      ∀ b, izumi2221.adj (rowLabel a) (rowLabel b) =
        if crossRel (fun u z => q2221Graded.bottom z u) q2221Graded.bottom a b = true
        then 1 else 0 := by decide +kernel
  have hlw : ∀ a, q2221Weight (rowLabel a) =
      Sum.elim q2221Square.wX q2221Square.wY a ∧
      q2221Weight (rowLabel a) = Sum.elim q2221Square.wU q2221Square.wZ a := fun a => by
    rcases a with a | a <;> fin_cases a <;> exact ⟨rfl, rfl⟩
  refine ⟨rowLabel.trans e, (rowLabel.trans τ).trans e', ⟨fun a => (hdep _).trans (hlab a).1,
    fun a b => (hadj _ _).trans ((hlab a).2.1 b), fun a => (hwt _).trans (hlw a).1,
    fun c => (hdep' _).trans ((flipArms_facts σ (rowLabel c) 0).2.1.trans (hlab c).1),
    fun c b => ((hadj' _ _).trans (flipArms_facts σ (rowLabel c) (rowLabel b)).1).trans
      ((hlab c).2.2 b),
    fun c => ((hwt' _).trans (q2221Weight_flipArms σ (rowLabel c))).trans (hlw c).2,
    fun a c => (hT _ _).trans (hσ a c)⟩⟩

end SmallIndexSubfactors

end
