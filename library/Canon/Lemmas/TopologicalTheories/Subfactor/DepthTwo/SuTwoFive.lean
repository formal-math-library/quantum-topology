import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.HeavyPair
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuTwoFive

/-!
# Two heavy branches at depth two: the even part of `su(2)` at level five

A standard λ-lattice with squared modulus in `(5, 21 / 4]` and two heavy branches at depth two on
both sides has two principal graphs of six vertices, whose weights are different within each
depth. So duality fixes the labels, the lattice is matched with the square of `su(2)` at level
five, and any two such lattices are isomorphic.

## Main results

* `FarTopology.Subfactor.exists_labelling_of_hasSuTwoFiveGraph`: the vertices in the labels of the
  square.
* `FarTopology.Subfactor.exists_isShapeMatching_of_hasHeavyPair`: the matching.
* `FarTopology.Subfactor.isomorphic_of_hasHeavyPair`: the uniqueness.
-/

open LambdaLattice SmallIndexSubfactors

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- Edges join vertices whose depths differ by one. -/
theorem adj_eq_zero_of_depth (L : LambdaLattice 𝔄) {v w : L.PrincipalVertex}
    (h₁ : w.1 ≠ v.1 + 1) (h₂ : v.1 ≠ w.1 + 1) : L.wgraph.adj v w = 0 := by
  change (if w.1 = v.1 + 1 then _ else if v.1 = w.1 + 1 then _ else 0) = 0
  rw [if_neg h₁, if_neg h₂]

/-- The depths of the labels of the square. -/
def suTwoFiveDepth : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim suTwoFiveGraded.dX suTwoFiveGraded.dY

/-- The weights of the labels of the square. -/
def suTwoFiveWeight : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim suTwoFiveGraded.wX suTwoFiveGraded.wY

/-- A label is determined by its depth and weight. -/
theorem eq_of_suTwoFive_depth_weight {a b : Fin 3 ⊕ Fin 3}
    (hd : suTwoFiveDepth a = suTwoFiveDepth b) (hw : suTwoFiveWeight a = suTwoFiveWeight b) :
    a = b := by
  obtain ⟨hb, hb'⟩ := suTwoFiveD_bounds
  have he : suTwoFiveE < 19 / 10 := by
    simp only [suTwoFiveE]
    nlinarith
  have he' := lt_suTwoFiveE
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [suTwoFiveDepth, suTwoFiveWeight] at hd hw ⊢ <;> linarith

/-- **The graph in the labels of the square.** -/
theorem exists_labelling_of_hasSuTwoFiveGraph (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hg : HasSuTwoFiveGraph L) :
    ∃ f : Fin 3 ⊕ Fin 3 ≃ L.PrincipalVertex, (∀ a, (f a).1 = suTwoFiveDepth a) ∧
      (∀ a b, L.wgraph.adj (f a) (f b) = if suTwoFiveGraded.topShape.adj a b then 1 else 0) ∧
      ∀ a, L.wgraph.wt (f a) = suTwoFiveWeight a := by
  classical
  obtain ⟨hm, P, Q, T, y, hPQ, hTy, hlev2, hlev3, hno4, hPT, hPy, hQT, hQy, hwQ, hwP, hwy⟩ := hg
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  set G := L.wgraph with hG
  have h := L.isGraded_wgraph hst
  have hP : P.1 = 2 := (hlev2 P).2 (Or.inl rfl)
  have hQ : Q.1 = 2 := (hlev2 Q).2 (Or.inr rfl)
  have hT : T.1 = 3 := (hlev3 T).2 (Or.inl rfl)
  have hy : y.1 = 3 := (hlev3 y).2 (Or.inr rfl)
  have hc0 : (c 0).1 = 0 := (hc.1 0 (by omega)).1
  have hc1 : (c 1).1 = 1 := (hc.1 1 (by omega)).1
  have hcP := adj_level_two_eq_one hst h01 h5 h21 hc hP
  have hcQ := adj_level_two_eq_one hst h01 h5 h21 hc hQ
  have hcc : G.adj (c 0) (c 1) = 1 := hc.2 0 (by omega)
  have hcubic := suTwoFiveD_cubic
  have hd0 : suTwoFiveD ≠ 0 := by linarith [suTwoFiveD_bounds.1]
  have hwP' : G.wt P = suTwoFiveE := by
    rw [hwP, hm]
    field_simp
    linear_combination -hcubic
  have hwT : G.wt T = suTwoFiveE := by
    have e := up_eq_of_depth_two hst h01 hc hP
    have hl : G.level 3 = {T, y} := by
      ext w
      rw [h.mem_level, Finset.mem_insert, Finset.mem_singleton]
      exact hlev3 w
    rw [WGraph.up, show G.depth P + 1 = 3 from congrArg (· + 1) hP, hl, Finset.sum_pair hTy, hPT,
      hPy, hcP, hwP', hm] at e
    simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, suTwoFiveE] at e ⊢
    linear_combination e + hcubic
  let φ : Fin 3 ⊕ Fin 3 → L.PrincipalVertex := Sum.elim ![c 0, Q, P] ![c 1, y, T]
  have hdep : ∀ a, (φ a).1 = suTwoFiveDepth a := by
    rintro (a | a) <;> fin_cases a <;> simp [φ, suTwoFiveDepth, hc0, hc1, hP, hQ, hT, hy]
  have hwt : ∀ a, G.wt (φ a) = suTwoFiveWeight a := by
    have hw0 : G.wt (c 0) = 1 := by rw [h.eq_base _ hc0, h.wt_base]
    have hw1 : G.wt (c 1) = suTwoFiveD := (wt_chain_one h01 hc).trans hm
    rintro (a | a) <;> fin_cases a <;>
      simp [φ, suTwoFiveWeight, hw0, hw1, hwQ, hwy, hwP', hwT, hm]
  have hinj : Function.Injective φ := fun a b hab => eq_of_suTwoFive_depth_weight
    (by rw [← hdep, ← hdep, hab]) (by rw [← hwt, ← hwt, hab])
  have hnone : ∀ n, ∀ w : L.PrincipalVertex, w.1 ≠ n + 4 := by
    intro n
    induction n with
    | zero => exact hno4
    | succ n ih =>
      intro w hw
      obtain ⟨u, hu, -⟩ := h.exists_parent w (show w.1 ≠ 0 by omega)
      exact ih u (by have : u.1 + 1 = w.1 := hu; omega)
  have hsurj : Function.Surjective φ := fun v => by
    rcases (show v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3 by
      by_contra hcon
      exact hnone (v.1 - 4) v (by omega)) with hv | hv | hv | hv
    · exact ⟨.inl 0, ((hc.1 0 (by omega)).2 v hv).symm⟩
    · exact ⟨.inr 0, ((hc.1 1 (by omega)).2 v hv).symm⟩
    · rcases (hlev2 v).1 hv with rfl | rfl
      · exact ⟨.inl 2, rfl⟩
      · exact ⟨.inl 1, rfl⟩
    · rcases (hlev3 v).1 hv with rfl | rfl
      · exact ⟨.inr 2, rfl⟩
      · exact ⟨.inr 1, rfl⟩
  refine ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, hdep, fun a b => ?_, hwt⟩
  change G.adj (φ a) (φ b) = _
  have hz : ∀ {a b}, suTwoFiveDepth b ≠ suTwoFiveDepth a + 1 →
      suTwoFiveDepth a ≠ suTwoFiveDepth b + 1 → G.adj (φ a) (φ b) = 0 := fun {a b} h₁ h₂ =>
    adj_eq_zero_of_depth L (by rwa [hdep, hdep]) (by rwa [hdep, hdep])
  have cross : ∀ x z, G.adj (φ (.inl x)) (φ (.inr z)) = if suTwoFiveAdj x z then 1 else 0 := by
    intro x z
    fin_cases x <;> fin_cases z <;>
      first
        | exact hcc
        | exact hz (by decide) (by decide)
        | exact (h.adj_comm _ _).trans hcQ
        | exact (h.adj_comm _ _).trans hcP
        | exact hQy
        | exact hQT
        | exact hPy
        | exact hPT
  have same : ∀ x z : Fin 3, (suTwoFiveDepth (.inl z) ≠ suTwoFiveDepth (.inl x) + 1) ∧
      (suTwoFiveDepth (.inr z) ≠ suTwoFiveDepth (.inr x) + 1) := by
    decide
  rcases a with x | x <;> rcases b with z | z
  · rw [hz (same x z).1 (same z x).1]
    exact (if_neg fun h' : false = true => Bool.false_ne_true h').symm
  · exact cross x z
  · rw [h.adj_comm]
    exact cross z x
  · rw [hz (same x z).2 (same z x).2]
    exact (if_neg fun h' : false = true => Bool.false_ne_true h').symm

/-- A heavy pair is one of the dual of the dual. -/
theorem hasHeavyPair_dual_dual (hst : L.IsStandard) (h : HasHeavyPair L) :
    HasHeavyPair L.dual.dual := by
  obtain ⟨σ, -, hσ⟩ := exists_wgraph_dual_dual_equiv L
  have hG := L.isGraded_wgraph hst
  have hG' := L.dual.dual.isGraded_wgraph (L.dual.dual_isStandard (L.dual_isStandard hst))
  have hl : L.dual.dual.wgraph.level 2 = (L.wgraph.level 2).map σ.toEmbedding := by
    ext w
    obtain ⟨v, rfl⟩ := σ.surjective w
    rw [hG'.mem_level, Finset.mem_map_equiv, σ.symm_apply_apply, hG.mem_level, (hσ v).1]
  refine ⟨by rw [hl, Finset.card_map, h.1], fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 (hl ▸ hw)
  exact ((h.2 v hv).trans_eq (hσ v).2.1.symm)

/-- **The matching with the square of `su(2)` at level five.** -/
theorem exists_isShapeMatching_of_hasHeavyPair (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hp : HasHeavyPair L)
    (hp' : HasHeavyPair L.dual) :
    ∃ f g, IsShapeMatching L suTwoFiveGraded.topShape suTwoFiveGraded.bottomShape
      suTwoFiveGraded.sideShape f g := by
  have hst' := L.dual_isStandard hst
  have h01' := alg_zero_one_dual_eq_bot h01
  have h5' : 5 < L.dual.modulus ^ 2 := by rwa [L.dual_modulus]
  have h21' : L.dual.modulus ^ 2 ≤ 21 / 4 := by rwa [L.dual_modulus]
  obtain ⟨c, hc⟩ := isChain_two_wgraph_of_alg_eq_bot hst h01
  obtain ⟨c', hc'⟩ := isChain_two_wgraph_of_alg_eq_bot hst' h01'
  obtain ⟨f, hfd, hfa, hfw⟩ := exists_labelling_of_hasSuTwoFiveGraph hst h01 h5 h21
    (hasSuTwoFiveGraph_of_hasHeavyPair hst h01 h5 h21 hc hp hp')
  obtain ⟨g, hgd, hga, hgw⟩ := exists_labelling_of_hasSuTwoFiveGraph hst' h01' h5' h21'
    (hasSuTwoFiveGraph_of_hasHeavyPair hst' h01' h5' h21' hc' hp'
      (hasHeavyPair_dual_dual hst hp))
  refine ⟨f, g, ⟨hfd, hfa, hfw, hgd, ?_, hgw, fun a c => ?_⟩⟩
  · intro a b
    refine (hga a b).trans ?_
    congr 1
  -- weights within a depth are different, so duality fixes every label
  have left : ∀ a n (ha : L.wgraph.depth (f a) = n),
      ((depthMatching L hst).left n ⟨f a, ha⟩).1 = f a := fun a n ha => by
    obtain ⟨b, hb⟩ := f.surjective ((depthMatching L hst).left n ⟨f a, ha⟩).1
    rw [← hb]
    refine congrArg f (eq_of_suTwoFive_depth_weight ?_ ?_)
    · rw [← hfd, ← hfd, hb]
      exact ((depthMatching L hst).left n ⟨f a, ha⟩).2.trans ha.symm
    · rw [← hfw, ← hfw, hb]
      exact wt_depthMatching_left hst n ⟨f a, ha⟩
  have right : ∀ a n (ha : L.dual.wgraph.depth (g a) = n),
      ((depthMatching L hst).right n ⟨g a, ha⟩).1 = g a := fun a n ha => by
    obtain ⟨b, hb⟩ := g.surjective ((depthMatching L hst).right n ⟨g a, ha⟩).1
    rw [← hb]
    refine congrArg g (eq_of_suTwoFive_depth_weight ?_ ?_)
    · rw [← hgd, ← hgd, hb]
      exact ((depthMatching L hst).right n ⟨g a, ha⟩).2.trans ha.symm
    · rw [← hgw, ← hgw, hb]
      exact wt_depthMatching_right hst n ⟨g a, ha⟩
  have across : ∀ a n (hn : Odd n) (ha : L.wgraph.depth (f a) = n),
      ((depthMatching L hst).across n hn ⟨f a, ha⟩).1 = g a := fun a n hn ha => by
    obtain ⟨b, hb⟩ := g.surjective ((depthMatching L hst).across n hn ⟨f a, ha⟩).1
    rw [← hb]
    refine congrArg g (eq_of_suTwoFive_depth_weight ?_ ?_)
    · rw [← hgd, hb, ← hfd]
      exact ((depthMatching L hst).across n hn ⟨f a, ha⟩).2.trans ha.symm
    · rw [← hgw, hb, ← hfw]
      exact wt_depthMatching_across hst hn ⟨f a, ha⟩
  have hside : ∀ a c, suTwoFiveGraded.sideShape.vadj a c ↔ suTwoFiveGraded.topShape.adj c a := by
    decide
  have hpar : ∀ a c, suTwoFiveDepth a % 2 = suTwoFiveDepth c % 2 →
      ¬suTwoFiveGraded.sideShape.vadj a c := by
    decide
  rcases Nat.even_or_odd (suTwoFiveDepth a) with ha | ha <;>
    rcases Nat.even_or_odd (suTwoFiveDepth c) with hc | hc
  · rw [if_neg (hpar a c ((Nat.even_iff.1 ha).trans (Nat.even_iff.1 hc).symm))]
    refine twistedAdj_eq_zero L ?_ ?_ <;> rw [hfd, hgd] <;>
      have := Nat.even_iff.1 ha <;> have := Nat.even_iff.1 hc <;> omega
  · -- an odd depth of the dual
    have hs : ((depthMatching L hst).across _ hc).symm ⟨g c, hgd c⟩ = ⟨f c, hfd c⟩ := by
      rw [Equiv.symm_apply_eq]
      exact Subtype.ext (across c _ hc (hfd c)).symm
    rw [twistedAdj_eq_adj_matching hst hc ha ⟨g c, hgd c⟩ ⟨f a, hfd a⟩, hs, left a _ (hfd a),
      hfa]
    exact if_congr (hside a c).symm rfl rfl
  · rw [twistedAdj_eq_dual_adj_matching hst hc ha ⟨g c, hgd c⟩ ⟨f a, hfd a⟩, right c _ (hgd c),
      across a _ ha (hfd a), hga]
    exact if_congr (hside a c).symm rfl rfl
  · rw [if_neg (hpar a c ((Nat.odd_iff.1 ha).trans (Nat.odd_iff.1 hc).symm))]
    refine twistedAdj_eq_zero L ?_ ?_ <;> rw [hfd, hgd] <;>
      have := Nat.odd_iff.1 ha <;> have := Nat.odd_iff.1 hc <;> omega

/-- **Two heavy branches at depth two determine the lattice.** -/
theorem isomorphic_of_hasHeavyPair (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥)
    (h5 : 5 < L.modulus ^ 2) (h21 : L.modulus ^ 2 ≤ 21 / 4) (hp : HasHeavyPair L)
    (hp' : HasHeavyPair L.dual) (hst₂ : L'.IsStandard) (h01₂ : L'.alg 0 1 = ⊥)
    (h5₂ : 5 < L'.modulus ^ 2) (h21₂ : L'.modulus ^ 2 ≤ 21 / 4) (hq : HasHeavyPair L')
    (hq' : HasHeavyPair L'.dual) : L.Isomorphic L' := by
  obtain ⟨f, g, hm⟩ := exists_isShapeMatching_of_hasHeavyPair hst h01 h5 h21 hp hp'
  obtain ⟨f', g', hm'⟩ := exists_isShapeMatching_of_hasHeavyPair hst₂ h01₂ h5₂ h21₂ hq hq'
  exact suTwoFiveGraded_isomorphic hst hst₂ hm hm'

end FarTopology.Subfactor

end
