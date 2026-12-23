/-
The difference of the two stacks of two edges of a triangulation.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.Biderivation
import Canon.Lemmas.Skein.RogerYang.Poisson.EdgeExchange
import Canon.Lemmas.Skein.RogerYang.Poisson.EdgeJoins
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Param
import Canon.Lemmas.Teichmuller.Penner.IsotopyEdge

/-!
# The bracket of two edges

Two stacks of two edges differ by the exchanges of their four pairs of ends.  An exchange at
different punctures changes nothing.  At one puncture it changes the link by a multiple of the
two joined arcs, whose values are the lambda lengths times the two segments of the horocycle.  So
where the parameter is `1` the quotient of the difference by `s - s⁻¹` has the value that
Mondello's bivector gives to the two lambda lengths.

## Main definition and statement

* `Skein.RogerYang.Poisson.IsEdgeValue x ev Ψ`.
* `Skein.RogerYang.Poisson.IsEdgeModel.exists_stack_sub_stack`.
-/

open scoped Manifold ContDiff Topology
open Set Metric FareySet Surface Teichmuller Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {U : TopologicalSpace.Opens Sbar} {E : Type*} {n : ℕ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {T : Surface.IdealTriangulation U (Fin n) E}
  {χ : Fin n × Fin 3 → OpenPartialHomeomorph Sbar ℂ}
  {ξ : Fin n × Fin 3 → ℝ × ℝ → Surface.idealTriangle}

/-- The levels at the starts and at the ends of two bands. -/
def levels (a a' c c' : ℝ) : Fin 2 → Bool → ℝ :=
  ![fun b => cond b a' a, fun b => cond b c' c]

theorem swapLevels_levels (a a' c c' : ℝ) :
    swapLevels (levels a a' c c') = levels c a' a c' := by
  funext j b
  fin_cases j <;> cases b <;> simp [swapLevels, levels]

/-- The levels of two stacked bands keep their distances. -/
theorem one_le_levels_stack {j j' : Fin 2} {b b' : Bool} (hne : (j, b) ≠ (j', b')) :
    1 ≤ |levels 3 4 1 2 j b - levels 3 4 1 2 j' b'| := by
  fin_cases j <;> fin_cases j' <;> cases b <;> cases b' <;> simp [levels] at hne ⊢ <;> norm_num

/-- The bands over the edges of two corners with given levels at their starts and ends. -/
def edgePairSet (T : Surface.IdealTriangulation U (Fin n) E)
    (χ : Fin n × Fin 3 → OpenPartialHomeomorph Sbar ℂ) (p q : Fin n × Fin 3) (a a' c c' : ℝ) :
    Set (Sbar × ℝ) :=
  heightBand (edgeCurve T χ p) (levelBand a a') '' bandRect ∪
    heightBand (edgeCurve T χ q) (levelBand c c') '' bandRect

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
theorem edgePairSet_eq (p q : Fin n × Fin 3) (a a' c c' : ℝ) :
    edgePairSet T χ p q a a' c c' =
      bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun j => heightBand (edgeCurve T χ (![p, q] j))
          (levelBand (levels a a' c c' j false) (levels a a' c c' j true))) := by
  ext z
  simp [edgePairSet, bandSystemSet, bandSet, arcBandSet, levels, Fin.exists_fin_two]

/-- A band over an edge read from the other end. -/
theorem IsEdgeModel.image_band_otherEnd (h : IsEdgeModel o T χ ξ) (p : Fin n × Fin 3) (a b : ℝ) :
    heightBand (edgeCurve T χ (otherEnd T p)) (levelBand b a) '' bandRect =
      heightBand (edgeCurve T χ p) (levelBand a b) '' bandRect := by
  conv_rhs => rw [← image_endFlip true, ← image_comp]
  refine image_congr fun q hq => ?_
  simp only [heightBand, endFlip, Function.comp_apply, levelBand_flip]
  rw [h.edgeCurve_otherEnd p hq.1]

theorem IsEdgeModel.edgePairSet_left (h : IsEdgeModel o T χ ξ) (p q : Fin n × Fin 3)
    (a a' c c' : ℝ) :
    edgePairSet T χ (otherEnd T p) q a' a c c' = edgePairSet T χ p q a a' c c' :=
  congrArg (· ∪ _) (h.image_band_otherEnd p a a')

theorem IsEdgeModel.edgePairSet_right (h : IsEdgeModel o T χ ξ) (p q : Fin n × Fin 3)
    (a a' c c' : ℝ) :
    edgePairSet T χ p (otherEnd T q) a a' c' c = edgePairSet T χ p q a a' c c' :=
  congrArg (_ ∪ ·) (h.image_band_otherEnd q c c')

variable [T2Space Sbar] (R : Type*) [CommRing R] (s : Rˣ)
  (u : ((range (Subtype.val : U → Sbar))ᶜ : Set Sbar) → Rˣ)

/-- `Ψ` reads off skein elements values at `x` over `ev`: at `s = 1` the horocycles for the
variables of the punctures, the products of lambda lengths for crossingless links, and the
determinants of arcs. -/
structure IsEdgeValue (x : DecoratedSpace (Subtype.val : U → Sbar)) (ev : R →+* ℂ)
    (Ψ : SkeinModule o R s u →+ ℂ) : Prop where
  map_smul : ∀ (r : R) a, Ψ (r • a) = ev r * Ψ a
  map_s : ev s = 1
  map_u : ∀ v, ev (u v) = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)
  map_crossingless : ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ)
    (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a →
        Ψ (SkeinModule.mk o R s u L) = classicalValue x c a
  arcs : HasArcDeterminants x fun L => Ψ (SkeinModule.mk o R s u L)

variable {g k : ℕ}

/-- The value of two edges with levelled ends. -/
theorem IsEdgeModel.value_edgePair (h : IsEdgeModel o T χ ξ)
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g k) {p q : Fin n × Fin 3}
    (hside : T.side p.1 p.2 ≠ T.side q.1 q.2) {a a' c c' : ℝ}
    (hl : IsSwapLevels (levels a a' c c')) {L : Link (range (Subtype.val : U → Sbar))ᶜ}
    (hL : L.1 = edgePairSet T χ p q a a' c c') {x : DecoratedSpace (Subtype.val : U → Sbar)}
    {ev : R →+* ℂ} {Ψ : SkeinModule o R s u →+ ℂ} (hΨ : IsEdgeValue R s u x ev Ψ) :
    Ψ (SkeinModule.mk o R s u L) = ((Real.exp (DecoratedSpace.signedLength x
      (T.edgeSet (T.side p.1 p.2)) / 2) * Real.exp (DecoratedSpace.signedLength x
      (T.edgeSet (T.side q.1 q.2)) / 2) : ℝ) : ℂ) := by
  have hk := h.isArcSystem_edgeCurve ![p, q]
  have hd := IsEdgeModel.hasDisjointInteriors (T := T) (χ := χ) (p := ![p, q]) hside
  have hG := isHeights_of_levels hk hd fun hne => (hl.one_le hne).1
  have hid : ∀ r : Fin n × Fin 3,
      IsIdealArc (Subtype.val : U → Sbar) (T.edgeSet (T.side r.1 r.2)) := fun r => by
    obtain ⟨a, ha, hr, h0, h1⟩ := T.exists_embedding_edgeSet hS (T.side r.1 r.2)
    exact ⟨a, ha, hr, h0, h1, T.not_exists_disc_edgeSet hS _⟩
  rw [hΨ.map_crossingless L _ _ _ _ (hG.isCrossingless hk hd (hL.trans (edgePairSet_eq ..)))]
  simp [classicalValue, arcValue, heightBand, image_edgeCurve, hid]

/-- Complex numbers with the norms `A`, `B` and the sum `A + B` are `A` and `B`. -/
theorem eq_of_norm_of_add {a b : ℂ} {A B : ℝ} (ha : ‖a‖ = A) (hb : ‖b‖ = B)
    (h : a + b = ((A + B : ℝ) : ℂ)) : a = (A : ℂ) ∧ b = (B : ℂ) := by
  have hre : a.re + b.re = A + B := by simpa using congrArg Complex.re h
  have ha' := ha ▸ Complex.re_le_norm a
  have hb' := hb ▸ Complex.re_le_norm b
  have hreal : ∀ {z : ℂ} {r : ℝ}, ‖z‖ = r → z.re = r → z = r := fun {z r} hn hr => by
    have h2 := Complex.sq_norm z
    rw [hn, Complex.normSq_apply, hr] at h2
    refine Complex.ext (by simp [hr]) ?_
    have : z.im * z.im = 0 := by linarith [sq r]
    simpa using this
  exact ⟨hreal ha (by linarith), hreal hb (by linarith)⟩

variable [Finite E]

/-- **One exchange.**  The upper end of the first band moves below the end of the second at the
start of both. -/
theorem IsEdgeModel.exists_step (h : IsEdgeModel o T χ ξ)
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g k) {p q : Fin n × Fin 3}
    (hside : T.side p.1 p.2 ≠ T.side q.1 q.2) {a a' c c' : ℝ}
    (hl : IsSwapLevels (levels a a' c c')) {L : Link (range (Subtype.val : U → Sbar))ᶜ}
    (hL : L.1 = edgePairSet T χ p q a a' c c') :
    ∃ (L' : Link (range (Subtype.val : U → Sbar))ᶜ) (z : SkeinModule o R s u),
      L'.1 = edgePairSet T χ p q c a' a c' ∧
      SkeinModule.mk o R s u L - SkeinModule.mk o R s u L' =
        ((s : R) - ((s⁻¹ : Rˣ) : R)) • z ∧
      ∀ x ev (Ψ : SkeinModule o R s u →+ ℂ), IsEdgeValue R s u x ev Ψ →
        let y := fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
        Ψ z = ((y (T.side p.1 p.2) * y (T.side q.1 q.2) *
          ((generalizedAngle T y q p - generalizedAngle T y p q) /
            (generalizedAngle T y p q + generalizedAngle T y q p)) : ℝ) : ℂ) := by
  classical
  have hk := h.isArcSystem_edgeCurve ![p, q]
  have hd := IsEdgeModel.hasDisjointInteriors (T := T) (χ := χ) (p := ![p, q]) hside
  have hG := isHeights_of_levels hk hd fun hne => (hl.one_le hne).1
  have hG' := isHeights_of_levels hk hd fun hne => (hl.one_le hne).2
  set L' := linkOf (hG'.isLinkParam hk)
  have hL'1 : L'.1 = edgePairSet T χ p q c a' a c' := by
    rw [edgePairSet_eq, ← swapLevels_levels]
    rfl
  have hper := h.minimalPeriod_pos
  by_cases hex : ∃ m, (cornerSucc T)^[m] q = p
  · obtain ⟨m, hm⟩ := hex
    obtain ⟨i, him, rfl⟩ : ∃ i < Function.minimalPeriod (cornerSucc T) q,
        (cornerSucc T)^[i] q = p :=
      ⟨_, Nat.mod_lt _ (hper q), Function.iterate_mod_minimalPeriod_eq.trans hm⟩
    have hi : 0 < i := Nat.pos_of_ne_zero fun h0 => hside (by simp [h0])
    obtain ⟨δ, cc, Hl, Hr, Ll, Lr, hδ, hδ8, hc, hcδ, hal, har, hHl, hHr, hLl, hLr, hv, h1, h2⟩ :=
      exists_exchange_edges h R s u hi him hside hl (hL.trans (edgePairSet_eq ..)) (L' := L') rfl
    set w := u ⟨_, hv⟩ with hw
    refine ⟨L', ((w⁻¹ : Rˣ) : R) • (SkeinModule.mk o R s u Ll - SkeinModule.mk o R s u Lr),
      hL'1, ?_, fun x ev Ψ hΨ => ?_⟩
    · rw [smul_comm, ← h2, smul_smul, Units.inv_mul, one_smul]
    intro y
    obtain ⟨hh, hn⟩ := h.exists_norm_joins hS hi him x hΨ.arcs
    have hA := (hn δ cc 1 hδ hδ8 hc hcδ (Or.inl rfl) Hl Ll hal hHl hLl)
    have hB := (hn δ cc (-1) hδ hδ8 hc hcδ (Or.inr rfl) Hr Lr har hHr hLr)
    rw [if_pos rfl] at hA
    rw [if_neg (by norm_num)] at hB
    have hinv : ev ((s⁻¹ : Rˣ) : R) = 1 := by
      have e := map_mul ev (s : R) ((s⁻¹ : Rˣ) : R)
      rwa [Units.mul_inv, map_one, hΨ.map_s, one_mul, eq_comm] at e
    have hev : ev (w : R) = ((x.horocycleLength ⟨(χ q).symm 0, hv⟩ : ℝ) : ℂ) := hΨ.map_u _
    have hsum := congrArg Ψ h1
    rw [map_add, hΨ.map_smul, hΨ.map_smul, hΨ.map_smul, hev, hΨ.map_s, hinv, one_mul, one_mul,
      h.value_edgePair R s u hS hside hl hL hΨ, hh hv] at hsum
    obtain ⟨eA, eB⟩ := eq_of_norm_of_add hA hB (by rw [← hsum]; push_cast; ring)
    have hwinv : ev ((w⁻¹ : Rˣ) : R) =
        (((x.horocycleLength ⟨(χ q).symm 0, hv⟩ : ℝ) : ℂ))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hev, ← map_mul, Units.inv_mul, map_one]
    rw [hΨ.map_smul, map_sub, eA, eB, hwinv, hh hv]
    simp only [y]
    push_cast
    ring
  · have hne : ¬ ∃ m, (cornerSucc T)^[m] p = q := fun ⟨m, hm⟩ => hex
      ⟨Function.minimalPeriod (cornerSucc T) p * m - m, by
        rw [← hm, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left m (hper p))]
        exact ((Function.isPeriodicPt_minimalPeriod (cornerSucc T) p).mul_const m)⟩
    refine ⟨L', 0, hL'1, ?_, fun x ev Ψ _ => by simp [generalizedAngle, hex, hne]⟩
    rw [smul_zero, sub_eq_zero]
    refine congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) ?_
    refine IsHeights.mk_eq_of_end_order hk hd hG hG' (fun j j' t ht t' ht' e hjt hlt => ?_)
      (hL.trans (edgePairSet_eq ..)) (L' := L') rfl
    obtain ⟨b₁, rfl, hb₁⟩ := exists_level_of_end ht
    obtain ⟨b₂, rfl, hb₂⟩ := exists_level_of_end ht'
    rw [hb₁ (levels a a' c c' j), hb₂ (levels a a' c c' j')] at hlt
    rw [hb₁ (swapLevels (levels a a' c c') j), hb₂ (swapLevels (levels a a' c c') j')]
    have hjb : (j, b₁) ≠ (j', b₂) := fun e' => hjt (by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e'
      rfl)
    by_cases hp : b₁ = true ∨ b₂ = true
    · have h' := hl.lt_iff hjb (by linarith) hp
      rcases le_abs.1 (hl.one_le hjb).2 with h'' | h'' <;> linarith
    · obtain ⟨hb0, hb0'⟩ := not_or.1 hp
      simp only [Bool.not_eq_true] at hb0 hb0'
      subst hb0 hb0'
      refine absurd e ?_
      simp only [Bool.false_eq_true, if_false, edgeCurve_zero]
      have hjj : j = 0 ∧ j' = 1 ∨ j = 1 ∧ j' = 0 := by
        have : j ≠ j' := fun e' => hjb (by rw [e'])
        revert this
        fin_cases j <;> fin_cases j' <;> simp
      have key := disjoint_left.1 (h.discs.disjoint p q hne)
        (mem_image_of_mem _ (mem_ball_self (one_pos (α := ℝ))) : (χ p).symm 0 ∈ _)
      rcases hjj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun e => key ⟨0, mem_ball_self one_pos, e.symm⟩
      · exact fun e => key ⟨0, mem_ball_self one_pos, e⟩

omit [Finite E] in
/-- Two edges stacked are two edges with the levels of the stack. -/
theorem IsEdgeModel.mk_stack_eq (h : IsEdgeModel o T χ ξ) {p q : Fin n × Fin 3}
    (hside : T.side p.1 p.2 ≠ T.side q.1 q.2)
    {L L' P : Link (range (Subtype.val : U → Sbar))ᶜ}
    (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (edgeCurve T χ p) (levelBand 0 1)))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (edgeCurve T χ q) (levelBand 0 1)))
    (hP : P.1 = edgePairSet T χ p q 3 4 1 2) :
    LinkClass.mk (L.stack L') = LinkClass.mk P := by
  have hk := h.isArcSystem_edgeCurve ![p, q]
  have hd := IsEdgeModel.hasDisjointInteriors (T := T) (χ := χ) (p := ![p, q]) hside
  have hG := isHeights_of_levels hk hd one_le_levels_stack
  have hone : ∀ j, IsHeights (fun _ : Fin 1 => edgeCurve T χ (![p, q] j))
      fun _ => levelBand 0 1 := fun j =>
    isHeights_of_levels (lev := fun _ b => cond b 1 0) (h.isArcSystem_edgeCurve fun _ => ![p, q] j)
      (fun i i' t ht t' ht' e => ⟨Subsingleton.elim _ _, (hd j j t ht t' ht' e).2⟩)
      fun {i i' b b'} hne => by
        have hb : b ≠ b' := fun e => hne (Prod.ext (Subsingleton.elim _ _) e)
        cases b <;> cases b' <;> simp at hb ⊢
  obtain ⟨H, hH, hset, hord⟩ := exists_pair_of_stack (L := ![L, L']) hone
    (fun j => by fin_cases j <;> [exact hL; exact hL']) 0
  refine IsHeights.mk_eq_of_end_order hk hd hH hG (fun j j' t ht t' ht' e hne hlt => ?_)
    (by simpa using hset) (hP.trans (edgePairSet_eq ..))
  have htI := mem_Icc_of_end ht
  have htI' := mem_Icc_of_end ht'
  have hle := (hH.le_of_mem j htI (right_mem_Icc.2 (by norm_num))).1
  have hle' := (hH.le_of_mem j' htI' (right_mem_Icc.2 (by norm_num))).1
  fin_cases j <;> fin_cases j' <;> simp only [Fin.zero_eta, Fin.mk_one] at *
  · rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact absurd rfl hne
    · norm_num [levels, levelBand_start, levelBand_end]
    · have := (hord 0 1).2 0 1 (-1) (by norm_num [levelBand_start, levelBand_end])
      linarith
    · exact absurd rfl hne
  · have := (hord t t').1
    simp only [sub_zero] at this
    linarith
  · rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      norm_num [levels, levelBand_start, levelBand_end]
  · rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact absurd rfl hne
    · norm_num [levels, levelBand_start, levelBand_end]
    · have := (hord 0 1).2 1 1 (-1) (by norm_num [levelBand_start, levelBand_end])
      linarith
    · exact absurd rfl hne

/-- **The bracket of two edges.**  The stacks of two different edges in the two orders differ by
`s - s⁻¹` times an element whose value at `s = 1` is sixteen times Mondello's bracket of the two
lambda lengths. -/
theorem IsEdgeModel.exists_stack_sub_stack {E : Type*} [Fintype E] [DecidableEq E]
    {T : Surface.IdealTriangulation U (Fin n) E} (h : IsEdgeModel o T χ ξ)
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g k) {p q : Fin n × Fin 3}
    (hside : T.side p.1 p.2 ≠ T.side q.1 q.2)
    {L L' : Link (range (Subtype.val : U → Sbar))ᶜ}
    (hL : L.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (edgeCurve T χ p) (levelBand 0 1)))
    (hL' : L'.1 = bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun _ : Fin 1 => heightBand (edgeCurve T χ q) (levelBand 0 1))) :
    ∃ z : SkeinModule o R s u,
      SkeinModule.mk o R s u (L.stack L') - SkeinModule.mk o R s u (L'.stack L) =
        ((s : R) - ((s⁻¹ : Rˣ) : R)) • z ∧
      ∀ x ev (Ψ : SkeinModule o R s u →+ ℂ), IsEdgeValue R s u x ev Ψ → Ψ z = 16 *
        mondelloBracket T (fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2))
          (fun w => (w (T.side p.1 p.2) : ℂ)) (fun w => (w (T.side q.1 q.2) : ℂ)) := by
  classical
  obtain ⟨hp, hp'⟩ := h.side_otherEnd p
  obtain ⟨hq, hq'⟩ := h.side_otherEnd q
  set p' := otherEnd T p with hp0
  set q' := otherEnd T q with hq0
  have hG := isHeights_of_levels (h.isArcSystem_edgeCurve ![p, q])
    (IsEdgeModel.hasDisjointInteriors (T := T) (χ := χ) (p := ![p, q]) hside) one_le_levels_stack
  obtain ⟨P, hP⟩ : ∃ P : Link (range (Subtype.val : U → Sbar))ᶜ,
      P.1 = edgePairSet T χ p q 3 4 1 2 :=
    ⟨linkOf (hG.isLinkParam (h.isArcSystem_edgeCurve ![p, q])), (edgePairSet_eq ..).symm⟩
  -- the four exchanges
  have hl : ∀ a a' c c' : ℝ, c + 1 ≤ a → (a' + 1 ≤ c ∨ a + 1 ≤ a') → (c' + 1 ≤ c ∨ a + 1 ≤ c') →
      1 ≤ |a' - c'| → IsSwapLevels (levels a a' c c') := fun a a' c c' h1 h2 h3 h4 =>
    ⟨h1, fun j => by fin_cases j <;> assumption, h4⟩
  obtain ⟨P₁, z₁, hP₁, e₁, v₁⟩ := h.exists_step R s u hS (p := p) (q := q') (hq'.symm ▸ hside)
    (hl 3 4 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (hP.trans (h.edgePairSet_right p q 3 4 1 2).symm)
  rw [h.edgePairSet_right p q 2 4 1 3] at hP₁
  obtain ⟨P₂, z₂, hP₂, e₂, v₂⟩ := h.exists_step R s u hS hside
    (hl 2 4 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hP₁
  obtain ⟨P₃, z₃, hP₃, e₃, v₃⟩ := h.exists_step R s u hS (p := p') (q := q')
    (by rwa [hp', hq'])
    (hl 4 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (hP₂.trans ((h.edgePairSet_left p q' 1 4 3 2).trans (h.edgePairSet_right p q 1 4 2 3)).symm)
  rw [(h.edgePairSet_left p q' 1 3 4 2).trans (h.edgePairSet_right p q 1 3 2 4)] at hP₃
  obtain ⟨P₄, z₄, hP₄, e₄, v₄⟩ := h.exists_step R s u hS (p := p') (q := q) (hp'.symm ▸ hside)
    (hl 3 1 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (hP₃.trans (h.edgePairSet_left p q 1 3 2 4).symm)
  rw [h.edgePairSet_left p q 1 2 3 4] at hP₄
  have hst : SkeinModule.mk o R s u (L.stack L') = SkeinModule.mk o R s u P :=
    congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) (h.mk_stack_eq hside hL hL' hP)
  have hst' : SkeinModule.mk o R s u (L'.stack L) = SkeinModule.mk o R s u P₄ :=
    congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1))
      (h.mk_stack_eq hside.symm hL' hL (hP₄.trans (union_comm _ _)))
  refine ⟨z₁ + z₂ + z₃ + z₄, ?_, fun x ev Ψ hΨ => ?_⟩
  · rw [hst, hst', smul_add, smul_add, smul_add, ← e₁, ← e₂, ← e₃, ← e₄]
    abel
  set y := fun i => Real.exp (DecoratedSpace.signedLength x (T.edgeSet i) / 2) with hy
  rw [map_add, map_add, map_add, v₁ x ev Ψ hΨ, v₂ x ev Ψ hΨ, v₃ x ev Ψ hΨ, v₄ x ev Ψ hΨ,
    mondelloBracket_coordinate, hp', hq']
  -- every edge has two corners
  have hpair : ∀ (r : Fin n × Fin 3) (f : Fin n × Fin 3 → ℝ),
      (∑ c, if T.side c.1 c.2 = T.side r.1 r.2 then f c else 0) = f r + f (otherEnd T r) := by
    intro r f
    obtain ⟨hr, hr'⟩ := h.side_otherEnd r
    rw [← Finset.sum_filter, show Finset.univ.filter (fun c : Fin n × Fin 3 =>
      T.side c.1 c.2 = T.side r.1 r.2) = {r, otherEnd T r} from ?_, Finset.sum_pair hr.symm]
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨h.eq_or_eq_otherEnd, by rintro (rfl | rfl); exacts [rfl, hr']⟩
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, hpair, ← hp0, ← hq0, y]
  push_cast
  ring

end Skein.RogerYang.Poisson
