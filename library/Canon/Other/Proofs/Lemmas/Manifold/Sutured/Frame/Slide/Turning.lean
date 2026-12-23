import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.ChordTree
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.NotSeen
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TurnEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TurnWitness
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Witness
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.WitnessOutside

/-!
# A core without witnesses has a negative gap

Below the first turn of the levels of a crossed core each piece is negative, or is seen against the
sign of the turn. In the second case the segment above it, a path in the piece and what lies beyond
the crossing that is seen are a two sided set. It is in one inner strip and gives a planar witness,
or it is outside all of them and gives a witness from before the slides, or the square bridges and
its edge has one sign.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_forall_isPocket_of_bad`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- A point of the discs off the sheet and the cores has points above the edge in its piece. -/
private theorem exists_pos_height_mem [IsManifold (𝓡 3) ∞ N] (F : Frame O P) {φ : N → ℂ}
    (hφ : Continuous φ) {w : N} (hw : w ∈ discSet P F.core F.disc \ φ ⁻¹' {1})
    (hk : ∀ i, F.core i w ≠ 0) :
    ∃ w' ∈ connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) w, 0 < P.height w' := by
  rcases hw.1.1.1.lt_or_eq with hpos | h0
  · exact ⟨w, mem_connectedComponentIn hw, hpos⟩
  set D := connectedComponentIn (discSet P F.core F.disc) w
  have hD : D ∈ F.discs := mem_image_of_mem _ hw.1
  have hwD : w ∈ D := mem_connectedComponentIn hw.1
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  obtain ⟨W, -, hwW, hWU, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space hd) (F.transverse_edge w hw.1 h0.symm)
    ((F.eventually_mem_iff hD hwD).and (hφ.continuousAt.eventually_ne hw.2))
  have hdw : (F.disc w).im = 0 := by simp [show F.disc w = 1 from hw.1.2]
  obtain ⟨hU, hUcl⟩ := hbox _ ((convex_Ici (0 : ℝ)).prod (convex_singleton (0 : ℝ)))
  obtain ⟨-, hcl⟩ := hbox _ ((convex_Ioi (0 : ℝ)).prod (convex_singleton (0 : ℝ)))
  obtain ⟨w', hw'W, hw'⟩ := Set.Nonempty.of_closure ⟨w, hcl w hwW (by
    simp [closure_prod_eq, ← h0, hdw])⟩
  refine ⟨w', hU.subset_connectedComponentIn (x := w) (F := discSet P F.core F.disc \ φ ⁻¹' {1})
    ⟨hwW, h0.le, hdw⟩ (fun y hy => ⟨?_, (hWU hy.1).2⟩)
    ⟨hw'W, show (0 : ℝ) ≤ P.height w' from le_of_lt hw'.1, hw'.2⟩, hw'.1⟩
  exact F.subset_discSet hD ((hWU hy.1).1.2
    ⟨hy.2.1, fun i hi => absurd hi (hk i), hy.2.2⟩)

namespace Frame.Slides

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]
variable {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m n x₀ hi : ℝ}
  {s : ℝ → ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- There is a first turn below the top. -/
private theorem exists_isFirstTurn (hs : ∀ p ∈ slideBox (S.len b), p.1.re ≤ 1 → p.2 ∈ S.levels b →
      0 < s p.2 * deriv (fun x => (φ (S.chart b (p.1, x))).im) p.2) :
    ∃ x₀ hi, S.IsFirstTurn b s x₀ hi := by
  classical
  have htop := S.top_mem_Ioo b
  have he := S.isSlideChart b
  have hne : ∀ l ∈ S.levels b, s l ≠ 0 := fun l hl h0 => by
    obtain ⟨h1, h2⟩ := S.level_mem_Ioc hl
    have := hs ((0 : ℂ), l)
      ⟨by simpa using (zero_le_one (α := ℝ)).trans he.toIsSlideBox.one_le, by simp,
        abs_le.2 ⟨by linarith, by linarith [htop.2]⟩⟩ (by simp) hl
    simp [h0] at this
  set T := (S.levels b).filter fun l => ∀ k ∈ S.levels b, l ≤ k → 0 < s k * s (S.top b)
  have htopT : S.top b ∈ T := Finset.mem_filter.2 ⟨he.top_mem.1, fun k hk hle => by
    rw [le_antisymm (S.level_mem_Ioc hk).2 hle]
    exact mul_self_pos.2 (hne _ he.top_mem.1)⟩
  obtain ⟨hi, hhi, hmin⟩ := T.exists_min_image id ⟨_, htopT⟩
  obtain ⟨hil, hiT⟩ := Finset.mem_filter.1 hhi
  have hsame : ∀ l ∈ S.levels b, hi ≤ l → 0 < s l * s hi := fun l hl hle => by
    nlinarith [mul_pos (hiT l hl hle) (hiT hi hil le_rfl), mul_self_nonneg (s (S.top b))]
  have hturn : ∀ l ∈ S.levels b, l < hi → (∀ k ∈ S.levels b, k < hi → k ≤ l) →
      s l * s hi < 0 := fun l hl hlt hmax => by
    refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (mul_ne_zero (hne l hl) (hne hi hil))
    refine (hlt.trans_le (hmin l (Finset.mem_filter.2 ⟨hl, fun k hk hle => ?_⟩))).false
    rcases le_or_gt hi k with h | h
    · exact hiT k hk h
    · rw [le_antisymm (hmax k hk h) hle]
      nlinarith [mul_pos hpos (hiT hi hil le_rfl), mul_self_nonneg (s hi)]
  obtain ⟨lo, hlo, hlomax⟩ := (insert 0 ((S.levels b).filter (· < hi))).exists_max_image id
    (Finset.insert_nonempty _ _)
  have hlo' : 0 ≤ lo ∧ lo < hi := by
    refine ⟨hlomax 0 (Finset.mem_insert_self _ _), ?_⟩
    rcases Finset.mem_insert.1 hlo with rfl | hlo
    · exact (S.level_mem_Ioc hil).1
    · exact (Finset.mem_filter.1 hlo).2
  refine ⟨(lo + hi) / 2, hi, hil, by linarith [hlo'.1, hlo'.2], by linarith [hlo'.2],
    fun l hl h => ?_, hsame, hturn⟩
  have : l ≤ lo := hlomax l (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hl, h.2⟩))
  linarith [h.1, hlo'.2]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Above a point below the top is a point in the gap just below the top. -/
private theorem exists_mem_top_gap {y : ℝ} (hy : y < S.top b) :
    ∃ x ∈ Ioo y (S.top b), ∀ l ∈ S.levels b, l < S.top b → l < x := by
  classical
  obtain ⟨M, hM, hmax⟩ := (insert y ((S.levels b).filter (· < S.top b))).exists_max_image id
    (Finset.insert_nonempty _ _)
  have hyM : y ≤ M := hmax y (Finset.mem_insert_self _ _)
  have hMt : M < S.top b := by
    rcases Finset.mem_insert.1 hM with rfl | hM
    · exact hy
    · exact (Finset.mem_filter.1 hM).2
  refine ⟨(M + S.top b) / 2, ⟨by linarith, by linarith⟩, fun l hl hlt => ?_⟩
  have : l ≤ M := hmax l (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hl, hlt⟩))
  linarith

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A set off the sheet that meets the strip beyond a copy is connected there to a core. -/
private theorem exists_core_of_beyond {k : ℝ} (hk : k ∈ S.slopes b) {T : Set N} {c : N}
    (hT : ∀ W : Set N, IsPreconnected W → c ∈ W → W ⊆ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} →
      W ⊆ T)
    {q : ℝ × ℝ} (hq : q ∈ slidStrip (S.shape b) k)
    (ha : S.arc b (slidRay (S.shift b) k q).1.re < q.2) (hc : S.point b k q = c) :
    ∃ i, (T ∩ {y | F₂.core i y = 0}).Nonempty := by
  obtain ⟨W, hW, hWs, -, hWa, y, hyW, j, -, hy⟩ := h.exists_preconnected_beyond hk
  exact ⟨j, y, hT W hW (hc ▸ hWa (mem_image_of_mem _ ⟨hq, ha⟩))
    (fun z hz => ⟨F₂.subset_discSet (h.disc_mem_discs hk) (hWs hz).1, (hWs hz).2⟩) hyW, hy⟩

variable [SigmaCompactSpace N]

omit [SigmaCompactSpace N] in
/-- A witness of a segment and what hangs on it in one strip below the copy is planar. -/
private theorem hasPlanarWitness_of_segment (hret : S.NoReturn) (hφ : P.IsSheet φ)
    (hplanar : ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hn : n ∈ S.slopes b) {y : ℝ} (hy : 0 ≤ y) (hyt : y < S.top b) {C V : Set N}
    (hV : P.IsTwoSided φ' (S.screenArc F₂ φ' b n) V)
    (hVeq : V = (fun x => S.point b n (5 / 2, x)) '' Icc y (S.top b) ∪ C)
    (hC : C ⊆ S.point b n '' {q ∈ slidStrip (S.shape b) n |
      q.2 ≤ S.arc b (slidRay (S.shift b) n q).1.re}) : S.HasPlanarWitness b := by
  obtain ⟨x, ⟨hyx, hxt⟩, hlev⟩ := exists_mem_top_gap hyt
  refine h.hasPlanarWitness_of_strip hret hφ hplanar hn hV ?_ ⟨hy.trans hyx.le, hxt⟩ hlev ?_
  · rw [hVeq]
    refine union_subset (image_subset_iff.2 fun x hx => ?_) hC
    exact mem_image_of_mem _ ⟨S.mem_slidStrip ⟨hy.trans hx.1,
      by linarith [hx.2, (S.top_mem_Ioo b).2]⟩,
      by rw [(S.re_slidRay_of_two_le hn (by norm_num) x).2]; exact hx.2⟩
  · rw [hVeq]
    exact .inl (mem_image_of_mem _ ⟨hyx.le, hxt.le⟩)

variable [SimplyConnectedSpace N]

/-- A piece that is not seen against some sign and reaches no core has pockets at its points above
the edge. -/
private theorem exists_isPocket_of_not_seen (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ')
    (hE : IsConnected P.edge) (hchild : ∀ Q, P.IsChild φ' Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    {z : N} (hz : z ∈ discSet P F₂.core F₂.disc ∩ P.openCut φ') {τ : ℝ}
    (hfree : ∀ i, Disjoint (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) z)
      {y | F₂.core i y = 0})
    (hseen : ¬ P.IsSeenAgainst φ'
      (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) z) τ) :
    ∃ s σ R, F₂.IsPocket φ' z s σ R :=
  Frame.IsTransversal.exists_pocket h.isSheet h.isTransversal hN hm hE hchild hz
    (fun i => (hfree i).mono_left ((F₂.isPreconnected_openPiece φ' z).subset_connectedComponentIn
      (F := discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (Frame.mem_openPiece hz) fun _ hy => ⟨(F₂.openPiece_subset φ' z hy).1,
        Piece.ne_one_of_mem_openCut (F₂.openPiece_subset φ' z hy).2⟩))
    (h.isTransversal.eventually_cutSign_ne_zero h.isSheet hseen).frequently

/-- A piece that reaches neither a core nor a segment is seen against each sign, if no pocket is
off the lines. -/
private theorem isSeenAgainst_of_lit (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ')
    (hE : IsConnected P.edge) (hchild : ∀ Q, P.IsChild φ' Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hlit : ∀ z, (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ' z) →
      ∀ (s τ : ℝ) (R : Set N), ¬ F₂.IsPocket φ' z s τ R)
    {w : N} (hw : w ∈ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) {X : Set N}
    (hwX : connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) w ⊆ X)
    (hX : ∀ i, Disjoint X {y | F₂.core i y = 0})
    (hXseg : ∀ c, ∀ k ∈ S.slopes c, ∀ y ∈ Icc (0 : ℝ) 1, S.point c k (5 / 2, y) ∉ X) (τ : ℝ) :
    P.IsSeenAgainst φ'
      (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) w) τ := by
  by_contra hseen
  obtain ⟨w', hw', hpos⟩ := exists_pos_height_mem F₂ h.isSheet.contMDiff.continuous hw
    fun i hi => (hX i).le_bot ⟨hwX (mem_connectedComponentIn hw), hi⟩
  have hw's := connectedComponentIn_subset _ _ hw'
  have hz : w' ∈ discSet P F₂.core F₂.disc ∩ P.openCut φ' :=
    ⟨hw's.1, Piece.mem_openCut hpos hw's.2⟩
  rw [connectedComponentIn_eq hw'] at hseen hwX
  obtain ⟨s', σ', R, hR⟩ :=
    h.exists_isPocket_of_not_seen hN hm hE hchild hz (fun i => (hX i).mono_left hwX) hseen
  refine hlit w' (fun c k hk x hx _ hmem => hXseg c k hk x
    ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo c).2]⟩ (hwX ?_)) s' σ' R hR
  exact (F₂.isPreconnected_openPiece φ' w').subset_connectedComponentIn
    (F := discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) (Frame.mem_openPiece hz)
    (fun y hy => ⟨(F₂.openPiece_subset φ' w' hy).1,
      Piece.ne_one_of_mem_openCut (F₂.openPiece_subset φ' w' hy).2⟩) hmem

omit [SimplyConnectedSpace N]

variable (hφ : P.IsSheet φ)
  (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
    (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
  (hret : S.NoReturn)
  (hs : ∀ p ∈ slideBox (S.len b), p.1.re ≤ 1 → p.2 ∈ S.levels b →
    0 < s p.2 * deriv (fun x => (φ (S.chart b (p.1, x))).im) p.2)
include hφ hplanar hret hs

omit [SigmaCompactSpace N] in
/-- Without a planar witness the feet below the first turn have the sign of the turn. -/
private theorem mul_sign_foot_pos (ht : S.IsFirstTurn b s x₀ hi) (hno : ¬ S.HasPlanarWitness b)
    (hall : ∀ l ∈ S.levels b, hi ≤ l) {k : ℝ} (hk : k ∈ S.slopes b) :
    0 < s hi * P.sign (S.point b k (5 / 2, 0)) := by
  by_contra hle
  have hst : ((5 / 2 : ℝ), (0 : ℝ)) ∈ slidStrip (S.shape b) k :=
    S.mem_slidStrip ⟨le_rfl, zero_le_one⟩
  obtain ⟨hi0, hitop⟩ := S.level_mem_Ioc ht.mem
  have hV := h.isTwoSided_segment_union hs hplanar ht hk le_rfl hi0
    (fun l hl hlt => absurd (hall l hl) hlt.not_ge) (isCompact_singleton) isPreconnected_singleton
    (mem_singleton (S.point b k (5 / 2, 0))) (V₁ := ∅) (.inl ⟨fun z hz h1 => ?_, rfl,
      S.point b k (5 / 2, 0), rfl, (S.height_point_nonneg hk hst).2.2 rfl, not_lt.1 hle⟩)
  · refine hno (h.hasPlanarWitness_of_segment hret hφ (hplanar b) hk le_rfl (hi0.trans_le hitop) hV
      (union_assoc _ _ _) (union_subset (singleton_subset_iff.2 (mem_image_of_mem _ ⟨hst, ?_⟩))
        (empty_subset _)))
    rw [(S.re_slidRay_of_two_le hk (by norm_num) 0).2]
    exact (S.top_mem_Ioo b).1.le
  · rw [mem_singleton_iff.1 hz] at h1
    exact (S.level_mem_Ioc ((S.mem_levels_of_two_le hk hst (by norm_num)).1
      (h.eq_one_of_eq_one (h.point_mem hk hst) h1))).1.false

/-- A two sided set that continues the segment in one inner strip or outside all of them is a
witness, unless the square bridges, and then the edge has the sign of the turn. -/
private theorem false_of_joined (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b)
    (hn : n ∈ S.slopes b)
    (harcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty)
    (hbad : ¬ S.HasPlanarWitness b ∧ ∀ m ∈ S.slopes b, (S.topArc b m ∩ P.edge).Nonempty →
      ¬ S.HasWitness φ (S.belowTop b m ∪ S.topArc b m) (S.topArc b m) b m)
    (hbelow : ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      ((S.levelArc F₂ φ' b m l ∩ P.edge) \ S.boxes).Nonempty →
      ((connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
        (S.point b m (5 / 2, 0)) ∩ P.sutures) \ S.boxes).Nonempty)
    (hbridge : ∀ m ∈ S.slopes b, S.screenArc F₂ φ' b m ∩ P.edge ⊆ S.boxes →
      S.farSide F₂ φ' b m ∩ P.sutures ⊆ S.boxes)
    {y : ℝ} (hy : 0 ≤ y) (hyhi : y < hi) {L V' V : Set N}
    (hV : P.IsTwoSided φ' (S.screenArc F₂ φ' b n) V)
    (hVeq : V = (fun x => S.point b n (5 / 2, x)) '' Icc y (S.top b) ∪ V')
    (hVsub : V' ⊆ insert (S.point b n (5 / 2, y)) L) (hL : IsPreconnected L)
    (hpL : S.point b n (5 / 2, y) ∈ closure L)
    (hLd : L ⊆ discSet P F₂.core F₂.disc \ S.screenArc F₂ φ' b n)
    (hLseg : Disjoint L (S.segments b))
    (hLbeyond : ∀ k ∈ S.slopes b, ∀ q ∈ slidStrip (S.shape b) k, S.point b k q ∈ L →
      q.2 ≤ S.arc b (slidRay (S.shift b) k q).1.re)
    {u : N} (huL : u ∈ L) (hu0 : P.height u = 0) (hu : s hi * P.sign u ≤ 0)
    (hupper : ∀ k ∈ S.slopes b, ∀ l ∈ S.levels b, l < hi →
      u ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b k l)
        (S.point b m (5 / 2, x₀))) : False := by
  have htop := S.top_mem_Ioo b
  have hyt : y < S.top b := hyhi.trans_le (S.level_mem_Ioc ht.mem).2
  have hst : ((5 / 2 : ℝ), y) ∈ slidStrip (S.shape b) n :=
    S.mem_slidStrip ⟨hy, by linarith [htop.2]⟩
  have hstle : y ≤ S.arc b (slidRay (S.shift b) n (5 / 2, y)).1.re := by
    rw [(S.re_slidRay_of_two_le hn (by norm_num) y).2]
    exact hyt.le
  rcases h.subset_innerStrip_or_disjoint hL (fun z hz => (hLd hz).1) hLseg hLbeyond with
    ⟨k, hk, hLk⟩ | hout
  · -- all in one inner strip
    obtain ⟨q, ⟨hq, -⟩, hqe⟩ :=
      ((S.isClosed_innerStrip hk).closure_subset_iff.2 hLk) hpL
    obtain ⟨-, rfl, -⟩ := eq_of_point_eq hk hq hn hst hqe
    refine hbad.1 (h.hasPlanarWitness_of_segment hret hφ (hplanar b) hk hy hyt hV hVeq
      fun z hz => ?_)
    rcases hVsub hz with rfl | hzL
    · exact mem_image_of_mem _ ⟨hst, hstle⟩
    · obtain ⟨q', ⟨hq', -⟩, rfl⟩ := hLk hzL
      exact mem_image_of_mem _ ⟨hq', hLbeyond k hk q' hq' hzL⟩
  -- outside the inner strips, on the far side
  set p := S.point b n (5 / 2, y)
  have hfar : ∀ x ∈ Ico 0 (S.top b), S.point b n (5 / 2, x) ∈ S.farSide F₂ φ' b n :=
    fun x hx => (h.point_notMem_screen hret hn (S.mem_slidStrip ⟨hx.1, by linarith [hx.2, htop.2]⟩)
      (by rw [(S.re_slidRay_of_two_le hn (by norm_num) x).2]; exact hx.2)).2
  have hpfar := hfar y ⟨hy, hyt⟩
  have hLfar : insert p L ⊆ S.farSide F₂ φ' b n := by
    rw [show S.farSide F₂ φ' b n = connectedComponentIn (discSet P F₂.core F₂.disc \
      S.screenArc F₂ φ' b n) p from connectedComponentIn_eq hpfar]
    exact (hL.subset_closure (subset_insert p L) (insert_subset hpL subset_closure)
      ).subset_connectedComponentIn (mem_insert p L)
        (insert_subset (connectedComponentIn_subset _ _ hpfar) hLd)
  by_cases hscreen : S.screenArc F₂ φ' b n ∩ P.edge ⊆ S.boxes
  · exact hu.not_gt (h.sign_pos_of_bridge hplanar hret hs ht hm hn hscreen hbelow hbridge
      (fun hall k hk => h.mul_sign_foot_pos hφ hplanar hret hs ht hbad.1 hall hk) hu0
      (hLfar (mem_insert_of_mem p huL)) (fun k hk huk => (hout k hk).le_bot ⟨huL, huk⟩) hupper)
  obtain ⟨e, he, heb⟩ := not_subset.1 hscreen
  refine hbad.2 n hn ⟨e, h.mem_topArc_of_mem_screenArc hret hn he.1
    fun c k hk q hq hqe => absurd (mem_iUnion.2 ⟨c, hqe ▸ mem_image_of_mem _
      ((S.isSlideChart c).slidRay_mem hk hq).1⟩) heb, he.2⟩ ?_
  obtain ⟨x, ⟨hyx, hxt⟩, hlev⟩ := exists_mem_top_gap hyt
  refine h.hasWitness_of_outside hret hφ hplanar harcs hn hV (fun z hz => ?_)
    (fun c k hk q hq hz => ?_) ⟨hy.trans hyx.le, hxt⟩ hlev ?_
  · rw [hVeq] at hz
    rcases hz with ⟨x, hx, rfl⟩ | hz
    · rcases hx.2.lt_or_eq with hlt | rfl
      · exact .inl (hfar x ⟨hy.trans hx.1, hlt⟩)
      · exact .inr (h.topArc_mem_screenArc hn (S.top_mem_slidStrip hn).1
          (S.top_mem_slidStrip hn).2)
    · exact .inl (hLfar (hVsub hz))
  · rw [hVeq] at hz
    have hseg : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → S.point c k q = S.point b n (5 / 2, x) → 2 ≤ q.1 :=
      fun hx he' => by
        rw [(eq_of_point_eq hk hq hn (S.mem_slidStrip hx) he').2.2]
        norm_num
    rcases hz with ⟨x, hx, he'⟩ | hz
    · exact hseg ⟨hy.trans hx.1, by linarith [hx.2, htop.2]⟩ he'.symm
    rcases hVsub hz with he' | hzL
    · exact hseg hst.2 he'
    obtain rfl : c = b := h.eq_of_mem_disc hn hk hq
      (h.farSide_subset hn (hLfar (mem_insert_of_mem p hzL)))
    by_contra! hlt
    exact (hout k hk).le_bot ⟨hzL, q, ⟨hq, by linarith⟩, rfl⟩
  · rw [hVeq]
    exact .inl (mem_image_of_mem _ ⟨hyx.le, hxt.le⟩)

omit [SigmaCompactSpace N] hφ in
/-- The piece of the gap stays below the copies of the top arcs. -/
private theorem le_arc_of_mem_piece (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b) {k : ℝ}
    (hk : k ∈ S.slopes b) {q : ℝ × ℝ} (hq : q ∈ slidStrip (S.shape b) k)
    (hqC : S.point b k q ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀))) :
    q.2 ≤ S.arc b (slidRay (S.shift b) k q).1.re := not_lt.1 fun hlt => by
  obtain ⟨i, hi'⟩ := h.exists_core_of_beyond hk
    (fun W hW hqW hWs => (hW.subset_connectedComponentIn hqW hWs).trans
      (connectedComponentIn_eq hqC).ge) hq hlt rfl
  exact (h.piece_core_free hplanar hret hs ht hm i).le_bot hi'.choose_spec

omit [SigmaCompactSpace N] hφ hplanar hret hs in
/-- The piece of the gap reaches a crossing from the side of the sign of the turn, if beyond it no
segment is reached and the other sign is seen. -/
private theorem eventually_pos_of_free_side (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b)
    {a x : N} (haC : a ∈ closure (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀)))) (ha1 : φ' a = 1)
    (haX : a ∈ closure (connectedComponentIn (discSet P F₂.core F₂.disc \
      connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a) x))
    (hXneg : ∀ᶠ y in 𝓝 a, y ∈ connectedComponentIn (discSet P F₂.core F₂.disc \
      connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a) x → s hi * (φ' y).im < 0)
    (hXseg : ∀ c, ∀ k ∈ S.slopes c, ∀ y ∈ Icc (0 : ℝ) 1, S.point c k (5 / 2, y) ∉
      connectedComponentIn (discSet P F₂.core F₂.disc \
        connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a) x) :
    ∀ᶠ w in 𝓝 a, w ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀)) → 0 < s hi * (φ' w).im := by
  set z := S.point b m (5 / 2, x₀)
  set C := connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) z
  have hCs : C ⊆ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  set A := connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a
  set X := connectedComponentIn (discSet P F₂.core F₂.disc \ A) x
  have hXs : X ⊆ discSet P F₂.core F₂.disc \ A := connectedComponentIn_subset _ _
  have had : a ∈ discSet P F₂.core F₂.disc :=
    F₂.isCompact_discSet.isClosed.closure_subset_iff.2 (fun w hw => (hCs hw).1) haC
  have hCmax : ∀ {c : N}, c ∈ C → ∀ W : Set N, IsPreconnected W → c ∈ W →
      W ⊆ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} → W ⊆ C := fun {c} hc W hW hcW hWs =>
    (hW.subset_connectedComponentIn hcW hWs).trans (connectedComponentIn_eq hc).ge
  have hCX : Disjoint C X := disjoint_left.2 fun w hwC hwX => hXseg b m hm x₀ ht.mem_Icc <| by
    change z ∈ X
    rw [show X = _ from connectedComponentIn_eq hwX]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (F := discSet P F₂.core F₂.disc \ A) hwC
      (fun v hv => ⟨(hCs hv).1, fun hvA => (hCs hv).2 (connectedComponentIn_subset _ _ hvA).2⟩)
      (mem_connectedComponentIn
        (connectedComponentIn_nonempty_iff.1 (show C.Nonempty from ⟨w, hwC⟩)))
  have hD : connectedComponentIn (discSet P F₂.core F₂.disc) a ∈ F₂.discs :=
    mem_image_of_mem _ had
  have hshi : s hi ≠ 0 := fun h0 => by
    have := ht.climb hi ht.mem le_rfl
    simp [h0] at this
  have hin := fun w (hw : w ∈ connectedComponentIn (discSet P F₂.core F₂.disc) a) =>
    F₂.subset_discSet hD hw
  obtain ⟨T, hT, hTsub, hTev, -⟩ := F₂.exists_preconnected_side h.isSheet hD
    h.isTransversal.off_cores (fun w hw => h.isTransversal.transverse w (hin w hw))
    (fun w hw => h.isTransversal.transverse_edge w (hin w hw)) (mem_connectedComponentIn had)
    ha1 (neg_ne_zero.2 hshi)
  have hre : ∀ᶠ w in 𝓝 a, 0 < (φ' w).re :=
    (Complex.continuous_re.comp h.isSheet.contMDiff.continuous).continuousAt.eventually_const_lt
      (by simp [ha1])
  have hmem := F₂.eventually_mem_of_mem_discs hD (mem_connectedComponentIn had)
  filter_upwards [hre, hmem, hTev] with w hw hwD hwT hwC
  by_contra hle
  have hne : s hi * (φ' w).im ≠ 0 := mul_ne_zero hshi fun h0 =>
    (hCs hwC).2 (h.isSheet.eq_one_of_im_eq_zero (hCs hwC).1.1.1 h0 hw.le)
  have hwT' : w ∈ T :=
    hwT (hwD (hCs hwC).1) (by nlinarith [lt_of_le_of_ne (not_lt.1 hle) hne])
  have hTC : T ⊆ C := hCmax hwC T hT hwT' fun v hv => ⟨hin v (hTsub hv).1, fun hv1 => by
    have := (hTsub hv).2
    simp [show φ' v = 1 from hv1] at this⟩
  obtain ⟨v, hvX, hvT, hvneg, hvD⟩ := ((mem_closure_iff_frequently.1 haX).and_eventually
    (hTev.and (hXneg.and hmem))).exists
  exact hCX.le_bot ⟨hTC (hvT (hvD (hXs hvX).1) (by linarith [hvneg hvX])), hvX⟩

/-- Where the piece of the gap sees the edge against the turn, there is a witness or a square
without one sign. -/
private theorem false_of_seen_edge (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b)
    (harcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty)
    (hbad : ¬ S.HasPlanarWitness b ∧ ∀ m ∈ S.slopes b, (S.topArc b m ∩ P.edge).Nonempty →
      ¬ S.HasWitness φ (S.belowTop b m ∪ S.topArc b m) (S.topArc b m) b m)
    (hbelow : ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      ((S.levelArc F₂ φ' b m l ∩ P.edge) \ S.boxes).Nonempty →
      ((connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
        (S.point b m (5 / 2, 0)) ∩ P.sutures) \ S.boxes).Nonempty)
    (hbridge : ∀ m ∈ S.slopes b, S.screenArc F₂ φ' b m ∩ P.edge ⊆ S.boxes →
      S.farSide F₂ φ' b m ∩ P.sutures ⊆ S.boxes)
    {u : N} (huC : u ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀))) (hu0 : P.height u = 0) (hu : s hi * P.sign u ≤ 0) : False := by
  set z := S.point b m (5 / 2, x₀)
  set C := connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) z
  have hCs : C ⊆ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hzC : z ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨u, huC⟩)
  obtain ⟨n₁, hn₁, y, hy, K, hKc, hKp, huK, hpK, -, hKpp, hpC, hKC, hKseg, hpcl⟩ :=
    h.exists_joining ht hm (subset_closure huC) fun h1 => absurd h1 (hCs huC).2
  obtain ⟨hyhi, hgap⟩ := h.gap_of_mem_piece hplanar hret hs ht hm hn₁ hy hpC
  by_cases hup : S.point b n₁ (5 / 2, y) = u
  · have hV := h.isTwoSided_segment_union hs hplanar ht hn₁ hy.1 hyhi hgap isCompact_singleton
      isPreconnected_singleton (mem_singleton _) (V₁ := ∅)
      (.inl ⟨fun w hw => by rw [mem_singleton_iff.1 hw]; exact (hCs hpC).2, rfl, _, rfl,
        hup ▸ hu0, hup ▸ hu⟩)
    refine hbad.1 (h.hasPlanarWitness_of_segment hret hφ (hplanar b) hn₁ hy.1
      (hyhi.trans_le (S.level_mem_Ioc ht.mem).2) hV (union_assoc _ _ _)
      (union_subset (singleton_subset_iff.2 (mem_image_of_mem _ ⟨S.mem_slidStrip hy, ?_⟩))
        (empty_subset _)))
    rw [(S.re_slidRay_of_two_le hn₁ (by norm_num) y).2]
    linarith [(S.level_mem_Ioc ht.mem).2]
  have hKC' : K ⊆ C := fun w hw => (em (w = u)).elim (fun h' => h' ▸ huC) fun h' => hKC ⟨hw, h'⟩
  have hV := h.isTwoSided_segment_union hs hplanar ht hn₁ hy.1 hyhi hgap hKc hKp hpK (V₁ := ∅)
    (.inl ⟨fun w hw => (hCs (hKC' hw)).2, rfl, u, huK, hu0, hu⟩)
  exact h.false_of_joined hφ hplanar hret hs ht hm hn₁ harcs hbad hbelow hbridge hy.1 hyhi
    hV (union_assoc _ _ _) (L := K \ {S.point b n₁ (5 / 2, y)}) (u := u)
    (union_subset (fun w hw => (em _).imp id fun h' => ⟨hw, h'⟩)
      (empty_subset _)) hKpp (hpcl hup)
    (fun w hw => ⟨(hCs (hKC' hw.1)).1, fun hwA =>
      (hCs (hKC' hw.1)).2 (connectedComponentIn_subset _ _ hwA).2⟩) hKseg
    (fun k hk q hq hqL => h.le_arc_of_mem_piece hplanar hret hs ht hm hk hq (hKC' hqL.1))
    ⟨huK, Ne.symm hup⟩ hu0 hu
    fun k hk l hl _ => (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (F := discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b k l) hzC
      fun w hw => ⟨(hCs hw).1, fun hwA => (hCs hw).2 (connectedComponentIn_subset _ _ hwA).2⟩) huC

variable [SimplyConnectedSpace N]

/-- Where the piece of the gap is seen against the turn across a crossing, there is a witness or a
square without one sign. -/
private theorem false_of_seen_crossing (ht : S.IsFirstTurn b s x₀ hi) (hm : m ∈ S.slopes b)
    (harcs : ∀ x ∈ discSet P F.core F.disc, φ x = 1 →
      (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x ∩
        {y | P.height y = 0 ∨ ∃ i, F.core i y = 0}).Nonempty)
    (hN : IsOrientableManifold 3 N) (hmE : P.MeetsEdge φ') (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ' Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hlit : ∀ z, (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ' z) →
      ∀ (s τ : ℝ) (R : Set N), ¬ F₂.IsPocket φ' z s τ R)
    (hbad : ¬ S.HasPlanarWitness b ∧ ∀ m ∈ S.slopes b, (S.topArc b m ∩ P.edge).Nonempty →
      ¬ S.HasWitness φ (S.belowTop b m ∪ S.topArc b m) (S.topArc b m) b m)
    (hbelow : ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      ((S.levelArc F₂ φ' b m l ∩ P.edge) \ S.boxes).Nonempty →
      ((connectedComponentIn (discSet P F₂.core F₂.disc \ S.levelArc F₂ φ' b m l)
        (S.point b m (5 / 2, 0)) ∩ P.sutures) \ S.boxes).Nonempty)
    (hbridge : ∀ m ∈ S.slopes b, S.screenArc F₂ φ' b m ∩ P.edge ⊆ S.boxes →
      S.farSide F₂ φ' b m ∩ P.sutures ⊆ S.boxes)
    {a : N} (haC : a ∈ closure (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀)))) (ha1 : φ' a = 1) (hah : 0 < P.height a)
    (hfr : ∃ᶠ u in 𝓝 a, u ∈ connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1})
      (S.point b m (5 / 2, x₀)) ∧ 0 ≤ s hi * (φ' u).im) : False := by
  set z := S.point b m (5 / 2, x₀)
  set C := connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) z
  have hCs : C ⊆ discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hzC : z ∈ C :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨a, haC⟩))
  obtain ⟨hAseg, x, hx, haX, hXneg, hXfree, hXseg⟩ :=
    h.exists_free_side hplanar hret hs ht hm haC ha1 hfr
  set A := connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) a
  set X := connectedComponentIn (discSet P F₂.core F₂.disc \ A) x
  have had : a ∈ discSet P F₂.core F₂.disc :=
    F₂.isCompact_discSet.isClosed.closure_subset_iff.2 (fun w hw => (hCs hw).1) haC
  have haA : a ∈ A := mem_connectedComponentIn ⟨had, ha1⟩
  have hAs : A ⊆ discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
  have hXs : X ⊆ discSet P F₂.core F₂.disc \ A := connectedComponentIn_subset _ _
  have hXmax : ∀ {c : N}, c ∈ X → ∀ W : Set N, IsPreconnected W → c ∈ W →
      W ⊆ discSet P F₂.core F₂.disc \ A → W ⊆ X := fun {c} hc W hW hcW hWs =>
    (hW.subset_connectedComponentIn hcW hWs).trans (connectedComponentIn_eq hc).ge
  have hoffA : discSet P F₂.core F₂.disc \ φ' ⁻¹' {1} ⊆ discSet P F₂.core F₂.disc \ A :=
    sdiff_subset_sdiff_right fun w hw => (hAs hw).2
  have hseenX : ∀ w ∈ X, φ' w ≠ 1 → ∀ τ : ℝ, τ ≠ 0 → P.IsSeenAgainst φ'
      (connectedComponentIn (discSet P F₂.core F₂.disc \ φ' ⁻¹' {1}) w) τ := fun w hw hw1 τ _ =>
    h.isSeenAgainst_of_lit hN hmE hE hchild hlit ⟨(hXs hw).1, hw1⟩
      (hXmax hw _ isPreconnected_connectedComponentIn
        (mem_connectedComponentIn ⟨(hXs hw).1, hw1⟩)
        ((connectedComponentIn_subset _ _).trans hoffA)) hXfree hXseg τ
  obtain ⟨V₁, haV₁, hV₁, hV₁X, hV₁fr⟩ :=
    h.isTransversal.exists_isTwoSided_beyond h.isSheet had ha1 hah haX hseenX
  obtain ⟨u, huX, hu0, hu⟩ :=
    h.isTransversal.exists_edge_against_beyond h.isSheet had ha1 hah haX hseenX hXneg
  have haseg : a ∉ S.segments b := fun h' => hAseg.le_bot ⟨haA, h'⟩
  obtain ⟨n₁, hn₁, y, hy, K, hKc, hKp, haK, hpK, hKa, hKpp, hpC, hKC, hKseg, hpcl⟩ :=
    h.exists_joining ht hm haC fun _ => haseg
  obtain ⟨hyhi, hgap⟩ := h.gap_of_mem_piece hplanar hret hs ht hm hn₁ hy hpC
  set p := S.point b n₁ (5 / 2, y)
  have hap : a ≠ p := fun h' => haseg (h' ▸ mem_iUnion₂.2 ⟨n₁, hn₁, mem_image_of_mem _ hy⟩)
  have haKcl : a ∈ closure (K \ {a}) := by
    obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hKp {a} (closure (K \ {a}))
      isClosed_singleton isClosed_closure
      (fun w hw => (em (w = a)).imp id fun h' => subset_closure ⟨hw, h'⟩)
      ⟨a, haK, rfl⟩ ⟨p, hpK, subset_closure ⟨hpK, hap.symm⟩⟩
    exact mem_singleton_iff.1 hw ▸ hw'
  have hV := h.isTwoSided_segment_union hs hplanar ht hn₁ hy.1 hyhi hgap hKc hKp hpK (V₁ := V₁)
    (.inr ⟨a, haK, ha1, hah, fun w hw h1 => by_contra fun hne => (hCs (hKC ⟨hw, hne⟩)).2 h1, hKa,
      ((mem_closure_iff_frequently.1 haKcl).and_eventually
        (h.eventually_pos_of_free_side ht hm haC ha1 haX hXneg hXseg)).mono
        fun w hw => ⟨hw.1.1, hw.2 (hKC hw.1)⟩, hV₁, haV₁,
      (hV₁fr.and_eventually hXneg).mono fun w hw => ⟨hw.1.1, hw.2
        ((hV₁X hw.1.1).resolve_left fun h' => hw.1.2 (h' ▸ ha1))⟩⟩)
  have hXa : IsPreconnected (insert a X) := isPreconnected_connectedComponentIn.subset_closure
    (subset_insert a X) (insert_subset haX subset_closure)
  have hCa : IsPreconnected (insert a C) := isPreconnected_connectedComponentIn.subset_closure
    (subset_insert a C) (insert_subset haC subset_closure)
  -- beyond the crossing there is no arc of a level
  have harc : ∀ k ∈ S.slopes b, ∀ l ∈ S.levels b,
      Disjoint (insert a X) (S.levelArc F₂ φ' b k l) := fun k hk l hl => by
    have hpA := h.point_mem_levelArc (hplanar b) hk hl
    have hl' : l ∈ Icc (0 : ℝ) 1 := (S.level_mem_slidStrip (m := k) hl).2
    have hoff : Disjoint (S.levelArc F₂ φ' b k l) A := disjoint_left.2 fun w hw hwA => by
      refine hAseg.le_bot ⟨?_, mem_iUnion₂.2 ⟨k, hk, mem_image_of_mem _ hl'⟩⟩
      rw [show A = _ from connectedComponentIn_eq hwA, ← connectedComponentIn_eq hw]
      exact hpA
    refine disjoint_left.2 fun w hw hwL => ?_
    rcases hw with rfl | hw
    · exact hoff.le_bot ⟨hwL, haA⟩
    · exact hXseg b k hk l hl' (hXmax hw _ isPreconnected_connectedComponentIn hwL
        (fun v hv => ⟨(connectedComponentIn_subset _ _ hv).1, fun hvA => hoff.le_bot ⟨hv, hvA⟩⟩)
        hpA)
  have hCaX : C ∪ insert a X ⊆ discSet P F₂.core F₂.disc :=
    union_subset (fun w hw => (hCs hw).1) (insert_subset had fun w hw => (hXs hw).1)
  have hsub : K \ {p} ⊆ C ∪ insert a X := fun w hw => (em (w = a)).elim
    (fun h' => .inr (.inl h')) fun h' => .inl (hKC ⟨hw.1, h'⟩)
  refine h.false_of_joined hφ hplanar hret hs ht hm hn₁ harcs hbad hbelow hbridge hy.1 hyhi
    hV (union_assoc _ _ _) (L := K \ {p} ∪ insert a X) (u := u) ?_
    (IsPreconnected.union a ⟨haK, hap⟩ (mem_insert a X) hKpp hXa)
    (closure_mono subset_union_left (hpcl hap.symm)) (fun w hw => ?_) ?_ (fun k hk q hq hw => ?_)
    (.inr (mem_insert_of_mem a huX)) hu0 hu fun k hk l hl hlhi => ?_
  · refine union_subset (fun w hw => (em _).imp id fun h' => .inl ⟨hw, h'⟩) fun w hw => .inr ?_
    exact .inr (hV₁X hw)
  · have hwCX : w ∈ C ∪ insert a X := hw.elim (fun h' => hsub h') .inr
    exact ⟨hCaX hwCX, fun hwA => hwCX.elim
      (fun h' => (hCs h').2 (connectedComponentIn_subset _ _ hwA).2)
      fun h' => (harc n₁ hn₁ _ (S.isSlideChart b).top_mem.1).le_bot ⟨h', hwA⟩⟩
  · refine disjoint_union_left.2 ⟨hKseg, disjoint_left.2 fun w hw hws => ?_⟩
    rcases hw with rfl | hw
    · exact haseg hws
    · obtain ⟨k, hk, y', hy', rfl⟩ := mem_iUnion₂.1 hws
      exact hXseg b k hk y' hy' hw
  · rcases hw.elim (fun h' => hsub h') (.inr ·) with h' | h' | h'
    · exact h.le_arc_of_mem_piece hplanar hret hs ht hm hk hq h'
    · exact not_lt.1 fun hlt => h.ne_one_of_lt hk hq hlt (h' ▸ ha1)
    · refine not_lt.1 fun hlt => ?_
      obtain ⟨i, hi'⟩ := h.exists_core_of_beyond hk
        (fun W hW hcW hWs => hXmax h' W hW hcW (hWs.trans hoffA)) hq hlt rfl
      exact (hXfree i).le_bot hi'.choose_spec
  · exact ((IsPreconnected.union a (mem_insert a C) (mem_insert a X) hCa hXa
      ).subset_connectedComponentIn (.inl (mem_insert_of_mem a hzC)) fun w hw => by
        rcases hw with (rfl | hw) | hw
        · exact ⟨had, fun hwA => (harc k hk l hl).le_bot ⟨mem_insert _ _, hwA⟩⟩
        · exact ⟨(hCs hw).1, fun hwA => (hCs hw).2 (connectedComponentIn_subset _ _ hwA).2⟩
        · exact ⟨hCaX (.inr hw), fun hwA => (harc k hk l hl).le_bot ⟨hw, hwA⟩⟩)
      (.inr (mem_insert_of_mem a huX))

omit hs in
/-- **A bad core makes the screen strict.** At a core without witnesses, if no bridging square has a
suture outside the boxes below its top arc, the gap of the first turn below the top is negative on
all lines. -/
theorem exists_forall_isPocket_of_bad (hleast : F.IsLeast φ) (hN : IsOrientableManifold 3 N)
    (hm : P.MeetsEdge φ') (hE : IsConnected P.edge)
    (hchild : ∀ Q, P.IsChild φ' Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hlit : ∀ z, (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ' z) →
      ∀ (s τ : ℝ) (R : Set N), ¬ F₂.IsPocket φ' z s τ R)
    (hbelow : ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      ((connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) (S.point b m (5 / 2, l)) ∩
        P.edge) \ S.boxes).Nonempty →
      ((connectedComponentIn (discSet P F₂.core F₂.disc \
          connectedComponentIn (discSet P F₂.core F₂.disc ∩ φ' ⁻¹' {1}) (S.point b m (5 / 2, l)))
        (S.point b m (5 / 2, 0)) ∩ P.sutures) \ S.boxes).Nonempty)
    (hbad : ¬ S.HasPlanarWitness b ∧ ∀ m ∈ S.slopes b, (S.topArc b m ∩ P.edge).Nonempty →
      ¬ S.HasWitness φ (S.belowTop b m ∪ S.topArc b m) (S.topArc b m) b m)
    (hbridge : ∀ m ∈ S.slopes b, S.screenArc F₂ φ' b m ∩ P.edge ⊆ S.boxes →
      S.farSide F₂ φ' b m ∩ P.sutures ⊆ S.boxes) :
    ∃ x₀ hi : ℝ, (0 < x₀ ∧ x₀ < hi ∧ hi ∈ S.levels b ∧ ∀ x ∈ S.levels b, x ∉ Ico x₀ hi) ∧
      ∀ m ∈ S.slopes b, ∃ (s τ : ℝ) (R : Set N),
        F₂.IsPocket φ' (S.point b m (5 / 2, x₀)) s τ R := by
  obtain ⟨s, hs⟩ := (S.isSlideChart b).climbs
  obtain ⟨x₀, hi, ht⟩ := exists_isFirstTurn hs
  refine ⟨x₀, hi, ⟨ht.pos, ht.lt, ht.mem, ht.gap⟩, fun m₁ hm₁ => ?_⟩
  by_contra hno
  set z := S.point b m₁ (5 / 2, x₀)
  have hst : ((5 / 2 : ℝ), x₀) ∈ slidStrip (S.shape b) m₁ := S.mem_slidStrip ht.mem_Icc
  have hzd := h.point_mem hm₁ hst
  have hz1 : φ' z ≠ 1 := fun h1 => ht.gap x₀
    ((S.mem_levels_of_two_le hm₁ hst (by norm_num)).1 (h.eq_one_of_eq_one hzd h1))
    ⟨le_rfl, ht.lt⟩
  have hzpos : 0 < P.height z := lt_of_le_of_ne (S.height_point_nonneg hm₁ hst).1 fun h0 =>
    ht.pos.ne' ((S.height_point_nonneg hm₁ hst).2.1 h0.symm)
  have hfree := h.piece_core_free hplanar hret hs ht hm₁
  rcases by_contra fun hns => hno (h.exists_isPocket_of_not_seen hN hm hE hchild
      ⟨hzd, Piece.mem_openCut hzpos hz1⟩ (τ := s hi) hfree hns) with
    ⟨u, huC, hu0, hu⟩ | ⟨a, haC, ha1, hah, hfr⟩
  · exact h.false_of_seen_edge hφ hplanar hret hs ht hm₁ hleast.arcs hbad hbelow hbridge huC hu0 hu
  · exact h.false_of_seen_crossing hφ hplanar hret hs ht hm₁ hleast.arcs hN hm hE hchild hlit hbad
      hbelow hbridge haC ha1 hah hfr

end IsSlid

end Frame.Slides

end Canon.Sutured

end
