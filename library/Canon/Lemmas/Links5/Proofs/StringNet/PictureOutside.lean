/-
Graphs that agree outside a disc in which they are pictures continued by strands.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.Links5.Proofs.StringNet.Pictures

/-!
# Agreement outside pictures

Let two coloured graphs be pictures in the upper half of a disc, continued by the same vertical
strands to the bottom, and let them agree outside the disc.  Then they agree outside the pictures:
an interval of an edge outside the pictures runs along a strand at its two ends at most.

## Main definitions and results

* `Links5.StringNet.IsTraced`: an interval of an edge occurs in another graph.
* `Links5.StringNet.isTraced_of_forall`: intervals are traced when their pieces are.
* `Links5.StringNet.agreeOutside_squeeze`: agreement outside the pictures.
-/

open CategoryTheory MonoidalCategory Set Function

namespace Links5.StringNet

open BordismPresentation.StringNets (continuousOn_invFunOn_of_isCompact exists_strictMonoOn_Icc)
open Canon.StringNet (BoundaryValue ColouredGraph GraphData SlicedNet unitSquare)

universe s v u

/-- The upper end of a strand lies in the upper half of the disc. -/
theorem middlePoint_mem {S : Type s} (g : ℂ → S) {n i : ℕ} (h : i < n) :
    g (SlicedNet.middlePoint n i) ∈ (g ∘ SlicedNet.squeeze) '' unitSquare :=
  ⟨SlicedNet.bottomPoint n i, ⟨Ioo_subset_Icc_self (Collar.abscissa_mem h), by
    simp [SlicedNet.bottomPoint]⟩, congrArg g (Complex.ext rfl (by
      simp [SlicedNet.squeeze, SlicedNet.bottomPoint, SlicedNet.middlePoint]))⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {B : BoundaryValue S C}

/-- The interval `[a, b]` of the edge `e` of `G` occurs in `G'`, with its colour and direction. -/
def IsTraced (G G' : GraphData B) (e : Fin G.numEdges) (a b : ℝ) : Prop :=
  ∃ e' ψ, G'.colour e' = G.colour e ∧ StrictMonoOn ψ (Icc a b) ∧ ContinuousOn ψ (Icc a b) ∧
    MapsTo ψ (Icc a b) (Icc 0 1) ∧ ∀ t ∈ Icc a b, G'.edge e' (ψ t) = G.edge e t

/-- Smaller intervals are traced, too. -/
theorem IsTraced.mono {G G' : GraphData B} {e : Fin G.numEdges} {a b a' b' : ℝ}
    (h : IsTraced G G' e a b) (ha : a ≤ a') (hb : b' ≤ b) : IsTraced G G' e a' b' := by
  obtain ⟨e', ψ, hc, hm, hn, hI, he⟩ := h
  have hs := Icc_subset_Icc ha hb
  exact ⟨e', ψ, hc, hm.mono hs, hn.mono hs, hI.mono_left hs, fun t ht => he t (hs ht)⟩

variable [TopologicalSpace S]

/-- The piece of an edge that runs along a segment is traced when the segment is a piece of the
other graph, too. -/
theorem isTraced_of_runsAlong [T2Space S] {G G' : GraphData B} {h : ℂ → S}
    {s : SlicedNet.Segment C} {e : Fin G.numEdges} {e' : Fin G'.numEdges} {φ φ' : ℝ → ℝ}
    (hs : G.RunsAlong h s e φ) (hs' : G'.RunsAlong h s e' φ') : IsTraced G G' e (φ 0) (φ 1) := by
  obtain ⟨hc, hm, hn, -, he⟩ := hs
  obtain ⟨hc', hm', hn', hI', he'⟩ := hs'
  have himage : ∀ t ∈ Icc (φ 0) (φ 1), t ∈ φ '' Icc 0 1 := fun t ht =>
    intermediate_value_Icc zero_le_one hn ht
  have hT : ∀ t ∈ Icc (φ 0) (φ 1), invFunOn φ (Icc 0 1) t ∈ Icc (0 : ℝ) 1 ∧
      φ (invFunOn φ (Icc 0 1) t) = t := fun t ht =>
    ⟨invFunOn_mem (himage t ht), invFunOn_eq (himage t ht)⟩
  have hTc : ContinuousOn (invFunOn φ (Icc 0 1)) (Icc (φ 0) (φ 1)) :=
    (continuousOn_invFunOn_of_isCompact isCompact_Icc hn hm.injOn).mono himage
  refine ⟨e', φ' ∘ invFunOn φ (Icc 0 1), hc'.symm.trans hc, fun t ht t' ht' htt => ?_,
    hn'.comp hTc fun t ht => (hT t ht).1, fun t ht => hI' (hT t ht).1, fun t ht => ?_⟩
  · refine hm' (hT t ht).1 (hT t' ht').1 ((hm.lt_iff_lt (hT t ht).1 (hT t' ht').1).1 ?_)
    rwa [(hT t ht).2, (hT t' ht').2]
  · refine (he' _ (hT t ht).1).trans ((he _ (hT t ht).1).symm.trans ?_)
    rw [(hT t ht).2]

variable {o o' : Canon.SurfaceOrientation S} {U U' : Set S}

/-- A point of an edge that is no vertex or boundary point is taken at an inner time. -/
theorem mem_Ioo_of_edge_notMem (G : ColouredGraph o U B) {e : Fin G.numEdges} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : G.edge e t ∉ range G.vertex ∪ range B.point) :
    t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
  · rintro rfl
    exact h (.inl ⟨_, (G.edge_zero e).symm⟩)
  · rintro rfl
    rw [G.edge_one] at h
    rcases ht : G.target e with v | b <;> rw [ht] at h
    exacts [h (.inl (mem_range_self v)), h (.inr (mem_range_self b))]

/-- The point of an edge at an inner time is on the edge alone. -/
theorem eq_of_inner_edge_eq (G : ColouredGraph o U B) {e e' : Fin G.numEdges} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : G.edge e t = G.edge e' t') :
    e' = e ∧ t' = t := by
  have ht'' := mem_Ioo_of_edge_notMem G ht' (h ▸ (G.edge_mem e t ht).2)
  by_cases he : e' = e
  · subst he
    exact ⟨rfl, G.edge_injOn e' ht'' ht h.symm⟩
  · exact absurd h.symm (G.edge_disjoint e' e he t' ht'' t ht)

/-- Two traces that follow each other are one trace. -/
theorem IsTraced.append (G' : ColouredGraph o U B) {G : GraphData B} {e : Fin G.numEdges}
    {a m b : ℝ} (ham : a < m) (hmb : m < b) (hv : G.edge e m ∉ range G'.vertex ∪ range B.point)
    (h₁ : IsTraced G G'.toGraphData e a m) (h₂ : IsTraced G G'.toGraphData e m b) :
    IsTraced G G'.toGraphData e a b := by
  obtain ⟨e₁, ψ₁, hc₁, hm₁, hn₁, hI₁, he₁⟩ := h₁
  obtain ⟨e₂, ψ₂, hc₂, hm₂, hn₂, hI₂, he₂⟩ := h₂
  have hmA := right_mem_Icc.2 ham.le
  have hmB := left_mem_Icc.2 hmb.le
  have hin : ψ₁ m ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_edge_notMem G' (hI₁ hmA) (he₁ m hmA ▸ hv)
  obtain ⟨rfl, htime⟩ := eq_of_inner_edge_eq G' hin (hI₂ hmB) ((he₁ m hmA).trans (he₂ m hmB).symm)
  have e1 : EqOn ψ₁ (fun t => if t ≤ m then ψ₁ t else ψ₂ t) (Icc a m) := fun t ht =>
    (if_pos ht.2).symm
  have e2 : EqOn ψ₂ (fun t => if t ≤ m then ψ₁ t else ψ₂ t) (Icc m b) := fun t ht => by
    dsimp only
    split_ifs with h
    · rw [le_antisymm h ht.1, htime]
    · rfl
  refine ⟨e₂, fun t => if t ≤ m then ψ₁ t else ψ₂ t, hc₁, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc ham.le hmb.le]
    exact StrictMonoOn.union (hm₁.congr e1) (hm₂.congr e2) (isGreatest_Icc ham.le)
      (isLeast_Icc hmb.le)
  · rw [← Icc_union_Icc_eq_Icc ham.le hmb.le]
    exact (hn₁.congr e1.symm).union_of_isClosed (hn₂.congr e2.symm) isClosed_Icc isClosed_Icc
  · dsimp only
    split_ifs with h
    exacts [hI₁ ⟨ht.1, h⟩, hI₂ ⟨(not_le.1 h).le, ht.2⟩]
  · dsimp only
    split_ifs with h
    exacts [he₁ t ⟨ht.1, h⟩, he₂ t ⟨(not_le.1 h).le, ht.2⟩]

/-- An interval is traced when all closed intervals in its inside are. -/
theorem isTraced_of_interior [T2Space S] (G : ColouredGraph o U B) (G' : ColouredGraph o' U' B)
    {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hv : ∀ t ∈ Ioo a b, G.edge e t ∉ range G'.vertex ∪ range B.point)
    (hsub : ∀ s u, a < s → s < u → u < b → IsTraced G.toGraphData G'.toGraphData e s u) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  obtain ⟨x, hx⟩ := exists_between hab
  obtain ⟨s₀, has₀, hs₀x⟩ := exists_between hx.1
  obtain ⟨u₀, hxu₀, hu₀b⟩ := exists_between hx.2
  obtain ⟨e₀, ψ₀, hc₀, -, -, hI₀, he₀⟩ := hsub s₀ u₀ has₀ (hs₀x.trans hxu₀) hu₀b
  have hin₀ : ψ₀ x ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_edge_notMem G' (hI₀ ⟨hs₀x.le, hxu₀.le⟩)
    (he₀ x ⟨hs₀x.le, hxu₀.le⟩ ▸ hv x hx)
  -- every interval through `x` is traced by the same edge
  let τ : ℝ → ℝ := fun t => invFunOn (G'.edge e₀) (Ioo 0 1) (G.edge e t)
  have key : ∀ t ∈ Ioo a b, ∀ t' ∈ Ioo a b, ∃ s u, t ∈ Ioo s u ∧ t' ∈ Ioo s u ∧
      StrictMonoOn τ (Icc s u) ∧ ContinuousOn τ (Icc s u) ∧
        ∀ r ∈ Icc s u, τ r ∈ Ioo (0 : ℝ) 1 ∧ G'.edge e₀ (τ r) = G.edge e r := by
    intro t ht t' ht'
    obtain ⟨s, has, hs⟩ := exists_between (lt_min hx.1 (lt_min ht.1 ht'.1))
    obtain ⟨u, hu, hub⟩ := exists_between (max_lt hx.2 (max_lt ht.2 ht'.2))
    obtain ⟨hsx, hst, hst'⟩ : s < x ∧ s < t ∧ s < t' := by simpa using hs
    obtain ⟨hxu, htu, htu'⟩ : x < u ∧ t < u ∧ t' < u := by simpa using hu
    obtain ⟨e', ψ, -, hm, hn, hI, he⟩ := hsub s u has (hsx.trans hxu) hub
    obtain ⟨rfl, -⟩ := eq_of_inner_edge_eq G' hin₀ (hI ⟨hsx.le, hxu.le⟩)
      ((he₀ x ⟨hs₀x.le, hxu₀.le⟩).trans (he x ⟨hsx.le, hxu.le⟩).symm)
    have hψ : ∀ r ∈ Icc s u, ψ r ∈ Ioo (0 : ℝ) 1 := fun r hr => mem_Ioo_of_edge_notMem G' (hI hr)
      (he r hr ▸ hv r ⟨has.trans_le hr.1, hr.2.trans_lt hub⟩)
    have hτ : EqOn ψ τ (Icc s u) := fun r hr => by
      simp only [τ, ← he r hr]
      exact ((G'.edge_injOn e').leftInvOn_invFunOn (hψ r hr)).symm
    exact ⟨s, u, ⟨hst, htu⟩, ⟨hst', htu'⟩, hm.congr hτ, hn.congr hτ.symm, fun r hr =>
      hτ hr ▸ ⟨hψ r hr, he r hr⟩⟩
  have hτ : ∀ t ∈ Ioo a b, τ t ∈ Ioo (0 : ℝ) 1 ∧ G'.edge e₀ (τ t) = G.edge e t := fun t ht =>
    let ⟨_, _, h, _, _, _, h'⟩ := key t ht t ht
    h' t (Ioo_subset_Icc_self h)
  obtain ⟨f, hfm, hfc, hfI, hfe⟩ := exists_strictMonoOn_Icc hab
    (fun t ht => Ioo_subset_Icc_self (hτ t ht).1) (fun t ht t' ht' htt =>
      let ⟨_, _, h, h', hm, _⟩ := key t ht t' ht'
      hm (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self h') htt) fun t ht =>
      let ⟨_, _, h, _, _, hn, _⟩ := key t ht t ht
      (hn.continuousAt (Icc_mem_nhds h.1 h.2)).continuousWithinAt
  refine ⟨e₀, f, hc₀, hfm, hfc, hfI, fun t ht => ?_⟩
  exact EqOn.of_subset_closure (fun r hr => (congrArg (G'.edge e₀) (hfe hr)).trans (hτ r hr).2)
    ((G'.continuousOn_edge e₀).comp hfc hfI)
    ((G.continuousOn_edge e).mono (Icc_subset_Icc ha hb)) Ioo_subset_Icc_self
    (closure_Ioo hab.ne).superset ht

/-- **Tracing piece by piece.**  An interval is traced when all pieces off a set `A` are, and for
every point of `A` the piece before or after it. -/
theorem isTraced_of_forall [T2Space S] (G : ColouredGraph o U B) (G' : ColouredGraph o' U' B)
    {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hv : ∀ t ∈ Ioo a b, G.edge e t ∉ range G'.vertex ∪ range B.point) {A : Set ℝ}
    (hA : ∀ t ∈ Ioo a b, t ∈ A → IsTraced G.toGraphData G'.toGraphData e a t ∨
      IsTraced G.toGraphData G'.toGraphData e t b)
    (hA' : ∀ s u, a < s → s < u → u < b → (∀ t ∈ Icc s u, t ∉ A) →
      IsTraced G.toGraphData G'.toGraphData e s u) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  by_contra hab'
  -- the longest traced piece at the start
  let T : Set ℝ := {t ∈ Icc a b | a < t → IsTraced G.toGraphData G'.toGraphData e a t}
  have haT : a ∈ T := ⟨left_mem_Icc.2 hab.le, fun h => absurd h (lt_irrefl a)⟩
  have hT : BddAbove T := bddAbove_Icc.mono (sep_subset _ _)
  set c := sSup T
  have hac : a ≤ c := le_csSup hT haT
  have hcb : c ≤ b := csSup_le ⟨a, haT⟩ fun t ht => ht.1.2
  have hc : a < c → IsTraced G.toGraphData G'.toGraphData e a c := fun h =>
    isTraced_of_interior G G' ha (hcb.trans hb) h (fun t ht => hv t ⟨ht.1, ht.2.trans_le hcb⟩)
      fun s u has hsu hu => by
        obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ hu
        exact (ht.2 (has.trans (hsu.trans hut))).mono has.le hut.le
  have hcb' : c < b := hcb.lt_of_ne fun h => hab' (h ▸ hc (h ▸ hab))
  -- the longest one at the end
  let D : Set ℝ := {t ∈ Icc c b | t < b → IsTraced G.toGraphData G'.toGraphData e t b}
  have hbD : b ∈ D := ⟨right_mem_Icc.2 hcb, fun h => absurd h (lt_irrefl b)⟩
  have hD : BddBelow D := bddBelow_Icc.mono (sep_subset _ _)
  set d := sInf D
  have hdb : d ≤ b := csInf_le hD hbD
  have hcd : c ≤ d := le_csInf ⟨b, hbD⟩ fun t ht => ht.1.1
  have hd : d < b → IsTraced G.toGraphData G'.toGraphData e d b := fun h =>
    isTraced_of_interior G G' (ha.trans (hac.trans hcd)) hb h
      (fun t ht => hv t ⟨(hac.trans hcd).trans_lt ht.1, ht.2⟩) fun s u hs hsu hub => by
        obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨b, hbD⟩ hs
        exact (ht.2 (hts.trans (hsu.trans hub))).mono hts.le hub.le
  have happ : ∀ t, c < t → t ≤ b → IsTraced G.toGraphData G'.toGraphData e c t →
      IsTraced G.toGraphData G'.toGraphData e a t := fun t hct htb h => by
    rcases hac.eq_or_lt with h' | h'
    · rwa [h']
    · exact (hc h').append G' h' hct (hv c ⟨h', hcb'⟩) h
  rcases hcd.eq_or_lt with h | h
  · exact hab' (happ b hcb' le_rfl (h ▸ hd (h ▸ hcb')))
  · refine (le_csSup hT ⟨⟨hac.trans hcd, hdb⟩, fun _ => happ d h hdb ?_⟩).not_gt h
    refine isTraced_of_interior G G' (ha.trans hac) (hdb.trans hb) h
      (fun t ht => hv t ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩) fun s u hcs hsu hud =>
      hA' s u (hac.trans_lt hcs) hsu (hud.trans_le hdb) fun t ht htA => ?_
    have hct := hcs.trans_le ht.1
    have htd := ht.2.trans_lt hud
    rcases hA t ⟨hac.trans_lt hct, htd.trans_le hdb⟩ htA with h' | h'
    · exact (le_csSup hT ⟨⟨hac.trans hct.le, htd.le.trans hdb⟩, fun _ => h'⟩).not_gt hct
    · exact (csInf_le hD ⟨⟨hct.le, htd.le.trans hdb⟩, fun _ => h'⟩).not_gt htd

/-- One direction of the agreement outside the pictures. -/
theorem occursOutside_squeeze [T2Space S] {Q : ColouredGraph o U B} {Q' : ColouredGraph o' U' B}
    {L : List (C × Bool)} {g : ℂ → S} {N N' : SlicedNet C L} (hN : IsPicture Q.toGraphData g N)
    (hN' : IsPicture Q'.toGraphData g N')
    (hag : Q.AgreeOutside Q'.toGraphData (g '' unitSquare)) :
    Q.OccursOutside Q'.toGraphData ((g ∘ SlicedNet.squeeze) '' unitSquare) := by
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => hag.1.2 v fun h => hv (hN.vertex_mem v h)⟩
  have hin : ∀ t ∈ Ioo a b, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩
  refine isTraced_of_forall Q Q' ha.1 hb.2 hab (A := {t | Q.edge e t ∈ g '' unitSquare})
    (fun t ht => ?_) (fun t ht htA => ?_) fun s u has hsu hub => hag.1.1 e s
      ⟨ha.1.trans has.le, (hsu.trans hub).le.trans hb.2⟩ u
      ⟨ha.1.trans (has.trans hsu).le, hub.le.trans hb.2⟩ hsu
  · have h := (Q.edge_mem e t (hin t ht)).2
    rintro (⟨w, hw⟩ | hB)
    · obtain ⟨v, hv, -⟩ := hag.2.2 w fun h' =>
        hn t (Ioo_subset_Icc_self ht) (hw ▸ hN'.vertex_mem w h')
      exact h (.inl ⟨v, hv.trans hw⟩)
    · exact h (.inr hB)
  · obtain h | ⟨i, u, hu, h⟩ := hN.edge_mem e t (Ioo_subset_Icc_self (hin t ht)) htA
    · exact absurd h (hn t (Ioo_subset_Icc_self ht))
    obtain ⟨e₁, φ, hφ⟩ := hN.strand i
    obtain ⟨e₂, φ', hφ'⟩ := hN'.strand i
    obtain ⟨-, hm, -, hI, he⟩ := id hφ
    obtain ⟨rfl, rfl⟩ := eq_of_inner_edge_eq Q (hin t ht) (hI hu) (h.trans (he u hu).symm)
    have hs := isTraced_of_runsAlong hφ hφ'
    have h0 := hm.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
    have h1 := hm.monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2
    -- the upper end of the strand lies outside of the interval
    have hmid := middlePoint_mem g i.2
    rcases hi : L.get i with ⟨X, _ | _⟩
    · refine .inr (hs.mono h0 (not_lt.1 fun hb' => hn (φ 1) ⟨ht.1.le.trans h1, hb'.le⟩ ?_))
      rw [he 1 (right_mem_Icc.2 zero_le_one), strand, hi]
      simpa [SlicedNet.endSegment, SlicedNet.Segment.path] using hmid
    · refine .inl (hs.mono (not_lt.1 fun ha' => hn (φ 0) ⟨ha'.le, h0.trans ht.2.le⟩ ?_) h1)
      rw [he 0 (left_mem_Icc.2 zero_le_one), strand, hi]
      simpa [SlicedNet.endSegment, SlicedNet.Segment.path] using hmid

/-- Graphs that agree outside a disc in which they are pictures continued by strands agree outside
the pictures. -/
theorem agreeOutside_squeeze [T2Space S] {Q : ColouredGraph o U B} {Q' : ColouredGraph o' U' B}
    {L : List (C × Bool)} {g : ℂ → S} {N N' : SlicedNet C L} (hN : IsPicture Q.toGraphData g N)
    (hN' : IsPicture Q'.toGraphData g N') (ha : Q.AgreeOutside Q'.toGraphData (g '' unitSquare)) :
    Q.AgreeOutside Q'.toGraphData ((g ∘ SlicedNet.squeeze) '' unitSquare) :=
  ⟨occursOutside_squeeze hN hN' ha, occursOutside_squeeze hN' hN ⟨ha.2, ha.1⟩⟩

end Links5.StringNet
