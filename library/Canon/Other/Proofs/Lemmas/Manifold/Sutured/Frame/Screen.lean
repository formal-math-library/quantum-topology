import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Position
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PushAcross

/-!
# Screens of frames

A screen of a frame is a closed union of arcs in which a sheet crosses the discs. The body is what
reaches a core without crossing it, and its index counts the sutures of the body and the ends of
the screen at which a cut makes a crossing on the side of the body. A screen comes with a compact
set to be kept when the frame is put in position: no negative piece lies beside it.

A push pattern is a box at a mouth beside the sheet in which the squares run straight across it; at
small width it becomes a box of a child in which the mouth can be pushed across a suture.

## Main definitions

* `Canon.Sutured.Frame.body`, `Canon.Sutured.Frame.bodyIndex`
* `Canon.Sutured.Frame.AgreesNear`, `Canon.Sutured.Frame.IsScreen`
* `Canon.Sutured.Frame.HasPushPattern`, `Canon.Sutured.Frame.IsFrameOfChild`
* `Canon.Sutured.Frame.IsPrunedFrameOfChild`

## Main results

* `Canon.Sutured.Frame.bodyIndex_le`
* `Canon.Sutured.Frame.AgreesNear.hasPushPattern`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The points of the discs off `T` that reach a core off `T`. -/
def Frame.body (F : Frame O P) (T : Set N) : Set N :=
  {z ∈ discSet P F.core F.disc \ T | ∃ i,
    (connectedComponentIn (discSet P F.core F.disc \ T) z ∩ {y | F.core i y = 0}).Nonempty}

/-- The sutures met by the body and the ends of `T` at which a cut makes a crossing on its side. -/
def Frame.bodyIndex (F : Frame O P) (φ : N → ℂ) (T : Set N) : ℕ :=
  (F.body T ∩ P.sutures).ncard +
    {r ∈ T ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ F.body T ∧ 0 < P.sign r * (φ z).im}.ncard

/-- The cores are the same sets with the same labels, and near `K` the discs are the same. -/
def Frame.AgreesNear (F F' : Frame O P) (K : Set N) : Prop :=
  (∃ e : Fin F'.card ≃ Fin F.card, ∀ i,
    {x | 0 ≤ F'.core i x} = {x | 0 ≤ F.core (e i) x} ∧
      {x | F'.core i x = 0} = {x | F.core (e i) x = 0} ∧ F'.label i = F.label (e i)) ∧
  ∀ z ∈ K, ∀ᶠ y in 𝓝 z, y ∈ discSet P F'.core F'.disc ↔ y ∈ discSet P F.core F.disc

/-- The arcs `T` of the sheet screen the cores, and `K` is to be kept by positioning: whatever
frame agrees near `K`, no negative piece of it lies beside `K`, and the sheet off the discs in `K`
runs up to the discs in `K`. -/
structure Frame.IsScreen (F : Frame O P) (φ : N → ℂ) (K T : Set N) : Prop where
  /-- What is kept is compact. -/
  isCompact : IsCompact K
  /-- What is kept lies in the piece. -/
  subset_side : K ⊆ P.side
  /-- The screen lies in the crossings that are kept. -/
  screen_subset : T ⊆ K ∩ (discSet P F.core F.disc ∩ φ ⁻¹' {1})
  /-- The screen is closed. -/
  isClosed_screen : IsClosed T
  /-- The screen is open in the crossings. -/
  arcs : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc → φ y = 1 → y ∈ T
  /-- Each arc of the screen comes up to what reaches a core within what is kept. -/
  visible : ∀ x ∈ T, ∃ y ∈ connectedComponentIn T x,
    y ∈ closure {z ∈ (K ∩ discSet P F.core F.disc) \ T | ∃ i,
      (connectedComponentIn ((K ∩ discSet P F.core F.disc) \ T) z ∩
        {w | F.core i w = 0}).Nonempty}
  /-- What is kept of the discs reaches the cores. -/
  core_reach : ∀ x ∈ K ∩ discSet P F.core F.disc, ∃ i,
    (connectedComponentIn (K ∩ discSet P F.core F.disc) x ∩ {y | F.core i y = 0}).Nonempty
  /-- The sheet kept off the discs runs up to discs that are kept. -/
  guard : ∀ x ∈ K, φ x = 1 → x ∉ discSet P F.core F.disc →
    (closure (connectedComponentIn (P.sheet φ \ discSet P F.core F.disc) x) ∩
      (K ∩ discSet P F.core F.disc)).Nonempty
  /-- No negative piece lies beside what is kept. -/
  certified : ∀ F' : Frame O P, F.AgreesNear F' K → F'.IsTransversal φ →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      (∀ i, Disjoint (connectedComponentIn
        (discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x) {y | F'.core i y = 0}) →
      (closure (connectedComponentIn (discSet P F'.core F'.disc \ φ ⁻¹' {1}) x) ∩
        (K ∩ discSet P F'.core F'.disc)).Nonempty →
      2 ≤ (connectedComponentIn (discSet P F'.core F'.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ∩
        {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard

/-- The mouth of the core `i` sits in a box beside the sheet, off the sutures, on the side on
which a cut makes a crossing; the squares at it run straight across the sheet on the lines
`im = c j`. -/
structure Frame.HasPushPattern (F : Frame O P) (φ : N → ℂ) (i : Fin F.card) {n : ℕ}
    (c : Fin n → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  isLevelChart : IsLevelChart P.height e
  box_subset : pushBox ⊆ e.source
  off_sutures : ∀ p ∈ pushBox, p.2 = 0 → P.sign (e p) ≠ 0
  sheet_iff : ∀ p ∈ pushBox, 0 ≤ p.2 → (φ (e p) = 1 ↔ p.1.re = 0)
  /-- Just left of the sheet the cut makes a crossing. -/
  favourable : ∀ p ∈ pushBox, p.2 = 0 → p.1.re = 0 → ∀ᶠ q in 𝓝 p, q ∈ pushBox → q.2 = 0 →
    q.1.re < 0 → 0 < P.sign (e q) * (φ (e q)).im
  mouth_subset : ∀ x, P.height x = 0 → 0 ≤ F.core i x → x ∈ e '' pushBox
  core_left : ∀ j, ∀ p ∈ pushBox, 0 ≤ p.2 → 0 ≤ F.core j (e p) →
    j = i ∧ |p.1.im| < 1 / 2 ∧ p.1.re ∈ Ioo (-(3 / 2) : ℝ) (-(1 / 2))
  disc_narrow : ∀ p ∈ pushBox, 0 ≤ p.2 → e p ∈ discSet P F.core F.disc →
    |p.1.im| < 1 / 2 ∧ -(3 / 2) < p.1.re
  /-- Left of the sheet the discs run to the core inside the box. -/
  reach : ∀ p ∈ pushBox, 0 < p.2 → p.1.re < 0 → e p ∈ discSet P F.core F.disc → ∃ y,
    F.core i y = 0 ∧
      JoinedIn (discSet P F.core F.disc ∩ e '' {q ∈ pushBox | 0 < q.2 ∧ q.1.re < 0}) (e p) y
  injective : Injective c
  abs_lt : ∀ j, |c j| < 1 / 2
  disc_iff : ∀ p ∈ pushBox, 0 ≤ p.2 → -(1 / 2) ≤ p.1.re →
    (e p ∈ discSet P F.core F.disc ↔ p.1.im ∈ range c)

/-- `F'` is the frame of the child `P'` that `eventually_exists_childFrame` makes from `F`. -/
def Frame.IsFrameOfChild (F : Frame O P) {P' : Piece N} (F' : Frame O P') : Prop :=
  F'.disc = F.disc ∧
    (∃ e : Fin F'.card → Fin F.card, Injective e ∧
      (∀ j, F'.core j = F.core (e j) ∧ F'.label j = F.label (e j)) ∧
      range e = {i | ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty}) ∧
    discSet P' F'.core F'.disc = P'.side ∩ discSet P F.core F.disc

/-- `F'` is a frame of the child `P'` with the cores of `F` that reach it and some of what the
discs of `F` are there, among it all that reaches a core there. -/
def Frame.IsPrunedFrameOfChild (F : Frame O P) {P' : Piece N} (F' : Frame O P') : Prop :=
  (∃ e : Fin F'.card → Fin F.card, Injective e ∧
    (∀ j, F'.core j = F.core (e j) ∧ F'.label j = F.label (e j)) ∧
    range e = {i | ({x | 0 ≤ F.core i x} ∩ P'.side).Nonempty}) ∧
  discSet P' F'.core F'.disc ⊆ P'.side ∩ discSet P F.core F.disc ∧
  ∀ S, IsPreconnected S → S ⊆ P'.side ∩ discSet P F.core F.disc →
    (∃ i, (S ∩ {y | F.core i y = 0}).Nonempty) → S ⊆ discSet P' F'.core F'.disc

/-- The frame of a child with all of the discs is one with some of them. -/
theorem Frame.IsFrameOfChild.isPruned {F : Frame O P} {P' : Piece N} {F' : Frame O P'}
    (h : F.IsFrameOfChild F') : F.IsPrunedFrameOfChild F' :=
  ⟨h.2.1, h.2.2.le, fun _ _ hS _ => hS.trans h.2.2.ge⟩

/-- A screen stays where the discs near it stay. -/
theorem Frame.AgreesNear.arcs {F F' : Frame O P} {φ : N → ℂ} {K T : Set N}
    (hK : F.IsScreen φ K T) (h : F.AgreesNear F' K) :
    T ⊆ discSet P F'.core F'.disc ∩ φ ⁻¹' {1} ∧
      ∀ x ∈ T, ∀ᶠ y in 𝓝 x, y ∈ discSet P F'.core F'.disc → φ y = 1 → y ∈ T :=
  ⟨fun x hx => ⟨(h.2 x (hK.screen_subset hx).1).self_of_nhds.2 (hK.screen_subset hx).2.1,
    (hK.screen_subset hx).2.2⟩, fun x hx => by
    filter_upwards [hK.arcs x hx, h.2 x (hK.screen_subset hx).1] with y hy hy' hd
    exact hy (hy'.1 hd)⟩

/-- A frame that agrees near the box has the push pattern. -/
theorem Frame.AgreesNear.hasPushPattern {F F' : Frame O P} {φ : N → ℂ} {K : Set N}
    {i : Fin F.card} {n : ℕ} {c : Fin n → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (h : F.AgreesNear F' K) (hp : F.HasPushPattern φ i c e) (heK : e '' pushBox ∩ P.side ⊆ K) :
    ∃ i', F'.HasPushPattern φ i' c e ∧ F'.label i' = F.label i ∧
      {x | 0 ≤ F'.core i' x} = {x | 0 ≤ F.core i x} := by
  obtain ⟨σ, hσ⟩ := h.1
  have hset : ∀ j x, 0 ≤ F'.core j x ↔ 0 ≤ F.core (σ j) x := fun j x =>
    (Set.ext_iff.1 (hσ j).1 x)
  have hK : ∀ p ∈ pushBox, 0 ≤ p.2 → e p ∈ K := fun p hp' h0 =>
    heK ⟨mem_image_of_mem e hp', (le_iff_lt_or_eq.1 h0).elim
      (fun h => ((hp.isLevelChart.pos_iff _ (hp.box_subset hp')).2 h).le)
      fun h => ((hp.isLevelChart.eq_zero_iff _ (hp.box_subset hp')).2 h.symm).ge⟩
  have hdisc : ∀ p ∈ pushBox, 0 ≤ p.2 →
      (e p ∈ discSet P F'.core F'.disc ↔ e p ∈ discSet P F.core F.disc) := fun p hp' h0 =>
    (h.2 _ (hK p hp' h0)).self_of_nhds
  refine ⟨σ.symm i, ?_, by rw [(hσ _).2.2, σ.apply_symm_apply],
    by rw [(hσ _).1, σ.apply_symm_apply]⟩
  refine
    { isLevelChart := hp.isLevelChart
      box_subset := hp.box_subset
      off_sutures := hp.off_sutures
      sheet_iff := hp.sheet_iff
      favourable := hp.favourable
      mouth_subset := fun x hx hx' =>
        hp.mouth_subset x hx (by simpa using (hset _ x).1 hx')
      core_left := fun j p hp' h0 hj => ?_
      disc_narrow := fun p hp' h0 hd => hp.disc_narrow p hp' h0 ((hdisc p hp' h0).1 hd)
      reach := fun p hp' h0 hre hd => ?_
      injective := hp.injective
      abs_lt := hp.abs_lt
      disc_iff := fun p hp' h0 hre => (hdisc p hp' h0).trans (hp.disc_iff p hp' h0 hre) }
  · obtain ⟨h1, h2, h3⟩ := hp.core_left (σ j) p hp' h0 ((hset j _).1 hj)
    exact ⟨σ.injective (by simpa using h1), h2, h3⟩
  · obtain ⟨y, hy, hj⟩ := hp.reach p hp' h0 hre ((hdisc p hp' h0.le).1 hd)
    refine ⟨y, ?_, hj.mono ?_⟩
    · have := Set.ext_iff.1 (hσ (σ.symm i)).2.1 y
      rw [σ.apply_symm_apply] at this
      exact this.2 hy
    · rintro _ ⟨hz, q, ⟨hq, hq0, hqx⟩, rfl⟩
      exact ⟨(hdisc q hq hq0.le).2 hz, q, ⟨hq, hq0, hqx⟩, rfl⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- Where the body is smaller, so is its index. -/
theorem Frame.bodyIndex_le {F F' : Frame O P} {φ : N → ℂ} {T U : Set N}
    (hfin : (T ∩ P.edge).Finite) (hU : IsOpen U) (hTU : T ⊆ U)
    (h : F'.body T ∩ (P.sutures ∪ U) ⊆ F.body T) : F'.bodyIndex φ T ≤ F.bodyIndex φ T := by
  refine Nat.add_le_add (ncard_le_ncard (fun z hz => ⟨h ⟨hz.1, .inl hz.2⟩, hz.2⟩)
    (F.finite_discSet_inter_sutures.subset fun z hz => ⟨hz.1.1.1, hz.2⟩)) ?_
  refine ncard_le_ncard (fun r hr => ⟨hr.1, ?_⟩) (hfin.subset fun r hr => hr.1)
  exact (hr.2.and_eventually (hU.eventually_mem (hTU hr.1.1))).mono
    fun z hz => ⟨h ⟨hz.1.1, .inr hz.2⟩, hz.1.2⟩

end Canon.Sutured

end
