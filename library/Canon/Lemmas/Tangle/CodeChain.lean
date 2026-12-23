/-
Reidemeister's theorem for oriented tangle diagram codes.
-/
import Canon.Lemmas.Tangle.EventBigonChange
import Canon.Lemmas.Tangle.EventCurlChange
import Canon.Lemmas.Tangle.EventTriangleChange
import Canon.Lemmas.Tangle.HybridJoined
import Canon.Lemmas.Tangle.IsotopyChain
import Canon.Lemmas.Tangle.PresentsEnds
import Canon.Lemmas.Tangle.PresentsReparam
import Canon.Lemmas.Tangle.PresentsStable
import Canon.Lemmas.Tangle.PresentsUnique
import Canon.Lemmas.Tangle.ReadBigon
import Canon.Lemmas.Tangle.ReadCurl
import Canon.Lemmas.Tangle.ReadTriangle
import Canon.Lemmas.Tangle.RigidCollar
import Canon.Lemmas.Tangle.VerticalEndsGeneric

/-!
# Reidemeister's theorem for oriented tangle diagram codes

Two oriented codes of the plane diagrams of tangles that are isotopic with fixed end points are
joined by relabellings and oriented Reidemeister moves of codes.

The isotopy is made vertical near the two faces of the box and put in general position.  Between
two event times the members of the family have the same codes; at an event time the code of an
earlier member and the code of the hybrid differ by the move of the event, and the hybrid and the
later member have the same codes.

## Main definitions

* `TangleB.RawPD.IsPresentedMove`: a relabelling or a move between codes of plane diagrams of
  tangles.
* `TangleB.CodeJoined`: every code of the first tangle is joined to a code of the second.

## Main results

* `TangleB.RawPD.Presents.eqvGen_isPresentedMove`: Reidemeister's theorem for oriented tangle codes.
* `TangleB.RawPD.Presents.eqvGen_isCodeMove`: the same chain for two codes of tangles isotopic to a
  given one, as a chain of `TangleB.RawPD.IsCodeMove`.
* `TangleB.PD.Presents.eqvGen_isCodeMove`: the chain between the raw codes of two diagram codes.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {k l a b : ℕ}

/-- The oriented codes `X` and `Y` are codes of plane diagrams of tangles with `k` arcs and `l`
closed components, and they differ by a relabelling or `Y` is `X` with one Reidemeister move
applied. -/
def RawPD.IsPresentedMove (k l : ℕ) (X Y : Σ D : RawPD a b, D.Orientation) : Prop :=
  RawPD.IsCodeMove X Y ∧ (∃ S : TangleB k l, X.1.Presents X.2 S) ∧
    ∃ S : TangleB k l, Y.1.Presents Y.2 S

/-- Every oriented code of the plane diagram of `S` is joined to an oriented code of the plane
diagram of `S'` by relabellings and Reidemeister moves. -/
def CodeJoined (a b : ℕ) (S S' : TangleB k l) : Prop :=
  ∀ (D : RawPD a b) (o : D.Orientation), D.Presents o S →
    ∃ (D' : RawPD a b) (o' : D'.Orientation), D'.Presents o' S' ∧
      Relation.EqvGen (RawPD.IsPresentedMove k l) ⟨D, o⟩ ⟨D', o'⟩

/-- Every code of a tangle is joined to itself. -/
theorem CodeJoined.refl (S : TangleB k l) : CodeJoined a b S S :=
  fun D o h => ⟨D, o, h, Relation.EqvGen.refl _⟩

/-- Chains of moves between the codes of three tangles compose. -/
theorem CodeJoined.trans {S S' S'' : TangleB k l} (h : CodeJoined a b S S')
    (h' : CodeJoined a b S' S'') : CodeJoined a b S S'' := by
  intro D o hD
  obtain ⟨D', o', hD', hc⟩ := h D o hD
  obtain ⟨D'', o'', hD'', hc'⟩ := h' D' o' hD'
  exact ⟨D'', o'', hD'', hc.trans _ _ _ hc'⟩

/-- A finite chain of tangles whose codes are joined step by step joins the codes of its first
and last member. -/
theorem codeJoined_of_reflTransGen {S S' : TangleB k l}
    (h : Relation.ReflTransGen (CodeJoined a b) S S') : CodeJoined a b S S' := by
  induction h with
  | refl => exact CodeJoined.refl S
  | tail _ h ih => exact ih.trans h

/-- An isotopy of plane diagrams keeps the codes. -/
theorem GenericJoined.codeJoined {S S' : TangleB k l} (h : S.GenericJoined S') :
    CodeJoined a b S S' :=
  fun D o hD => ⟨D, o, hD.of_genericJoined h, Relation.EqvGen.refl _⟩

/-- An isotopy of plane diagrams is an isotopy with fixed end points. -/
theorem GenericJoined.fixedEndIsotopic {S S' : TangleB k l} (h : S.GenericJoined S') :
    S.FixedEndIsotopic S' := by
  obtain ⟨F, hF, hE, -, h0, h1⟩ := h
  exact ⟨F, hF, hE, h0, h1⟩

/-- The members of a family over an interval of times at which all members are in generic
position are joined by an isotopy of plane diagrams. -/
theorem genericJoined_of_forall_hasGenericProjection {F : ℝ → TangleB k l}
    (hF : IsSmoothFamily F) (hE : HasFixedEnds F) {s t : ℝ} (hst : s ≤ t)
    (hgen : ∀ u ∈ Icc s t, (F u).HasGenericProjection) : (F s).GenericJoined (F t) := by
  have hρ : ContDiff ℝ ∞ fun u : ℝ => s + u * (t - s) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  refine ⟨fun u => F (s + u * (t - s)), hF.comp hρ, hE.comp _, fun u hu => hgen _ ⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [hu.1, hu.2]
  · nlinarith [hu.1, hu.2]
  · simp only [zero_mul, add_zero]
    exact IsReparam.refl _
  · simp only [one_mul, add_sub_cancel]
    exact IsReparam.refl _

/-- Adding a curl is a move of the codes. -/
theorem IsCurlChange.codeJoined {S S' : TangleB k l} {x : Fin k ⊕ Fin l} {lo hi τ₁ τ₂ : ℝ}
    (h : IsCurlChange S S' x lo hi τ₁ τ₂) : CodeJoined a b S S' := by
  intro D o hD
  obtain ⟨D', o', hD'⟩ := h.base.exists_presents hD
  exact ⟨D', o', hD', Relation.EqvGen.rel _ _
    ⟨Or.inr (Or.inl (h.addsOrientedCurl hD hD')), ⟨S, hD⟩, ⟨S', hD'⟩⟩⟩

/-- Removing a curl is a move of the codes. -/
theorem IsCurlChange.codeJoined' {S S' : TangleB k l} {x : Fin k ⊕ Fin l} {lo hi τ₁ τ₂ : ℝ}
    (h : IsCurlChange S S' x lo hi τ₁ τ₂) : CodeJoined a b S' S := by
  intro D o hD
  obtain ⟨D', o', hD'⟩ := h.base.exists_presents' hD
  exact ⟨D', o', hD', Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    ⟨Or.inr (Or.inl (h.addsOrientedCurl hD' hD)), ⟨S, hD'⟩, ⟨S', hD⟩⟩)⟩

/-- Pushing a strand over another is a move of the codes. -/
theorem IsBigonChange.codeJoined {S S' : TangleB k l} {x : Fin 2 → Fin k ⊕ Fin l}
    {lo hi σ τ : Fin 2 → ℝ} (h : IsBigonChange S S' x lo hi σ τ) : CodeJoined a b S S' := by
  intro D o hD
  obtain ⟨D', o', hD'⟩ := h.base.exists_presents hD
  exact ⟨D', o', hD', Relation.EqvGen.rel _ _
    ⟨Or.inr (Or.inr (Or.inl (h.addsOrientedBigon hD hD'))), ⟨S, hD⟩, ⟨S', hD'⟩⟩⟩

/-- Pulling a strand back from over another is a move of the codes. -/
theorem IsBigonChange.codeJoined' {S S' : TangleB k l} {x : Fin 2 → Fin k ⊕ Fin l}
    {lo hi σ τ : Fin 2 → ℝ} (h : IsBigonChange S S' x lo hi σ τ) : CodeJoined a b S' S := by
  intro D o hD
  obtain ⟨D', o', hD'⟩ := h.base.exists_presents' hD
  exact ⟨D', o', hD', Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    ⟨Or.inr (Or.inr (Or.inl (h.addsOrientedBigon hD' hD))), ⟨S, hD'⟩, ⟨S', hD⟩⟩)⟩

/-- Moving a strand across a crossing is a move of the codes. -/
theorem IsTriangleChange.codeJoined {S S' : TangleB k l} {x : Fin 3 → Fin k ⊕ Fin l}
    {lo hi : Fin 3 → ℝ} {p p' : Fin 3 → Fin 3 → ℝ} (h : IsTriangleChange S S' x lo hi p p') :
    CodeJoined a b S S' := by
  intro D o hD
  obtain ⟨D', o', hD'⟩ := h.base.exists_presents hD
  exact ⟨D', o', hD', Relation.EqvGen.rel _ _
    ⟨Or.inr (Or.inr (Or.inr (h.flipsOrientedTriangle hD hD'))), ⟨S, hD⟩, ⟨S', hD'⟩⟩⟩

/-- **Codes along a generic isotopy.**  Along a collared smooth family of tangles with fixed end
points which is in generic position except at finitely many event times, every code of the first
member is joined to a code of the last member by relabellings and Reidemeister moves. -/
theorem codeJoined_of_events {G : ℝ → TangleB k l} (hG : IsSmoothFamily G) (hE : HasFixedEnds G)
    {η ζ : ℝ} (hcol : IsCollared G η ζ) {S : Finset ℝ} (hS : ∀ e ∈ S, 0 < e ∧ e < 1)
    (hgen : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → (G u).HasGenericProjection)
    (hevt : ∀ e ∈ S, IsEventTime G e) : CodeJoined a b (G 0) (G 1) := by
  refine codeJoined_of_reflTransGen
    (reflTransGen_of_finite_exceptions hS (fun s t hs hst ht hfree => ?_) fun e he => ?_)
  · exact Relation.ReflTransGen.single
      (genericJoined_of_forall_hasGenericProjection hG hE hst fun u hu =>
        hgen u ⟨hs.trans hu.1, hu.2.trans ht⟩ (hfree u hu)).codeJoined
  · obtain ⟨x, hx⟩ := hevt e he
    have hstrip := (hx.mem_strip hcol).1
    -- the move at the event, between an earlier member and the hybrid
    have key : ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
        (∀ y ∈ Metric.closedBall x ρ, χ y = 1) → (∀ y, y ∉ Metric.ball x (2 * ρ) → χ y = 0) →
        (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) →
        ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ → (G s).HasGenericProjection →
          ∀ H : TangleB k l, IsHybrid G e χ (s, t) H → H.HasGenericProjection →
            CodeJoined a b (G s) H := by
      rcases hx.2 with ⟨c, t₀, hcusp, rfl⟩ | ⟨c₁, t₁, c₂, t₂, htan, rfl⟩ | ⟨c, t, htri, rfl⟩
      · obtain ⟨ρ₀, hρ₀, H0⟩ := hcusp.exists_isCurlChange hG hstrip
        refine ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ h1 h0 h01 => ?_⟩
        obtain ⟨δ, hδ, H1⟩ := H0 ρ hρ hρle χ hχ h1 h0 h01
        refine ⟨δ, hδ, fun s t hs hse het ht hgs H hH hHg => ?_⟩
        obtain ⟨lo, hi, τ₁, τ₂, hch | hch⟩ := H1 s t hs hse het ht hgs H hH hHg
        · exact hch.codeJoined
        · exact hch.codeJoined'
      · obtain ⟨ρ₀, hρ₀, H0⟩ := htan.exists_isBigonChange hG hstrip
        refine ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ h1 h0 h01 => ?_⟩
        obtain ⟨δ, hδ, H1⟩ := H0 ρ hρ hρle χ hχ h1 h0 h01
        refine ⟨δ, hδ, fun s t hs hse het ht hgs H hH hHg => ?_⟩
        obtain ⟨y, lo, hi, σ, τ, hch | hch⟩ := H1 s t hs hse het ht hgs H hH hHg
        · exact hch.codeJoined
        · exact hch.codeJoined'
      · obtain ⟨ρ₀, hρ₀, H0⟩ := htri.exists_isTriangleChange hG hstrip
        refine ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ h1 h0 h01 => ?_⟩
        obtain ⟨δ, hδ, H1⟩ := H0 ρ hρ hρle χ hχ h1 h0 h01
        refine ⟨δ, hδ, fun s t hs hse het ht hgs H hH hHg => ?_⟩
        obtain ⟨y, lo, hi, p, p', hch⟩ := H1 s t hs hse het ht hgs H hH hHg
        exact hch.codeJoined
    obtain ⟨ρ₀, hρ₀, H0⟩ := key
    obtain ⟨χ, hχc, hχ1, hχ0, hχ01⟩ := exists_contDiff_bump_square x hρ₀
    obtain ⟨δ₄, hδ₄, H1⟩ := H0 ρ₀ hρ₀ le_rfl χ hχc hχ1 hχ0 hχ01
    have h3 := eventually_exists_isHybrid_genericJoined hG hE hρ₀ hχc
      (fun y hy => hχ1 y (Metric.ball_subset_closedBall hy)) hx.1
    obtain ⟨ε, hε, h3'⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨min δ₄ ε, lt_min hδ₄ hε, fun s t hs0 ht1 hs hse het ht hst => ?_⟩
    have hsS : s ∉ S := fun hsS => (hst s ⟨le_rfl, hse.le.trans het.le⟩ hsS).not_lt hse
    have htS : t ∉ S := fun htS => (hst t ⟨hse.le.trans het.le, le_rfl⟩ htS).not_gt het
    have hgs := hgen s ⟨hs0, hse.le.trans (het.le.trans ht1)⟩ hsS
    have hgt := hgen t ⟨hs0.trans (hse.le.trans het.le), ht1⟩ htS
    have hdist : dist (s, t) (e, e) < ε := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith [min_le_right δ₄ ε]
      · rw [abs_of_nonneg (by linarith)]
        linarith [min_le_right δ₄ ε]
    obtain ⟨H, hH, hHg, hHj⟩ := h3' hdist hgt
    have hM := H1 s t (by linarith [min_le_left δ₄ ε]) hse het (by linarith [min_le_left δ₄ ε])
      hgs H hH hHg
    exact Relation.ReflTransGen.head hM (Relation.ReflTransGen.single hHj.codeJoined)

/-- **Reidemeister's theorem for oriented tangle diagram codes.**  Two oriented codes of the
plane diagrams of tangles that are isotopic with fixed end points are joined by relabellings and
oriented Reidemeister moves of codes, through codes of plane diagrams of tangles. -/
theorem RawPD.Presents.eqvGen_isPresentedMove {T T' : TangleB k l} {D D' : RawPD a b}
    {o : D.Orientation} {o' : D'.Orientation} (h : D.Presents o T) (h' : D'.Presents o' T')
    (hiso : T.FixedEndIsotopic T') :
    Relation.EqvGen (RawPD.IsPresentedMove k l) ⟨D, o⟩ ⟨D', o'⟩ := by
  -- both tangles are made vertical near their end points
  obtain ⟨Tv, hTv, hv⟩ := h.1.exists_genericJoined_hasVerticalEnds
  obtain ⟨Tv', hTv', hv'⟩ := h'.1.exists_genericJoined_hasVerticalEnds
  have hDv : D.Presents o Tv := h.of_genericJoined hTv
  have hDv' : D'.Presents o' Tv' := h'.of_genericJoined hTv'
  obtain ⟨F₀, hF₀, hE₀, hr0, hr1⟩ :=
    (hTv.fixedEndIsotopic.symm.trans hiso).trans hTv'.fixedEndIsotopic
  have hg0 : (F₀ 0).HasGenericProjection := hr0.hasGenericProjection hDv.1
  have hg1 : (F₀ 1).HasGenericProjection := hr1.symm.hasGenericProjection hDv'.1
  -- vertical collars
  obtain ⟨G₁, hG₁, hE₁, hG₁0, hG₁1, η, ζ, hcol₁⟩ :=
    exists_isCollared_family hF₀ hE₀ (hr0.hasVerticalEnds hv) (hr1.symm.hasVerticalEnds hv')
  -- general position
  obtain ⟨G, hG, hE, hG0, hG1, ⟨η', ζ', hcol⟩, S, hS, hgen, hevt⟩ :=
    exists_generic_family hG₁ hE₁ hcol₁ (fun u hu => (hG₁0 u hu).trans (hG₁0 0 le_rfl).symm)
      (fun u hu => (hG₁1 u hu).trans (hG₁1 1 le_rfl).symm) (by rw [hG₁0 0 le_rfl]; exact hg0)
      (by rw [hG₁1 1 le_rfl]; exact hg1)
  have hG0' : G 0 = F₀ 0 := hG0.trans (hG₁0 0 le_rfl)
  have hG1' : G 1 = F₀ 1 := hG1.trans (hG₁1 1 le_rfl)
  -- the chain along the family
  have hD0 : D.Presents o (G 0) := by
    rw [hG0']
    exact hDv.of_isReparam hr0
  obtain ⟨D₂, o₂, hD₂, hc⟩ := codeJoined_of_events (a := a) (b := b) hG hE hcol hS hgen hevt D o hD0
  have hD₂' : D₂.Presents o₂ Tv' := by
    rw [hG1'] at hD₂
    exact hD₂.of_isReparam hr1
  exact hc.trans _ _ _ (Relation.EqvGen.rel _ _
    ⟨Or.inl (hD₂'.isoCarrying hDv'), ⟨Tv', hD₂'⟩, ⟨T', h'⟩⟩)

/-- **Reidemeister's theorem for oriented tangle diagram codes**, for codes of tangles isotopic
to a given one: two oriented codes of the plane diagrams of tangles that are isotopic with fixed
end points to one tangle are joined by relabellings, oriented Reidemeister moves of codes and
their inverses. -/
theorem RawPD.Presents.eqvGen_isCodeMove (L : TangleB k l) (D D' : RawPD a b) (o : D.Orientation)
    (o' : D'.Orientation) (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) :
    Relation.EqvGen (RawPD.IsCodeMove (a := a) (b := b)) ⟨D, o⟩ ⟨D', o'⟩ := by
  obtain ⟨T, hT, h⟩ := hD
  obtain ⟨T', hT', h'⟩ := hD'
  exact Relation.EqvGen.mono (fun _ _ hXY => hXY.1) _ _
    (h.eqvGen_isPresentedMove h' (hT.symm.trans hT'))

/-- **Reidemeister's theorem for oriented tangle diagram codes**, for diagram codes: the raw codes
of two oriented diagram codes of tangles that are isotopic with fixed end points to one tangle
are joined by relabellings, oriented Reidemeister moves of codes and their inverses.  The codes
along the chain are raw codes. -/
theorem PD.Presents.eqvGen_isCodeMove (L : TangleB k l) (D D' : PD a b) (o : D.Orientation)
    (o' : D'.Orientation) (hD : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D.Presents o T)
    (hD' : ∃ T : TangleB k l, L.FixedEndIsotopic T ∧ D'.Presents o' T) :
    Relation.EqvGen (RawPD.IsCodeMove (a := a) (b := b)) ⟨D.toRaw, o.toRaw⟩
      ⟨D'.toRaw, o'.toRaw⟩ :=
  RawPD.Presents.eqvGen_isCodeMove L D.toRaw D'.toRaw o.toRaw o'.toRaw
    (hD.imp fun T h => ⟨h.1, (PD.presents_toRaw D o T).2 h.2⟩)
    (hD'.imp fun T h => ⟨h.1, (PD.presents_toRaw D' o' T).2 h.2⟩)

end TangleB
