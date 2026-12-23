/-
The value of a reading of a web.
-/
import Canon.Lemmas.Skein.SLnCounit.Approximation
import Canon.Lemmas.Skein.SLnCounit.Invariance
import Canon.Lemmas.Skein.SLnCounit.Renumbering

/-!
# The value of a reading of a web

All shaped drawings close enough to a reading of a web are drawings of webs with one value, the
value of the reading.  It is constant along continuous families of readings of webs.

## Main definitions

* `Skein.SLnCounit.readingVal`: the value of a reading.

## Main results

* `Skein.SLnCounit.readingVal_eq`: it is the value of the drawings close to the reading.
* `Skein.SLnCounit.readingVal_eq_goodVal`: a drawing of a web has the value of its reading.
* `Skein.SLnCounit.readingVal_eq_of_family`: invariance along families.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n} {γ : Reading N}

omit [NeZero n] in
/-- Closeness within a bound is closeness within every larger one. -/
theorem Reading.Near.mono {m m' : ℝ} {D : Drawing N} (h : γ.Near m D) (hm : m ≤ m') :
    γ.Near m' D :=
  ⟨fun i s hs => ⟨(h.1 i s hs).1.trans_le hm, (h.1 i s hs).2.1.trans_le hm,
      (h.1 i s hs).2.2.trans_le hm⟩,
    fun j s hs => ⟨(h.2 j s hs).1.trans_le hm, (h.2 j s hs).2.1.trans_le hm,
      (h.2 j s hs).2.2.trans_le hm⟩⟩

omit [NeZero n] in
/-- Combinations of two shaped drawings have a common margin of straightness. -/
theorem exists_straight_lineMap {D D' : Drawing N} (hD : D.IsShaped) (hD' : D'.IsShaped) :
    ∃ δ > (0 : ℝ), ∀ (t : ℝ) (x : Fin N.edges × Bool) (s : ℝ), |s - endTime x.2| ≤ δ →
      (D.lineMap D' t).edge x.1 s = (D.lineMap D' t).reading.pos x +
          (s - endTime x.2) • (D.lineMap D' t).reading.vel x ∧
        (D.lineMap D' t).edgeFraming x.1 s = (D.lineMap D' t).reading.frame x := by
  obtain ⟨δ, hδ, h⟩ := hD.straight
  obtain ⟨δ', hδ', h'⟩ := hD'.straight
  refine ⟨min δ δ', lt_min hδ hδ', fun t x s hs => ?_⟩
  obtain ⟨e₁, e₂⟩ := h x s (hs.trans (min_le_left _ _))
  obtain ⟨f₁, f₂⟩ := h' x s (hs.trans (min_le_right _ _))
  constructor
  · show (1 - t) • D.edge x.1 s + t • D'.edge x.1 s =
      ((1 - t) • D.reading.pos x + t • D'.reading.pos x) +
        (s - endTime x.2) • (D.lineMap D' t).reading.edgeVel x.1 (endTime x.2)
    rw [e₁, f₁, Drawing.edgeVel_lineMap hD.toIsSmooth hD'.toIsSmooth]
    simp only [Reading.vel]
    module
  · show (1 - t) • D.edgeFraming x.1 s + t • D'.edgeFraming x.1 s = _
    rw [e₂, f₂]
    rfl

/-- Close drawings of a web have one value. -/
theorem goodVal_eq_of_near {m : ℝ} (h : ∀ D : Drawing N, γ.Near m D → D.IsShaped → D.IsGood)
    {D D' : Drawing N} (hn : γ.Near m D) (hD : D.IsShaped) (hn' : γ.Near m D')
    (hD' : D'.IsShaped) : goodVal v D = goodVal v D' := by
  obtain ⟨δ, hδ, hst⟩ := exists_straight_lineMap hD hD'
  have hmem : ∀ t, smoothStep 0 1 t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg 0 1 t, smoothStep_le_one 0 1 t⟩
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothStep 0 1 p.1 :=
    (contDiff_smoothStep 0 1).comp contDiff_fst
  have hcomb : ∀ {f g : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - smoothStep 0 1 p.1) • f p.2 + smoothStep 0 1 p.1 • g p.2 :=
    fun hf hg => ((contDiff_const.sub hw).smul (hf.comp contDiff_snd)).add
      (hw.smul (hg.comp contDiff_snd))
  have key := goodVal_eq_of_path v (D := fun t => D.lineMap D' (smoothStep 0 1 t)) hδ
    (fun t => h _ (hn.lineMap hn' hD.toIsSmooth hD'.toIsSmooth (hmem t))
      (hD.lineMap hD' (hmem t)))
    (fun t => hst _)
    (fun t C =>
      { loop_contDiffAt := fun i s =>
          (hcomb (hD.loop_contDiff i) (hD'.loop_contDiff i)).contDiffAt
        loopFraming_contDiffAt := fun i s =>
          (hcomb (hD.loopFraming_contDiff i) (hD'.loopFraming_contDiff i)).contDiffAt
        edge_contDiffAt := fun j s =>
          (hcomb (hD.edge_contDiff j) (hD'.edge_contDiff j)).contDiffAt
        edgeFraming_contDiffAt := fun j s =>
          (hcomb (hD.edgeFraming_contDiff j) (hD'.edgeFraming_contDiff j)).contDiffAt
        up_contDiffAt := fun _ => contDiffAt_const
        angle_contDiffAt := fun _ => contDiffAt_const }) 0 1
  simpa [smoothStep_of_le zero_lt_one, smoothStep_of_ge zero_lt_one, Drawing.lineMap_zero,
    Drawing.lineMap_one] using key

/-- The shaped drawings close to a reading of a web have a common value. -/
theorem Reading.IsWeb.exists_goodVal (hγ : γ.IsWeb) :
    ∃ (x : ValHom v N) (m : ℝ), 0 < m ∧
      ∀ D : Drawing N, γ.Near m D → D.IsShaped → D.IsGood ∧ goodVal v D = x := by
  obtain ⟨m, hm, hgood⟩ := hγ.exists_pos_forall_isGood
  obtain ⟨D₀, hn₀, hD₀⟩ := hγ.exists_near_isShaped hm
  exact ⟨_, m, hm, fun D hn hD => ⟨hgood D hn hD, goodVal_eq_of_near v hgood hn hD hn₀ hD₀⟩⟩

open Classical in
/-- **The value of a reading**: the common value of the shaped drawings close to it, zero if it
does not read a web. -/
def readingVal (γ : Reading N) : ValHom v N :=
  if h : γ.IsWeb then (h.exists_goodVal v).choose else 0

/-- **The value of a reading is that of the drawings close to it.** -/
theorem readingVal_eq (hγ : γ.IsWeb) :
    ∃ m > (0 : ℝ), ∀ D : Drawing N, γ.Near m D → D.IsShaped →
      D.IsGood ∧ goodVal v D = readingVal v γ := by
  rw [readingVal, dif_pos hγ]
  exact (hγ.exists_goodVal v).choose_spec

/-- **The value of a drawing of a web is that of its reading.** -/
theorem readingVal_eq_goodVal {D : Drawing N} (hD : D.IsGood) :
    readingVal v D.reading = goodVal v D := by
  obtain ⟨m, hm, h⟩ := readingVal_eq v hD.isWeb_reading
  refine (h D ⟨fun i s _ => ?_, fun j s _ => ?_⟩ hD.toIsShaped).2.symm <;>
    simp [Drawing.reading, hm]

/-- **The value of a reading is that of a resolved drawing.** -/
theorem exists_resolved_eq_readingVal (hγ : γ.IsWeb) :
    ∃ (D : Drawing N) (C : Choice N) (η : ℝ)
      (T : Diagram (∅ : Boundary (SLnSkein.VectorCat R n v)) (topBoundary v N)),
      T.shape = resolvedShape v D C η ∧ readingVal v γ = T.presentedVal
        (SLnSkein.VectorCat.isRibbon_twist v) Boundary.isCentred_empty
        (isCentred_topBoundary v N) := by
  obtain ⟨m, hm, hval⟩ := readingVal_eq v hγ
  obtain ⟨D, hn, hD⟩ := hγ.exists_near_isShaped hm
  obtain ⟨hgood, hval⟩ := hval D hn hD
  obtain ⟨up, hup⟩ := IsUp.exists_isUp hgood
  obtain ⟨C, hC, -⟩ := hup.exists_isAdapted hgood
  obtain ⟨δ, r, hev⟩ := drawingVal_eq (R := R) v hgood hC
  obtain ⟨η, hfit, hη⟩ := hev.exists
  obtain ⟨T, hT⟩ := hfit.exists_diagram v
  refine ⟨D, C, η, T, hT, ?_⟩
  rw [← hval, ← drawingVal_eq_goodVal v hgood hC, ← hη, shapeVal_eq v hT]

/-- Near a parameter of a continuous family of readings of webs the value is constant. -/
theorem eventually_readingVal_eq {U : Type*} [TopologicalSpace U] {Γ : U → Reading N} {K : Set U}
    (hΓ : Reading.IsContinuousFamily Γ K) (hweb : ∀ u ∈ K, (Γ u).IsWeb) {u₀ : U} (hu₀ : u₀ ∈ K) :
    ∀ᶠ u in 𝓝[K] u₀, readingVal v (Γ u) = readingVal v (Γ u₀) := by
  obtain ⟨m₀, hm₀, h₀⟩ := readingVal_eq v (hweb u₀ hu₀)
  filter_upwards [Reading.eventually_near_of_near hΓ hu₀ (half_lt_self hm₀), self_mem_nhdsWithin]
    with u hu hK
  obtain ⟨m, hm, h⟩ := readingVal_eq v (hweb u hK)
  obtain ⟨D, hn, hD⟩ := (hweb u hK).exists_near_isShaped (lt_min hm (half_pos hm₀))
  rw [← (h D (hn.mono (min_le_left _ _)) hD).2,
    ← (h₀ D (hu D (hn.mono (min_le_right _ _))) hD).2]

/-- **The value is constant along continuous families of readings of webs.** -/
theorem readingVal_eq_of_family {U : Type*} [TopologicalSpace U] {Γ : U → Reading N} {K : Set U}
    (hK : IsPreconnected K) (hΓ : Reading.IsContinuousFamily Γ K) (hweb : ∀ u ∈ K, (Γ u).IsWeb)
    {a b : U} (ha : a ∈ K) (hb : b ∈ K) : readingVal v (Γ a) = readingVal v (Γ b) :=
  hK.induction₂ (fun x y => readingVal v (Γ x) = readingVal v (Γ y))
    (fun _ hx => (eventually_readingVal_eq v hΓ hweb hx).mono fun _ e => e.symm)
    (fun _ _ _ _ _ _ e e' => e.trans e') (fun _ _ _ _ e => e.symm) ha hb

end Skein.SLnCounit

end
