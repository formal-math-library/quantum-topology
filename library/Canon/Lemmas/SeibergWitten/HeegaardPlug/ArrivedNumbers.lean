/-
Ends that arrive at a stop have the numbers of the reference ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RepresentedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RotatedSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SecondExchangeGauge
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Arrived ends represent static ends

Two monopoles, one for each copy of a plug, arrive at a stop near static curves which have the
limits of the reference curves. The static ends of the stop have reference paths, and for all large
multiples of the one-form gauge transformations carry them to the paths of the arrived ends. The
number of a pair of paths does not change on the way, up to a sign of the degree. So the arrived
ends represent the static ends of the stop.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.StripLabel.exists_representEnds`: **arrived ends
  represent the static ends of their stop.**
* `SeibergWitten.HeegaardPlug.holdsWithScale_representEnds`: the same for all fine fields.
-/

open Filter FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold Metric MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open FurtherProofs.MonopoleKnot.SliceDatum
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section Field

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d} {n₀ : ℕ}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

/-- The inverse operators on a wide strip. -/
private theorem injective_and_denseRange {g : ℕ} {Z : StripSize g} (h : Z.α < Z.β) :
    Function.Injective Z.green ∧ DenseRange Z.green := by
  have h1 := isSymmetric_intervalInverse (d := g) h subset_rfl
  have h2 := injective_intervalInverse (d := g) h
  exact ⟨(dilatedPath Z.c_pos).injective.comp <| (injective_timeGreen h1 h2).comp
    (dilatedPath Z.c_pos).symm.injective, (dilatedPath Z.c_pos).surjective.denseRange.comp
      ((denseRange_timeGreen h1 h2).comp (dilatedPath Z.c_pos).symm.surjective.denseRange
        (timeGreen _).continuous) (dilatedPath Z.c_pos).continuous⟩

/-- The bounds of an arrived end may be larger. -/
theorem AlignedField.IsArrivedEnd.mono {r C C' δ₁ δ₂ : ℝ} {G : ExactField (-o)} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V} {β : (Q.datum v).ZeroTerm}
    {X y x e} (h : N.IsArrivedEnd s m r C δ₁ G Z β X y x e) (hC : C ≤ C') (hδ : δ₁ ≤ δ₂) :
    N.IsArrivedEnd s m r C' δ₂ G Z β X y x e where
  __ := h
  exists_gauge := by
    obtain ⟨γ, hγ, hγ1, y₁, hy₁, ⟨A', φ', V', hV, hX, hA⟩, s₁, h1, h2, h3, h4, h5⟩ := h.exists_gauge
    have h6 : C / √r ≤ C' / √r := div_le_div_of_nonneg_right hC (Real.sqrt_nonneg r)
    exact ⟨γ, hγ, hγ1, y₁, hy₁, ⟨A', φ', V', { hV with
      norm_snd_le := fun y => (hV.norm_snd_le y).trans
        (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg r)) }, { hX with
      norm_sub_le := fun p hp => ⟨(hX.norm_sub_le p hp).1.trans hδ,
        (hX.norm_sub_le p hp).2.trans hδ⟩ }, hA⟩, s₁, h1, h2, h3, h4.trans h6, h5.trans h6⟩

/-- An arrived end sees the frame and the field only. -/
theorem AlignedField.IsArrivedEnd.congr {r C δ₁ : ℝ} {G G' : ExactField (-o)} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V} {v : V} {β : (Q.datum v).ZeroTerm}
    {X y x e} (h : N.IsArrivedEnd s m r C δ₁ G Z β X y x e) (hG : G.frame = G'.frame)
    (hG' : G.field = G'.field) : N.IsArrivedEnd s m r C δ₁ G' Z β X y x e := by
  obtain ⟨f, b, a, h1, h2, h3, h4⟩ := G
  obtain ⟨f', b', a', h1', h2', h3', h4'⟩ := G'
  obtain rfl : f = f' := hG
  obtain rfl : b = b' := hG'
  exact ⟨⟨h.frame_eq, h.isLimitAt, h.start_eq, h.isPairOperator⟩, h.exists_gauge⟩

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The field of the plug in the frame of the data. -/
private theorem eq_inFrame {G G₀ : ExactField (-o)} {f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (h : f = fun k y => -G₀.frame k y) (hG : G.form = N.form) (hf : f = fun k y => -G.frame k y) :
    G = N.inFrame G₀ :=
  ExactField.eq_of_form_eq (funext₂ fun k y =>
    neg_injective (congrFun (congrFun (hf.symm.trans h) k) y)) hG

omit [ConnectedSpace Y] in
/-- A label has a line at rest. -/
private theorem exists_isLine {k : ℕ} {l : N.StripLabel Ω s n₀ m}
    (hl : N.IsEndCurve Ω s k m l.1.1 l.curve) (hZ : N.IsStripSize s Z)
    (hk : Z.toStripBounds.IsAtLeast k) :
    ∃ Λ : N.PlugLine s Z vortexProfile l.1.1.1.isFrame fun y => l.1.1.1.vector (m y) y,
      l.IsLine Λ :=
  (hl.exists_line hZ hk).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Arrived ends represent the static ends of their stop**, for all large multiples of the
one-form. -/
theorem AlignedField.StripLabel.exists_representEnds
    (hP : Z.HasPartnerPaths.{0} vortexProfile Z.cutoff)
    (hR : Z.HasRestingBounds vortexProfile Z.cutoff) (hN : N.IsExchangeScale s Z) {k₁ : ℕ}
    (hk₁ : Z.toStripBounds.IsAtLeast k₁) (hσ : N.AreStripSigns Ω s n₀ m Z (N.stripSigns Ω s n₀ m Z))
    (hσ' : ∀ {k l : N.StripLabel Ω s n₀ m}, k.turns = l.turns → k.term Z = l.term Z →
      IsStaticSign 1 Z.green (fun _ => k.term Z) (N.stripSigns Ω s n₀ m Z k l))
    (hB : 1 / 10 < B) (hH : H.core < B) (hs : s.handle.IsRaised H s.left s.right)
    (hA : Disjoint A (F.short.image F.short.radius)) (hμ : μ ≤ 1)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hm : ∀ y, m y ⬝ᵥ m y = 1)
    (hmc : ∃ a, ∀ i, ∀ y ∈ (N.handle i).target, m y = a) {l l' : N.StripLabel Ω s n₀ m}
    (hl : N.IsEndCurve Ω s k₁ m l.1.1 l.curve) (hl' : N.IsEndCurve Ω s k₁ m l'.1.1 l'.curve)
    (h0 : l.1.2 = 0) (h0' : l'.1.2 = 0) {X X' : WideCurve Y (E.genus + 1 - 1)}
    (hX : X.HasSameEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z l.curve.curve)
    (hX' : X'.HasSameEnd l'.1.1.1.isFrame (fun y => l'.1.1.1.vector (m y) y) Z l'.curve.curve)
    (C : ℝ) : ∃ δ₁ > 0, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Q Q' : DataPath Y V} {v : V}, Q.direction = m → Q'.direction = m →
      ∀ {β β' C₀ J K} {G G' : ExactField (-o)}, β.toLinearMap.IsSymmetric →
      β'.toLinearMap.IsSymmetric → ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ((Q'.datum v).line (.const ℝ β')).IsInvertible → G.form = N.form → G'.form = N.form →
      (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v = fun k y => -G'.frame k y) →
      (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft) → N.IsExchange s Z G G' C₀ β β' J K →
      ∀ {k k' : N.StripLabel Ω s n₀ m}, k.turns = l.turns → k'.turns = l'.turns →
      k.term Z = l.term Z → k'.term Z = l'.term Z → ∀ {y y' x x' a a'} {i : ℤ},
        N.IsArrivedEnd s m r C δ₁ l.1.1.1 Z β X y x a →
        N.IsArrivedEnd s m r C δ₁ l'.1.1.1 Z β' X' y' x' a' →
        (∃ g ∈ gaugeGroup Y, gaugeField l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) g
          (l.curve.monopole r) = y) →
        (∃ g ∈ gaugeGroup Y, gaugeField l'.1.1.1.isFrame (fun y => l'.1.1.1.vector (m y) y) g
          (l'.curve.monopole r) = y') →
        (Q'.datum v).HasDegree (reverseField (fun _ => y') 0) i →
        N.RepresentEnds Ω n₀ s m r Z β β' J K l.1.1 l'.1.1 i k k' x x' (a.path (Z.M / Z.r))
          (a'.path (Z.M / Z.r)) := by
  have hZ := hN.isStripSize
  have hαβ : Z.α < Z.β := by
    have h1 : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hZ.α_eq, hZ.β_eq, hN.μ_pos]
  have hi (l : N.StripLabel Ω s n₀ m) (h : l.1.2 = 0) :
      (greenOperator Z.green (.const ℝ (l.curve.curve.stripTerm Z 0))).IsInvertible := by
    have h1 := hσ.isGreenLine.isInvertible l
    have h2 : N.wholeTurn 0 = 1 := funext fun _ => congrFun middleTurn_zero _
    rwa [AlignedField.StripLabel.term, h, h2, WideCurve.turned_one] at h1
  let m₀ (i j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) : ℝ :=
    if i.isLeft = j.isLeft then 1 else 0
  have hm₀ (i j) (h : m₀ i j ≠ 0) : i.isLeft = j.isLeft := by
    by_contra h1
    exact h (if_neg h1)
  have hmj (i j) (_ : m₀ i j ≠ 0) (p : EuclideanSpace ℝ (Fin 3))
      (hp : p ∈ ball 0 (s.right + s.room)) : m (N.handle j p) = m (N.handle i p) := by
    obtain ⟨a, ha⟩ := hmc
    have h1 (i) : m (N.handle i p) = a := ha i _ <| (N.handle i).map_source <|
      (N.isScaled i).source_eq ▸ ball_subset_ball hN.right_add_le hp
    rw [h1, h1]
  refine (exists_isLine hl hZ hk₁).elim fun Λ hΛ => (exists_isLine hl' hZ hk₁).elim fun Λ' hΛ' => ?_
  refine (hΛ.exists_turnsEnd hN hB hH hη hm hl h0 hX C).elim fun M₁ e₁ => e₁.2.elim fun K₁ e₁' => ?_
  refine (hΛ'.exists_turnsEnd hN hB hH hη hm hl' h0' hX' C).elim fun M₂ e₂ => e₂.2.elim
    fun K₂ e₂' => ?_
  refine (hΛ.exists_isExplicitEnd hΛ' hR hN hH hs hA hl hl' h0 h0' (hi l h0) (hi l' h0') hm₀
    hmj).elim fun K₃ e₃ => ?_
  have hK : ∃ K ≥ 1, K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K :=
    ⟨max (max K₁ K₂) (max K₃ 1), by simp, by simp, by simp, by simp⟩
  refine hK.elim fun K hK => ?_
  refine (exists_eq_of_turnsEnd hK.1).elim fun ε₂ h => ?_
  have hε : min ε₂ 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min h.1 one_pos, min_le_right _ _⟩
  refine (e₁' (max M₁ M₂) (le_max_left _ _) K hK.2.1 _ hε).elim fun δ₁ d₁ => ?_
  refine (e₂' (max M₁ M₂) (le_max_right _ _) K hK.2.2.1 _ hε).elim fun δ₂ d₂ => ?_
  refine ⟨min δ₁ δ₂, lt_min d₁.1 d₂.1, ?_⟩
  have hε : ε ∈ Icc (0 : ℝ) (1 / 4) := ⟨hN.ε_mem.1.le, hN.ε_mem.2⟩
  have r₁ := exists_isPath hl hB hH hε hμ hZ hk₁ hη hm
  have r₂ := exists_isPath hl' hB hH hε hμ hZ hk₁ hη hm
  have r₃ := eventually_arePartnerPaths hP hN hH hs hA hk₁ hl hl' (hi l h0) (hi l' h0') hm₀ hmj
  refine ((d₁.2.and d₂.2).and ((e₃ K hK.2.2.2).and ((r₁.and (r₂.and r₃)).and (hl'.isStationary.and
    hl'.isNondegenerate)))).mono fun r h1 => ?_
  intro V _ _ Q Q' v hQ hQ' β β' C₀ J K' G G' hβ hβ' hi hi' hG hG' hQG hQG' hC hJ k k' hk hk' hkl
    hkl' y y' x x' a a' i ha ha' hg hg' hd O τ₀ τ₀' τ E' S h₀ h₀' hE hS q q' hq hq'
  -- the reference ends
  obtain ⟨t, b, hp, hb⟩ := h1.2.2.1.1 (β := β) hQ ha.frame_eq hi
  obtain ⟨t', b', hp', hb'⟩ := h1.2.2.1.2.1 (β := β') hQ' ha'.frame_eq hi'
  obtain ⟨-, hs', -⟩ := hp'.2.isLimitAt
  obtain ⟨i₀, hi₀⟩ := (Q'.datum v).exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hs')
  have hC' (i j) (h : C₀ i j ≠ 0) : m₀ i j ≠ 0 := (if_pos (hC i j h)).trans_ne one_ne_zero
  have hpp' := h1.2.2.1.2.2 (β := β) (β' := β') hQ hQ' hβ hβ' hi hi' h0 h0' hp hp' hb hb' hC' <|
    eq_inFrame ha.frame_eq hG hQG ▸ eq_inFrame ha'.frame_eq hG' hQG' ▸ hJ
  obtain ⟨a₀, a₀', ha₀, ha₀', hJK, hκ, hlin, hbd⟩ := h1.2.1 (β := β) (β' := β') hQ hQ' hβ hβ' hi hi'
    hp hp' hG hG' hQG hQG' hC' hJ
  have z : b.path (Z.M / Z.r) 0 = (Q.datum v).besideLimit Z β (StripLabel.term Z) (k, t) :=
    hp.path_zero.trans (congrArg (termSum · _) hkl.symm)
  have z' : b'.path (Z.M / Z.r) 0 = (Q'.datum v).besideLimit Z β' (StripLabel.term Z) (k', t') :=
    hp'.path_zero.trans (congrArg (termSum · _) hkl'.symm)
  have n₁ := (hS Z.toStripBounds).eq_of_term_eq (O.isLimitLine _) (O.isLimitLine _) h₀ h₀' hE
    hkl.symm hkl'.symm (hσ' hk hkl) (hσ' hk' hkl') h0' hi₀ hp hp'
    (p := ⟨((k, t), ⇑(b.path (Z.M / Z.r))), z⟩) (p' := ⟨((k', t'), ⇑(b'.path (Z.M / Z.r))), z'⟩)
    rfl rfl hpp'
  -- they are carried to the ends that arrive
  obtain ⟨g, rfl, hy, t₁⟩ := h1.1.1 (β := β) hQ hi hp hb ha₀ (ha.mono le_rfl (min_le_left _ _)) hg
  obtain ⟨g', rfl, hy', t₂⟩ := h1.1.2 (β := β') hQ' hi' hp' hb' ha₀'
    (ha'.mono le_rfl (min_le_right _ _)) hg'
  obtain ⟨hw, hnd⟩ := (ExactField.exists_isNondegenerate_iff (G := l'.1.1.1) (r := r)
    (x := l'.curve.monopole r) ha'.frame_eq).2 (by rw [hQ']; exact h1.2.2.2)
  have hlim : (Q'.datum v).IsLimitAt (r • l'.1.1.1.field)
      (reverseField (fun _ => l'.curve.monopole r) 0) t' := by
    rw [← hl'.form_eq]
    exact hp'.2.isLimitAt
  have hZ' := injective_and_denseRange hαβ
  have e := h.2 (Z := Z) (D := Q.datum v) (D' := Q'.datum v) (β := β) (β' := β') (E := E')
    (κ := Z.M / Z.r) (l := k) (l' := k') hZ'.1 hZ'.2 (O.isLimitLine _) h₀ (O.isLimitLine _) h₀' hE
    hJK hκ hlin hbd ?_ ?_ ?_ (t₁.mono (min_le_left _ _)) ?_ (t₂.mono (min_le_left _ _))
  · refine e.2 ⟨((k, t), ⇑(b.path (Z.M / Z.r))), z⟩ q ⟨((k', t'), ⇑(b'.path (Z.M / Z.r))), z'⟩ q'
      rfl hq rfl hq' hw rfl hlim hnd hi₀ (hy' ▸ hd) ?_
    rw [n₁, ← h0]
  · exact fun u hu => hJ.actsAs fun y hy => hu y <|
      show Real.cos (N.exchangeAngle s y) ≠ 0 by simpa [AlignedField.exchangeSide] using hy
  · exact fun u hu => hJ.actsAs_snd hu
  · exact (hp.2.isStaticEnd.stripTerm_eq 0).symm.trans hkl.symm
  · exact (hp'.2.isStaticEnd.stripTerm_eq 0).symm.trans hkl'.symm

end Field

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Arrived ends have the numbers of the static ends** of their stop, for all fine fields. -/
theorem holdsWithScale_representEnds (hF : IsThinning F)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ}
    (hm : ∀ y, m y ⬝ᵥ m y = 1) (n₀ : ℕ) (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ _ N =>
      (∀ i, ∀ y ∈ (N.handle i).target, m y = ![-1, 0, 0]) →
      ∀ Z, N.IsStripSize σ Z → N.IsExchangeScale σ Z → Z.toStripBounds.IsAtLeast (k n σ) →
        Z.HasPartnerPaths.{0} vortexProfile Z.cutoff → Z.HasRestingBounds vortexProfile Z.cutoff →
        (∃ η, IsEdgeCutoff Z.p₁ Z.q η) →
      -- the static ends of the stop
      ∀ l l' : N.StripLabel Ω σ n₀ m, l.1.2 = 0 → l'.1.2 = 0 → l.1.1.1.frame = N.frame →
        l'.1.1.1.frame = N.frame → N.IsEndCurve Ω σ (k n σ) m l.1.1 l.curve →
        N.IsEndCurve Ω σ (k n σ) m l'.1.1 l'.curve →
      -- the curves with which the ends arrive
      ∀ X X' : WideCurve Y (E.genus + 1 - 1),
        X.HasSameEnd l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) Z l.curve.curve →
        X'.HasSameEnd l'.1.1.1.isFrame (fun y => l'.1.1.1.vector (m y) y) Z l'.curve.curve →
      ∀ C : ℝ, ∃ δ₁ > 0, ∀ᶠ r in atTop, ∀ (Q Q' : DataPath Y ℂ) (v : ℂ), Q.direction = m →
        Q'.direction = m → ∀ (β : (Q.datum v).ZeroTerm) (β' : (Q'.datum v).ZeroTerm) (C₀ J K)
        (G G' : ExactField (-o)), β.toLinearMap.IsSymmetric → β'.toLinearMap.IsSymmetric →
        ((Q.datum v).line (.const ℝ β)).IsInvertible →
        ((Q'.datum v).line (.const ℝ β')).IsInvertible → G.form = N.form → G'.form = N.form →
        (Q.frame v = fun k y => -G.frame k y) → (Q'.frame v = fun k y => -G'.frame k y) →
        C₀ * C₀.transpose = 1 → (∀ i j, C₀ i j ≠ 0 → i.isLeft = j.isLeft) →
        N.IsExchange σ Z G G' C₀ β β' J K →
      -- the fields with which the ends arrive, which are those of the stop
      ∀ D D' : ExactField (-o), D.frame = l.1.1.1.frame → D.field = l.1.1.1.field →
        D'.frame = l'.1.1.1.frame → D'.field = l'.1.1.1.field →
      -- the arrived ends, with their labels `k` and `k'`
      ∀ k k' : N.StripLabel Ω σ n₀ m, k.turns = l.turns → k'.turns = l'.turns →
        k.term Z = l.term Z → k'.term Z = l'.term Z →
        ∀ (y y' : MonopoleFloer.Field Y) (x x') (a a' : MovedEnd _ _) (i : ℤ),
        N.IsArrivedEnd σ m r C δ₁ D Z β X y x a → a.β₁ = k.term Z →
        N.IsArrivedEnd σ m r C δ₁ D' Z β' X' y' x' a' → a'.β₁ = k'.term Z →
        (∃ g ∈ gaugeGroup Y, gaugeField l.1.1.1.isFrame (fun y => l.1.1.1.vector (m y) y) g
          (l.curve.monopole r) = y) →
        (∃ g ∈ gaugeGroup Y, gaugeField l'.1.1.1.isFrame (fun y => l'.1.1.1.vector (m y) y) g
          (l'.curve.monopole r) = y') →
        (Q'.datum v).HasDegree (reverseField (fun _ => y') 0) i →
        ArePartnerPaths ((Q.datum v).besideStrip Z β) ((Q'.datum v).besideStrip Z β') J K
          (a.path (Z.M / Z.r)) (a'.path (Z.M / Z.r)) →
        N.RepresentEnds Ω n₀ σ m r Z β β' J K l.1.1 l'.1.1 i k k' x x' (a.path (Z.M / Z.r))
          (a'.path (Z.M / Z.r)) := by
  refine ((hA.holdsWithScale_isRaised hF hwind).and
    ((holdsWithScale_exists_areStripSigns hA Ω n₀).and
      (holdsWithScale_isStaticSign hA Ω n₀))).mono ?_
  intro n d H μ B σ η N h
  obtain ⟨⟨hs, hB, -, hμ, hAs⟩, hsig, hstat⟩ := h
  intro hmN Z hZ hN hk hP hR hη l l' hl0 hl0' _ _ hl hl' X X' hX hX' C
  have hB' : 1 / 10 < B := by linarith [σ.nine_le_room, σ.right_pos, hN.right_add_le]
  have hσ : N.AreStripSigns Ω σ n₀ m Z (N.stripSigns Ω σ n₀ m Z) :=
    Classical.epsilon_spec (hsig hZ)
  refine (AlignedField.StripLabel.exists_representEnds hP hR hN hk hσ (fun {k l} h1 h2 => ?_) hB' hB
    hs hAs hμ.2 hη hm ⟨_, hmN⟩ hl hl' hl0 hl0' hX hX' C).imp fun δ₁ h => h.imp_right fun h =>
      h.mono fun r h => ?_
  · have h3 := (hstat hZ hσ h1.symm).2
    simp only [← h2, AffineMap.lineMap_same_apply] at h3
    exact h3
  · intro Q Q' v hQ hQ' β β' C₀ J K G G' hβ hβ' hi hi' hG hG' hQG hQG' _ hC hJ D D' hD hD₁ hD' hD₁'
      k k' hk hk' ht ht' y y' x x' a a' i ha _ ha' _ hg hg' hd _
    exact h hQ hQ' hβ hβ' hi hi' hG hG' hQG hQG' hC hJ hk hk' ht ht' (ha.congr hD hD₁)
      (ha'.congr hD' hD₁') hg hg' hd

end SeibergWitten.HeegaardPlug
