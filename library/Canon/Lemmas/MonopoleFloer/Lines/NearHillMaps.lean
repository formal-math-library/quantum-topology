/-
Maps between data with hills at near times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree
import Canon.Lemmas.MonopoleFloer.Lines.HillJoints
import Canon.Lemmas.MonopoleFloer.Lines.HillLines
import Canon.Lemmas.MonopoleFloer.Lines.NearMaps
import Canon.Lemmas.MonopoleFloer.Lines.NearThereAndBack
import Canon.Lemmas.MonopoleFloer.Lines.SameEnds
import Canon.Lemmas.MonopoleFloer.Lines.Weights
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.FormRanges

/-!
# Data with hills at near times

If the first Chern class is torsion, then the complexes of data with deep hills at near times of a
path have maps there and back, which are the inclusion up to homotopy.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_hasHillMaps`
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsMapOf Keeps)

/-- Joined lines keep the allowed pairs for fewer forms, too. -/
theorem SliceDatum.Line.KeepsJoints.mono {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {N N' N'' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {V : N.Line N'.toSliceDatum f f'} {V' : N'.Line N''.toSliceDatum f' f''}
    {E : Set (N.CriticalClass × N''.CriticalClass)}
    {c : N'.Slice → Fin 3 → ℝ} {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)}
    {B B' B₁ B₁' : Set (ℝ × Y → PairSpace)} {r b : ℝ} (h : V.KeepsJoints V' E hc B B' r b)
    (hB : B₁ ⊆ B) (hB' : B₁' ⊆ B') : V.KeepsJoints V' E hc B₁ B₁' r b :=
  fun J hJ a ha s hs η ⟨h1, ⟨ζ, hζ, h2⟩, ζ', hζ', h3⟩ =>
    h J hJ a ha s hs η ⟨h1, ⟨ζ, hB hζ, h2⟩, ζ', hB' hζ', h3⟩

/-- The larger datum at both ends of a line. -/
private theorem keeps_of_enlarge {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {D : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : D.Line D f f} {c : D.Change}
    {hr : c.datum.IsRegular} {d} {X : (hr.counted d).Enlargement} {C Q}
    (h : Keeps (N := hr.counted d) (N' := X.datum)
      (SpincBundle.Continuation.enlarge (N := hr.counted d) (N' := hr.counted d)
        (V.change c c).ends X) C Q) :
    Keeps (N := hr.counted d) (N' := X.datum) (V.change c (c.enlarge X)).ends C Q := by
  have h1 : SpincBundle.Continuation.enlarge (N := hr.counted d) (N' := hr.counted d)
      (V.change c c).ends X = (V.change c (c.enlarge X)).ends := V.ends_change _ _
  exact h1 ▸ h

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- There and back between data with hills. -/
private theorem exists_areHomotopic_map [MeasurableSpace Y] [BorelSpace Y] (P : DataPath Y)
    {t η : ℝ} (hf : HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field) (hη : 0 < η) :
    ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'} {L' : TimeLine s' s}, L.bound = 1 → L'.bound = 1 →
      L.IsSlow t ρ 1 → L'.IsSlow t ρ 1 → ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change},
        P.IsNearChange (ρ / 2) c → P.IsNearChange (ρ / 2) c' →
        IsAdmissiblePerturbation (P.datum s).isLocalFrameOn (P.datum s).field c.perturbation →
        IsAdmissiblePerturbation (P.datum s').isLocalFrameOn (P.datum s').field c'.perturbation →
        let V := (P.toLine L).change c c'
        let V' := (P.toLine L').change c' c
        ∃ K : ℝ → ℝ, ∀ M, ∃ B B', V.bundle.IsFormRange V.core B ∧ V'.bundle.IsFormRange V'.core B' ∧
          ∃ r, ∀ {k K₀ K₁}, IsHillProfile k K₀ K₁ → r ≤ K₀ → ∀ {p σ p' σ'} (Q : c.datum.Push p σ k)
            (Q' : c'.datum.Push p' σ' k), ∀ᶠ n in atTop, ∀ {R₀ R₁ M' M₂ : ℝ}
              {A A₂ : Set (Q.datum n).BlownUpClass} {A' : Set (Q'.datum n).BlownUpClass}
              (a : Q.IsClosedRange R₀ M A) (a' : Q'.IsClosedRange R₁ M' A')
              (a₂ : Q.IsClosedRange (K M) M₂ A₂) (hA : A ⊆ A₂) (d : (Q.datum n).OrientationData)
              (d' : (Q'.datum n).OrientationData),
              let W := V.change (Q.change n A) (Q'.change n A')
              let W' := V'.change (Q'.change n A') (Q.change n A₂)
              let X := a.enlargement a₂ hA d
              ∀ {F G}, IsMapOf (N := a.counted d) (N' := a'.counted d') W.ends (W.equation 1)
                {ζ | (2 : ℝ) • ζ ∈ B} F →
              IsMapOf (N := a'.counted d') (N' := X.datum) W'.ends (W'.equation 1)
                {ζ | (2 : ℝ) • ζ ∈ B'} G → ∃ χ : ℤˣ, CountedDatum.AreHomotopic
                  {p | (a.counted d).IsNext X.datum.toSliceDatum 1 η p.1 p.2} X.map
                    (χ • G ∘ₗ F) := by
  obtain ⟨ρ, hρ, -, h⟩ := (P.isWideControl_isNext t).exists_areHomotopic_comp hη one_pos
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L L' hL1 hL1' hL hL' c c' hc hc' ha ha' V V'
  obtain ⟨K, hK, Q₀, β, -, hQ₀, -, hβ, hβ1, hβb, h⟩ := h hL1 hL1' hL hL'
  have hf' (s : ℝ) : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field :=
    hasFlatConnection_of_eq rfl hf
  have hV : V.HasBase (P.form s) (P.form s') := ⟨(P.hasBase_toLine L).1, (P.hasBase_toLine L).2⟩
  have hV' : V'.HasBase (P.form s') (P.form s) := ⟨(P.hasBase_toLine L').1, (P.hasBase_toLine L').2⟩
  let V₀ := (P.toLine K).change c c
  have hV₀ : V₀.HasBase (P.form s) (P.form s) := ⟨(P.hasBase_toLine K).1, (P.hasBase_toLine K).2⟩
  obtain ⟨K₁, h₁⟩ := SliceDatum.Line.exists_keepsJoints V V' (hf' s) (hf' s) (P.isTame s)
    (P.isTame s') (P.isTame s) hV hV' ha ha' ha 47
  obtain ⟨K₂, h₂⟩ := V₀.exists_keeps_of_family (hf' s) (hf' s) (P.isTame s) (P.isTame s) hV₀ ha ha
    (Λ := ℝ) (Z := Icc 0 1) isCompact_Icc (Q := Q₀) hQ₀
  obtain ⟨K₃, h₃⟩ := SliceDatum.exists_keeps_of_weight (D := c.datum) (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (M := ℝ × Y) (hf' s) ha (P.isTame s) hβ hβ1 hβb
  refine ⟨fun M => max (K₁ M) (max (K₂ M) (K₃ M)), fun M => ?_⟩
  obtain ⟨B₁, B₁', hB₁, hB₁', r₁, h₁⟩ := h₁ M
  obtain ⟨B₂, hB₂, r₂, h₂⟩ := h₂ M
  obtain ⟨r₃, h₃⟩ := h₃ M
  have hB := hB₁.inter (V.bundle.isFormRange_norm_le V.core hρ)
  have hB' := hB₁'.inter (V'.bundle.isFormRange_norm_le V'.core hρ)
  have hB₀ := hB₂.inter (V₀.bundle.isFormRange_norm_le V₀.core hρ)
  refine ⟨_, _, hB, hB', max r₁ (max r₂ r₃), fun {k K₀ K'} hk hK₀ p σ p' σ' Q Q' => ?_⟩
  simp only [max_le_iff] at hK₀
  filter_upwards [h₁ hk hK₀.1 Q Q' Q, h₂ hk hK₀.2.1 Q Q, h₃ hk hK₀.2.2 Q,
    hc.eventually_comp (half_lt_self hρ) hk Q, hc'.eventually_comp (half_lt_self hρ) hk Q']
    with n h1 h2 h3 h4 h5
  intro R₀ R₁ M' M₂ A A₂ A' a a' a₂ hA d d' W W' X F G hF hG
  have b₁ := a₂.mono (le_max_left _ _)
  have b₂ := a₂.mono ((le_max_left _ _).trans (le_max_right _ _))
  have b₃ := a₂.mono ((le_max_right _ _).trans (le_max_right _ _))
  have e1 := h1 a a' b₁ d d' d
  have e2 := h2 a b₂ d d
  have e3 := h3 a b₃ hA d (P.isCylinder_toLine hK (c.comp (Q.change n A)))
  refine h (c := c.comp (Q.change n A)) (c' := c'.comp (Q'.change n A')) (h4 A) (h5 A')
    (.inl (hf' s)) (hr := (a.counted d).isRegular) (d := d) (hr' := (a'.counted d').isRegular)
    (d' := d') (X := X) (hc := P.isTame s) (hc' := P.isTame s') hB hB' hB₀ (fun ζ hζ => hζ.2.2.2)
    (fun ζ hζ => hζ.2.2.2) (fun ζ hζ => hζ.2.2.2) ?_ (fun l hl => ⟨fun ζ hζ => ?_, ?_⟩) hF hG
  · exact e1.mono inter_subset_left inter_subset_left
  · exact e2 ζ hζ.1 l hl
  · exact keeps_of_enlarge (V := P.toLine K) (c := c.comp (Q.change n A))
      (hr := (a.counted d).isRegular) (d := d) (X := X) (e3 l hl)

/-- Small changes are near the one-forms of the path. -/
private theorem isNearChange_of_isSmallChange {s ρ : ℝ} {c : (P.datum s).Change}
    (h : (P.datum s).IsSmallChange ρ c.perturbation) : P.IsNearChange ρ c := fun x hx => by
  obtain ⟨C, hC, h⟩ := h.exists_fieldNorm_sub_le
  exact (h x hx).trans (mul_le_mul_of_nonneg_right hC.le (by positivity))

/-- **Maps between data with hills** at near times. -/
theorem exists_hasHillMaps (P : DataPath Y) {t : ℝ}
    (hf : HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ {s s'}, |s - t| < ρ → |s' - t| < ρ →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'},
        (P.datum s).IsSmallChange ρ q → (P.datum s').IsSmallChange ρ q' →
        IsAdmissiblePerturbation (P.datum s).isLocalFrameOn (P.datum s).field q →
        IsAdmissiblePerturbation (P.datum s').isLocalFrameOn (P.datum s').field q' →
        ((P.datum s).perturb hq).HasHillMaps ((P.datum s').perturb hq') η := by
  borelize Y
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_areHomotopic_map hf hη
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_isFactored t hη
  obtain ⟨ρ₀, hρ₀, h01, h02⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ :=
    ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ, h₀⟩ := TimeLine.exists_isSlow t hρ₀
  refine ⟨min δ (ρ₀ / 2), lt_min hδ (half_pos hρ₀),
    fun {s s'} hs hs' {q q' hq hq'} hqs hqs' ha ha' => ?_⟩
  obtain ⟨L, hL1, hL⟩ := h₀ s s' (hs.trans_le (min_le_left _ _)) (hs'.trans_le (min_le_left _ _))
  obtain ⟨L', hL1', hL'⟩ := h₀ s' s (hs'.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _))
  let c : (P.datum s).Change := ⟨q, hq, (P.datum s).allowed, (P.datum s).gaugeField_mem⟩
  let c' : (P.datum s').Change := ⟨q', hq', (P.datum s').allowed, (P.datum s').gaugeField_mem⟩
  have hc : P.IsNearChange (ρ₀ / 2) c :=
    (isNearChange_of_isSmallChange (c := c) hqs).mono (min_le_right _ _)
  have hc' : P.IsNearChange (ρ₀ / 2) c' :=
    (isNearChange_of_isSmallChange (c := c') hqs').mono (min_le_right _ _)
  have hf' (s : ℝ) : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field :=
    hasFlatConnection_of_eq rfl hf
  let V := (P.toLine L).change c c'
  let V' := (P.toLine L').change c' c
  have hV : V.HasBase (P.form s) (P.form s') := ⟨(P.hasBase_toLine L).1, (P.hasBase_toLine L).2⟩
  have hV' : V'.HasBase (P.form s') (P.form s) := ⟨(P.hasBase_toLine L').1, (P.hasBase_toLine L').2⟩
  have h03 : ρ₀ / 2 ≤ ρ₁ / 2 := by linarith
  obtain ⟨K₁, k₁⟩ := h₁ hL1 hL1' (hL.mono h01) (hL'.mono h01) (hc.mono h03) (hc'.mono h03) ha ha'
  obtain ⟨K₂, k₂⟩ := h₁ hL1' hL1 (hL'.mono h01) (hL.mono h01) (hc'.mono h03) (hc.mono h03) ha' ha
  obtain ⟨K₃, k₃⟩ := V.exists_keeps (hf' s) (hf' s') (P.isTame s) (P.isTame s') hV ha ha'
    (isCompact_singleton (x := (0 : ℝ))) (MetricFrame.isSmoothFamily_const 1) fun _ _ _ => rfl
  obtain ⟨K₄, k₄⟩ := V'.exists_keeps (hf' s') (hf' s) (P.isTame s') (P.isTame s) hV' ha' ha
    (isCompact_singleton (x := (0 : ℝ))) (MetricFrame.isSmoothFamily_const 1) fun _ _ _ => rfl
  choose K hK using fun M => (Set.toFinite {M, K₁ M, K₂ M, K₃ M, K₄ M}).bddAbove
  simp only [upperBounds_insert, mem_inter_iff, mem_Ici, upperBounds_singleton] at hK
  refine ⟨K, fun M M₁ M₂ M₃ hM hM₁ hM₂ => ?_⟩
  obtain ⟨B₁, B₁', hB₁, hB₁', r₁, k₁⟩ := k₁ M
  obtain ⟨B₂', B₂, hB₂', hB₂, r₂, k₂⟩ := k₂ M₁
  obtain ⟨B₅, hB₅, r₅, k₅⟩ := k₃ M₂
  obtain ⟨B₃, hB₃, r₃, k₃⟩ := k₃ M
  obtain ⟨B₄, hB₄, r₄, k₄⟩ := k₄ M₁
  obtain ⟨r, hr⟩ := (Set.toFinite {r₁, r₂, r₃, r₄, r₅}).bddAbove
  simp only [upperBounds_insert, mem_inter_iff, mem_Ici, upperBounds_singleton] at hr
  have hC₀ := V.bundle.isFormRange_norm_le V.core hρ₂
  have hC' := V'.bundle.isFormRange_norm_le V'.core hρ₂
  refine ⟨r, fun {k C C'} hk hC p σ p' σ' Q Q' => ?_⟩
  filter_upwards [k₁ hk (hr.1.trans hC) Q Q', k₂ hk (hr.2.1.trans hC) Q' Q,
    k₃ hk (hr.2.2.1.trans hC) Q Q', k₄ hk (hr.2.2.2.1.trans hC) Q' Q,
    k₅ hk (hr.2.2.2.2.trans hC) Q Q', hc.eventually_comp (half_lt_self hρ₀) hk Q,
    hc'.eventually_comp (half_lt_self hρ₀) hk Q'] with n e₁ e₂ e₃ e₄ e₅ e₆ e₇
  intro R₀ A A₂ A₁ A₃ a a₁ a₂ a₃ hA hA' d d'
  have b₁ := a₁.mono (hK M).2.2.2.1
  have b₂ := a₂.mono (hK M₁).2.2.2.2
  have b₃ := a₃.mono (hK M₂).2.2.2.1
  -- the maps of the lines
  obtain ⟨F, hF⟩ := SliceDatum.Line.exists_isMapOf (N := a.counted d) (N' := a₁.counted d')
    (V := V.change (Q.change n A) (Q'.change n A₁)) ((hB₃.inter hB₁).inter hC₀) fun η hη =>
      e₃ a b₁ d d' η hη.1.1 0 rfl
  obtain ⟨G, hG⟩ := SliceDatum.Line.exists_isMapOf (N := a₁.counted d') (N' := a₂.counted d)
    (V := V'.change (Q'.change n A₁) (Q.change n A₂)) ((hB₄.inter (hB₁'.inter hB₂')).inter hC')
      fun η hη => e₄ a₁ b₂ d' d η hη.1.1 0 rfl
  obtain ⟨F', hF'⟩ := SliceDatum.Line.exists_isMapOf (N := a₂.counted d) (N' := a₃.counted d')
    (V := V.change (Q.change n A₂) (Q'.change n A₃)) ((hB₅.inter hB₂).inter hC₀) fun η hη =>
      e₅ a₂ b₃ d d' η hη.1.1 0 rfl
  -- there and back
  obtain ⟨χ, hχ⟩ := e₁ a a₁ (a₂.mono ((hK M).2.1.trans (hM.trans (hK M₁).1))) hA d d'
    (hF.mono fun η hη => hη.1.2) (hG.mono fun η hη => hη.1.2.1)
  obtain ⟨χ', hχ'⟩ := e₂ a₁ a₂ (a₃.mono ((hK M₁).2.2.1.trans (hM₁.trans (hK M₂).1))) hA' d' d
    (hG.mono fun η hη => hη.1.2.2) (hF'.mono fun η hη => hη.1.2)
  obtain ⟨G, F', H, H', i₁, i₂⟩ := h₂ hL1 hL1' (hL.mono h02) (hL'.mono h02)
    (c := c.comp (Q.change n A)) (c' := c'.comp (Q'.change n A₁)) ((e₆ A).mono h02)
    ((e₇ A₁).mono h02) (hr := (a.counted d).isRegular) (d := d) (hr' := (a₁.counted d').isRegular)
    (d' := d') (X := a.enlargement a₂ hA d) (X' := a₁.enlargement a₃ hA' d')
    ((hB₃.inter hB₁).inter hC₀) ((hB₄.inter (hB₁'.inter hB₂')).inter hC')
    ((hB₅.inter hB₂).inter hC₀) (fun ζ hζ => hζ.2.2.2) (fun ζ hζ => hζ.2.2.2)
    (fun ζ hζ => hζ.2.2.2) hF hG hF' hχ hχ'
  exact ⟨F, G, F', H, H', i₁, i₂⟩

end DataPath

end FurtherProofs.MonopoleKnot
