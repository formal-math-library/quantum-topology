/-
Joined lines between data with hills keep the allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.HillEnds
import Canon.Lemmas.MonopoleFloer.Lines.JointHalves

/-!
# Joined lines between data with hills

A closed range of the classes of a datum with hills is sent into one of another datum by the
monopoles on the lines which are joined from two lines.  The bounds depend on the two lines and on
the depth of the hills only, not on the length of the neck.  The perturbation on the neck may end
earlier.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_keepsJoints`: joined lines.
-/

open scoped Manifold ContDiff
open Set MonopoleFloer Filter
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot
open SpincBundle.Ends (toEnd)

/-- The weights between two families of weights. -/
private def between (w w' : ℝ × ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  (1 - smoothTransition z.1.2) * w (z.1.1, z.2) + smoothTransition z.1.2 * w' (z.1.1, z.2)

private theorem IsLateWeight.between {Z Z' : Set ℝ} {T : ℝ} {w w' : ℝ × ℝ → ℝ}
    (h : IsLateWeight Z T w) (h' : IsLateWeight Z T w') :
    IsLateWeight (Z ×ˢ Z') T (between w w') where
  contDiff := by
    have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => smoothTransition z.1.2 :=
      smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2) := by fun_prop
    exact ((contDiff_const.sub h1).mul (h.contDiff.comp h2)).add (h1.mul (h'.contDiff.comp h2))
  mem_Icc z := convex_Icc (0 : ℝ) 1 (h.mem_Icc _) (h'.mem_Icc _)
    (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (sub_add_cancel _ _)
  eq_zero hl ht := by
    rw [Line.between, h.eq_zero hl.1 ht, h'.eq_zero hl.1 ht, mul_zero, mul_zero, add_zero]
  eq hl ht := by
    rw [Line.between, Line.between, h.eq hl.1 ht, h'.eq hl.1 ht]

/-- The weights on the left half of a neck.  The perturbation may end at a time `a`. -/
private def leftWeight : (ℝ × ℝ) × ℝ → ℝ := between (fun z => smoothTransition (z.2 - 1))
  fun z => smoothTransition (z.2 - 1) * smoothTransition (z.1 - z.2)

/-- The weights on the right half of a neck.  The perturbation may begin later by the time `a`. -/
private def rightWeight : (ℝ × ℝ) × ℝ → ℝ := between (fun z => smoothTransition (z.2 - 1))
  fun z => smoothTransition (z.2 - 1 - z.1)

private theorem isLateWeight_sub (b : ℝ) : IsLateWeight (Icc (-b) b) (max 2 b)
    fun z => smoothTransition (z.2 - 1) * smoothTransition (z.1 - z.2) where
  contDiff := (smoothTransition.contDiff.comp (by fun_prop)).mul
    (smoothTransition.contDiff.comp (by fun_prop))
  mem_Icc z := ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
  eq_zero _ ht := by rw [smoothTransition.zero_of_nonpos (sub_nonpos.2 ht), zero_mul]
  eq {l t} hl ht := by
    have h1 : b ≤ max 2 b := le_max_right 2 b
    rw [smoothTransition.zero_of_nonpos (x := l - t) (by linarith [hl.2]),
      smoothTransition.zero_of_nonpos (x := l - max 2 b) (by linarith [hl.2]), mul_zero, mul_zero]

private theorem isLateWeight_add (b : ℝ) : IsLateWeight (Icc 0 b) (b + 2)
    fun z => smoothTransition (z.2 - 1 - z.1) where
  contDiff := smoothTransition.contDiff.comp (by fun_prop)
  mem_Icc _ := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  eq_zero hl ht := smoothTransition.zero_of_nonpos (by linarith [hl.1])
  eq {l t} hl ht := by
    rw [smoothTransition.one_of_one_le (x := t - 1 - l) (by linarith [hl.2]),
      smoothTransition.one_of_one_le (x := b + 2 - 1 - l) (by linarith [hl.2])]

private theorem isLateWeight_leftWeight (b : ℝ) :
    IsLateWeight (Icc (-b) b ×ˢ Icc 0 1) (max 2 b) leftWeight :=
  ((isLateWeight_smoothTransition _).mono (le_max_left 2 b)).between (isLateWeight_sub b)

private theorem isLateWeight_rightWeight (b : ℝ) :
    IsLateWeight (Icc 0 b ×ˢ Icc 0 1) (max 2 (b + 2)) rightWeight :=
  ((isLateWeight_smoothTransition _).mono (le_max_left 2 (b + 2))).between
    ((isLateWeight_add b).mono (le_max_right 2 (b + 2)))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- The weights of a joined line on both halves. -/
private theorem exists_weight_eq {V : D.Line D' f f'} {V' : D'.Line D'' f' f''} (J : V.Joint V')
    (hJ : 21 ≤ J.radius) {a b s : ℝ} (ha : a ∈ Icc 0 b) (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ l ∈ Icc (-(2 * b + 13)) (2 * b + 13) ×ˢ Icc (0 : ℝ) 1,
      (∀ t ≤ J.radius + 8, J.weight a s t = leftWeight (l, t)) ∧
        (leftWeight (l, max 2 (2 * b + 13)) = 1 ∨ J.radius + 3 ≤ b + 7)) ∧
    ∃ l ∈ Icc 0 b ×ˢ Icc (0 : ℝ) 1,
      (∀ t ≤ J.radius + 8, J.weight a s (2 * J.radius + 6 - t) = rightWeight (l, t)) ∧
        rightWeight (l, max 2 (b + 2)) = 1 := by
  obtain ⟨θ, hθ, rfl⟩ : s ∈ smoothTransition '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn
      (by rwa [smoothTransition.zero, smoothTransition.one])
  have h0 (t : ℝ) (ht : t ≤ J.radius + 8) : smoothTransition (2 * J.radius + 5 - t) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  have h1 (c : ℝ) : smoothTransition (max 2 c - 1) = 1 :=
    smoothTransition.one_of_one_le (by linarith [le_max_left 2 c])
  refine ⟨?_, (a, θ), ⟨ha, hθ⟩, fun t ht => ?_, ?_⟩
  · rcases le_or_gt (a + 4) J.radius with h | h
    · refine ⟨(0, 0), ⟨⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩, ⟨le_rfl, zero_le_one⟩⟩,
        fun t ht => ?_, .inl ?_⟩
      · rw [Joint.weight, h0 t ht, leftWeight, between, smoothTransition.zero,
          smoothTransition.one_of_one_le (x := 2 * J.radius + 5 - a - t) (by linarith)]
        ring
      · rw [leftWeight, between, smoothTransition.zero, h1]
        ring
    · refine ⟨(2 * J.radius + 5 - a, θ), ⟨⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩, hθ⟩,
        fun t ht => ?_, .inr (by linarith [ha.2])⟩
      rw [Joint.weight, h0 t ht, leftWeight, between]
      ring
  · rw [Joint.weight, rightWeight, between, show 2 * J.radius + 6 - t - 1 = 2 * J.radius + 5 - t by
      ring, h0 t ht, one_mul]
    ring_nf
  · rw [rightWeight, between, h1, smoothTransition.one_of_one_le
      (x := max 2 (b + 2) - 1 - a) (by linarith [le_max_right 2 (b + 2), ha.2])]
    ring

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (V : D.Line D' f f') (V' : D'.Line D'' f' f'')
  {c : D.Slice → Fin 3 → ℝ} {c' : D'.Slice → Fin 3 → ℝ} {c'' : D''.Slice → Fin 3 → ℝ}
  (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (hf'' : HasFlatConnection D''.isLocalFrameOn D''.field)
  (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0))
  (hc' : IsTame D'.isLocalFrameOn D'.field fun _ => (c', 0))
  (hc'' : IsTame D''.isLocalFrameOn D''.field fun _ => (c'', 0)) (hV : V.HasBase c c')
  (hV' : V'.HasBase c' c'')
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation)
  (ha'' : IsAdmissiblePerturbation D''.isLocalFrameOn D''.field D''.perturbation)
include hf hf'' hc hc' hc'' hV hV' ha ha' ha''

/-- **Joined lines between data with hills** keep the allowed pairs. -/
theorem exists_keepsJoints (b : ℝ) : ∃ K : ℝ → ℝ, ∀ L, ∃ B B', V.bundle.IsFormRange V.core B ∧
    V'.bundle.IsFormRange V'.core B' ∧ ∃ R, ∀ {k : ℝ → ℝ} {K₀ K₁ : ℝ}, IsHillProfile k K₀ K₁ →
      R ≤ K₀ → ∀ {p σ p' σ' p'' σ''} (P : D.Push p σ k) (P' : D'.Push p' σ' k)
        (P'' : D''.Push p'' σ'' k), ∀ᶠ n in atTop, ∀ {R₀ R₁ L' L'' : ℝ}
          {A : Set (P.datum n).BlownUpClass} {A' : Set (P'.datum n).BlownUpClass}
          {A'' : Set (P''.datum n).BlownUpClass} (h : P.IsClosedRange R₀ L A)
          (h' : P'.IsClosedRange R₁ L' A') (h'' : P''.IsClosedRange (K L) L'' A'')
          (d : (P.datum n).OrientationData) (d' : (P'.datum n).OrientationData)
          (d'' : (P''.datum n).OrientationData),
          KeepsJoints (N := h.counted d) (N' := h'.counted d') (N'' := h''.counted d'')
            (V.change (P.change n A) (P'.change n A'))
            (V'.change (P'.change n A') (P''.change n A'')) univ hc' B B' 21 b := by
  obtain ⟨C, hC⟩ := Push.exists_keeps_of_hasRate (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ℝ × Y) hf hf''
  obtain ⟨C₁, h₁⟩ := V.exists_rate_le hc hc' hV ha ha' (isCompact_Icc.prod isCompact_Icc)
    (MetricFrame.isSmoothFamily_const 1) (fun _ _ _ => rfl)
      ((isLateWeight_smoothTransition _).mono (le_max_left _ _))
        (isLateWeight_leftWeight (2 * b + 13)) (b + 7)
  obtain ⟨C₂, h₂⟩ := V'.exists_rate_le hc' hc'' hV' ha' ha'' (isCompact_Icc.prod isCompact_Icc)
    (MetricFrame.isSmoothFamily_const 1) (fun _ _ _ => rfl) (isLateWeight_rightWeight b)
      ((isLateWeight_smoothTransition _).mono (le_max_left _ _)) 0
  choose L₁ B hB h₁ using h₁ (2 * C + C₂)
  choose L₂ B' hB' h₂ using h₂ (2 * C + C₁)
  choose R hR using hC
  refine ⟨fun L => R (L₂ (L₁ (L + C))), fun L => ⟨B (L + C), B' (L₁ (L + C)), hB _, hB' _,
    R (L₂ (L₁ (L + C))), fun {k K₀ K₁} hk hK p σ p' σ' p'' σ'' P P' P'' => ?_⟩⟩
  have hP {D : SliceDatum} {p σ} (P : D.Push p σ k) := (P.tendsToPerturbation hk).tendsto_nearHills
  filter_upwards [hR (L₂ (L₁ (L + C))) hk hK P P'', ((hP P).prodMk (hP P')).eventually (h₁ (L + C)),
    ((hP P').prodMk (hP P'')).eventually (h₂ (L₁ (L + C)))]
    with n hn h1 h2 R₀ R₁ L' L'' A A' A'' h h' h'' d d' d'' J hJ a ha s hs η hη
  refine hn h h'' d d'' J.line.ends (a := 2) (fun _ _ => rfl) (fun v t y ht => ?_)
    fun v hv hsol hev => ?_
  · have h3 := (J.isFormRange_forms (hB (L + C)) (hB' (L₁ (L + C)))).tsupport_subset hη
    have h4 : η (J.line.ends.map (.inr ()) (t, y)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => by
        have h4 : J.line.stop + 20 + t ≤ J.line.stop := (ends_inr (V := J.line) (p := (t, y))
          (two_pos.trans ht)).symm.trans_le (J.cores_subset (h3 h)).1.2
        linarith
    exact (congrArg₂ (· + ·) (J.equation_term_map_inr hc' ht y)
      ((congrArg ((2 : ℝ) • ·) h4).trans (smul_zero _))).trans (add_zero _)
  let q := P.change n A
  let q' := P'.change n A'
  let q'' := P''.change n A''
  -- the monopole on both halves
  obtain ⟨-, ⟨ζ, hζ, hηζ⟩, ζ', hζ', hηζ'⟩ := hη
  obtain ⟨⟨l, hl, hlw, hl1⟩, l', hl', hlw', hl1'⟩ := exists_weight_eq J hJ ha hs
  obtain ⟨u, hu, hus, hu1, hu2⟩ := J.exists_solvesUntil_left hc' hc (b := J.radius + 3)
    (w := fun t => leftWeight (l, t)) (ζ := (2 : ℝ) • ζ) (by linarith) (by linarith) hsol
      (fun x hx => congrArg ((2 : ℝ) • ·) (hηζ x hx)) fun t ht => hlw t (by linarith)
  obtain ⟨u', hu', hus', hu1', hu2'⟩ := J.exists_solvesUntil_right hc' hc'' (b := J.radius + 3)
    (w := fun t => rightWeight (l', t)) (ζ := (2 : ℝ) • ζ') (by linarith) (by linarith) hsol
      (fun x hx => congrArg ((2 : ℝ) • ·) (hηζ' x hx)) fun t ht => hlw' t (by linarith)
  have h3 (t : ℝ) (ht : 2 ≤ t) : smoothTransition (t - 1) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  have h4 (t : ℝ) (ht : 2 ≤ t) (τ : ℝ) (hτ : 1 ≤ τ) (hτr : τ ≤ J.radius + 3) :=
    h1 q q' rfl ζ hζ l hl t τ (by linarith) hτ (.inl (h3 _ (le_max_left _ _)))
      (hl1.imp_right hτr.trans) u hu ((hus t).mono le_rfl hτr)
  have h5 (t : ℝ) (ht : 2 ≤ t) (τ : ℝ) (hτ : 1 ≤ τ) (hτr : τ ≤ J.radius + 3) :=
    h2 q' q'' rfl ζ' hζ' l' hl' τ t hτ (by linarith) (.inl hl1')
      (.inl (h3 _ (le_max_left _ _))) u' hu' ((hus' t).mono hτr le_rfl)
  -- the values of the functional
  let e := toEnd J.line.ends (.inl ())
  let e' := toEnd J.line.ends (.inr ())
  let F (τ : ℝ) := perturbedValue D'.isLocalFrameOn D'.field
    (q'.datum.weighted c' (J.weight a s τ)) (J.middle.slice v τ)
  have h6 (t : ℝ) (ht : 2 ≤ t) : perturbedValue D.isLocalFrameOn D.field
      (q.datum.weighted c (smoothTransition (t - 1)))
        ((toEnd (V.change q q').ends (.inl ())).slice u (-t)) = e.value v t :=
    congrArg₂ (perturbedValue D.isLocalFrameOn D.field)
      ((congrArg (q.datum.weighted c) (h3 t ht)).trans (weighted_one q.datum c))
        ((hu1 _ (by linarith)).trans (congrArg (e.slice v) (neg_one_mul t).symm))
  have h7 (t : ℝ) (ht : 2 ≤ t) : perturbedValue D''.isLocalFrameOn D''.field
      (q''.datum.weighted c'' (smoothTransition (t - 1)))
        ((toEnd (V'.change q' q'').ends (.inr ())).slice u' t) = e'.value v t :=
    congrArg₂ (perturbedValue D''.isLocalFrameOn D''.field)
      ((congrArg (q''.datum.weighted c'') (h3 t ht)).trans (weighted_one q''.datum c''))
        ((hu2' _ (by linarith)).trans (congrArg (e'.slice v) (one_mul t).symm))
  have h8 (τ : ℝ) (hτ : τ ∈ Ioc 0 (J.radius + 8)) : perturbedValue D'.isLocalFrameOn D'.field
      (q'.datum.weighted c' (leftWeight (l, τ)))
        ((toEnd (V.change q q').ends (.inr ())).slice u τ) = F τ :=
    congrArg₂ (perturbedValue D'.isLocalFrameOn D'.field)
      (congrArg (q'.datum.weighted c') (hlw τ hτ.2).symm) (hu2 τ ⟨hτ.1, by linarith [hτ.2]⟩)
  have h9 (τ : ℝ) (hτ : τ ∈ Ioc 0 (J.radius + 8)) : perturbedValue D'.isLocalFrameOn D'.field
      (q'.datum.weighted c' (rightWeight (l', τ)))
        ((toEnd (V'.change q' q'').ends (.inl ())).slice u' (-τ)) = F (2 * J.radius + 6 - τ) :=
    congrArg₂ (perturbedValue D'.isLocalFrameOn D'.field)
      (congrArg (q'.datum.weighted c') (hlw' τ hτ.2).symm) (hu1' τ ⟨hτ.1, by linarith [hτ.2]⟩)
  filter_upwards [eventually_ge_atTop 2, hev,
    (tendsto_atTop_add_const_right atTop 4 tendsto_id).eventually hev] with t ht hvt hvt'
  have h10 : F (2 * J.radius + 6 - (J.radius + 3 + 4)) ≤ e.value v t + C₁ := by
    rw [← h6 t ht, show 2 * J.radius + 6 - (J.radius + 3 + 4) = J.radius - 1 by ring,
      ← h8 (J.radius - 1) ⟨by linarith, by linarith⟩]
    exact (h4 t ht (J.radius - 1) (by linarith) (by linarith)).1
  have h11 : e'.value v t ≤ F (J.radius + 3 + 4) + C₂ := by
    rw [← h7 t ht, show J.radius + 3 + 4 = 2 * J.radius + 6 - (J.radius - 1) by ring,
      ← h9 (J.radius - 1) ⟨by linarith, by linarith⟩]
    exact (h5 t ht (J.radius - 1) (by linarith) (by linarith)).1
  have h12 : e.value v (t + 4) ≤ F (J.radius + 3 + 4) + (2 * C + C₂) := by
    have h12 : e.value v (t + 4) ≤ C := hvt'.2.1
    have h13 : -C ≤ e'.value v t := hvt.2.2
    linarith
  have h13 : F (2 * J.radius + 6 - (J.radius + 3 + 4)) ≤ e'.value v (t + 4) + (2 * C + C₁) := by
    have h13 : e.value v t ≤ C := hvt.2.1
    have h14 : -C ≤ e'.value v (t + 4) := hvt'.2.2
    linarith
  -- the rates on both halves
  have h14 := (h4 t ht (J.radius + 3) (by linarith) le_rfl).2 ((h6 (t + 4) (by linarith)).trans_le
    (h12.trans (add_le_add_left (h8 (J.radius + 3 + 4) ⟨by linarith, by linarith⟩).ge _)))
  have h15 := (h5 t ht (J.radius + 3) (by linarith) le_rfl).2
    ((h9 (J.radius + 3 + 4) ⟨by linarith, by linarith⟩).trans_le
      (h13.trans (add_le_add_left (h7 (t + 4) (by linarith)).ge _)))
  have h16 : (toEnd (V.change q q').ends (.inr ())).slice u (1 * (J.radius + 3)) =
      (toEnd (V'.change q' q'').ends (.inl ())).slice u' (-1 * (J.radius + 3)) := by
    rw [one_mul, neg_one_mul]
    exact (hu2 (J.radius + 3) ⟨by linarith, by linarith⟩).trans ((congrArg (J.middle.slice v)
      (by ring)).trans (hu1' (J.radius + 3) ⟨by linarith, by linarith⟩).symm)
  let r (N : SliceDatum) (L : ℝ) (x : MonopoleFloer.Field N.Slice) : Prop :=
    x.2 ≠ 0 ∧ rate N.isLocalFrameOn N.field 0 (blowUp N.frame x) ≤ L
  have h17 := h14 ((congrArg (r D (L + C)) (hu1 (-1 * t) (by linarith))).mpr hvt.1)
  have h18 := h15 ((congrArg (r D' (L₁ (L + C))) h16).mp h17)
  exact (congrArg (r D'' (L₂ (L₁ (L + C)))) (hu2' (1 * t) (by linarith))).mp h18

end FurtherProofs.MonopoleKnot.SliceDatum.Line
