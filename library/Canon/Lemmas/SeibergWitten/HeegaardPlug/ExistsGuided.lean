/-
Moving fields that follow a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSpeed
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LiftedEnds

/-!
# Fields that follow a disc

For each holomorphic disc of a Heegaard diagram there is a moving field for which the surface of the
disc, continued along the lines to the zeros, is a holomorphic curve. It runs from the static field
of one end of the disc to that of the other.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isGuided`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The curves from an edge to a handle tend to that from the end of the edge. -/
theorem AlignedField.tendsto_guide {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {A : Set M} {d : ℝ} {H : Handle w d} {ε δ μ B κ ℓ : ℝ} (N : AlignedField F A H P ν ε δ μ B)
    (hμ : 0 < μ) (hμℓ : μ < ℓ) (hκ : 0 < κ) (hδ : 0 < δ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {j : Fin g ⊕ Fin g} (hν : IsSqueeze w δ₀ (P j) (ν j)) {C : ℕ → ℝ} {f : ℝ × ℝ → ℂ}
    (hf : IsEdge (zeroSign j) κ ℓ C (ν j) f) {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) {y t : ℝ}
    (hy : Tendsto (fun s => f (s, 0)) l (𝓝 (y : ℂ))) (ht : t ∈ Ico 0 (N.delay j)) :
    Tendsto (fun s => (N.guide j f).curve (s, t)) l
      (𝓝 ((N.guide j fun _ => y).curve (0, t))) := by
  have h1 : ContinuousOn (N.turn j) ({z | z.im = 0} ×ˢ univ) := by
    rintro p ⟨hp, -⟩
    replace hp : p.1.im = 0 := hp
    have h2 := N.lt_delay j
    rcases lt_or_ge p.2 (N.delay j - μ * (d + 1)) with h3 | h3
    · have h4 : ContinuousAt (fun p : ℂ × ℝ => ν j (p.1, p.2 / μ)) p :=
        (hν.contDiffOn.continuousOn.continuousAt (x := (p.1, p.2 / μ))
          (((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod
            isOpen_univ).mem_nhds ⟨by simpa [hp] using hδ₀, mem_univ _⟩)).comp
          (f := fun p : ℂ × ℝ => (p.1, p.2 / μ)) (by fun_prop)
      refine (h4.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h3,
        (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) continuous_const).mem_nhds
          (show |p.1.im| < δ by simpa [hp] using hδ)] with q hq hq'
      rw [turn, stripTurn]
      split_ifs with h5
      · rfl
      · rw [N.turn_eq j q.1 q.2 hq' ⟨not_lt.1 h5, le_of_lt hq⟩, height, neckHeight]
        push_cast
        rfl
    · have h4 : Continuous fun p : ℂ × ℝ => (N.height j p.2 : ℂ) * I :=
        (continuous_ofReal.comp ((contDiff_neckHeight (μ := μ) (D := N.delay j)
          H.contDiff_stretch).continuous.comp continuous_snd)).mul continuous_const
      refine (h4.continuousAt.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show μ < p.2 by nlinarith)] with q hq
      exact (if_neg (not_lt.2 (le_of_lt hq))).symm
  rcases hl with rfl | rfl
  · have h2 := hf.tendsto_edgeCurve (d := d) (D := N.delay j) hκ (.inr rfl) h1 hμ hμℓ ht
      (y := y) (by simpa [Function.comp_def] using hy.comp tendsto_neg_atTop_atBot)
    refine (h2.comp tendsto_neg_atBot_atTop).congr fun s => ?_
    simp [guide, edgeGuide, turn]
  · simpa [guide, edgeGuide, turn] using hf.tendsto_edgeCurve (d := d) (D := N.delay j) hκ
      (.inl rfl) h1 hμ hμℓ ht (y := y) (by simpa using hy)

/-- **Fields that follow a disc** exist. They run slowly from the static field of one end of the
disc to that of the other. -/
theorem exists_isGuided [RiemannSurface S] [CompactSpace S] [Nonempty S] [T2Space M]
    [CompactSpace M] (hD : IsPlugDiagram a b c T) {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hs : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (he : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y)
    (hc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {δ₀ : ℝ} (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x) :
    ∃ (κ ℓ d₀ : ℝ) (C : ℕ → ℝ) (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (y' : Fin g ⊕ Fin g → ℝ),
      0 < κ ∧ 0 < ℓ ∧ (∀ j, IsEdge (zeroSign j) κ (4 * ℓ) C (ν j) (f j)) ∧
      (∀ j, P j (y' j) ∈ points y) ∧ AreLiftedEnds P x' y' ∧
      (∀ j s, ∀ r ∈ Ico 0 (4 * ℓ), |(f j (s, r)).im| < δ₀ / 4 ∧
        P j (f j (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) ∧
      ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, ∀ H' : Handle w d, H'.stretch = H.stretch →
        H'.radius = H.radius → ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L)
          (A : Set M) (ε δ B : ℝ), IsClosed A → ε ∈ Ioo 0 (1 / 4) → δ ∈ Ioc 0 δ₀ →
          H.radius (d + 1) + 1 ≤ B →
        (∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
          F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) →
        ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0,
          ∀ (N : AlignedField F A H' P ν ε δ μ B) (G₁ G₂ : ExactField o), N.IsStill η x' G₁ →
            N.IsStill η y' G₂ →
          let q (ζ : ℂ) := stripForm u (ζ.re, ζ.im)
          ∃ (G : ℝ → ExactField o) (ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ)
            (V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ), IsMovingField G A G₁ G₂ ∧
              N.IsGuided K κ ℓ η q G ξ V ∧ IsMovingCurve G N.offAxes (N.surface q ξ) ∧
              (∀ j s, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) =
                f j (s / (1 - 2 * ε + 2 * μ), (μ - t) / (1 - 2 * ε + 2 * μ))) ∧
              (∀ j, ∀ t ∈ Ico 0 (N.delay j), Tendsto (fun s => ξ j (s, t)) atBot
                (𝓝 ((N.guide j fun _ => x' j).curve (0, t)))) ∧
              (∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤
                K * μ * Real.exp (-κ * |s|)) ∧
              ∃ e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ, ∀ j,
                IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (e j) ∧
                ξ j = (N.guide j (e j)).curve ∧ V j = curlField (N.edgeForm η j (e j)) ∧
                Tendsto (fun s => e j (s, 0)) atBot (𝓝 (x' j : ℂ)) ∧
                Tendsto (fun s => e j (s, 0)) atTop (𝓝 (y' j : ℂ)) := by
  obtain ⟨κ, ℓ₀, C, f, y', hκ, hℓ₀, hf⟩ := exists_isEdge hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu hJ hs he hw hδ₀ fun j => ⟨hx' j, hP j⟩
  obtain ⟨ℓ, hℓ, hℓ1, hℓ2⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧ 4 * ℓ ≤ ℓ₀ ∧ |C 1| * (4 * ℓ) < δ₀ / 4 := by
    refine ⟨min (ℓ₀ / 4) (δ₀ / (32 * (|C 1| + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (ℓ₀ / 4) (δ₀ / (32 * (|C 1| + 1)))]
    · have h1 := min_le_right (ℓ₀ / 4) (δ₀ / (32 * (|C 1| + 1)))
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0 < min (ℓ₀ / 4) (δ₀ / (32 * (|C 1| + 1))) := by positivity
      nlinarith
  have hf' (j) : IsEdge (zeroSign j) κ (4 * ℓ) (fun k => |C k|) (ν j) (f j) :=
    (hf j).1.mono le_rfl hℓ1 fun _ => le_rfl
  have hC (k) : |(|C k|)| ≤ 2 ^ k * |C k| :=
    (abs_abs _).trans_le (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two))
  obtain ⟨d₀, hd₀⟩ := AlignedField.exists_isGuided_of_isEdge (o := o) (ι := ι) (c := c) (T := T)
    (L := L) hw hδ₀ hP hκ hℓ fun k => 2 ^ k * |C k|
  obtain ⟨d₁, hd₁⟩ := AlignedField.exists_norm_deriv_formField_le (o := o) (ι := ι) (c := c)
    (T := T) (L := L) hw hδ₀ hP hκ (mul_pos two_pos hℓ) fun k => 2 ^ k * |C k|
  refine ⟨κ, ℓ, max (max d₀ d₁) 0, fun k => 2 ^ k * |C k|, f, y', hκ, hℓ,
    fun j => (hf' j).mono le_rfl le_rfl hC, fun j => (hf j).2.2.2.1,
    areLiftedEnds_of_isWhitneyDisk hD.isCurveFamily_lower hD.isCurveFamily_upper hu hδ₀
      (fun j => (hP j).1) (f := fun j s => (f j (s, 0)).re)
      (fun j => continuous_re.comp ((hf j).1.contDiffOn.continuousOn.comp_continuous (by fun_prop)
        fun s => ⟨mem_univ s, by simpa using hℓ₀⟩))
      (fun j => (continuous_re.tendsto (x' j : ℂ)).comp (hf j).2.1)
      (fun j => (continuous_re.tendsto (y' j : ℂ)).comp (hf j).2.2.1) fun j s => ?_,
    fun j s r hr => ⟨?_, ?_⟩, fun d hd H => ?_⟩
  · rw [show ((f j (s, 0)).re : ℂ) = f j (s, 0) from Complex.ext rfl ((hf j).1.im_eq_zero s).symm]
    simpa using ((hf j).2.2.2.2.2 s 0 ⟨le_rfl, hℓ₀⟩ _).2 ⟨j, rfl, rfl⟩
  · refine ((hf' j).abs_im_le hκ s ⟨by linarith [hr.1], hr.2⟩).trans_lt ?_
    rw [abs_abs, abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_left hr.2.le (abs_nonneg _)).trans_lt hℓ2
  · exact ((hf j).2.2.2.2.2 s r ⟨hr.1, hr.2.trans_le hℓ1⟩ _).2 ⟨j, rfl, rfl⟩
  have hd' : max d₀ d₁ ≤ d := (le_max_left _ _).trans hd
  obtain ⟨K, hK⟩ := hd₀ d ((le_max_left _ _).trans hd') H
  obtain ⟨K₁, hK₁⟩ := hd₁ d ((le_max_right _ _).trans hd') H
  refine ⟨max K K₁, fun H' hS hR thin F A ε δ B hA hε hδ hB hF => ?_⟩
  obtain ⟨η₁, hη₁, h1⟩ := hK H' hS hR thin F A ε δ B hδ hB
  obtain ⟨η₂, hη₂, hslow⟩ := hK₁ H' hS hR thin F A ε δ B hδ hB
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη => ?_⟩
  have hKμ : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 2 * max K K₁ * μ < η := by
    have h2 : Tendsto (fun μ => 2 * max K K₁ * μ) (𝓝[>] 0) (𝓝 (2 * max K K₁ * 0)) :=
      ((continuous_const_mul _).tendsto 0).mono_left nhdsWithin_le_nhds
    exact h2.eventually_lt_const (by simpa using hη.1)
  filter_upwards [h1 η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩,
    hslow η ⟨hη.1, hη.2.trans (min_le_right _ _)⟩, hKμ, Ioo_mem_nhdsGT (lt_min hℓ hε.1)]
    with μ h1 hslow hKμ hμ N G₁ G₂ h₁ h₂ q
  have hμ1 := hμ.2.trans_le (min_le_left _ _)
  have hμ2 := hμ.2.trans_le (min_le_right _ _)
  set l := 1 - 2 * ε + 2 * μ with hl
  have hl1 : l ∈ Icc (1 / 2) 1 := ⟨by linarith [hμ.1, hε.2], by linarith⟩
  have hl0 : 0 < l := by linarith [hl1.1]
  have hf2 (j) : IsEdge (zeroSign j) κ (2 * ℓ) (fun k => 2 ^ k * |C k|) (ν j)
      fun x => f j (x.1 / l, x.2 / l) := by
    have h2 := (hf' j).comp_div hκ.le (by positivity) hl1
    rwa [show 4 * ℓ / 2 = 2 * ℓ by ring] at h2
  obtain ⟨h2, h3⟩ := h1 N _ hf2
  choose G hG using h2
  obtain ⟨h4, h5⟩ := h3 G hG
  have h6 := (h4 q fun j s t ht p => ?_).mono hμ.1 (le_max_left _ _) le_rfl hKμ
  · have h7 (j) : Tendsto (fun s => f j (s / l, 0 / l)) atBot (𝓝 (x' j : ℂ)) := by
      simpa [Function.comp_def] using (hf j).2.1.comp (tendsto_id.atBot_div_const hl0)
    have h8 (j) : Tendsto (fun s => f j (s / l, 0 / l)) atTop (𝓝 (y' j : ℂ)) := by
      simpa [Function.comp_def] using (hf j).2.2.1.comp (tendsto_id.atTop_div_const hl0)
    refine ⟨G, _, _, h5 x' y' G₁ G₂ (fun j => ⟨h7 j, h8 j⟩) h₁ h₂, h6,
      h6.isMovingCurve hD hA hF hu hJ hc hℓ hμ.1 ⟨hε.1, by linarith [hε.2]⟩
        ((le_max_right _ _).trans hd) (by rwa [hR]),
      fun j s t ht => N.curve_guide hμ.1 j _ s (ht.2.trans (by linarith [hμ.1])),
      fun j t ht => N.tendsto_guide hμ.1 (by linarith) hκ hδ.1 hδ₀ (hP j).2 (hf2 j) (.inl rfl)
        (h7 j) ht, fun s x => (hslow N _ hf2 G hG s x).trans ?_, _,
      fun j => ⟨hf2 j, rfl, rfl, h7 j, h8 j⟩⟩
    have := hμ.1
    gcongr
    exact le_max_right _ _
  · have h7 : narrowDisc ε μ q ⟨1 / 2 + zeroSign j * (1 / 2 - ε + t), s⟩ =
        stripForm u (1 / 2 + zeroSign j * (1 / 2 - (μ - t) / l), s / l) := by
      refine congrArg (stripForm u) (Prod.ext ?_ ?_)
      · rw [div_ofReal_re, sub_re, ofReal_re, div_eq_iff hl0.ne']
        have h8 := div_mul_cancel₀ (μ - t) hl0.ne'
        linear_combination zeroSign j * h8 - (1 / 2 + zeroSign j / 2) * hl
      · rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
    rw [h7]
    refine (hf j).2.2.2.2.2 (s / l) ((μ - t) / l)
      ⟨div_nonneg (by linarith [hμ.1, ht.2]) hl0.le, ?_⟩ p
    rw [div_lt_iff₀ hl0]
    nlinarith [hl1.1, ht.1]

end SeibergWitten.HeegaardPlug
