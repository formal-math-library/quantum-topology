/-
A gradient-like field with transverse circles gives a balanced diagram.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.Reach
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Sutured.Diagram

/-!
# Balanced diagrams from gradient-like fields

A gradient-like field of a sutured manifold without tori whose boundary components all meet
annuli, with its zeros of index one at one negative height and those of index two at one positive
height, is the field of a balanced diagram, if at every point of level zero no non-zero vector is
tangent both to the trace of an ascending disc and to that of a descending one.

## Main definitions

* `Sutured.HasTransverseTraces w f a b`: the transversality.

## Main results

* `Sutured.IsGradientLike.exists_levelCircles`: the surface and the two families of circles.
* `Sutured.IsGradientLike.exists_balancedDiagram_of_circles`: crossing circles give a diagram.
* `Sutured.IsGradientLike.exists_balancedDiagram`
* `Sutured.hasTransverseTraces_of_disjoint`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
  {a b : Fin d → M}

/-- No two curves in the traces on level zero of an ascending and of a descending disc that start
at one point have the same non-zero velocity there. -/
def HasTransverseTraces (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (a b : Fin d → M) :
    Prop :=
  ∀ i j (c c' : ℝ → M), range c ⊆ ascendingTrace w f (a i) →
    range c' ⊆ ascendingTrace (fun q => -w q) (fun q => -f q) (b j) →
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 → MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 →
    c 0 = c' 0 →
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) →
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)) = 0

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Traces that do not meet are transverse. -/
theorem hasTransverseTraces_of_disjoint
    (h : ∀ i j, Disjoint (ascendingTrace w f (a i))
      (ascendingTrace (fun q => -w q) (fun q => -f q) (b j))) : HasTransverseTraces w f a b :=
  fun i j _ _ hc hc' _ _ h0 _ =>
    (disjoint_left.1 (h i j) (hc ⟨0, rfl⟩) (h0 ▸ hc' ⟨0, rfl⟩)).elim

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- The slowed flow of a gradient-like field with its saddles at two heights, with the traces on
level zero read by it. -/
theorem IsGradientLike.exists_saddleFlow (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1) (hlow : ∀ i, f (a i) = α)
    (hup : ∀ j, f (b j) = β) :
    ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M), IsHeightFlow v f Θ ∧
      ((∀ i, v (a i) = 0 ∧ f (a i) = α ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ) ∧
        (∀ q, v q = 0 → -1 < f q → f q ≤ 0 → q ∈ range a) ∧
        ∀ i, ascendingTrace w f (a i) = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
          Tendsto (fun t => Θ t q) atBot (𝓝 (a i))}) ∧
      ((∀ j, -v (b j) = 0 ∧ -f (b j) = -β ∧
          ∃ k Φ, IsSaddleChart (fun q => -v q) (b j) k Φ) ∧
        (∀ q, -v q = 0 → -1 < -f q → -f q ≤ 0 → q ∈ range b) ∧
        ∀ j, ascendingTrace (fun q => -w q) (fun q => -f q) (b j) =
          {q | q ∈ (𝓡∂ 3).interior M ∧ -f q = 0 ∧
            Tendsto (fun t => Θ (-t) q) atBot (𝓝 (b j))}) := by
  classical
  obtain ⟨hw, -, -, hzero, hlz, huz, ⟨hb, -, -, -⟩, -, -⟩ := id hgl
  set s := (1 + max (-α) β) / 2 with hsdef
  have hmax : max (-α) β < 1 := max_lt (by linarith [hα.1]) hβ.2
  have hs0 : 0 ≤ s := by
    have : 0 ≤ max (-α) β := hβ.1.le.trans (le_max_right _ _)
    linarith
  have hs1 : s < 1 := by linarith
  have hαs : -α < s := by linarith [le_max_left (-α) β]
  have hβs : β < s := by linarith [le_max_right (-α) β]
  have hzlt : ∀ q, w q = 0 → |f q| < 1 := fun q hq => by
    rcases (hzero q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hlow]; exact abs_lt.2 ⟨hα.1, hα.2.trans one_pos⟩
    · rw [hup]; exact abs_lt.2 ⟨(neg_lt_zero.2 one_pos).trans hβ.1, hβ.2⟩
  obtain ⟨v, Θ, h, hvw, hv0⟩ := hgl.exists_heightFlow hT hs0 hs1 hzlt
  have hband : IsOpen {q | |f q| < s} := isOpen_lt hgl.2.1.continuous.abs continuous_const
  have hab : ∀ q, v q = 0 → |f q| < 1 → q ∈ range a ∪ range b := fun q hq hlt =>
    (hzero q).1 (((hv0 q).1 hq).resolve_left (not_le.2 hlt))
  -- the saddles of the two signs
  have hsadA : ∀ i, v (a i) = 0 ∧ f (a i) = α ∧ ∃ k Φ, IsSaddleChart v (a i) k Φ := fun i => by
    refine ⟨(hv0 _).2 (Or.inr ((hzero _).2 (Or.inl ⟨i, rfl⟩))), hlow i, 0, ?_⟩
    obtain ⟨Φ, hΦ, -⟩ := (hlz i).1.exists_isSaddleChart (v := v) hband
      (show |f (a i)| < s by rw [hlow, abs_of_neg hα.2]; exact hαs) fun q hq => hvw q (le_of_lt hq)
    exact ⟨Φ, hΦ⟩
  have hsadB : ∀ j, -v (b j) = 0 ∧ -f (b j) = -β ∧
      ∃ k Φ, IsSaddleChart (fun q => -v q) (b j) k Φ := fun j => by
    refine ⟨neg_eq_zero.2 ((hv0 _).2 (Or.inr ((hzero _).2 (Or.inr ⟨j, rfl⟩)))), by rw [hup], 2, ?_⟩
    obtain ⟨Φ, hΦ, -⟩ := (huz j).1.exists_isSaddleChart_neg (v := fun q => -v q) hband
      (show |f (b j)| < s by rw [hup, abs_of_pos hβ.1]; exact hβs) fun q hq =>
      congrArg Neg.neg (hvw q (le_of_lt hq))
    exact ⟨Φ, hΦ⟩
  have hzA : ∀ q, v q = 0 → -1 < f q → f q ≤ 0 → q ∈ range a := fun q hq h1 h2 => by
    rcases hab q hq (abs_lt.2 ⟨h1, h2.trans_lt one_pos⟩) with hqa | ⟨j, rfl⟩
    · exact hqa
    · rw [hup] at h2; linarith [hβ.1]
  have hzB : ∀ q, -v q = 0 → -1 < -f q → -f q ≤ 0 → q ∈ range b := fun q hq h1 h2 => by
    rcases hab q (neg_eq_zero.1 hq) (abs_lt.2 ⟨by linarith, by linarith⟩) with ⟨i, rfl⟩ | hqb
    · rw [hlow] at h2; linarith [hα.2]
    · exact hqb
  -- the traces are the ends of the orbits from the saddles
  have hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))) := fun c t hc =>
    hgl.mfderiv_nonneg_of_curve hc
  have htA : ∀ i, ascendingTrace w f (a i) = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
      Tendsto (fun t => Θ t q) atBot (𝓝 (a i))} := fun i =>
    h.ascendingTrace_eq hs0 hvw hmono (by rw [hlow, abs_of_neg hα.2]; exact hαs.le)
  have htB : ∀ j, ascendingTrace (fun q => -w q) (fun q => -f q) (b j) =
      {q | q ∈ (𝓡∂ 3).interior M ∧ -f q = 0 ∧
        Tendsto (fun t => Θ (-t) q) atBot (𝓝 (b j))} := fun j => by
    refine h.neg.ascendingTrace_eq (w := fun q => -w q) hs0 (fun q hq => ?_)
      (fun c t hc => hgl.mfderiv_nonneg_of_curve_neg hc) ?_
    · exact congrArg Neg.neg (hvw q (by simpa using hq))
    · simp only [abs_neg]; rw [hup, abs_of_pos hβ.1]; exact hβs.le
  exact ⟨v, Θ, h, ⟨hsadA, hzA, htA⟩, hsadB, hzB, htB⟩

/-- **The surface and the circles**: the level zero is a Riemann surface, positively transverse to
the field, and the traces are smoothly embedded circles of it. -/
theorem IsGradientLike.exists_levelCircles (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1) (hlow : ∀ i, f (a i) = α)
    (hup : ∀ j, f (b j) = β) :
    ∃ _ : ChartedSpace ℂ {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
      RiemannSurface {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} ∧
      let ι : {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} → M := Subtype.val
      ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι ∧
        (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) ∧
        (∀ z, IsPositiveFrame o (ι z) ![w (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I]) ∧
        (∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
          ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x) ∧
        (∀ i, ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
          Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
          range (ι ∘ c) = ascendingTrace w f (a i)) ∧
        ∀ j, ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
          Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
          range (ι ∘ c) = ascendingTrace (fun q => -w q) (fun q => -f q) (b j) := by
  obtain ⟨hw, -, -, hzero, hlz, huz, -, -, -⟩ := id hgl
  obtain ⟨v, Θ, h, ⟨hsadA, hzA, htA⟩, hsadB, hzB, htB⟩ :=
    hgl.exists_saddleFlow hT hα hβ hlow hup
  have hpos : ∀ q ∈ (𝓡∂ 3).interior M, f q = 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := fun q _ hq =>
    hgl.mfderiv_pos (fun h0 => by
      rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [hlow] at hq; linarith [hα.2]
      · rw [hup] at hq; linarith [hβ.1]) (by rw [hq]; norm_num)
  obtain ⟨cs, hR, hι, hdι, hfr, hπ⟩ := exists_levelSurface (o := o) hgl.2.1 hw (c := 0) hpos
  let ι : {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} → M := Subtype.val
  have hιe : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have hιr : range ι = {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} := Subtype.range_coe
  -- the circles
  have hA : ∀ i, ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      range (ι ∘ c) = ascendingTrace w f (a i) := fun i => by
    obtain ⟨k, Φ, hΦ⟩ := (hsadA i).2.2
    obtain ⟨L, hL, hLi, hLd, hLr⟩ := hΦ.exists_ascendingCircle h (by rw [hlow]; exact hα.2)
      fun q h1 h2 h0 => by
        rw [hlow] at h1
        obtain ⟨k, rfl⟩ := hzA q h0 (hα.1.trans h1) h2
        rw [hlow] at h1; exact lt_irrefl _ h1
    obtain ⟨c, hc, hcL⟩ := exists_circle_of_immersion hιe hι hπ hL hLi hLd
      (by rw [hLr, hιr]; exact fun q hq => ⟨hq.1, hq.2.1⟩)
    exact ⟨c, hc, by rw [hcL, hLr, htA]⟩
  have hB : ∀ j, ∃ c : Circle → {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = 0},
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      range (ι ∘ c) = ascendingTrace (fun q => -w q) (fun q => -f q) (b j) := fun j => by
    obtain ⟨k, Φ, hΦ⟩ := (hsadB j).2.2
    obtain ⟨L, hL, hLi, hLd, hLr⟩ := hΦ.exists_ascendingCircle h.neg
      (show -f (b j) < 0 by rw [hup]; linarith [hβ.1]) fun q h1 h2 h0 => by
        have h1' : -β < -f q := by simpa [hup] using h1
        obtain ⟨k, rfl⟩ := hzB q h0 (by linarith [hβ.2]) h2
        rw [hup] at h1'; exact lt_irrefl _ h1'
    obtain ⟨c, hc, hcL⟩ := exists_circle_of_immersion hιe hι hπ hL hLi hLd
      (by rw [hLr, hιr]; exact fun q hq => ⟨hq.1, neg_eq_zero.1 hq.2.1⟩)
    exact ⟨c, hc, by rw [hcL, hLr, htB]⟩
  exact ⟨cs, hR, hι, hdι, hfr, hπ, hA, hB⟩

/-- **Crossing circles that are the traces give a balanced diagram.** -/
theorem IsGradientLike.exists_balancedDiagram_of_circles (hgl : IsGradientLike γ w f a b)
    (hT : γ.tori = ∅)
    (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1) (hlow : ∀ i, f (a i) = α)
    (hup : ∀ j, f (b j) = β)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
    (hιe : Topology.IsEmbedding ι) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι)
    (hdι : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z))
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0})
    (hfr : ∀ z, IsPositiveFrame o (ι z) ![w (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I])
    {A B : Fin d → Circle → S} (hAe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hBe : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B j))
    (hAr : ∀ i, range (ι ∘ A i) = ascendingTrace w f (a i))
    (hBr : ∀ j, range (ι ∘ B j) = ascendingTrace (fun q => -w q) (fun q => -f q) (b j))
    (hcross : ∀ i j s t, A i s = B j t →
      ((starRingEnd ℂ) (HeegaardFloer.velocity (A i) s) * HeegaardFloer.velocity (B j) t).im ≠ 0) :
    ∃ D : BalancedDiagram γ, D.size = d ∧ D.field = w ∧ D.height = f := by
  obtain ⟨-, -, -, -, -, -, ⟨hb, -, -, -⟩, -, -⟩ := id hgl
  obtain ⟨v, Θ, h, ⟨hsadA, hzA, htA⟩, hsadB, hzB, htB⟩ :=
    hgl.exists_saddleFlow hT hα hβ hlow hup
  have hmem : ∀ z : S,
      ∀ {C : Fin d → Circle → S}, z ∉ Manifold3.circleSet C →
      ∀ i, ι z ∉ range (ι ∘ C i) := fun z C hz i ⟨x, hx⟩ =>
    hz (mem_iUnion.2 ⟨i, x, hιe.injective hx⟩)
  refine ⟨{
    size := d
    Surface := S
    inclusion := ι
    lower := A
    upper := B
    field := w
    height := f
    lowerZero := a
    upperZero := b
    tori_eq_empty := hT
    isGradientLike := hgl
    isEmbedding := hιe
    contMDiff := hι
    injective_mfderiv := hdι
    range_inclusion := hιr
    positive := hfr
    lower_isSmoothEmbedding := hAe
    upper_isSmoothEmbedding := hBe
    range_lower := fun i => ?_
    range_upper := fun j => ?_
    transverse := hcross
    lower_reaches := fun z hz => ?_
    upper_reaches := fun z hz => ?_ }, rfl, rfl, rfl⟩
  · rw [← range_comp, hAr i, hιr]
    ext q
    exact ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
  · rw [← range_comp, hBr j, hιr]
    ext q
    exact mem_ascendingTrace_neg.trans
      ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
  · have himg : ι '' (Manifold3.circleSet A)ᶜ = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0 ∧
        ∀ i, ¬ Tendsto (fun t => Θ t q) atBot (𝓝 (a i))} := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := hιr.subset (mem_range_self x)
        refine ⟨h1, h2, fun i hi => hmem x hx i ?_⟩
        rw [hAr i, htA i]; exact ⟨h1, h2, hi⟩
      · rintro ⟨hq, hq0, hn⟩
        obtain ⟨x, rfl⟩ := hιr.symm.subset ⟨hq, hq0⟩
        refine ⟨x, ?_, rfl⟩
        rintro hx
        obtain ⟨i, y, hy⟩ := mem_iUnion.1 hx
        have h1 : ι x ∈ range (ι ∘ A i) := ⟨y, congrArg ι hy⟩
        rw [hAr i, htA i] at h1
        exact hn i h1.2.2
    rw [hιe.image_connectedComponentIn_eq, himg]
    exact h.closure_component_inter_boundary_nonempty (fun q => (hb q).1)
      (fun i => ⟨(hsadA i).1, (hlow i).symm ▸ hα, (hsadA i).2.2⟩) hzA
      (fun x hx _ => hgl.exists_abs_lt_mem_component hγ hx)
      (himg ▸ mem_image_of_mem ι hz)
  · have himg : ι '' (Manifold3.circleSet B)ᶜ = {q | q ∈ (𝓡∂ 3).interior M ∧ -f q = 0 ∧
        ∀ j, ¬ Tendsto (fun t => Θ (-t) q) atBot (𝓝 (b j))} := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨h1, h2⟩ := hιr.subset (mem_range_self x)
        refine ⟨h1, neg_eq_zero.2 h2, fun i hi => hmem x hx i ?_⟩
        rw [hBr i, htB i]; exact ⟨h1, neg_eq_zero.2 h2, hi⟩
      · rintro ⟨hq, hq0, hn⟩
        obtain ⟨x, rfl⟩ := hιr.symm.subset ⟨hq, neg_eq_zero.1 hq0⟩
        refine ⟨x, ?_, rfl⟩
        rintro hx
        obtain ⟨i, y, hy⟩ := mem_iUnion.1 hx
        have h1 : ι x ∈ range (ι ∘ B i) := ⟨y, congrArg ι hy⟩
        rw [hBr i, htB i] at h1
        exact hn i h1.2.2
    rw [hιe.image_connectedComponentIn_eq, himg]
    exact h.neg.closure_component_inter_boundary_nonempty (fun q => by linarith [(hb q).2])
      (fun j => ⟨(hsadB j).1, by
        rw [(hsadB j).2.1]; exact ⟨neg_lt_neg hβ.2, neg_lt_zero.2 hβ.1⟩, (hsadB j).2.2⟩) hzB
      (fun x hx _ => by
        simpa only [abs_neg] using hgl.exists_abs_lt_mem_component hγ hx)
      (himg ▸ mem_image_of_mem ι hz)

/-- **A gradient-like field with transverse traces has a balanced diagram.** -/
theorem IsGradientLike.exists_balancedDiagram (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {α β : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 0) (hβ : β ∈ Ioo (0 : ℝ) 1) (hlow : ∀ i, f (a i) = α)
    (hup : ∀ j, f (b j) = β)
    (htr : HasTransverseTraces w f a b) :
    ∃ D : BalancedDiagram γ, D.size = d ∧ D.field = w ∧ D.height = f := by
  obtain ⟨cs, hR, hι, hdι, hfr, -, hA, hB⟩ := hgl.exists_levelCircles hT hα hβ hlow hup
  choose A hAe hAr using hA
  choose B hBe hBr using hB
  exact hgl.exists_balancedDiagram_of_circles hT hγ hα hβ hlow hup
    Topology.IsEmbedding.subtypeVal hι hdι Subtype.range_coe hfr hAe hBe hAr hBr
    fun i j s t hst => im_conj_velocity_mul_ne_zero hι hdι (hAe i) (hBe j)
      (fun c c' hc hc' => htr i j c c' (hc.trans (hAr i).subset) (hc'.trans (hBr j).subset)) hst

end Sutured
