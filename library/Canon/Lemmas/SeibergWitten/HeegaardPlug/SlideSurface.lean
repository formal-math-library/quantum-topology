/-
The surface of the lines of a generator while one of them slides in a neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InvertibleSlide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LongRay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedVariant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RegularSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetRate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom

/-!
# The surfaces of lines that slide

In an aligned field of a plug, one line of a generator slides in the neck of a handle. For all fine
fields and slow clocks, the moving lines are the surface of solutions of the equations, and its ends
are the lines of the still fields.

## Main result

* `SeibergWitten.HeegaardPlug.exists_solvableSurface_slide`
-/

open Complex Filter HeegaardFloer Manifold Metric SeibergWitten.VortexEnd Set
open SymmetricProductSpace Topology
open scoped ContDiff Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The surfaces of lines that slide**, for all fine fields and slow clocks. -/
theorem exists_solvableSurface_slide (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    {H₁ H₂ : Set M} (hFH : ∀ n, (F n).HasClasses H₁ H₂) {E₀ : ℝ}
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField E₀ 0)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁) (hη₁ : 0 < η₁)
    (j : Fin g ⊕ Fin g) (E : ℝ → Slide) :
    HoldsWithScale F w A P ν ε δ fun {i d _ _ _} s η N =>
      ∀ (u₀ : (x : M) → TangentSpace (𝓡 3) x)
        (hu₀ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u₀ x⟩ : TangentBundle (𝓡 3) M))
        (hu0 : ∀ x, u₀ x ≠ 0), N.IsFitting (direction N.isFrame u₀) →
        (∀ t, SymmetricProductSpace.mk t = x → IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i)
          (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ t)
            (VectorFieldClass.mk u₀ (isRelativeVectorField_of_contMDiff hu₀ hu0))) →
        ∀ G, N.IsStill η x' G → ∀ k : ℕ, k < T → ∀ (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
          (K : ℝ → ExactField o), N.IsSlide j (E d) Θ K →
        ∀ {E₁ μ₁ : ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, (F i).IsVariant (A i) (K s) E₁ μ₁) →
        ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (E d) K x x' G s₁ →
        ∀ u, direction (K 0).isFrame u = direction N.isFrame u₀ →
        let n (p : ℂ × ℝ) : M := N.neck j (p.1 + (E d).curve (0, p.2), p.2)
        ∃ (Z : ℝ → M → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField o), ζ ∈ Ioc 0 (1 / 4) ∧
          MapsTo n (lineBox (E d).first (E d).last ζ) (N.handle j).target ∧
          IsSlidingLine K Θ Z n (E d).first (E d).last ζ ∧
          IsSpeedFamily K Θ Z n (E d).first (E d).last ζ Γ ∧
          ∃ κ > 0, ∀ (c' : ℝ → ℝ) (t₁ t₂ : ℝ), ContDiff ℝ ∞ c' → (∀ᶠ t in atBot, c' t = t₁) →
            (∀ᶠ t in atTop, c' t = t₂) →
            (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |deriv (deriv c') t| ≤ κ) →
            ∃ R : N.SolvableSurface (K 0).isFrame u (K t₁) (K t₂) k k 0 δ₁ η₁,
              R.IsSliding Γ Θ c' s₁ x x' s.bound ∧ ((∀ t, |c' t - t₁| ≤ κ) → R.HasTimes) ∧
              (∀ t, (∀ t', c' t' = t) →
                (∀ t, R.unit t = R.unit 0 ∧ R.length t = R.length 0 ∧ R.σ t = R.σ 0) ∧ ∃ s₀,
                  (F i).IsLabelSection (K t) (direction (K 0).isFrame u) x k s₀ ∧
                    R.zeros = {p | (K t).field p.2 = 0 ∨ s₀ p.2 = 0}) ∧ R.HasRoom s := by
  have hP (j) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) :=
    ⟨hA.isCollar j, hA.isSqueeze j⟩
  obtain ⟨d₂, hstill⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hx hw hA.pos hP hx' one_pos
    one_pos
  have hP' (j) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ₀ → P j z ∉ c.symm '' closedBall 0 1 :=
    ⟨hA.isCollar j, hA.isSqueeze j, hA.notMem j⟩
  obtain ⟨l₁, d₃, hinv⟩ := exists_isInvertible_slide (o := o) (ι := ι) (L := L) hD hx hw hA.pos hP'
    hx' j E
  obtain ⟨r₀, hr₀, hC⟩ := hA.exists_hasCollar
  refine (((hA.holds_apply_two_eq_zero hF hw hr₀ hr₀ hC).and
    (hF.holds_handle_mem_target hw hr₀ hr₀ hC)).holdsWithScale.and (.of_isFlat
    (Q := fun {i _ _ _ B} _ _ N => (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) → (∀ j, ∀ p : ℂ × ℝ, p.1 ≠ 0 →
        spacePoint p ∈ ball 0 B → N.handle j (spacePoint p) ∈ (F i).page.target) → _)
    ⟨max (max (4 * l₁ + 1) 37) (16 / η₁), max (max d₂ d₃) 3, δ₁ / 40, by positivity,
      fun l d H a₀ a₁ b₁ hl hd hH hHw hHs => ?_⟩)).mono fun _ η N h => h.2 (h.1.1 j) h.1.2
  simp only [max_le_iff] at hl hd
  obtain ⟨K₁, hK₁⟩ := hstill d hd.1.1 H
  have hR := hH.later (a₀' := a₀ + l / 2 + 3 / 2) (l' := l / 4 - 1 / 4) (by linarith [hl.1.2])
    (by linarith [hl.1.2]) (by linarith [hl.1.2]) (by linarith [hH.add_le])
  filter_upwards [hv, hA.eventually_isProductAt, hA.eventually_le,
    hA.eventually_disjoint_middle hF hD.lt, hA.eventually_time 1 one_pos,
    hA.tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with i hvi hFA hδi hAm
      hAt hεi
  have hε : ε i ∈ Ioo 0 (1 / 4) := ⟨hA.pos_left i, hεi⟩
  have hδ : δ i ∈ Ioc 0 δ₀ := ⟨hA.pos_right i, hδi⟩
  rw [← hF.page_eq i, ← hF.height_eq i] at hFA
  have hFp (q) (hq : q ∈ (F i).page.source) (hq2 : q.2 ∈ Ioo (1 + ε i) (2 - ε i)) :=
    (hFA q hq hq2).1
  -- the short orbit
  have hsi : (F i).short.image (F i).short.radius = (F 0).short.image (F 0).short.radius := by
    rw [(hF.short_eq i).1]
    exact image_congr fun p _ => (hF.short_eq i).2 p
  have hsi' : ∀ y ∈ (F i).short.image (F i).short.radius, ‖(F i).winding y‖ < 1 / 2 := by
    rwa [hsi, hF.winding_eq i]
  have hAs : Disjoint (A i) ((F i).short.image (F i).short.radius) :=
    disjoint_left.2 fun y hy hy' => by
      obtain ⟨t, -, h1⟩ := hAt y hy
      have h2 := hshort y (hsi ▸ hy')
      rw [h1, Complex.norm_exp] at h2
      norm_num [← ofReal_mul, ← ofReal_div] at h2
  have hF1 (q) (hq : q ∈ (F i).page.source) (hq2 : q.2 ∈ Ioo (1 + ε i) (2 - ε i)) :=
    And.intro (hFA q hq hq2).2 ((F i).dotProduct_self _ fun h =>
      hFp q hq hq2 (interior_subset (hA.handles_subset i h)))
  obtain ⟨K₃, t, -, hinv⟩ := hinv hd.1.2 hR (by linarith [hl.1.1]) ⟨hε.1, hε.2.le⟩ hδ hF1 hsi'
  filter_upwards [eventually_ge_atTop K₃] with K₂ hK₂
  filter_upwards [eventually_ge_atTop t⁻¹] with α hα H' hH'' hα'
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1),
    eventually_gt_atTop (H.radius d + w * 1 / (π * H.core ^ 2))] with B hB hBn
  obtain ⟨η₃, hη₃, hs⟩ := hK₁ H' hH''.stretch_eq hH''.radius_eq (thin i) (F i) (A i) (ε i) (δ i) B
    hδ hB
  obtain ⟨η₄, hη₄, hinv⟩ := hinv (hA.isClosed i) hH'' (hα.trans hα') hB
    (fun p hp hp' => (H.norm_neckPoint_le hw.le hp' hp).trans_lt hBn) hFp
  have h00 (j) : (0 : ℂ × ℝ) ∈ (Sum.elim (F 0).lower (F 0).upper j).source := by
    obtain j | j := j
    · simp [((F 0).isFlatZero_lower j).source_eq]
    · simp [((F 0).isFlatZero_upper j).source_eq]
  have hO (k : Fin g) := AlignedField.eventually_winding (F := F i) hD (half_pos hε.1) k
  have hflat := AlignedField.eventually_target_subset (F := F i) (A := A i) (H := H') (P := P)
    (ν := ν) (ε := ε i) (δ := δ i) (B := B) (F 0).scale_pos
    (f := Sum.elim (F 0).lower (F 0).upper) h00 fun k => ⟨hO k _ (.inl rfl), hO k _ (.inr rfl)⟩
  filter_upwards [Ioc_mem_nhdsGT hη₃, Ioc_mem_nhdsGT hη₄] with η hη hη₄
  filter_upwards [hs η hη, hinv η hη₄, Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT hε.1, hflat]
    with μ hsμ hinv hμ hμε hflat N hN hline hpage u₀ hu₀ hu0 hfit hux G hG k hk Θ K hK E₁ μ₁ hKv s₁
      hs₁ hKG u hu
  intro f
  obtain ⟨ξ₁, V₁, hG₁, -, hξ₁⟩ := (hsμ N).2 G hG
  obtain rfl : ξ₁ = fun j => (N.guide j fun _ => x' j).curve := by
    funext j p
    rw [(hξ₁ j p.1 p.2).2]
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  have hFN (y) (hy : y ∈ (F i).short.image (F i).short.radius) (k) :
      N.frame k y = (F i).frame k y := N.frame_eq y (disjoint_right.1 hAs hy) k
  have hB' : H'.radius (d + 1) + 1 ≤ B := by rwa [hH''.radius_eq]
  have hd0 : 0 ≤ d := by linarith [hd.2]
  have hk₀ (r) (hr : a₀ ≤ r) : H'.speed r = 1 := hH''.speed_eq ▸ hH.speed_eq r hr
  have hm₀ (r) (hr : r ≤ a₀ + l + 3) : H'.rate r = 1 := by
    rw [hH''.rate_eq r fun h => by linarith [h.1, hH.add_le, hl.1.2],
      hH.rate_eq_of_le r (by linarith [hH.add_le, hl.1.2, hH.lt])]
  have hr₁ : a₀ + l + 3 ≤ b₁ + 3 * l / 4 + 1 / 4 := by linarith [hH.add_le, hH.lt, hl.1.2]
  have hr₁L : b₁ + 3 * l / 4 + 1 / 4 + 2 ≤ H'.tubeLength := by
    linarith [hH''.tubeLength_eq, hH.add_le_tubeLength, hl.1.2]
  have hray := hHw ▸ hH''.isFlatRay (l := a₀ + l + 3) (by linarith [hH.one_le, hH.add_le, hl.1.2])
    (by linarith [hH.add_le, hl.1.2]) (by linarith [hH''.tubeLength_eq])
  obtain ⟨n₀, s, i₀, hn₀, hx₀, hlab, hs1, hs2, hs3, hs4⟩ := hG₁.exists_isLabelSection hD hvi
    (hA.isClosed i) hAm hAs hFA hμ.1 hε hd0 hB' (fun j r => ((hA.isCollar j).mem_iff r (by
      simpa using hA.pos)).2 (ofReal_im r)) (hFH i) hx one_pos
    (fun j s t => ⟨(hξ₁ j s t).1, (hξ₁ j s t).2.trans (hξ₁ j 0 t).2.symm⟩) hH.one_le
    (by linarith [hl.1.2]) hk₀ (fun r hr =>
      (hH.rate_eq_of_le r (by linarith [hl.1.2]) ▸ one_pos).trans_le (hH''.rate_le r)) hr₁L
    (fun q hq => hH.eq_zero_of_field hH'' (by rw [hHw]; norm_num)
      ⟨hq.1, by linarith [hq.2, hl.1.2]⟩) hu₀ hu0 hux hfit hFN k
  have hBd : H'.radius d + 1 ≤ B := by
    linarith [H'.strictMono_radius (show d < d + 1 by linarith)]
  have hpart' : N.handle j '' (E d).part H' ⊆ (N.handle j).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (N.handle j).map_source ((N.isScaled j).source_eq ▸ hK.isFlat.part_subset hBd hp)
  have hFK (y) (hy : y ∈ (F i).short.image (F i).short.radius) (k) :
      (K 0).frame k y = (F i).frame k y := by
    rw [(hK.eq_of_notMem y ?_).2 k, hFN y hy k]
    rintro ⟨p, hp, rfl⟩
    exact (hsi' _ hy).not_ge (hflat N hN j (hpart' (mem_image_of_mem _ hp))).1.le
  obtain ⟨Z, hZ⟩ := hK.exists_isSlidingLine hw hμ.1 hBd
  obtain ⟨ζ, ⟨⟨hZ, hnA⟩, hn⟩, hζ⟩ := ((hZ.and (hK.eventually_image_subset hB')).and
    (show ∀ᶠ ζ : ℝ in 𝓝[>] 0, ζ ∈ Ioc 0 (min (1 / 4) w⁻¹) from
      Ioc_mem_nhdsGT (by positivity))).exists
  have hwζ : w * ζ ≤ 1 := by
    simpa [hw.ne'] using mul_le_mul_of_nonneg_left (hζ.2.trans (min_le_right _ _)) hw.le
  replace hζ : ζ ∈ Ioc 0 (1 / 4) := ⟨hζ.1, hζ.2.trans (min_le_left _ _)⟩
  obtain ⟨Γ, hΓ⟩ := hZ.exists_isSpeedFamily hζ.1
  have hsurf := hK.exists_hasSurface hμ.1 hd0 hB' hH.one_le hη₁
    ((div_le_iff₀' hη₁).1 hl.2) hk₀ hm₀ (by linarith) hr₁L hray (δ' := δ₁) (fun r => ?_)
    (contMDiff_direction N.isFrame u₀ hu₀ hu0) hfit.dotProduct_self hn₀ hx₀ hD hw hδ.1 hε hμε.2
    (fun j x hx => hflat N hN j hx) hFN hfit.eq_of_mem_short hG₁ hs1 hs2
    (fun j p hp hp' => (hs3 j p ⟨hp.1, by linarith [hp.2]⟩ hp').mono fun y hy _ => hy.2) hs4
    (hA.isClosed i) hFA one_pos hx
    rfl (hpage j) hline hs₁ hKG hKv hu hFK rfl hζ hwζ hnA hZ hΓ
  rotate_left
  · rw [hH''.speed_eq]
    exact (hHs r).trans (mul_le_mul_of_nonneg_left (hH''.rate_le r) (by positivity))
  obtain ⟨κ₁, hκ₁, ρ, hρ, hρF, V', St, χ, hfield, hchart, hrc, hspin, hboxes, hbox,
    ⟨W, hWo, hSW, hWE, hWs, hWF⟩, hslow, hcut, hχ1, hsurf⟩ := hsurf
  obtain ⟨κ₂, hκ₂, hinv⟩ := hinv (fun j x hx => (hflat N hN j hx).1) hline hG hK hs₁ hKG hFK hζ rfl
    hZ hΓ
  have hm := contMDiff_direction N.isFrame u₀ hu₀ hu0
  have hm1 := hfit.dotProduct_self
  rw [← hu] at hm hm1
  obtain ⟨κ₃, hκ₃, htime⟩ := AlignedField.IsSlide.exists_hasTimes hD (hA.isClosed i) hFA one_pos
    one_pos hμ.1 hd0 ⟨hε.1, by linarith [hε.2]⟩ hB' (fun j x hx => (hflat N hN j hx).1) hsi' hx hG₁
    hK hKG hn hΓ
  obtain ⟨κ, hκ, hκκ₁, hκκ₂, hκκ₃⟩ : ∃ κ > 0, κ ≤ κ₁ ∧ κ ≤ κ₂ ∧ κ ≤ κ₃ :=
    ⟨min κ₁ (min κ₂ κ₃), by positivity, by simp, by simp, by simp⟩
  refine ⟨Z, ζ, Γ, hζ, hnA, hZ, hΓ, κ, hκ, fun c' t₁ t₂ hc' hc₁ hc₂ hc => ?_⟩
  have hcs : HasCompactSupport (deriv c') := by
    obtain ⟨t₁, h₁⟩ := eventually_atBot.1 hc₁
    obtain ⟨t₂, h₂⟩ := eventually_atTop.1 hc₂
    refine .intro (isCompact_Icc (a := t₁) (b := t₂)) fun t ht => ?_
    obtain h | h := not_and_or.1 ht
    · rw [EventuallyEq.deriv_eq (f := fun _ => _) (by
        filter_upwards [gt_mem_nhds (not_le.1 h)] with s hs using h₁ s hs.le), deriv_const]
    · rw [EventuallyEq.deriv_eq (f := fun _ => _) (by
        filter_upwards [lt_mem_nhds (not_le.1 h)] with s hs using h₂ s hs.le), deriv_const]
  obtain ⟨v, r, σ, hfill, hsurf, hσ, hrest, hends⟩ := hsurf c' hc' hcs fun t =>
    ⟨(hc t).1, (hc t).2.1.trans hκκ₁⟩
  have hXW {t : ℝ} {y : M} (hy : y ∈ (fun y => Θ t ((Θ s₁).symm y)) '' N.stillLines x x')
      (hyW : y ∈ W) : ∃ j, ∃ r ∈ Icc 0 (a₀ + l / 2 + 3 / 2),
        N.handle j (spacePoint (r, 0)) = y := by
    obtain ⟨z, hz, rfl⟩ := hy
    have h1 := (hK.eq_of_notMem _ fun h1 => disjoint_left.1 hWE hyW h1).1
    have h2 := (Θ t).injective (h1 t)
    rw [h2] at h1
    have h3 : Θ t ((Θ s₁).symm z) = z :=
      h2.trans ((h1 s₁).symm.trans ((Θ s₁).apply_symm_apply z))
    dsimp only at hyW ⊢
    rw [h3] at hyW ⊢
    exact hWs z hz hyW
  have hinvertible {c' : ℝ → ℝ} (hc' : ContDiff ℝ ∞ c')
      (hc : ∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ ∧ |deriv (deriv c') t| ≤ κ)
      {v : ℝ → M → Fin 3 → ℝ} {r : ℝ → M → ℝ} {σ : ℝ → M → ℍ[ℝ]}
      (hfill : ∀ t, (Γ (c' t) (deriv c' t)).IsFilled V' (v t) (r t))
      (hsurf : St.HasSurface v r (fun _ : Unit => ((F i).short.congr hFK).shrink hρ hρF)
        (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => (F i).short.rotation 0) V'
        {p | p.2 ∈ (fun y => Θ (c' p.1) ((Θ s₁).symm y)) '' N.stillLines x x'}
        (fun _ _ _ => 0) (fun _ _ _ => 0) σ) :
      St.IsInvertibleWith χ v (fun _ : Unit => ((F i).short.congr hFK).shrink hρ hρF)
        (fun _ => k) (fun _ => k) (fun _ => k) σ ![] ![] K₂ :=
    (hinv c' hc' (fun t => ⟨(hc t).1, (hc t).2.1.trans hκκ₂, (hc t).2.2.trans hκκ₂⟩) hfill hWo hSW
      (fun _ hp hpW => hXW hp hpW) (fun j r hr => hχ1 j r ⟨hr.1, by linarith [hr.2]⟩)
      hsurf).mono hK₂
  have hrate : HasRate (2 * π / T) 0 (fun (_ : Fin k) _ => 0) 0 :=
    ⟨∅, 0, rfl, fun _ _ _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  refine ⟨{
    field := fun t => Γ (c' t) (deriv c' t)
    surface := _
    unit := v
    length := r
    ends := V'
    still := St
    cutoff := χ
    radius := ρ
    sheet := _
    σ := σ
    weight := ![]
    test := ![]
    isMovingField := hΓ.isMovingField hZ (hA.isClosed i)
      (fun s y hy => (hK.eq_of_notMem y fun h => hy (N.handle_subset j (hpart' h))).1 s)
      ((image_mono (Set.prod_mono (closedBall_subset_ball (half_lt_self hζ.1))
        (Icc_subset_Ioo (by linarith [hζ.1]) (by linarith [hζ.1])))).trans
        (hnA.image_subset.trans (N.handle_subset j))) hc' hc₁ hc₂
    frame_first := hK.frame_eq _
    isFilled := hfill
    field_eq := fun t y hy => hfield y hy _ _
    eq_of_mem_chart := hchart
    exists_isOpen := ⟨W, hWo, hSW, fun p hp hpW => by
      obtain ⟨j, r, hr, h⟩ := hXW hp hpW
      obtain ⟨t, h1, h2, h3⟩ := (hrc j).exists_toFun_eq (zeroSign_eq j) hμ.1 (by norm_num)
        ⟨hr.1, hr.2.trans_lt (by linarith [hl.1.2])⟩
      have h4 := H'.isRayProfile.length_nonpos (neg_nonpos.2 hr.1)
      rw [H'.isRayProfile.odd] at h4
      exact ⟨j, t, h1, h2 ▸ neg_nonpos.1 h4, h3.trans h⟩⟩
    isSlow := hslow
    areCutoffs := hcut
    radius_pos := hρ
    radius_le := hρF
    frame_eq := hFK
    hasSurface := hsurf
    exists_isNonresonant := ⟨_, (F i).isNonresonant (by linarith [hD.lt]) hk hrate⟩
    isInvertible := ⟨K₂, hinvertible hc' hc hfill hsurf⟩
    contDiff_weight := fun j => j.elim0
    hasCompactSupport_weight := fun j => j.elim0
    contMDiff_test := fun j => j.elim0
    notMem_tsupport := fun j => j.elim0
    clockField_ne_zero := fun j => j.elim0 }, ⟨fun _ => rfl, rfl, ⟨_, ?_, ?_, hrc⟩, ?_, ?_, ?_,
      hinvertible hc' hc hfill hsurf, ?_⟩, ?_, fun t ht => ?_,
      hrc, fun j => hu ▸ hspin j, hboxes, fun j p hp hp' => ?_,
      ⟨W, hWo, hSW, fun _ hp hpW => hXW hp hpW⟩, hχ1⟩
  · linarith [hH.one_le, hl.1.2]
  · linarith [H'.tubeLength_le_core]
  · have h1 : 0 < a₀ + l + 3 / 2 := by linarith [hH.one_le, hl.1.2]
    obtain ⟨t, h2, h3, -⟩ := (hrc j).exists_toFun_eq (zeroSign_eq j) hμ.1 (by norm_num)
      ⟨(half_pos h1).le, half_lt_self h1⟩
    exact ⟨(0, _), .inr ⟨j, t, h2, h3 ▸ H'.isRayProfile.pos _ (half_pos h1), rfl⟩⟩
  · rintro p (⟨hp, -⟩ | ⟨j', t, ht, ht0, htp⟩)
    · exact hp
    · obtain ⟨h1, h2⟩ := hK.mem_stillLines hμ.1 hd0 hBd (by
        linarith [H'.tubeLength_le_core, H'.le_radius 0 le_rfl]) (hrc j') x x' ht ht0.le (c' p.1) s₁
      exact ⟨_, h1, h2.trans htp⟩
  · refine hK.isRigidSurface hD hμ.1 hd0 ⟨hε.1, by linarith [hε.2]⟩ hB' hFp
      (fun j x hx => (hflat N hN j hx).1) hsi' hx one_pos hG₁ ?_ ?_ ?_ hrc hSW hWE
      (fun y hy hyW => ?_) ?_ hFK hρ hρF hc'.continuous hsurf ⟨K₂, hinvertible hc' hc hfill hsurf⟩
      fun ς v' σ' hvσ => ?_
    · exact hm
    · exact hm1
    · exact ⟨by linarith [hH.one_le, hl.1.2], by
        linarith [H'.tubeLength_le_core, H'.le_radius 0 le_rfl]⟩
    · obtain ⟨j, r, hr, h⟩ := hWs y hy hyW
      exact ⟨j, r, ⟨hr.1, hr.2.trans_lt (by linarith [hl.1.2])⟩, h⟩
    · intro y hy hy0
      have h1 := hfield y (.inr hy) s₁ 0
      rw [hΓ.eq_static, hy0] at h1
      exact hG₁.exists_handle_eq ((H'.le_radius 0 le_rfl).trans_lt (by
        linarith [H'.strictMono_radius (show (0 : ℝ) < d + 1 by linarith)])) 0
          (hKG.eq_zero y 1 ⟨zero_le_one, le_rfl⟩ (by simp [h1]))
    · have hL := hG₁.isClosed_slice hD hFA hμ.1 hε hd0 hB' hx one_pos
      obtain ⟨t', ht', hct'⟩ : ∃ t' ∈ Icc (0 : ℝ) 1, ∀ᶠ t : ℝ in atTop,
          c' ((ς : ℤ) * t) = t' ∧ deriv c' ((ς : ℤ) * t) = 0 := by
        have h0 : ∀ᶠ t in cocompact ℝ, deriv c' t = 0 := by
          rw [← coclosedCompact_eq_cocompact]
          exact hasCompactSupport_iff_eventuallyEq.1 hcs
        have hmem {l : Filter ℝ} [NeBot l] {t' : ℝ} (h : ∀ᶠ t in l, c' t = t') :
            t' ∈ Icc (0 : ℝ) 1 := by
          obtain ⟨t, ht⟩ := h.exists
          exact ht ▸ (hc t).1
        rcases Int.units_eq_one_or ς with rfl | rfl
        · exact ⟨t₂, hmem hc₂, by simpa using hc₂.and (h0.filter_mono atTop_le_cocompact)⟩
        · refine ⟨t₁, hmem hc₁, ?_⟩
          simpa using tendsto_neg_atTop_atBot.eventually
            (hc₁.and (h0.filter_mono atBot_le_cocompact))
      obtain ⟨h', h1, h2⟩ := hsurf.exists_isFilled_limit (ς := ς)
        (L := (fun y => Θ t' ((Θ s₁).symm y)) '' N.stillLines x x') (hct'.mono fun t ht y => by
          simp only [mem_ofPred_eq, ht.1]) (fun y => (hvσ y).2)
        hm hm1
        (((Θ s₁).symm.toHomeomorph.trans (Θ t').toHomeomorph).isClosedMap _ hL)
        (G := fun t => Γ (c' t) (deriv c' t)) (K := K t')
        (hct'.mono fun t ht => by simp only [ht.1, ht.2, hΓ.eq_static]) hfill (fun y => (hvσ y).1)
      refine ⟨K₂, hinvertible (c' := fun _ => t') contDiff_const
        (fun t => ⟨ht', by simp [hκ.le]⟩) (r := fun _ => h')
        (fun _ => by simpa only [deriv_const, hΓ.eq_static] using h1) ?_⟩
      convert h2 using 1
      ext p
      simp
  · rintro q (rfl | rfl)
    · refine hends (-1) (.inr rfl) t₁ (tendsto_const_nhds.congr' ?_)
      filter_upwards [tendsto_neg_atTop_atBot.eventually hc₁] with t ht using by simp [ht]
    · refine hends 1 (.inl rfl) t₂ (tendsto_const_nhds.congr' ?_)
      filter_upwards [hc₂] with t ht using by simp [ht]
  · obtain ⟨t, ht⟩ := hc₁.exists
    exact fun h => htime t₁ (ht ▸ (hc t).1) c'
      (fun t => ⟨(h t).trans hκκ₃, (hc t).2.1.trans hκκ₃⟩) _ (fun _ => rfl) rfl
      (by linarith [hH.one_le, hl.1.2]) hrc
  · obtain ⟨h1, h2⟩ := hK.isLabelSection hD (hA.isClosed i) hAm hFA hμ.1 hε hd0 hB' hx one_pos hG₁
      hKG hlab (fun y hy => (hs1 y hy).2.2.trans (or_congr_right (and_congr_right fun _ =>
        exists_congr fun _ => eq_comm))) t
    refine ⟨hrest fun t' => (ht t').trans (ht 0).symm, _, hu ▸ h1,
      Set.ext fun p => Iff.trans ?_ (h2 p.2).symm⟩
    rw [← ht p.1]
    rfl
  · filter_upwards [hbox j p hp hp', hσ j p hp hp', hs3 j p hp hp'] with y hy hy' hsy
    obtain ⟨h1, h2⟩ := AlignedField.eq_smul_axisSection (N := N) hμ.1
      (n := direction (K 0).isFrame u) (j := j) (s := s y) (by rw [hsy.2, hy.2.1, hu, hsy.1])
    exact ⟨fun t => hy.2.2.1 _ _, fun hyV t => (hy' hyV t).trans h1, hy.2.2.2.trans (h2 _)⟩

end SeibergWitten.HeegaardPlug
