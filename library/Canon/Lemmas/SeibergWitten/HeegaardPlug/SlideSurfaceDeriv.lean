/-
The derivatives of the moving fields along the surfaces of lines that slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideFieldDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingFieldDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceFieldDeriv

/-!
# The moving fields of slow slides along their lines

In an aligned field of a plug, one line of a generator slides in the neck of a handle. If it moves
slowly, then the covariant derivatives of the moving field along the lines are bounded in the scale
of the handles, off the barriers. The bound belongs to the plug, to its handles and to the slide.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.exists_holds_norm_fieldDeriv_slide_le`
-/

open Filter HeegaardFloer Manifold Metric SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The still fields** of a generator along its lines, off the barriers. -/
private theorem exists_norm_fieldDeriv_still_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) (j : Fin g ⊕ Fin g) :
    ∃ (C : ℕ → ∀ {d : ℝ}, Handle w d → ℝ) (d₀ : ℝ),
      ∀ d ≥ d₀, ∀ H : Handle w d, ∀ᶠ n in atTop, ∀ (H' : Handle w d) (a₁ b₁ : ℝ),
        H.IsRaised H' a₁ b₁ → ∀ B, H.radius (d + 1) + 1 ≤ B → ∀ᶠ η in 𝓝[>] 0, ∀ᶠ μ in 𝓝[>] 0,
          ∀ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B, ∀ G, N.IsStill η x' G →
            ∀ z ∈ N.stillLines x x', (∀ j, ∀ r ∈ Icc a₁ b₁, N.handle j (spacePoint (r, 0)) ≠ z) →
              ∀ i, ‖imQ (fieldDeriv N.isFrame G.field z i)‖ ≤ C n H / μ := by
  obtain ⟨d₁, h1⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hx hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) hx' one_pos one_pos
  choose K hK using h1
  have h2 (n : ℕ) {d : ℝ} (H : Handle w d) : ∃ C : ℝ, ∀ hd : d ≥ d₁, 2 < d → 0 ≤ K d hd H →
      δ n ≤ δ₀ → (∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F n).page q ∉ A n) →
      ∃ μ₀ > 0, ∀ {H' : Handle w d} {μ B η a₁ b₁ : ℝ}
        {N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B} {G : ExactField o}
        {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ},
        H.IsRaised H' a₁ b₁ → 0 < μ → μ ≤ μ₀ → H.radius 0 < B →
        N.IsGuided (K d hd H) 1 1 η (fun _ => x) (fun _ => G) ξ V →
          ∀ z, (0, z) ∈ N.surface (fun _ => x) ξ →
            (∀ j, ∀ r ∈ Icc a₁ b₁, N.handle j (spacePoint (r, 0)) ≠ z) →
              ∀ i, ‖imQ (fieldDeriv N.isFrame G.field z i)‖ ≤ C / μ := by
    by_cases h : ∃ hd : d ≥ d₁, 2 < d ∧ 0 ≤ K d hd H ∧ δ n ≤ δ₀ ∧
      ∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) → (F n).page q ∉ A n
    · obtain ⟨hd, hd2, hK0, hδ, hFA⟩ := h
      obtain ⟨C, μ₀, hμ₀, h2⟩ := (F n).exists_norm_fieldDeriv_surface_le H hw hd2
        (hA.pos_right n) hK0 (fun j z hz => (hA.isCollar j).injective_mfderiv z (hz.trans_le hδ))
        (fun j => ⟨(hA.isSqueeze j).contDiffOn.mono
          (prod_mono (fun z hz => lt_of_lt_of_le hz hδ) subset_rfl), (hA.isSqueeze j).add_period,
          fun z t hz => (hA.isSqueeze j).im_pos z t (hz.trans_le hδ), fun z t hz =>
            (hA.isSqueeze j).mfderiv_apply z t (hz.trans_le hδ), (hA.isSqueeze j).exists_eq_exp.imp
              fun k h => ⟨h.1, fun z t hz => h.2 z t (hz.trans_le hδ)⟩,
          (hA.isSqueeze j).integral_eq⟩) (hA.isClosed n) (hA.pos_left n) hFA
      exact ⟨C, fun _ _ _ _ _ => ⟨μ₀, hμ₀, fun hH hμ hμ' hB hG z hz hzb =>
        (h2 hH hμ hμ' hB one_pos hG (0, z) hz hzb).1⟩⟩
    · exact ⟨0, fun hd hd2 hK0 hδ hFA => (h ⟨hd, hd2, hK0, hδ, hFA⟩).elim⟩
  choose C hC using h2
  refine ⟨fun n _ H => C n H, max d₁ 3, fun d hd H => ?_⟩
  have hd1 : d ≥ d₁ := (le_max_left _ _).trans hd
  have hd2 : 2 < d := by linarith [(le_max_right d₁ 3).trans hd]
  filter_upwards [hA.eventually_isProductAt, hA.eventually_le] with n hn hδ H' a₁ b₁ hH B hB
  rw [← hF.page_eq n] at hn
  obtain ⟨η₁, hη₁, h3⟩ := hK d hd1 H H' hH.stretch_eq hH.radius_eq (thin n) (F n) (A n) (ε n)
    (δ n) B ⟨hA.pos_right n, hδ⟩ hB
  have hB0 : H.radius 0 < B :=
    (H.strictMono_radius (by linarith : (0 : ℝ) < d + 1)).trans_le (by linarith)
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  by_cases hK0 : 0 ≤ K d hd1 H
  · obtain ⟨μ₀, hμ₀, h4⟩ := hC n H hd1 hd2 hK0 hδ fun q hq hq2 => (hn q hq hq2).1
    filter_upwards [h3 η hη, Ioc_mem_nhdsGT hμ₀] with μ h3 hμ N G hG z hz hzb i
    obtain ⟨ξ, V, h5, -, h6⟩ := (h3 N).2 G hG
    refine h4 hH hμ.1 hμ.2 hB0 h5 z ?_ hzb i
    obtain (h7 | ⟨j, t, ht, h7⟩) | h7 := hz
    · exact .inl (.inl h7)
    · exact .inl (.inr ⟨j, t, ht, by rw [(h6 j 0 t).2]; exact h7⟩)
    · exact .inr h7
  · filter_upwards [h3 η hη, self_mem_nhdsWithin] with μ h3 hμ N G hG z hz hzb i
    obtain ⟨ξ, V, h5, -⟩ := (h3 N).2 G hG
    replace hμ : 0 < μ := hμ
    have h6 : 0 < N.delay j := (by positivity : 0 < μ * (d + 2)).trans (N.lt_delay j)
    have h7 : |(ξ j (0, 0)).im| ≤ K d hd1 H * μ * N.height j 0 :=
      le_of_add_le_of_nonneg_left ((h5.isGuide j).norm_curve_le 0 0 ⟨le_rfl, h6⟩).1 (abs_nonneg _)
    exact (hK0 (nonneg_of_mul_nonneg_left (mul_assoc (K d hd1 H) μ _ ▸ (abs_nonneg _).trans h7)
      (mul_pos hμ (neckHeight_pos H'.stretch_pos hμ.ne' _)))).elim

/-- **The moving fields of slow slides** along the sliding lines, where the exchange of two copies
is not complete. -/
theorem IsAligning.exists_holds_norm_fieldDeriv_slide_le (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram a b c T) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) (j : Fin g ⊕ Fin g) (E : ℝ → Slide) :
    ∃ C : ℕ → ∀ {d : ℝ}, Handle w d → ℝ, HoldsWithScale F w A P ν ε δ fun {n d _ μ _} s η N =>
      ∀ G, N.IsStill η x' G → ∀ (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : ℝ → ExactField o),
        N.IsSlide j (E d) Θ K → ∀ s₁, N.IsStillAt j (E d) K x x' G s₁ →
      let n' (p : ℂ × ℝ) : M := N.neck j (p.1 + (E d).curve (0, p.2), p.2)
      ∀ Z, ∀ ζ ∈ Ioc (0 : ℝ) (1 / 4),
        MapsTo n' (lineBox (E d).first (E d).last ζ) (N.handle j).target →
        IsSlidingLine K Θ Z n' (E d).first (E d).last ζ →
        ∀ Γ, IsSpeedFamily K Θ Z n' (E d).first (E d).last ζ Γ → ∃ κ > 0, ∀ {c' : ℝ → ℝ} {t : ℝ},
          ContDiff ℝ ∞ c' → c' t ∈ Icc 0 1 → |deriv c' t| ≤ κ → |deriv (deriv c') t| ≤ κ →
          ∀ y ∈ (fun y => Θ (c' t) ((Θ s₁).symm y)) '' N.stillLines x x', N.exchangeAngle s y ≠ 0 →
            (∀ i, ‖imQ (fieldDeriv (K 0).isFrame (Γ (c' t) (deriv c' t)).field y i)‖ ≤
              C n s.handle / μ) ∧
              ‖imQ (deriv (fun t => (Γ (c' t) (deriv c' t)).field y) t)‖ ≤ C n s.handle / μ := by
  obtain ⟨C, d₁, hstill⟩ := exists_norm_fieldDeriv_still_le (o := o) (ι := ι) hD hF hA hw hx hx' j
  have h1 (d : ℝ) : ∃ C₁ : ℝ, (E d).IsFlat w d → ∀ {n : ℕ} {H : Handle w d} {μ B : ℝ}
      {N : AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      {K : ℝ → ExactField o}, N.IsSlide j (E d) Θ K → 0 < μ → H.radius d + 1 ≤ B →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 d, ∀ i,
          ‖imQ (fieldDeriv (K 0).isFrame (K s).field (N.neck j ((E d).curve (s, t), t)) i)‖ ≤
            C₁ / μ := by
    by_cases h : (E d).IsFlat w d
    · obtain ⟨C₁, h1⟩ := h.exists_norm_fieldDeriv_le hw.le
      exact ⟨C₁, fun _ _ _ _ _ _ _ _ => h1⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose C₁ hC₁ using h1
  obtain ⟨r₀, hr₀, hC⟩ := hA.exists_hasCollar
  refine ⟨fun n d H => |C₁ d| + |C n H| + 1, ((hA.holds_apply_two_eq_zero hF hw hr₀ hr₀
    hC).holdsWithScale.and (.of_isFlat (Q := fun {_ _ _ _ B} _ _ N => (∀ p ∈ ball 0 B, ∀ r : ℝ,
      ∀ t ∈ Ico 0 (N.delay j), N.line j (r, t) = N.handle j p → p 2 = 0) → _)
    ⟨0, d₁, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH hH' _ => ?_⟩)).mono fun _ η N h => h.2 (h.1 j)⟩
  filter_upwards [hstill d hd H, hA.eventually_isProductAt,
    hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hstill hn hε
  rw [← hF.page_eq n] at hn
  refine .of_forall fun K₀ => .of_forall fun _ H' hr _ => ?_
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
  filter_upwards [hstill H' a₁ b₁ hr B hB] with η hstill
  filter_upwards [hstill, self_mem_nhdsWithin] with μ hstill hμ N _ hline G hG Θ K hK s₁ hKG n' Z ζ
    hζ hn' hZ Γ hΓ
  replace hμ : 0 < μ := hμ
  have hd0 : 1 < d := by
    have := hK.isFlat.one_le
    have := hK.isFlat.lt
    have := hK.isFlat.le_sub
    linarith
  have hrad := H.strictMono_radius
  have hBd : H'.radius d + 1 ≤ B := by
    rw [hr.radius_eq]
    linarith [hrad (by linarith : d < d + 1)]
  have h2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Ioo 0 d) (i : Fin 3) :
      ‖imQ (fieldDeriv (K 0).isFrame (K s).field (N.neck j ((E d).curve (s, t), t)) i)‖ ≤
        (|C₁ d| + |C n H|) / μ := by
    refine (hC₁ d hK.isFlat hK hμ hBd s hs t ht i).trans ?_
    gcongr
    linarith [le_abs_self (C₁ d), abs_nonneg (C n H)]
  have h3 (z : M) (hz : z ∈ N.stillLines x x' ∩
      {z | ∀ j, ∀ r ∈ Icc a₁ b₁, N.handle j (spacePoint (r, 0)) ≠ z}) (i : Fin 3) :
      ‖imQ (fieldDeriv N.isFrame G.field z i)‖ ≤ (|C₁ d| + |C n H|) / μ := by
    refine (hstill N G hG z hz.1 hz.2 i).trans ?_
    gcongr
    linarith [le_abs_self (C n H), abs_nonneg (C₁ d)]
  obtain ⟨κ, hκ, h⟩ := hK.exists_norm_fieldDeriv_le hμ (hA.pos_right n)
    ⟨hA.pos_left n, by linarith⟩ hBd (fun q hq hq2 => (hn q hq hq2).1) hline hKG rfl hζ hn' hZ hΓ
    (one_div_pos.2 hμ) h2 h3
  refine ⟨κ, hκ, fun {c' t} hc ht h4 h5 => ?_⟩
  rintro _ ⟨z, hz, rfl⟩ h0
  have hzb (k : Fin g ⊕ Fin g) (r : ℝ) (hrb : r ∈ Icc a₁ b₁) :
      N.handle k (spacePoint (r, 0)) ≠ z := by
    rintro rfl
    have hr0 : 0 ≤ r := by linarith [hrb.1, hH.one_le, hH.add_le, hH.nine_le]
    have hrn : ‖spacePoint (r, 0)‖ = r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hr0, norm_spacePoint_sq]
      simp
    have hrR : r ≤ H.radius 0 := by
      linarith [hrb.2, hH.add_le_tubeLength, hH.nine_le, H.tubeLength_le_core, H.le_radius 0 le_rfl]
    have hrB : r < B := by linarith [hrad (by linarith : 0 < d + 1)]
    have h6 : N.handle k (spacePoint (r, 0)) ∉ N.handle j '' (E d).part H' := by
      rintro ⟨p, hp, h6⟩
      have hps : p ∈ (N.handle j).source :=
        (N.isScaled j).source_eq ▸ hK.isFlat.part_subset hBd hp
      have hrs : spacePoint (r, 0) ∈ (N.handle k).source :=
        (N.isScaled k).source_eq ▸ mem_ball_zero_iff.2 (hrn.trans_lt hrB)
      obtain rfl : j = k := by
        by_contra hjk
        exact disjoint_left.1 (N.disjoint hjk) (.inl ((N.handle j).map_source hps))
          (.inl (h6 ▸ (N.handle k).map_source hrs))
      obtain rfl := (N.handle j).injOn hps hrs h6
      have h7 := hp.1.1
      rw [hr.radius_eq] at h7
      have h8 := hrad (by linarith [hK.isFlat.one_le] : 0 < (E d).first)
      have h9 : √(spacePoint (r, 0) 0 ^ 2 + spacePoint (r, 0) 1 ^ 2) = r := by
        simp [spacePoint, Real.sqrt_sq hr0]
      linarith
    have h7 := (hK.eq_of_notMem _ h6).1
    have h8 : Θ (c' t) ((Θ s₁).symm (N.handle k (spacePoint (r, 0)))) =
        N.handle k (spacePoint (r, 0)) := by
      rw [← h7 s₁, Diffeomorph.symm_apply_apply, h7, h7]
    refine h0 ?_
    dsimp only
    rw [h8, N.exchangeAngle_axis _ k ⟨hr0, hrB⟩, FineScale.exchangePart_eq_one, sub_self, mul_zero]
    linarith [hrb.2, hH.nine_le]
  obtain ⟨h6, h7⟩ := h hc ht h4 h5 z ⟨hz, hzb⟩
  refine ⟨fun i => (h6 i).trans_eq (by ring), h7.trans ?_⟩
  gcongr
  linarith [abs_nonneg (C₁ d), abs_nonneg (C n H)]

end SeibergWitten.HeegaardPlug
