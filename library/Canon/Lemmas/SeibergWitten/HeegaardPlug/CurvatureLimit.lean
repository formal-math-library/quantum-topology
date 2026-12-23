/-
The curvature in the limit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureSum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WeakSums

/-!
# The curvature in the limit

The limit of a sequence of solutions with large perturbations is a family of points of the pages.
In the mean the curvature over the pages tends to a fixed number minus `4 π` times the sum over
these points.

## Main definition

* `SeibergWitten.HeegaardPlug.HasVacuumMeans`: the fixed numbers.

## Main result

* `SeibergWitten.HeegaardPlug.exists_hasVacuumMeans`: these numbers exist.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L}

/-- The numbers `C h` belong to the vacuum: the integrals of the curvature over the pages, with the
weight `h`, tend to `C h` minus `4 π` times the sum over the points of the limit, in the mean, at
the times at which the limit contains no whole pages. -/
def HasVacuumMeans (F : ∀ n, PlugField o ι a b c (thin n) T L) (d : M → Fin 3 → ℝ)
    (C : (S × ℝ → ℝ) → ℝ) : Prop :=
  ∀ h : S × ℝ → ℝ, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h → HasCompactSupport h →
    tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2 →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (A : ℕ → Set M) (D : ℝ) (P : PathSequence o)
      (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞), IsPlugSequence (fun n => F (φ n)) A D P →
        P.direction = d → (∀ y ∈ (F 0).page.target, P.IsBoundedAt y) → HasLimit P (F 0) N B E →
          ∀ U : Set ℝ, IsOpen U →
            (∀ ζ ∈ verticalStrip 0 1, ζ.im ∈ U → ∀ p ≠ c.symm 0, N ζ p ≠ ⊤) →
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
              Tendsto (fun n => ∫ t, ρ t * (F (φ n)).curvature
                (fun x => (P.field n).vector (d x) x) h (P.path n t)) atTop
                  (𝓝 (∫ t, ρ t * (C h - 4 * π * ∫ s in (0 : ℝ)..1,
                    ∑ᶠ p, (N (s + t * I) p).toNat * h (p, 2 - s))))

/-- The curvature in the limit, for one weight. -/
private theorem exists_forall_tendsto_curvature (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (d : M → Fin 3 → ℝ) {h : S × ℝ → ℝ}
    (hh : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2) :
    ∃ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (A : ℕ → Set M) (D : ℝ) (P : PathSequence o)
      (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞), IsPlugSequence (fun n => F (φ n)) A D P →
        P.direction = d → (∀ y ∈ (F 0).page.target, P.IsBoundedAt y) → HasLimit P (F 0) N B E →
          ∀ U : Set ℝ, IsOpen U →
            (∀ ζ ∈ verticalStrip 0 1, ζ.im ∈ U → ∀ p ≠ c.symm 0, N ζ p ≠ ⊤) →
            ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
              Tendsto (fun n => ∫ t, ρ t * (F (φ n)).curvature
                (fun x => (P.field n).vector (d x) x) h (P.path n t)) atTop
                  (𝓝 (∫ t, ρ t * (C - 4 * π * ∫ s in (0 : ℝ)..1,
                    ∑ᶠ p, (N (s + t * I) p).toNat * h (p, 2 - s)))) := by
  by_cases hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d ∧ ∀ y, d y ⬝ᵥ d y = 1
  swap
  · exact ⟨0, fun φ _ A D P N B E hP hPd => absurd ⟨hPd ▸ P.contMDiff_direction,
      hPd ▸ P.direction_self⟩ hd⟩
  have h0 : c.symm 0 ∈ c.symm '' closedBall 0 1 := ⟨0, by simp, rfl⟩
  have hsrc (p : S) (t : ℝ) (hp : p ∉ c.symm '' closedBall 0 1) (ht : t ∈ Ioo 1 2) :
      (p, t) ∈ (F 0).page.source := by
    rw [(F 0).page_source]
    exact ⟨fun h => hp ((show p = c.symm 0 from h).symm ▸ h0),
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => absurd ht.1 h.not_gt,
      fun h => absurd ht.2 h.not_gt⟩
  have hK : IsCompact (c.symm '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))
  set k := (F 0).page.target.indicator (h ∘ (F 0).page.symm)
  have hkh : tsupport k ⊆ (F 0).page '' tsupport h :=
    ((F 0).page.symm.tsupport_indicator_subset hc fun x hx => hsrc x.1 x.2 (hs hx).1 (hs hx).2).2
  have hkp : tsupport k ⊆ (F 0).page.target := hkh.trans (image_subset_iff.2 fun x hx =>
    (F 0).page.map_source (hsrc x.1 x.2 (hs hx).1 (hs hx).2))
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun x hx => by
    refine ((hh.contMDiffAt.comp x ((F 0).isSmoothChart_page.contMDiffOn_symm.contMDiffAt
      ((F 0).page.open_target.mem_nhds (hkp hx))))).congr_of_eventuallyEq ?_
    filter_upwards [(F 0).page.open_target.mem_nhds (hkp hx)] with y hy using indicator_of_mem hy _
  obtain ⟨C, hC⟩ := exists_forall_hasCurvatureLimit hF hd.1 hd.2 hk hkp
  refine ⟨C, fun φ hφ A D P N B E hP hPd hb hL U hU hN ρ hρ hρc hρU => ?_⟩
  set Ω := {q : ℂ × S | q.2 ∉ c.symm '' closedBall 0 1 ∧ q.1.re ∈ Ioo 0 1 ∧ q.1.im ∈ U}
  have hΩ : IsOpen Ω := (hK.isClosed.isOpen_compl.preimage continuous_snd).inter
    ((isOpen_Ioo.preimage (continuous_re.comp continuous_fst)).inter
      (hU.preimage (continuous_im.comp continuous_fst)))
  have hΩp (q : ℂ × S) (hq : q ∈ Ω) : (q.2, 2 - q.1.re) ∈ (F 0).page.source :=
    hsrc _ _ hq.1 ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩
  have hΦ (q : ℂ × S) (hq : q ∈ Ω) : (F 0).pageMap q = (q.1.im, (F 0).page (q.2, 2 - q.1.re)) := by
    change (q.1.im - (F 0).height q.2, _) = _
    rw [(F 0).height_eq_zero _ hq.1, sub_zero]
  have hinj : InjOn (F 0).pageMap Ω := fun q hq q' hq' h => by
    rw [hΦ q hq, hΦ q' hq'] at h
    have h1 := (F 0).page.injOn (hΩp q hq) (hΩp q' hq') (congrArg Prod.snd h)
    exact Prod.ext (Complex.ext (sub_right_injective (congrArg Prod.snd h1))
      (congrArg Prod.fst h)) (congrArg Prod.fst h1)
  have hGs := tsupport_mul_subset_prod ρ k
  have hGc : HasCompactSupport fun x : ℝ × M => ρ x.1 * k x.2 :=
    (hρc.isCompact.prod (isClosed_tsupport k).isCompact).of_isClosed_subset
      (isClosed_tsupport _) hGs
  have hsum : P.TendstoSums (F 0).pageMap N Ω fun x => ρ x.1 * k x.2 := by
    refine PathSequence.tendstoSums (D := D) hΩ hinj (fun x hx => congrArg Prod.fst (hΦ x hx))
      (fun x hx => hN _ hx.2.1 hx.2.2 _ fun h => hx.1 (h ▸ h0)) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => hL.page x (hΩp x hx)) ?_ ?_ ?_
    · rw [← hF.pageMap_eq (φ 0)]
      exact hP.isBoxAt_pageMap (by rw [hF.page_eq]; exact hΩp x hx)
    · rw [hΦ x hx]
      exact hP.isSteadyAt (.inl (.inl (by
        rw [hF.page_eq]
        exact (F 0).page.map_source (hΩp x hx))))
    · rw [hΦ x hx]
      exact hb _ ((F 0).page.map_source (hΩp x hx))
    · exact (hρ.contMDiff.comp contMDiff_fst).mul (hk.comp contMDiff_snd)
    · exact hGc
    · refine hGs.trans ?_
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      obtain ⟨⟨p, s⟩, hps, hp⟩ := hkh hy
      have h1 : ((⟨2 - s, t⟩, p) : ℂ × S) ∈ Ω :=
        ⟨(hs hps).1, ⟨by linarith [(hs hps).2.2], by linarith [(hs hps).2.1]⟩, hρU ht⟩
      refine ⟨_, h1, (hΦ _ h1).trans ?_⟩
      simp [hp]
  set X : ℂ → ℝ := fun ζ => ∑ᶠ p, (N ζ p).toNat * h (p, 2 - ζ.re) with hXdef
  set R : ℂ → ℝ := fun ζ => (Ioo 0 1).indicator (fun _ => ρ ζ.im * X ζ) ζ.re with hRdef
  have hX : (fun ζ => ∑ᶠ p, ((N ζ p).toNat * Ω.indicator ((fun x : ℝ × M => ρ x.1 * k x.2) ∘
      (F 0).pageMap) (ζ, p) : ℝ)) = R := by
    funext ζ
    by_cases hζ : ζ.re ∈ Ioo 0 1 ∧ ζ.im ∈ U
    · rw [hRdef, hXdef]
      simp only [indicator_of_mem hζ.1]
      rw [← smul_eq_mul (ρ ζ.im), smul_finsum]
      refine finsum_congr fun p => ?_
      by_cases hp : p ∈ c.symm '' closedBall 0 1
      · rw [indicator_of_notMem fun h => h.1 hp,
          image_eq_zero_of_notMem_tsupport (f := h) fun h => (hs h).1 hp]
        simp
      · have h1 : (ζ, p) ∈ Ω := ⟨hp, hζ⟩
        have h2 : k ((F 0).page (p, 2 - ζ.re)) = h (p, 2 - ζ.re) := by
          refine (indicator_of_mem ((F 0).page.map_source (hΩp _ h1)) _).trans ?_
          rw [Function.comp_apply, (F 0).page.left_inv (hΩp _ h1)]
        rw [indicator_of_mem h1, Function.comp_apply, hΦ _ h1, h2, smul_eq_mul]
        ring
    · have h1 (p : S) : (ζ, p) ∉ Ω := fun h => hζ h.2
      have h2 (h : ζ.re ∈ Ioo 0 1) : ρ ζ.im = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hζ ⟨h, hρU h'⟩
      simp +contextual [h1, hRdef, indicator, h2]
  have hRi : Integrable R := hX ▸ hsum.integrable
  have hR := hX ▸ hsum.tendsto_integral
  have hlim := (hC φ hφ A D P hP hPd hb ρ hρ hρc).tendsto_integral.sub (hR.const_mul (4 * π))
  refine (hlim.congr' ?_).trans_eq ?_
  · filter_upwards [(hC φ hφ A D P hP hPd hb ρ hρ hρc).eventually_integrable,
      hsum.eventually_integrable] with n h1 h2
    rw [hP.field_eq n] at h1 h2 ⊢
    have := isLocallyFiniteMeasure_frameVolume (F (φ n)).isFrame
    have : IsFiniteMeasure (frameVolume (F (φ n)).frame) := CompactSpace.isFiniteMeasure
    set κ : ℝ × M → ℝ := fun x => (F (φ n)).field x.2 ⬝ᵥ starCurvature (F (φ n)).isFrame
      (fun x => (F (φ n)).vector (d x) x) (P.path n x.1).1 x.2
    have h3 : (fun x : ℝ × M => ρ x.1 * k x.2 * P.curvatureSum n x -
        4 * π * (ρ x.1 * k x.2 * (F (φ n)).crossForm (P.form n) x)) =
          fun x => ρ x.1 * (k x.2 * κ x) := by
      funext x
      have h4 {f : ExactField o} (hf : f = (F (φ n)).toExactField) : f.field x.2 ⬝ᵥ
          starCurvature f.isFrame (fun x => f.vector (d x) x) (P.path n x.1).1 x.2 = κ x := by
        rw [hf]
      rw [PathSequence.curvatureSum, hPd, h4 (hP.field_eq n), hP.field_eq n]
      ring
    rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul _), h3, integral_prod]
    · refine integral_congr_ae (.of_forall fun t => ?_)
      change ∫ y, ρ t * (k y * κ (t, y)) ∂_ = ρ t * _
      rw [integral_const_mul, PlugField.curvature, hF.page_eq (φ n)]
    · exact h3 ▸ h1.sub (h2.const_mul (4 * π))
  · have hm := Complex.volume_preserving_equiv_real_prod.symm
    have h1 : Integrable (fun z : ℝ × ℝ => R ⟨z.1, z.2⟩) ((volume : Measure ℝ).prod volume) :=
      (hm.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hRi
    have h2 (t : ℝ) : ∫ s, R ⟨s, t⟩ = ρ t * ∫ s in (0 : ℝ)..1, X (s + t * I) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun s => ?_)
      change (Ioo 0 1).indicator (fun _ => ρ t * X ⟨s, t⟩) s =
        (Ioo 0 1).indicator (fun s : ℝ => ρ t * X (s + t * I)) s
      simp only [indicator, Complex.mk_eq_add_mul_I]
    have h3 : ∫ ζ, R ζ = ∫ t, ρ t * ∫ s in (0 : ℝ)..1, X (s + t * I) := by
      rw [← hm.integral_comp' R]
      refine (integral_prod_symm _ h1).trans ?_
      simp only [h2]
    have h4 : Integrable fun t => ρ t * ∫ s in (0 : ℝ)..1, X (s + t * I) := by
      simpa only [h2] using h1.integral_prod_right
    have h5 : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
    rw [h3, ← integral_mul_const, ← integral_const_mul, ← integral_sub (h5.mul_const C)
      (h4.const_mul _)]
    refine congrArg 𝓝 (integral_congr_ae (.of_forall fun t => ?_))
    simp [hXdef]
    ring

/-- **The curvature in the limit**: its integrals over the pages tend to sums over the points of the
limit, with the same constants for all subsequences of the fields. -/
theorem exists_hasVacuumMeans (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (d : M → Fin 3 → ℝ) : ∃ C, HasVacuumMeans F d C := by
  choose! C hC using fun h hh hc hs =>
    exists_forall_tendsto_curvature hD hF d (h := h) hh hc hs
  exact ⟨C, hC⟩

end SeibergWitten.HeegaardPlug
