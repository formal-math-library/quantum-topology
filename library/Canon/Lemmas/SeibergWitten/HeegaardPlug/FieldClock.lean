/-
Equal curvatures of the solutions for one field of the plug and the pages of their limits.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureSum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WeakSums

/-!
# Clocks for one field

For solutions for larger and larger multiples of one field, the curvature over the pages and `4 π`
times the sum over the zeros cancel in the mean, up to a number that does not depend on the
solutions. So if the curvatures of two sequences have the same means, so have their limits.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_forall_hasCurvatureLimit`: the curvature in the mean.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.integral_eq`: the means over the pages of the limits.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}

/-- **The curvature in the mean** for one field: the limit does not depend on the solutions. -/
theorem PlugField.exists_forall_hasCurvatureLimit (hA : IsClosed A) (hFA : F.handles ⊆ A)
    {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1)
    {k : M → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkA : tsupport k ⊆ Aᶜ) :
    ∃ C : ℝ, ∀ (ε D : ℝ) (P : PathSequence o), IsFieldSequence F A ε D P → P.direction = d →
      ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → P.HasCurvatureLimit ρ k C := by
  refine induction_on_tsupport hk (.of_compactSpace k) (p := fun k => ∃ C : ℝ, ∀ (ε D : ℝ)
    (P : PathSequence o), IsFieldSequence F A ε D P → P.direction = d → ∀ ρ : ℝ → ℝ,
      ContDiff ℝ ∞ ρ → HasCompactSupport ρ → P.HasCurvatureLimit ρ k C) ?_ ?_ ?_
  · exact ⟨0, fun ε D P _ _ ρ _ _ => ⟨by simp, by simp⟩⟩
  · rintro g g' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun ε D P h hP ρ hρ hρc => ?_⟩
    obtain ⟨h1, h2⟩ := hC ε D P h hP ρ hρ hρc
    obtain ⟨h3, h4⟩ := hC' ε D P h hP ρ hρ hρc
    constructor <;> simp only [Pi.add_apply, mul_add, add_mul]
    · exact (h1.and h3).mono fun n hn => hn.1.add hn.2
    · exact (h2.add h4).congr' ((h1.and h3).mono fun n hn => (integral_add hn.1 hn.2).symm)
  · intro x hx
    have hxA := hA.isOpen_compl.mem_nhds (hkA hx)
    obtain ⟨v, hv, hv1, hvF⟩ := exists_unit_field_eventuallyEq F.contMDiff
      (x := x) (by filter_upwards [hxA] with y hy using F.dotProduct_self y fun h => hy (hFA h))
    obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (hvF.and hxA)
    have hdir : direction F.isFrame (fun x => F.vector (d x) x) = d := funext fun x =>
      direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hd1 x
    have hd' := hdir.symm ▸ hd
    have hd1' (y : M) : direction F.isFrame (fun x => F.vector (d x) x) y ⬝ᵥ
        direction F.isFrame (fun x => F.vector (d x) x) y = 1 := by rw [hdir, hd1]
    obtain ⟨W, hW, -, hLOC⟩ := exists_abs_integral_starCurvature_le (he := F.isFrame)
      (u := fun x => F.vector (d x) x) hd' hd1' hv hv1 (contMDiff_const (c := (0 : Fin 3 → ℝ)))
    refine ⟨O, hOo.mem_nhds hxO, fun g hg hgO =>
      ⟨∫ y, g y * (v y ⬝ᵥ W y) ∂frameVolume F.frame, fun ε D P h hP ρ hρ hρc => ?_⟩⟩
    subst hP
    refine PathSequence.hasCurvatureLimit (D := D) hd' hd1' hv hv1 hW hLOC hxO
      (.of_forall fun n => ⟨hOo, fun y hy k => ?_, fun y hy => ?_, fun y hy => ?_⟩) (fun s => ?_)
      (fun y hy => h.isBoundedAt y (hO hy).2) hg (hgO.trans inter_subset_left) hρ hρc
    · rw [h.field_eq]
    · rw [P.direction_eq, hdir]
    · rw [h.field_eq]
      exact (hO hy).1.symm
    · filter_upwards [P.tendsto_strength.eventually_ge_atTop 0] with n hr
      exact (h.isPathOn n (max s 1)).mono hr le_rfl (fun y hy => (hO hy).2) (le_max_left _ _)
        (lt_max_of_lt_right one_pos)

open Classical in
/-- The integrals of the curvature tend to a number minus `4 π` times the mean over the pages of the
limit. The number does not depend on the solutions, and only the integral of the weight enters. -/
theorem IsFieldSequence.exists_forall_tendsto_curvature [RiemannSurface S]
    (hD : IsPlugDiagram a b c T) (h : IsFieldSequence F A ε D P) (hε : 0 < ε) {f : S × ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo (1 + ε) (2 - ε)) :
    ∃ C : ℝ, ∀ (P' : PathSequence o) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞)
      (U : ℂ → SymmetricProductSpace S g), IsFieldSequence F A ε D P' → HasFieldLimit P' F ε N B E →
        P'.direction = P.direction →
        (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ p ≠ c.symm 0, N ζ p = (points (U ζ)).count p) →
        ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
          Tendsto (fun n => ∫ t, ρ t * F.curvature (fun x => F.vector (P.direction x) x) f
            (P'.path n t)) atTop (𝓝 ((∫ t, ρ t) * C - 4 * π * ∫ ζ in {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)},
              ρ ζ.im * ((points (U ζ)).map fun p => f (p, 2 - ζ.re)).sum)) := by
  have h0 : c.symm 0 ∈ c.symm '' closedBall 0 1 := ⟨0, by simp, rfl⟩
  have hsrc (q : S × ℝ) (hq : q.1 ∉ c.symm '' closedBall 0 1) (ht : q.2 ∈ Ioo (1 + ε) (2 - ε)) :
      q ∈ F.page.source :=
    F.mem_page_source_of_mem_Ioo (fun h => hq (h ▸ h0)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK : IsCompact (c.symm '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))
  set k := F.page.target.indicator (f ∘ F.page.symm)
  have hkf : tsupport k ⊆ F.page '' tsupport f :=
    (F.page.symm.tsupport_indicator_subset hc fun x hx => hsrc x (hs hx).1 (hs hx).2).2
  have hkp : tsupport k ⊆ F.page.target := hkf.trans (image_subset_iff.2 fun x hx =>
    F.page.map_source (hsrc x (hs hx).1 (hs hx).2))
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun x hx => by
    refine ((hf.contMDiffAt.comp x (F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
      (F.page.open_target.mem_nhds (hkp hx))))).congr_of_eventuallyEq ?_
    filter_upwards [F.page.open_target.mem_nhds (hkp hx)] with y hy using indicator_of_mem hy _
  obtain ⟨C, hC⟩ := F.exists_forall_hasCurvatureLimit h.isClosed h.handles_subset
    P.contMDiff_direction P.direction_self hk (hkf.trans (image_subset_iff.2 fun x hx =>
      (h.isProductAt x (hsrc x (hs hx).1 (hs hx).2) (hs hx).2).1))
  refine ⟨C, fun P' N B E U hP hL hPd hN ρ hρ hρc => ?_⟩
  set Ω := {q : ℂ × S | q.2 ∉ c.symm '' closedBall 0 1 ∧ q.1.re ∈ Ioo ε (1 - ε)}
  have hΩ : IsOpen Ω := (hK.isClosed.isOpen_compl.preimage continuous_snd).inter
    (isOpen_Ioo.preimage (continuous_re.comp continuous_fst))
  have hΩ0 (q : ℂ × S) (hq : q ∈ Ω) : q.2 ≠ c.symm 0 := fun h => hq.1 (h ▸ h0)
  have hΩt (q : ℂ × S) (hq : q ∈ Ω) : 2 - q.1.re ∈ Ioo (1 + ε) (2 - ε) :=
    ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hΩp (q : ℂ × S) (hq : q ∈ Ω) : (q.2, 2 - q.1.re) ∈ F.page.source := hsrc _ hq.1 (hΩt q hq)
  have hΦ (q : ℂ × S) (hq : q ∈ Ω) : F.pageMap q = (q.1.im, F.page (q.2, 2 - q.1.re)) := by
    change (q.1.im - F.height q.2, _) = _
    rw [F.height_eq_zero _ hq.1, sub_zero]
  have hinj : InjOn F.pageMap Ω := fun q hq q' hq' h => by
    rw [hΦ q hq, hΦ q' hq'] at h
    have h1 := F.page.injOn (hΩp q hq) (hΩp q' hq') (congrArg Prod.snd h)
    exact Prod.ext (Complex.ext (sub_right_injective (congrArg Prod.snd h1))
      (congrArg Prod.fst h)) (congrArg Prod.fst h1)
  have hA (q : ℂ × S) (hq : q ∈ Ω) : (F.pageMap q).2 ∉ A :=
    (hP.isProductAt _ (hΩp q hq) (hΩt q hq)).1
  have hGs := tsupport_mul_subset_prod ρ k
  have hsum : P'.TendstoSums F.pageMap N Ω fun x => ρ x.1 * k x.2 := by
    refine PathSequence.tendstoSums (D := D) hΩ hinj (fun x hx => congrArg Prod.fst (hΦ x hx))
      (fun x hx => ?_) (fun x hx => hP.isBoxAt_pageMap (hΩp x hx) (hΩt x hx))
      (fun x hx => hP.isSteadyAt (hA x hx)) (fun x hx => hP.isBoundedAt _ (hA x hx))
      (fun x hx => hL.page x (hΩ0 x hx) hx.2)
      ((hρ.contMDiff.comp contMDiff_fst).mul (hk.comp contMDiff_snd))
      ((hρc.isCompact.prod (isClosed_tsupport k).isCompact).of_isClosed_subset
        (isClosed_tsupport _) hGs) (hGs.trans ?_)
    · rw [hN _ hx.2 _ (hΩ0 x hx)]
      exact ENat.natCast_ne_top _
    · rintro ⟨t, y⟩ ⟨-, hy⟩
      obtain ⟨⟨p, s⟩, hps, hp⟩ := hkf hy
      have h1 : ((⟨2 - s, t⟩, p) : ℂ × S) ∈ Ω :=
        ⟨(hs hps).1, by linarith [(hs hps).2.2], by linarith [(hs hps).2.1]⟩
      refine ⟨_, h1, (hΦ _ h1).trans ?_⟩
      simp [hp]
  have hX : (fun ζ => ∑ᶠ p, ((N ζ p).toNat * Ω.indicator ((fun x : ℝ × M => ρ x.1 * k x.2) ∘
      F.pageMap) (ζ, p) : ℝ)) = {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}.indicator fun ζ =>
        ρ ζ.im * ((points (U ζ)).map fun p => f (p, 2 - ζ.re)).sum := by
    funext ζ
    by_cases hζ : ζ.re ∈ Ioo ε (1 - ε)
    · rw [indicator_of_mem (s := {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}) hζ, Finset.sum_multiset_map_count,
        ← finsum_eq_sum_of_support_subset, ← smul_eq_mul, smul_finsum]
      · refine finsum_congr fun p => ?_
        by_cases hp : p ∈ c.symm '' closedBall 0 1
        · rw [indicator_of_notMem fun h => h.1 hp,
            image_eq_zero_of_notMem_tsupport (f := f) fun h => (hs h).1 hp]
          simp
        · have h1 : (ζ, p) ∈ Ω := ⟨hp, hζ⟩
          have h2 : k (F.page (p, 2 - ζ.re)) = f (p, 2 - ζ.re) := by
            refine (indicator_of_mem (F.page.map_source (hΩp _ h1)) _).trans ?_
            rw [Function.comp_apply, F.page.left_inv (hΩp _ h1)]
          rw [indicator_of_mem h1, Function.comp_apply, hΦ _ h1, h2, hN ζ hζ p (hΩ0 _ h1),
            ENat.toNat_natCast, nsmul_eq_mul, smul_eq_mul]
          ring
      · intro p hp
        by_contra h1
        exact hp (by simp_all)
    · rw [indicator_of_notMem (s := {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}) hζ]
      have h1 (p : S) : (ζ, p) ∉ Ω := fun h => hζ h.2
      simp [h1]
  have hm : MeasurableSet {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)} :=
    (isOpen_Ioo.preimage continuous_re).measurableSet
  have h1 := hC ε D P' hP hPd ρ hρ hρc
  rw [← integral_indicator hm, ← hX]
  refine (h1.tendsto_integral.sub (hsum.tendsto_integral.const_mul (4 * π))).congr' ?_
  filter_upwards [h1.eventually_integrable, hsum.eventually_integrable] with n h2 h3
  rw [hP.field_eq n] at h2 h3 ⊢
  have := isLocallyFiniteMeasure_frameVolume F.isFrame
  have : IsFiniteMeasure (frameVolume F.frame) := CompactSpace.isFiniteMeasure
  set κ : ℝ × M → ℝ := fun x => F.field x.2 ⬝ᵥ MonopoleFloer.starCurvature F.isFrame
    (fun x => F.vector (P.direction x) x) (P'.path n x.1).1 x.2
  have h4 : (fun x : ℝ × M => ρ x.1 * k x.2 * P'.curvatureSum n x -
      4 * π * (ρ x.1 * k x.2 * F.crossForm (P'.form n) x)) =
        fun x => ρ x.1 * (k x.2 * κ x) := by
    funext x
    have h5 {f : ExactField o} (hf : f = F.toExactField) : f.field x.2 ⬝ᵥ
        MonopoleFloer.starCurvature f.isFrame (fun x => f.vector (P.direction x) x)
          (P'.path n x.1).1 x.2 = κ x := by
      rw [hf]
    rw [PathSequence.curvatureSum, hPd, h5 (hP.field_eq n), hP.field_eq n]
    ring
  rw [← integral_const_mul, ← integral_sub h2 (h3.const_mul _), h4, integral_prod _
    (h4 ▸ h2.sub (h3.const_mul (4 * π)))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change ∫ y, ρ t * (k y * κ (t, y)) ∂_ = ρ t * _
  rw [integral_const_mul, PlugField.curvature]

open Classical in
/-- **Clocks**: if the curvatures of two sequences for one field have the same means, so have the
pages of their limits. -/
theorem HasFieldLimit.integral_eq [RiemannSurface S] (hD : IsPlugDiagram a b c T)
    (h : IsFieldSequence F A ε D P) (hL : HasFieldLimit P F ε N B E) {P' : PathSequence o}
    {N' : ℂ → S → ℕ∞} {B' E' : ℂ → ℂ → ℕ∞} (h' : IsFieldSequence F A ε D P')
    (hL' : HasFieldLimit P' F ε N' B' E') (hd : P'.direction = P.direction) (hε : 0 < ε)
    {U U' : ℂ → SymmetricProductSpace S g}
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ p ≠ c.symm 0,
      N ζ p = (points (U ζ)).count p ∧ N' ζ p = (points (U' ζ)).count p) {f : S × ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo (1 + ε) (2 - ε)) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hP : ∀ n, ∫ t, ρ t * F.curvature (fun x => F.vector (P.direction x) x) f (P.path n t) =
      ∫ t, ρ t * F.curvature (fun x => F.vector (P.direction x) x) f (P'.path n t)) :
    ∫ ζ in {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)},
        ρ ζ.im * ((points (U ζ)).map fun p => f (p, 2 - ζ.re)).sum =
      ∫ ζ in {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)},
        ρ ζ.im * ((points (U' ζ)).map fun p => f (p, 2 - ζ.re)).sum := by
  obtain ⟨C, hC⟩ := h.exists_forall_tendsto_curvature hD hε hf hc hs
  have h1 := hC P N B E U h hL rfl (fun ζ hζ p hp => (hU ζ hζ p hp).1) ρ hρ hρc
  have h2 := hC P' N' B' E' U' h' hL' hd (fun ζ hζ p hp => (hU ζ hζ p hp).2) ρ hρ hρc
  exact mul_left_cancel₀ (by positivity : 4 * π ≠ 0)
    (sub_right_injective (tendsto_nhds_unique (h1.congr hP) h2))

end SeibergWitten.HeegaardPlug
