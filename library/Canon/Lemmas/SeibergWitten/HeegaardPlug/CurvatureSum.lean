/-
The curvature of sequences of solutions in the mean.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormComponents
import Canon.Lemmas.Manifold.SmallSupports
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CrossForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceBounds
import Canon.Lemmas.SeibergWitten.LargeField.WeakPathCurvature

/-!
# The curvature in the mean

Over the lines of a plug the curvature of late solutions and `4 π` times the two-form of their zeros
cancel in the mean, up to a function that does not depend on the solutions.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.curvatureSum`: the sum of the curvature and of the
  two-form, on the planes orthogonal to the field.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_hasCurvatureLimit`: the limit of its integrals.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The curvature of the path `n` plus `4 π` times its two-form, both across the field. -/
def PathSequence.curvatureSum (P : PathSequence o) (n : ℕ) (x : ℝ × M) : ℝ :=
  (P.field n).field x.2 ⬝ᵥ MonopoleFloer.starCurvature (P.field n).isFrame
    (fun x => (P.field n).vector (P.direction x) x) (P.path n x.1).1 x.2 +
      4 * π * (P.field n).crossForm (P.form n) x

variable [MeasurableSpace M] [BorelSpace M]

/-- The integral of the sum with the weight `ρ t k y` tends to that of `ρ`, times `C`. -/
structure PathSequence.HasCurvatureLimit (P : PathSequence o) (ρ : ℝ → ℝ) (k : M → ℝ) (C : ℝ) :
    Prop where
  eventually_integrable : ∀ᶠ n in atTop, Integrable (fun x => ρ x.1 * k x.2 * P.curvatureSum n x)
    ((volume : Measure ℝ).prod (frameVolume (P.field n).frame))
  tendsto_integral : Tendsto (fun n => ∫ x, ρ x.1 * k x.2 * P.curvatureSum n x
    ∂(volume : Measure ℝ).prod (frameVolume (P.field n).frame)) atTop (𝓝 ((∫ t, ρ t) * C))

/-- In the mean, the curvature of solutions with large perturbations is near `W` minus `4 π` times
the two-form of the zeros. -/
def IsWeakCurvature {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡 3) x) (v W : M → Fin 3 → ℝ) : Prop :=
  ∀ (U : Set M) (S D : ℝ) (η : ℝ → M → Fin 3 → ℝ), IsOpen U → 0 < S → IsSmoothFunctionFamily η →
    tsupport (fun p : ℝ × M => η p.1 p.2) ⊆ Ioo (-S) S ×ˢ U →
      ∃ C : ℝ, ∀ r, C ≤ r → ∀ z τ, IsPathOn he u v 0 r D S U z → mass he u v r z S U ≤ D →
        IsWindingForm he u v z τ →
          |∫ t, ∫ y, η t y ⬝ᵥ (W y - MonopoleFloer.starCurvature he u (z t).1 y - (4 * π) • fun k =>
            τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)]) ∂frameVolume e| ≤ C / √r

variable [CompactSpace M] [T2Space M] {P : PathSequence o} {D : ℝ} {O : Set M} {x : M}
  {v W : M → Fin 3 → ℝ} {g : M → ℝ} {ρ : ℝ → ℝ} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x}

/-- The limit for functions with supports in an open set over which the fields do not change. -/
theorem PathSequence.hasCurvatureLimit
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u))
    (hn : ∀ y, SeibergWitten.direction he u y ⬝ᵥ SeibergWitten.direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W) (h : IsWeakCurvature he u v W) (hx : x ∈ O)
    (hs : ∀ᶠ n in atTop, IsSameOn (P.field n).isFrame he
      (fun x => (P.field n).vector (P.direction x) x) u (P.field n).field v O)
    (hp : ∀ S, ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S O
        (P.path n))
    (hb : ∀ y ∈ O, P.IsBoundedAt y) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hgO : tsupport g ⊆ O)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    P.HasCurvatureLimit ρ g (∫ y, g y * (v y ⬝ᵥ W y) ∂frameVolume e) := by
  have hOo : IsOpen O := hs.exists.choose_spec.isOpen
  obtain ⟨L, hL, hgL, hLO⟩ := exists_compact_between (isClosed_tsupport g).isCompact hOo hgO
  obtain ⟨S, hS, hρS⟩ := hρc.isCompact.isBounded.subset_ball_lt 0 0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hρS
  have hsm : ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (P.path n) :=
    (hp 1).mono fun n hn => (hn.isPathAt 0 (by simp) x hx).smooth
  obtain ⟨C₁, hC₁⟩ := exists_mass_le hL (fun y hy => hb y (hLO hy)) hsm hS.le
  set η : ℝ → M → Fin 3 → ℝ := fun t y => (ρ t * g y) • v y
  have hη : IsSmoothFunctionFamily η :=
    ((hρ.contMDiff.comp contMDiff_fst).mul (hg.comp contMDiff_snd)).smul (hv.comp contMDiff_snd)
  have hηK : tsupport (fun p : ℝ × M => η p.1 p.2) ⊆ tsupport ρ ×ˢ tsupport g :=
    (tsupport_smul_subset_left (fun p : ℝ × M => ρ p.1 * g p.2) fun p => v p.2).trans
      (tsupport_mul_subset_prod ρ g)
  obtain ⟨C₂, hC₂⟩ := h _ S (max D C₁) η isOpen_interior hS hη (hηK.trans (prod_mono hρS hgL))
  set μ := (volume : Measure ℝ).prod (frameVolume e)
  have hfin {e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) :
      IsFiniteMeasure (frameVolume e') := by
    have := isLocallyFiniteMeasure_frameVolume he'
    exact CompactSpace.isFiniteMeasure
  have := hfin he
  have hint {F : ℝ × M → Fin 3 → ℝ} (hF : Continuous F)
      {e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) :
      Integrable (fun p => η p.1 p.2 ⬝ᵥ F p) ((volume : Measure ℝ).prod (frameVolume e')) := by
    have := hfin he'
    exact (hη.continuous.dotProduct hF).integrable_of_hasCompactSupport
      (.intro (hρc.isCompact.prod (isClosed_tsupport g).isCompact) fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × M => η p.1 p.2) fun h => hp (hηK h),
          zero_dotProduct])
  have key : ∀ᶠ n in atTop, Integrable (fun x => ρ x.1 * g x.2 * P.curvatureSum n x)
      ((volume : Measure ℝ).prod (frameVolume (P.field n).frame)) ∧
      |∫ x, η x.1 x.2 ⬝ᵥ W x.2 ∂μ - ∫ x, ρ x.1 * g x.2 * P.curvatureSum n x
        ∂(volume : Measure ℝ).prod (frameVolume (P.field n).frame)| ≤ C₂ / √(P.strength n) := by
    filter_upwards [hp S, hC₁, hsm, P.tendsto_strength.eventually_ge_atTop (max C₂ 0), hs]
      with n hnO hn1 hz hr hs
    have hr0 : 0 ≤ P.strength n := (le_max_right _ _).trans hr
    have hU : interior L ⊆ O := interior_subset.trans hLO
    obtain ⟨τ, hτ⟩ := exists_isWindingForm hdir hn hv hz
    have h1 := hC₂ (P.strength n) ((le_max_left _ _).trans hr) (P.path n) τ
      ((hs.isPathOn subset_rfl hnO).mono hr0 (le_max_left _ _) hU le_rfl hS) ?_ hτ
    swap
    · rw [← hs.mass_eq hU]
      exact ((mass_mono (P.contMDiff_direction_field n) (P.field n).contMDiff hz hr0 interior_subset
        le_rfl hS.le).trans hn1).trans (le_max_right _ _)
    set F := fun p : ℝ × M => MonopoleFloer.starCurvature he u (P.path n p.1).1 p.2 +
      (4 * π) • fun k => τ p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)]
    have hF : Continuous F := continuous_pi fun k =>
      (isSmoothFunctionFamily_starCurvature hdir (a := fun t => (P.path n t).1) hz.1
        k).continuous.add (continuous_const.mul (contMDiff_apply_of_boxForm (fun Φ W hW hΦ =>
          (hτ.contDiffOn_boxForm hdir hn hv hv1 hz hW hΦ).1) 0 0
            (contMDiff_totalSpace_of_isLocalFrameOn he (k + 1))
            (contMDiff_totalSpace_of_isLocalFrameOn he (k + 2))).continuous)
    have hB : (fun x => ρ x.1 * g x.2 * P.curvatureSum n x) = fun p => η p.1 p.2 ⬝ᵥ F p := by
      funext p
      by_cases hp : p.2 ∈ O
      · have h2 : MonopoleFloer.starCurvature (P.field n).isFrame
            (fun x => (P.field n).vector (P.direction x) x) (P.path n p.1).1 p.2 =
              MonopoleFloer.starCurvature he u (P.path n p.1).1 p.2 :=
          funext fun k => hs.starCurvature_eq hp _ k
        have h3 : (P.field n).crossForm (P.form n) p =
            v p.2 ⬝ᵥ fun k => τ p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)] := by
          rw [ExactField.crossForm, hs.field_eq _ hp,
            ← hs.symm.eq_of_isWindingForm hdir hn hv hv1 hτ (P.isWindingForm n) hp]
          simp only [hs.frame_eq _ hp]
        rw [curvatureSum, h2, h3, hs.field_eq _ hp]
        simp only [F, η, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      · have h2 : g p.2 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hgO h)
        simp [η, h2]
    have hBe : ∫ x, η x.1 x.2 ⬝ᵥ F x ∂(volume : Measure ℝ).prod (frameVolume (P.field n).frame) =
        ∫ x, η x.1 x.2 ⬝ᵥ F x ∂μ := by
      have := hfin (P.field n).isFrame
      rw [integral_prod _ (hint hF (P.field n).isFrame), integral_prod _ (hint hF he)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      have h2 (y : M) (hy : y ∉ O) : η t y ⬝ᵥ F (t, y) = 0 := by
        simp [η, image_eq_zero_of_notMem_tsupport fun h => hy (hgO h)]
      change ∫ y, η t y ⬝ᵥ F (t, y) ∂_ = ∫ y, η t y ⬝ᵥ F (t, y) ∂_
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, hs.restrict_eq subset_rfl,
        setIntegral_eq_integral_of_forall_compl_eq_zero h2]
    rw [hB]
    refine ⟨hint hF (P.field n).isFrame, ?_⟩
    have hWi : Integrable (fun x : ℝ × M => η x.1 x.2 ⬝ᵥ W x.2) μ :=
      hint (hW.continuous.comp continuous_snd) he
    rw [hBe, ← integral_sub hWi (hint hF he), integral_prod
      (fun x : ℝ × M => η x.1 x.2 ⬝ᵥ W x.2 - η x.1 x.2 ⬝ᵥ F x) (hWi.sub (hint hF he))]
    refine (congrArg abs (integral_congr_ae (.of_forall fun t => ?_))).trans_le h1
    exact integral_congr_ae (.of_forall fun y => (dotProduct_sub _ _ _).symm.trans
      (congrArg (η t y ⬝ᵥ ·) (sub_sub _ _ _).symm))
  have hA : ∫ x, η x.1 x.2 ⬝ᵥ W x.2 ∂μ = (∫ t, ρ t) * ∫ y, g y * (v y ⬝ᵥ W y) ∂frameVolume e := by
    rw [← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [η, smul_dotProduct, smul_eq_mul, mul_assoc]
  refine ⟨key.mono fun n hn => hn.1, ?_⟩
  rw [← hA]
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero' (.of_forall fun n => dist_nonneg) (key.mono fun n hn => ?_)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp P.tendsto_strength) :
      Tendsto (fun n => C₂ / √(P.strength n)) atTop (𝓝 0))
  rw [dist_comm]
  exact hn.2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {ι : S → M}
  {a b : Fin n → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Near the points on the lines the late fields are parts of one unit field. -/
theorem IsThinning.exists_unit_field (hF : IsThinning F) {x : M} (hx : x ∈ (F 0).page.target) :
    ∃ N O v, IsOpen O ∧ x ∈ O ∧ O ⊆ (F 0).page.target ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧
      (∀ y, v y ⬝ᵥ v y = 1) ∧ ∀ n ≥ N, ∀ y ∈ O,
        (∀ k, (F n).frame k y = (F N).frame k y) ∧ (F n).field y = v y := by
  obtain ⟨N₁, hN₁⟩ := hF.exists_frame_eq x (.inl (.inl hx))
  have hq := (F 0).page.map_target hx
  obtain ⟨N, hN, hN₁N⟩ := ((hF.eventually_notMem _ hq).and (eventually_ge_atTop N₁)).exists
  have h1 : ∀ᶠ y in 𝓝 x, (F N).field y ⬝ᵥ (F N).field y = 1 := by
    filter_upwards [((F 0).page.continuousAt_symm hx).eventually_mem hN,
      (F 0).page.open_target.mem_nhds hx] with y hy hy'
    refine (F N).dotProduct_self y fun h2 => hy ((F N).page_preimage_handles ?_)
    rw [hF.page_eq]
    refine ⟨(F 0).page.map_target hy', ?_⟩
    rwa [mem_preimage, (F 0).page.right_inv hy']
  obtain ⟨v, hv, hv1, hvN⟩ := exists_unit_field_eventuallyEq (F N).contMDiff h1
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1
    ((hN₁.and hvN).and ((F 0).page.open_target.mem_nhds hx))
  refine ⟨N, O, v, hOo, hxO, fun y hy => (hO hy).2, hv, hv1, fun n hn y hy => ?_⟩
  have h2 (k : Fin 3) : (F n).frame k y = (F N).frame k y :=
    ((hO hy).1.1 n (hN₁N.trans hn) k).trans ((hO hy).1.1 N hN₁N k).symm
  refine ⟨h2, (ExactField.field_eq ?_ h2).trans (hO hy).1.2.symm⟩
  rw [hF.form_eq, hF.form_eq N]

/-- **The curvature in the mean**: the limit does not depend on the sequence of solutions, and is
the same for all subsequences of the fields. -/
theorem exists_forall_hasCurvatureLimit (hF : IsThinning F) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1) {k : M → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkp : tsupport k ⊆ (F 0).page.target) :
    ∃ C : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (A : ℕ → Set M) (D : ℝ) (P : PathSequence o),
      IsPlugSequence (fun n => F (φ n)) A D P → P.direction = d →
        (∀ y ∈ (F 0).page.target, P.IsBoundedAt y) → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
          HasCompactSupport ρ → P.HasCurvatureLimit ρ k C := by
  refine induction_on_tsupport hk (.of_compactSpace k) (p := fun k => ∃ C : ℝ, ∀ φ : ℕ → ℕ,
    StrictMono φ → ∀ (A : ℕ → Set M) (D : ℝ) (P : PathSequence o),
      IsPlugSequence (fun n => F (φ n)) A D P → P.direction = d →
        (∀ y ∈ (F 0).page.target, P.IsBoundedAt y) → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
          HasCompactSupport ρ → P.HasCurvatureLimit ρ k C) ?_ ?_ ?_
  · exact ⟨0, fun φ _ A D P _ _ _ ρ _ _ => ⟨by simp, by simp⟩⟩
  · rintro g g' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun φ hφ A D P h hP hb ρ hρ hρc => ?_⟩
    obtain ⟨h1, h2⟩ := hC φ hφ A D P h hP hb ρ hρ hρc
    obtain ⟨h3, h4⟩ := hC' φ hφ A D P h hP hb ρ hρ hρc
    constructor <;> simp only [Pi.add_apply, mul_add, add_mul]
    · exact (h1.and h3).mono fun n hn => hn.1.add hn.2
    · exact (h2.add h4).congr' ((h1.and h3).mono fun n hn => (integral_add hn.1 hn.2).symm)
  · intro x hx
    obtain ⟨N, O, v, hO, hxO, hOp, hv, hv1, hvO⟩ := hF.exists_unit_field (hkp hx)
    obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO hxO
    have hdir : direction (F N).isFrame (fun x => (F N).vector (d x) x) = d := funext fun x =>
      direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hd1 x
    have hd' := hdir.symm ▸ hd
    have hd1' (y : M) : direction (F N).isFrame (fun x => (F N).vector (d x) x) y ⬝ᵥ
        direction (F N).isFrame (fun x => (F N).vector (d x) x) y = 1 := by rw [hdir, hd1]
    obtain ⟨W, hW, -, hLOC⟩ := exists_abs_integral_starCurvature_le (he := (F N).isFrame)
      (u := fun x => (F N).vector (d x) x) hd' hd1' hv hv1
      (contMDiff_const (c := (0 : Fin 3 → ℝ)))
    refine ⟨interior K, isOpen_interior.mem_nhds hxK, fun g hg hgK =>
      ⟨∫ y, g y * (v y ⬝ᵥ W y) ∂frameVolume (F N).frame, fun φ hφ A D P h hP hb ρ hρ hρc => ?_⟩⟩
    have hKA : ∀ᶠ n in atTop, K ⊆ (A n)ᶜ := by
      have h1 : ∀ᶠ z : ℕ × M in atTop ×ˢ 𝓝ˢ K, z.2 ∉ A z.1 := hK.mem_prod_nhdsSet_of_forall
        fun y hy => h.eventually_notMem y (.inl (.inl (hF.page_eq (φ 0) ▸ hOp (hKO hy))))
      exact h1.curry.mono fun n hn y hy => hn.self_of_nhdsSet y hy
    subst hP
    refine PathSequence.hasCurvatureLimit (D := D) hd' hd1' hv hv1 hW hLOC hxK ?_ (fun s => ?_)
      (fun y hy => hb y (hOp (hKO (interior_subset hy)))) hg (hgK.trans inter_subset_left) hρ hρc
    · filter_upwards [eventually_ge_atTop N] with n hn
      refine ⟨isOpen_interior, fun y hy k => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · rw [h.field_eq]
        exact (hvO (φ n) (hn.trans hφ.le_apply) y (hKO (interior_subset hy))).1 k
      · rw [P.direction_eq, hdir]
      · rw [h.field_eq]
        exact (hvO (φ n) (hn.trans hφ.le_apply) y (hKO (interior_subset hy))).2
    · filter_upwards [hKA, P.tendsto_strength.eventually_ge_atTop 0] with n hn hr
      exact (h.isPathOn n (max s 1)).mono hr le_rfl (interior_subset.trans hn) (le_max_left _ _)
        (lt_max_of_lt_right one_pos)

end SeibergWitten.HeegaardPlug
