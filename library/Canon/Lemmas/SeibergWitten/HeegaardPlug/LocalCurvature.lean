/-
The curvature of solutions in the mean, against any one-form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureSum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EmptyMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneTimes

/-!
# The curvature against one-forms

The curvature of solutions for larger and larger multiples of a field and `4 π` times the two-form
of their zeros cancel in the mean, up to a number that does not depend on the solutions. This is
true near any set of points where the masses are bounded. So if the spinors of some solutions are
not small near a clock, their clock shows another time than that of solutions that pass a page
there.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.curvatureForm`: the sum of the curvature and of the
  two-form.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.tendsto_integral_curvatureForm`: near a point.
* `SeibergWitten.HeegaardPlug.ExactField.exists_forall_tendsto_curvatureForm`: for one field.
* `SeibergWitten.HeegaardPlug.PlugField.tendsto_curvatureMean_sub_planeIntegral`: the clocks.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface (curvatureMean)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The curvature of the path `n` plus `4 π` times the two-form of its zeros. -/
def PathSequence.curvatureForm (P : PathSequence o) (n : ℕ) (p : ℝ × M) : Fin 3 → ℝ :=
  MonopoleFloer.starCurvature (P.field n).isFrame (fun x => (P.field n).vector (P.direction x) x)
    (P.path n p.1).1 p.2 + (4 * π) • (PathForm.ofForm (P.field n).frame (P.form n)).2 p.1 p.2

section Congr

variable {P : PathSequence o} {n : ℕ} {G : ExactField o} (h : P.field n = G) {d : M → Fin 3 → ℝ}
  (hd : P.direction = d)

include h hd
omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The sum of the curvature and of the two-form, for a given field. -/
theorem PathSequence.curvatureForm_eq (p : ℝ × M) : P.curvatureForm n p =
    MonopoleFloer.starCurvature G.isFrame (fun x => G.vector (d x) x) (P.path n p.1).1 p.2 +
      (4 * π) • (PathForm.ofForm G.frame (P.form n)).2 p.1 p.2 := by
  subst h hd
  rfl

/-- The points where the spinor is small, for a given field. -/
theorem PathSequence.smallSet_eq_of_field_eq : P.smallSet n =
    LargeField.smallSet G.isFrame (fun x => G.vector (d x) x) G.field (P.path n) := by
  subst h hd
  rfl

end Congr

section Local

variable {P : PathSequence o} {D : ℝ} {O : Set M} {x : M} {v W : M → Fin 3 → ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x}

/-- **The curvature against a one-form** with support in an open set over which the fields do not
change. -/
theorem PathSequence.tendsto_integral_curvatureForm
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u))
    (hn : ∀ y, SeibergWitten.direction he u y ⬝ᵥ SeibergWitten.direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W) (h : IsWeakCurvature he u v W) (hx : x ∈ O)
    (hs : ∀ᶠ n in atTop, IsSameOn (P.field n).isFrame he
      (fun x => (P.field n).vector (P.direction x) x) u (P.field n).field v O)
    (hp : ∀ S, ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S O
        (P.path n))
    (hb : ∀ y ∈ O, P.IsBoundedAt y) {θ : M → Fin 3 → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ) (hθO : tsupport θ ⊆ O) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    (∀ᶠ n in atTop, Integrable (fun p : ℝ × M => ρ p.1 * (θ p.2 ⬝ᵥ P.curvatureForm n p))
      ((volume : Measure ℝ).prod (frameVolume (P.field n).frame))) ∧
    Tendsto (fun n => ∫ p : ℝ × M, ρ p.1 * (θ p.2 ⬝ᵥ P.curvatureForm n p)
      ∂(volume : Measure ℝ).prod (frameVolume (P.field n).frame)) atTop
        (𝓝 (∫ p : ℝ × M, ρ p.1 * (θ p.2 ⬝ᵥ W p.2)
          ∂(volume : Measure ℝ).prod (frameVolume e))) := by
  have hOo : IsOpen O := hs.exists.choose_spec.isOpen
  obtain ⟨L, hL, hθL, hLO⟩ := exists_compact_between (isClosed_tsupport θ).isCompact hOo hθO
  obtain ⟨S, hS, hρS⟩ := hρc.isCompact.isBounded.subset_ball_lt 0 0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hρS
  have hsm : ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (P.path n) :=
    (hp 1).mono fun n hn => (hn.isPathAt 0 (by simp) x hx).smooth
  obtain ⟨C₁, hC₁⟩ := exists_mass_le hL (fun y hy => hb y (hLO hy)) hsm hS.le
  set η : ℝ → M → Fin 3 → ℝ := fun t y => ρ t • θ y
  have hη : IsSmoothFunctionFamily η :=
    (hρ.contMDiff.comp contMDiff_fst).smul (hθ.comp contMDiff_snd)
  have hηK : tsupport (fun p : ℝ × M => η p.1 p.2) ⊆ tsupport ρ ×ˢ tsupport θ :=
    closure_minimal (fun p hp => ⟨subset_tsupport _ fun h => hp (by simp [η, h]),
      subset_tsupport _ fun h => hp (by simp [η, h])⟩)
        ((isClosed_tsupport _).prod (isClosed_tsupport _))
  obtain ⟨C₂, hC₂⟩ := h _ S (max D C₁) η isOpen_interior hS hη (hηK.trans (prod_mono hρS hθL))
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
      (.intro (hρc.isCompact.prod (isClosed_tsupport θ).isCompact) fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × M => η p.1 p.2) fun h => hp (hηK h),
          zero_dotProduct])
  have hηρ (p : ℝ × M) (w : Fin 3 → ℝ) : ρ p.1 * (θ p.2 ⬝ᵥ w) = η p.1 p.2 ⬝ᵥ w :=
    (smul_dotProduct (ρ p.1) (θ p.2) w).symm
  simp only [hηρ]
  have key : ∀ᶠ n in atTop, Integrable (fun p => η p.1 p.2 ⬝ᵥ P.curvatureForm n p)
      ((volume : Measure ℝ).prod (frameVolume (P.field n).frame)) ∧
      |∫ p, η p.1 p.2 ⬝ᵥ W p.2 ∂μ - ∫ p, η p.1 p.2 ⬝ᵥ P.curvatureForm n p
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
    have h0 {p : ℝ × M} (hp : p.2 ∉ O) : η p.1 p.2 = 0 := by
      simp [η, image_eq_zero_of_notMem_tsupport fun h => hp (hθO h)]
    have hB : (fun p => η p.1 p.2 ⬝ᵥ P.curvatureForm n p) = fun p => η p.1 p.2 ⬝ᵥ F p := by
      funext p
      by_cases hp : p.2 ∈ O
      · refine congrArg (η p.1 p.2 ⬝ᵥ ·) (funext fun k => congrArg₂ (· + ·)
          (hs.starCurvature_eq hp _ k) (congrArg (4 * π * ·) ?_))
        change P.form n p _ = τ p _
        rw [hs.frame_eq _ hp, hs.frame_eq _ hp,
          ← hs.symm.eq_of_isWindingForm hdir hn hv hv1 hτ (P.isWindingForm n) hp]
      · rw [h0 hp, zero_dotProduct, zero_dotProduct]
    have hBe : ∫ p, η p.1 p.2 ⬝ᵥ F p ∂(volume : Measure ℝ).prod (frameVolume (P.field n).frame) =
        ∫ p, η p.1 p.2 ⬝ᵥ F p ∂μ := by
      have := hfin (P.field n).isFrame
      rw [integral_prod _ (hint hF (P.field n).isFrame), integral_prod _ (hint hF he)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      have h2 (y : M) (hy : y ∉ O) : η t y ⬝ᵥ F (t, y) = 0 := by
        rw [h0 (p := (t, y)) hy, zero_dotProduct]
      change ∫ y, η t y ⬝ᵥ F (t, y) ∂_ = ∫ y, η t y ⬝ᵥ F (t, y) ∂_
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, hs.restrict_eq subset_rfl,
        setIntegral_eq_integral_of_forall_compl_eq_zero h2]
    rw [hB]
    refine ⟨hint hF (P.field n).isFrame, ?_⟩
    have hWi : Integrable (fun p : ℝ × M => η p.1 p.2 ⬝ᵥ W p.2) μ :=
      hint (hW.continuous.comp continuous_snd) he
    rw [hBe, ← integral_sub hWi (hint hF he), integral_prod
      (fun p : ℝ × M => η p.1 p.2 ⬝ᵥ W p.2 - η p.1 p.2 ⬝ᵥ F p) (hWi.sub (hint hF he))]
    refine (congrArg abs (integral_congr_ae (.of_forall fun t => ?_))).trans_le h1
    exact integral_congr_ae (.of_forall fun y => (dotProduct_sub _ _ _).symm.trans
      (congrArg (η t y ⬝ᵥ ·) (sub_sub _ _ _).symm))
  refine ⟨key.mono fun n hn => hn.1, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero' (.of_forall fun n => dist_nonneg) (key.mono fun n hn => ?_)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp P.tendsto_strength) :
      Tendsto (fun n => C₂ / √(P.strength n)) atTop (𝓝 0))
  rw [dist_comm]
  exact hn.2

end Local

/-- **The curvature against a one-form**, for one field: the limit does not depend on the
solutions. -/
theorem ExactField.exists_forall_tendsto_curvatureForm (G : ExactField o) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1) {U : Set M}
    (hU : IsOpen U) (hG : ∀ y ∈ U, G.field y ⬝ᵥ G.field y = 1) {α : M → Fin 3 → ℝ}
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ α) {k : M → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hkU : tsupport k ⊆ U) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    ∃ C : ℝ, ∀ (D : ℝ) (P : PathSequence o), (∀ n, P.field n = G) → P.direction = d →
      (∀ S, ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
        (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S U
          (P.path n)) → (∀ y ∈ U, P.IsBoundedAt y) →
      (∀ᶠ n in atTop, Integrable (fun p : ℝ × M => ρ p.1 * (k p.2 • α p.2 ⬝ᵥ P.curvatureForm n p))
        ((volume : Measure ℝ).prod (frameVolume G.frame))) ∧
      Tendsto (fun n => ∫ p : ℝ × M, ρ p.1 * (k p.2 • α p.2 ⬝ᵥ P.curvatureForm n p)
        ∂(volume : Measure ℝ).prod (frameVolume G.frame)) atTop (𝓝 C) := by
  refine induction_on_tsupport hk (.of_compactSpace k) (p := fun k => ∃ C : ℝ, ∀ (D : ℝ)
    (P : PathSequence o), (∀ n, P.field n = G) → P.direction = d →
      (∀ S, ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
        (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S U
          (P.path n)) → (∀ y ∈ U, P.IsBoundedAt y) →
      (∀ᶠ n in atTop, Integrable (fun p : ℝ × M => ρ p.1 * (k p.2 • α p.2 ⬝ᵥ P.curvatureForm n p))
        ((volume : Measure ℝ).prod (frameVolume G.frame))) ∧
      Tendsto (fun n => ∫ p : ℝ × M, ρ p.1 * (k p.2 • α p.2 ⬝ᵥ P.curvatureForm n p)
        ∂(volume : Measure ℝ).prod (frameVolume G.frame)) atTop (𝓝 C)) ?_ ?_ ?_
  · exact ⟨0, fun D P _ _ _ _ => ⟨by simp, by simp⟩⟩
  · rintro g g' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun D P hP hd hon hb => ?_⟩
    obtain ⟨h1, h2⟩ := hC D P hP hd hon hb
    obtain ⟨h3, h4⟩ := hC' D P hP hd hon hb
    constructor <;> simp only [Pi.add_apply, add_smul, add_dotProduct, mul_add]
    · exact (h1.and h3).mono fun n hn => hn.1.add hn.2
    · exact (h2.add h4).congr' ((h1.and h3).mono fun n hn => (integral_add hn.1 hn.2).symm)
  · intro x hx
    obtain ⟨v, hv, hv1, hvG⟩ := exists_unit_field_eventuallyEq G.contMDiff (x := x)
      (by filter_upwards [hU.mem_nhds (hkU hx)] with y hy using hG y hy)
    obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (hvG.and (hU.mem_nhds (hkU hx)))
    have hdir : direction G.isFrame (fun x => G.vector (d x) x) = d := ExactField.direction_eq hd1
    have hd' := hdir.symm ▸ hd
    have hd1' (y : M) : direction G.isFrame (fun x => G.vector (d x) x) y ⬝ᵥ
        direction G.isFrame (fun x => G.vector (d x) x) y = 1 := by rw [hdir, hd1]
    obtain ⟨W, hW, -, hLOC⟩ := exists_abs_integral_starCurvature_le (he := G.isFrame)
      (u := fun x => G.vector (d x) x) hd' hd1' hv hv1 (contMDiff_const (c := (0 : Fin 3 → ℝ)))
    refine ⟨O, hOo.mem_nhds hxO, fun g hg hgO => ⟨∫ p : ℝ × M, ρ p.1 * (g p.2 • α p.2 ⬝ᵥ W p.2)
      ∂(volume : Measure ℝ).prod (frameVolume G.frame), fun D P hP hPd hon hb => ?_⟩⟩
    subst hPd
    have h1 := PathSequence.tendsto_integral_curvatureForm (P := P) (D := D) hd' hd1' hv hv1 hW hLOC
      hxO (.of_forall fun n => ⟨hOo, fun y hy k => by rw [hP], fun y hy => by
        rw [P.direction_eq, hdir], fun y hy => by rw [hP]; exact (hO hy).1.symm⟩)
      (fun S => ?_) (fun y hy => hb y (hO hy).2) (hg.smul hα)
      ((tsupport_smul_subset_left g α).trans (hgO.trans inter_subset_left)) hρ hρc
    · simp only [hP] at h1
      exact h1
    · filter_upwards [hon (max S 1), P.tendsto_strength.eventually_ge_atTop 0] with n hn hr
      exact hn.mono hr le_rfl (fun y hy => (hO hy).2) (le_max_left _ _)
        (lt_max_of_lt_right one_pos)

omit [CompactSpace M] [T2Space M] in
/-- Points near which one field is a unit field are steady. -/
theorem PathSequence.isSteadyAt_of_field_eq {G : ExactField o} {P : PathSequence o}
    (hP : ∀ n, P.field n = G) {U : Set M} (hG : ∀ y ∈ U, G.field y ⬝ᵥ G.field y = 1) {D : ℝ}
    (hon : ∀ S, ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S U
        (P.path n)) {x : M} (hx : U ∈ 𝓝 x) : P.IsSteadyAt D x where
  exists_eq := ⟨0, by
    filter_upwards [hx] with y hy n _
    rw [hP, hP]
    exact ⟨fun _ => rfl, rfl, hG y hy⟩⟩
  exists_isPathOn := ⟨U, hx, hon⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- **The clocks of solutions without zeros** near them differ from those of solutions that pass a
page by the integral over the page. -/
theorem PlugField.tendsto_curvatureMean_sub_planeIntegral (hT : 6 < T) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ y, d y ⬝ᵥ d y = 1) {U : Set M}
    (hU : IsOpen U) (hUF : U ⊆ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) {k : M → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkU : tsupport k ⊆ U) {α : M → Fin 3 → ℝ}
    (hα : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ α) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) {D : ℝ} {P P' : PathSequence o}
    -- the solutions without zeros
    (hP : ∀ n, P.field n = F.toExactField) (hPd : P.direction = d)
    (hon : ∀ S, ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
      (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S U
        (P.path n)) (h0 : ∀ᶠ n in atTop, ∀ t ∈ tsupport ρ, ∀ y ∈ U, (t, y) ∉ P.smallSet n)
    -- the solutions that pass a page
    {A : Set M} {ε D' : ℝ} (hP' : IsFieldSequence F A ε D' P') (hPd' : P'.direction = d) {σ : ℂ}
    (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2))
    (hp : ∀ x : ℂ × ℂ, (σ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
      P'.TendstoAt (F.planeMap σ) (fun _ z => if z = 0 then 1 else 0) x) :
    let u := fun x => F.vector (d x) x
    Tendsto (fun n => curvatureMean F.isFrame u ρ (fun y => k y • α y) (P.path n) -
      curvatureMean F.isFrame u ρ (fun y => k y • α y) (P'.path n)) atTop
        (𝓝 (4 * π * F.planeIntegral F.isFrame (fun t y => ρ t • k y • α y, 0) σ)) := by
  intro u
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · simp [curvatureMean, PlugField.planeIntegral, PathForm.apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [curvatureMean, PlugField.planeIntegral, PathForm.apply]
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hρ0
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hk0
  replace hx := hkU (subset_tsupport k hx)
  have hUA {y : M} (hy : y ∈ U) : y ∉ A := fun h => by
    obtain ⟨q, hq, rfl⟩ := hUF hy
    have h2 := (F.mem_back_source_of_mem (σ₀ := q.2 * I) (by simpa using hq) hT q.1).1
    rw [im_ofReal_mul, I_im, mul_one] at h2
    exact disjoint_left.1 hP'.disjoint h (.inl (F.back.map_source h2))
  have hF (y : M) (hy : y ∈ U) : F.field y ⬝ᵥ F.field y = 1 :=
    F.dotProduct_self y fun h => hUA hy (hP'.handles_subset h)
  have hdir : direction F.isFrame u = d := ExactField.direction_eq hd1
  have hθ : Continuous fun y => k y • α y := (hk.smul hα).continuous
  obtain ⟨hθt, hθs⟩ := isTest_clock hρ hρc (hk.smul hα)
  obtain ⟨C, hC⟩ := F.toExactField.exists_forall_tendsto_curvatureForm hd hd1 hU hF hα hk hkU hρ hρc
  let W (P : PathSequence o) (n : ℕ) : ℝ := ∫ p : ℝ × M, PathForm.wedge
    (fun t y => ρ t • k y • α y, 0) (.ofForm F.frame (P.form n)) p.1 p.2
      ∂(volume.prod (frameVolume F.frame))
  -- the clocks and the zeros
  have key {D : ℝ} {P : PathSequence o} (hP : ∀ n, P.field n = F.toExactField)
      (hPd : P.direction = d) (hon : ∀ S, ∀ᶠ n in atTop, IsPathOn (P.field n).isFrame
        (fun x => (P.field n).vector (P.direction x) x) (P.field n).field 0 (P.strength n) D S U
          (P.path n)) (hb : ∀ y ∈ U, P.IsBoundedAt y) :
      Tendsto (fun n => curvatureMean F.isFrame u ρ (fun y => k y • α y) (P.path n) +
        4 * π * W P n) atTop (𝓝 C) := by
    obtain ⟨h1, h2⟩ := hC D P hP hPd hon hb
    refine h2.congr' ?_
    filter_upwards [h1, hon 1] with n h1 h3
    obtain ⟨h4, h5⟩ := curvatureMean_eq_integral (he := F.isFrame) (u := u) (hdir.symm ▸ hd)
      hρ.continuous hρc hθ (h3.isPathAt 0 (by simp) x hx).smooth
    rw [h5, ← sub_eq_iff_eq_add', ← integral_sub h1 h4, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [PathSequence.curvatureForm_eq (hP n) hPd, PathForm.wedge, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, Pi.zero_apply, zero_dotProduct, u]
    ring
  have e0 := key hP hPd hon fun y hy => (PathSequence.isSteadyAt_of_field_eq hP hF hon
    (hU.mem_nhds hy)).isBoundedAt_of_notMem (prod_mem_nhds (mem_of_superset
      ((hρ.continuous.isOpen_support).mem_nhds hs) (subset_tsupport ρ)) (hU.mem_nhds hy))
        (h0.mono fun n hn p hp => hn p.1 hp.1 p.2 hp.2)
  have e1 := key hP'.field_eq hPd' (fun S => by
    filter_upwards [P'.tendsto_strength.eventually_ge_atTop 0] with n hr
    exact (hP'.isPathOn n (max S 1)).mono hr le_rfl (fun y hy => hUA hy) (le_max_left _ _)
      (lt_max_of_lt_right one_pos)) fun y hy => hP'.isBoundedAt y (hUA hy)
  have e2 : Tendsto (W P') atTop
      (𝓝 (F.planeIntegral F.isFrame (fun t y => ρ t • k y • α y, 0) σ)) :=
    hP'.tendsto_planeIntegral hT hσ hp hθt fun p hp =>
    mem_image_planeMap σ (hUF (hkU (tsupport_smul_subset_left k α (hθs hp).2)))
  have e3 : ∀ᶠ n in atTop, W P n = 0 := by
    filter_upwards [h0, hon 1] with n h0 h3
    refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
    simp only [PathForm.wedge, Pi.zero_apply, zero_dotProduct, add_zero]
    by_cases hpU : p.1 ∈ tsupport ρ ∧ p.2 ∈ tsupport k
    · have h4 : P.form n p = 0 := by
        have h5 := P.isWindingForm n
        have h6 := h0 p.1 hpU.1 p.2 (hkU hpU.2)
        rw [PathSequence.smallSet_eq_of_field_eq (hP n) hPd] at h6
        rw [hP, hPd] at h5
        exact h5.eq_zero_of_eventually (hdir.symm ▸ hd) (fun y => by rw [hdir, hd1]) F.contMDiff
          (h3.isPathAt 0 (by simp) x hx).smooth
          (by filter_upwards [hU.mem_nhds (hkU hpU.2)] with y hy using hF y hy) h6
      rw [show (PathForm.ofForm F.frame (P.form n)).2 p.1 p.2 = 0 from
        funext fun k => by simp [PathForm.ofForm, h4], dotProduct_zero]
    · have h4 : ρ p.1 • k p.2 • α p.2 = 0 := by
        rcases not_and_or.1 hpU with h | h
        · rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
        · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, smul_zero]
      rw [h4, zero_dotProduct]
  have e4 := (e0.congr' (e3.mono fun n hn => by rw [hn, mul_zero, add_zero])).sub
    (e1.sub (e2.const_mul (4 * π)))
  rw [sub_sub_cancel] at e4
  exact e4.congr fun n => by rw [add_sub_cancel_right]

end SeibergWitten.HeegaardPlug
