/-
Signs that the solutions for a large multiple of a field pass a page outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LocalCurvature
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLimits

/-!
# Signs that a solution passes a page

The spinor of a solution for a large multiple of a field is small at a point outside a plug, if a
component of it vanishes there. It is small near this point, too, if a clock at this point is not
far behind that of a solution whose zeros are near the page through the point.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.eventually_norm_alphaPart_lt_of_eq`: components that vanish.
* `SeibergWitten.HeegaardPlug.PlugField.TendsToPage.eventually_curvatureMean_lt`: solutions whose
  spinor is not small.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (gradientForm scaledPath tsupport_gradientForm_subset)
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

/-- **The clocks of two structures** agree if the structures do so on their support. -/
theorem SeibergWitten.LargeField.IsSameOn.curvatureMean_gradientForm {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (x : Y) → TangentSpace (𝓡 3) x} {v v' : Y → Fin 3 → ℝ} {U : Set Y}
    (h : IsSameOn he he' u u' v v' U) (b : ℝ → ℝ) {G : Y → ℝ} (hG : tsupport G ⊆ U) (g : Y → ℝ)
    (z : ℝ → MonopoleFloer.Field Y) :
    curvatureMean he u b (gradientForm e G g) z =
      curvatureMean he' u' b (gradientForm e' G g) z := by
  have h0 (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (y : Y) (hy : y ∉ tsupport G) :
      gradientForm e G g y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_gradientForm_subset e G g h)
  refine integral_congr_ae (.of_forall fun t => congrArg (b t * ·) ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport G) fun y hy => by
      rw [h0 e y hy, zero_dotProduct],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport G) (μ := frameVolume e')
      fun y hy => by rw [h0 e' y hy, zero_dotProduct], h.restrict_eq hG]
  refine setIntegral_congr_fun (isClosed_tsupport G).measurableSet fun y hy => ?_
  simp only [dotProduct, gradientForm, h.starCurvature_eq (hG hy),
    h.frameDeriv_eq (hG hy) _ fun _ _ => rfl]

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} (hA : IsClosed A) (hFA : F.handles ⊆ A)
  {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hs : ∀ x ∉ A, (∀ k, e k x = F.frame k x) ∧ v x = F.field x) {D : ℝ}
include hA hFA hd hd1 hv hs

/-- **Where a component vanishes**, the spinor is small. -/
theorem PlugField.eventually_norm_alphaPart_lt_of_eq {K : Set M} (hK : IsCompact K)
    (hKA : Disjoint K A) {ψ : ℍ[ℝ]} (hψ : ∀ y ∈ K, alphaPart (F.field y) (d y) ψ ≠ 0) :
    ∀ᶠ r in atTop, ∀ z : ℝ → MonopoleFloer.Field M,
      IsFlowOn he (fun x => ∑ k, d x k • e k x) (fun _ _ => (r • v, 0)) univ z →
      (∀ s t, s ≤ t → ∫ t in s..t, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 z t) ^ 2 ≤ D * r) →
      ∀ y ∈ K, spinorInner (d y) ((z 0).2 y) ψ = 0 →
        ‖alphaPart (F.field y) (d y) ((√r)⁻¹ • (z 0).2 y)‖ ^ 2 < 3 / 4 := by
  by_contra hcon
  obtain ⟨r, hr, h0⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at h0
  choose z hz hE y hy hy0 h0 using h0
  obtain ⟨P, hPF, rfl, -, hP, hon⟩ := PlugField.exists_pathSequence hA hFA hd hd1 hv hs hr hz hE
  have hF (y : M) (hy : y ∈ Aᶜ) : F.field y ⬝ᵥ F.field y = 1 :=
    F.dotProduct_self y fun h => hy (hFA h)
  obtain ⟨i, hi⟩ := (PathSequence.eventually_norm_betaPart_lt hPF hK (fun y hy =>
    PathSequence.isSteadyAt_of_field_eq hPF hF (fun S => hon.mono fun i h => h S)
      (hA.isOpen_compl.mem_nhds (disjoint_left.1 hKA hy))) hψ 0).exists
  refine spinorInner_ne_zero (hF _ (disjoint_left.1 hKA (hy i))) (P.direction_self _)
    (hi (y i) (hy i) ?_) ?_
  · rw [mem_smallSet_iff (hPF i), hP]
    exact (h0 i).not_gt
  · rw [hP]
    exact (spinorInner_smul_left _ _ _ _).trans (by rw [hy0, mul_zero])

/-- **Solutions whose spinor is not small** near the middle of a disc across the pages have a clock
that is behind that of solutions whose zeros tend to the page there. -/
theorem PlugField.TendsToPage.eventually_curvatureMean_lt {X : F.PageDisc} {r : ℕ → ℝ}
    {s : ℕ → ℝ → MonopoleFloer.Field M} (h : F.TendsToPage d r s X.time) (hT : 6 < T)
    (hr : Tendsto r atTop atTop) {O : Set (ℝ × M)} (Z : X.Clocks O) {U : Set M} (hU : IsOpen U)
    (hne : U.Nonempty) (hUF : U ⊆ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)})
    (hUA : Disjoint U A) (hZ : tsupport (Z.factor 2) ⊆ U)
    (hZ2 : tsupport (Z.weight 2).1 ⊆ closedBall 0 2) {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ i, IsFlowOn he (fun x => ∑ k, d x k • e k x) (fun _ _ => (r i • v, 0)) univ (z i))
    (hE : ∀ i s t, s ≤ t →
      ∫ t in s..t, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 (z i) t) ^ 2 ≤ D * r i)
    (h0 : ∀ i t, |t| ≤ 2 → ∀ y ∈ U,
      3 / 4 ≤ ‖alphaPart (F.field y) (d y) ((√(r i))⁻¹ • (z i t).2 y)‖ ^ 2) :
    let T := curvatureMean he (fun x => ∑ k, d x k • e k x) (Z.weight 2).1
      (gradientForm e (Z.factor 2) Z.primitive)
    ∀ᶠ i in atTop, T (z i) < T (s i) - 2 * π := by
  intro T'
  have hσ : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith
  obtain ⟨A', ε, D', P', hP', hPd', -, hPs, hp⟩ := h.exists_pathSequence
  obtain ⟨P, hPF, hPd, -, hP, hon⟩ := PlugField.exists_pathSequence hA hFA hd hd1 hv hs hr hz hE
  have h1 := PlugField.tendsto_curvatureMean_sub_planeIntegral hT hd hd1 hU hUF
    (Z.contMDiff_factor 2) hZ (α := fun y k => frameDeriv F.frame k Z.primitive y)
    (contMDiff_pi_space.2 fun k => contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn F.isFrame k) Z.contMDiff_primitive)
    (Z.weight 2).2.1 ((isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset (isClosed_tsupport _) hZ2)
    hPF hPd (fun S => by
      filter_upwards [hon, P.tendsto_strength.eventually_ge_atTop 0] with i h1 h2
      exact (h1 (max S 1)).mono h2 le_rfl (fun y hy => disjoint_left.1 hUA hy) (le_max_left _ _)
        (lt_max_of_lt_right one_pos)) (.of_forall fun i t ht y hy => by
      rw [mem_smallSet_iff (hPF i), hP, hPd]
      exact (h0 i t (mem_closedBall_zero_iff.1 (hZ2 ht)) y hy).not_gt) hP' hPd' hσ hp
  -- the clocks in the frame of the plug
  have hdir {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
      direction he (fun x => ∑ k, d x k • e k x) = d :=
    funext fun y => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hd1 y)
  have hsame : IsSameOn he F.isFrame (fun x => ∑ k, d x k • e k x) (fun x => F.vector (d x) x) v
      F.field Aᶜ := ⟨hA.isOpen_compl, fun y hy k => (hs y hy).1 k, fun y _ => by
        rw [hdir, ExactField.direction_eq hd1], fun y hy => (hs y hy).2⟩
  have hT' (z : ℝ → MonopoleFloer.Field M) (r : ℝ) : T' z = curvatureMean F.isFrame
      (fun x => F.vector (d x) x) (Z.weight 2).1 (fun y => Z.factor 2 y • fun k =>
        frameDeriv F.frame k Z.primitive y) (scaledPath r z) :=
    hsame.curvatureMean_gradientForm _ (fun y hy => disjoint_left.1 hUA (hZ hy)) _ z
  have h2 : F.planeIntegral F.isFrame (fun t y => (Z.weight 2).1 t • Z.factor 2 y • fun k =>
      frameDeriv F.frame k Z.primitive y, 0) X.time = -1 := by
    rw [← neg_neg (F.planeIntegral _ _ _)]
    exact congrArg Neg.neg ((Z.planeIntegral_eq F.isFrame hσ).2.2.1 (by
      rw [sub_self, norm_zero]
      linarith [Z.size_mem.1]))
  rw [h2] at h1
  filter_upwards [h1.eventually_lt_const (show 4 * π * -1 < -(2 * π) by linarith [Real.pi_pos])]
    with i hi
  rw [hP, hPs, ← hT', ← hT'] at hi
  linarith

end SeibergWitten.HeegaardPlug
