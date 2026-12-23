/-
Pushing the decomposed surface off its ends.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Projection
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.StretchProfile
import Canon.Lemmas.Sutured.GeneratorSpinc.FlowFrame

/-!
# Pushing the decomposed surface off its ends

Along the lines of an end function the decomposed surface is pushed onto the part where the
function exceeds a small number.  The push is the identity away from the ends and is isotopic to
the identity by smooth injective maps, so it keeps the positive frames of the level zero.

## Main results

* `Sutured.SurfaceCut.exists_mfderiv_proj`: the differential of the projection is a
  multiplication.
* `Sutured.BalancedDiagram.IsEndFunction.exists_push`: the push.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

open Profile

namespace SurfaceCut

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] (C : SurfaceCut X)

/-- The projection is smooth as a map of real surfaces. -/
theorem contMDiff_proj_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C.proj := fun z =>
  ⟨(C.contMDiff_proj z).1, ((C.contMDiff_proj z).2.restrict_scalars ℝ).of_le le_top⟩

/-- The differential of the projection is the multiplication by a number other than zero. -/
theorem exists_mfderiv_proj (z : C.Decomposed) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj z v) = a * v := by
  have hc := ((C.contMDiff_proj z).mdifferentiableAt (by simp)).hasMFDerivAt
  set L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) C.proj z
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z C.proj) L (range 𝓘(ℂ))
      (extChartAt 𝓘(ℂ) z z) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj z (L.restrictScalars ℝ) :=
    ⟨hc.1, h2.restrictScalars ℝ⟩
  have hL : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj z v) = L 1 * v := fun v => by
    rw [hr.mfderiv]
    show L v = L 1 * v
    rw [mul_comm, ← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]
  refine ⟨L 1, fun h0 => ?_, hL⟩
  obtain ⟨s, hs, hsz, hsp⟩ := C.exists_section z
  have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (g := C.proj)
    (C.proj z) (C.contMDiff_proj_real.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    (1 : ℂ)
  rw [Filter.EventuallyEq.mfderiv_eq (f := id) (show C.proj ∘ s =ᶠ[𝓝 (C.proj z)] id from hsp),
    mfderiv_id, hsz] at h1
  obtain ⟨w, hw⟩ : ∃ w : ℂ, (1 : ℂ) = L 1 * w := ⟨_, h1.trans (hL _)⟩
  rw [h0, zero_mul] at hw
  exact one_ne_zero hw

/-- The differential of the projection is injective and keeps the orientation. -/
theorem mfderiv_proj_pos (z : C.Decomposed) (A : ℂ →L[ℝ] ℂ)
    (hA : A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj z) :
    Injective A ∧ 0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
  obtain ⟨a, ha, hav⟩ := C.exists_mfderiv_proj z
  have h : ∀ v : ℂ, A v = a * v := fun v => (DFunLike.congr_fun hA v).trans (hav v)
  refine ⟨fun x y hxy => mul_left_cancel₀ ha (by rwa [← h, ← h]), ?_⟩
  rw [h, h, mul_one]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, mul_neg, sub_neg_eq_add, add_zero]
  exact Complex.normSq_pos.2 ha

end SurfaceCut

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **Positivity is constant along a connected family of frames.** -/
theorem isPositiveFrame_of_preconnectedSpace {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {π : T → M} {v : ∀ s, Fin 3 → TangentSpace (𝓡∂ 3) (π s)}
    (hv : ∀ i s, ContinuousAt (fun s => (⟨π s, v s i⟩ : TangentBundle (𝓡∂ 3) M)) s)
    (hne : ∀ s, frameDet (v s) ≠ 0) {s₀ : T} (h₀ : IsPositiveFrame o (π s₀) (v s₀)) (s : T) :
    IsPositiveFrame o (π s) (v s) := by
  have hform : ∀ s, v s = ![v s 0, v s 1, v s 2] := fun s => by funext i; fin_cases i <;> rfl
  set P : Set T := {s | IsPositiveFrame o (π s) (v s)}
  have hopen : IsOpen P := isOpen_iff_mem_nhds.2 fun s hs =>
    eventually_isPositiveFrame (fun i => hv i s) hs
  have hopen' : IsOpen Pᶜ := isOpen_iff_mem_nhds.2 fun s hs => by
    have hsn : IsPositiveFrame o (π s) ![v s 0, v s 1, -v s 2] :=
      (isPositiveFrame_or_neg (hform s ▸ hne s)).resolve_left fun h => hs <| by
        show IsPositiveFrame o (π s) (v s)
        rw [hform]
        exact h
    filter_upwards [eventually_isPositiveFrame (π := π) (v := fun r => ![v r 0, v r 1, -v r 2])
      (fun i => by
        fin_cases i
        · exact hv 0 s
        · exact hv 1 s
        · obtain ⟨h1, h2⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 (hv 2 s)
          refine (FiberBundle.continuousAt_totalSpace _ _).2
            ⟨h1, h2.neg.congr (Eventually.of_forall fun r => ?_)⟩
          exact ((tangentCoordChange (𝓡∂ 3) (π r) (π s) (π r)).map_neg (v r 2)).symm) hsn]
      with r hr hrP
    refine not_isPositiveFrame_of_neg hr ?_
    rw [← hform]
    exact hrP
  rcases isClopen_iff.1 ⟨⟨hopen'⟩, hopen⟩ with hP | hP
  · exact absurd h₀ ((Set.ext_iff.1 hP s₀).1 · |>.elim)
  · exact (Set.ext_iff.1 hP s).2 (mem_univ s)

/-- Vectors combined from two of a positive frame by an injective real linear map of the plane
keep the determinant different from zero, and are positive exactly when the map is. -/
theorem frame_map_iff {p : M} {u : TangentSpace (𝓡∂ 3) p}
    {l : ℂ →L[ℝ] TangentSpace (𝓡∂ 3) p} (hpos : IsPositiveFrame o p ![u, l 1, l Complex.I])
    {A : ℂ →L[ℝ] ℂ} (hA : Injective A) :
    frameDet ![u, l (A 1), l (A Complex.I)] ≠ 0 ∧
      (IsPositiveFrame o p ![u, l (A 1), l (A Complex.I)] ↔
        0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re) := by
  have hdec : ∀ w : ℂ, w = w.re • (1 : ℂ) + w.im • Complex.I := fun w => by
    simp
  have hl : ∀ w : ℂ, l w = w.re • l 1 + w.im • l Complex.I := fun w => by
    conv_lhs => rw [hdec w]
    rw [map_add, map_smul, map_smul]
  rw [hl (A 1), hl (A Complex.I), frameDet_combine, isPositiveFrame_combine_iff hpos]
  refine ⟨mul_ne_zero (fun h => ?_)
    (right_ne_zero_of_mul ((isPositiveFrame_iff_det _ _).1 hpos).ne'), Iff.rfl⟩
  have hzero : ∀ a b : ℝ, a • A 1 + b • A Complex.I = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have := hA (show A (a • 1 + b • Complex.I) = A 0 by rw [map_add, map_smul, map_smul, hab,
      map_zero])
    simpa [Complex.ext_iff] using this
  obtain ⟨h1, h2⟩ := hzero (A Complex.I).im (-(A 1).im)
    (by simp [Complex.ext_iff]; constructor <;> linarith)
  obtain ⟨-, h3⟩ := hzero (A Complex.I).re (-(A 1).re)
    (by simp [Complex.ext_iff]; constructor <;> linarith)
  have h4 : A 1 = 0 := Complex.ext (neg_eq_zero.1 h3) (neg_eq_zero.1 h2)
  exact one_ne_zero (hA (h4.trans (map_zero A).symm))

variable [CompactSpace M] [T2Space M] {γ : SuturedManifold o}

namespace BalancedDiagram

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {ρ : C.Decomposed → ℝ}
  {L : C.Decomposed → ℝ → C.Decomposed} {E : C.Decomposed → M}

open Classical in
/-- The map that moves every point near the ends along its line by the profile `φ` of the end
function. -/
def pushAlong (ρ : C.Decomposed → ℝ) (L : C.Decomposed → ℝ → C.Decomposed) (φ : ℝ → ℝ)
    (z : C.Decomposed) : C.Decomposed :=
  if ρ z < 1 then L z (φ (ρ z)) else z

namespace IsEndFunction

variable (hE : D.IsEndFunction C ρ L E)

include hE

/-- Away from the ends a push is the identity. -/
theorem pushAlong_of_le {φ : ℝ → ℝ} (hid : ∀ r, 1 / 2 ≤ r → φ r = r) {z : C.Decomposed}
    (hz : 1 / 2 ≤ ρ z) : pushAlong ρ L φ z = z := by
  unfold pushAlong
  split_ifs with h
  · rw [hid _ hz, hE.line_self z (by linarith)]
  · rfl

/-- A family of pushes is smooth in the parameter and the point. -/
theorem contMDiffAt_pushAlong {φ : ℝ → ℝ → ℝ} (hid : ∀ s r, 1 / 2 ≤ r → φ s r = r)
    (hφ : ContDiff ℝ ∞ fun a : ℝ × ℝ => φ a.1 a.2) {s : ℝ} {z : C.Decomposed}
    (hmem : ρ z < 1 → φ s (ρ z) ∈ Ioo (0 : ℝ) 2) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun a : ℝ × C.Decomposed => pushAlong ρ L (φ a.1) a.2) (s, z) := by
  by_cases hz : ρ z < 1
  · have hO : IsOpen ({w | ρ w < 2} ×ˢ Ioo (0 : ℝ) 2) :=
      (isOpen_lt hE.contMDiff.continuous continuous_const).prod isOpen_Ioo
    have hL : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun b : C.Decomposed × ℝ => L b.1 b.2) (z, φ s (ρ z)) :=
      hE.contMDiffOn_line.contMDiffAt (hO.mem_nhds ⟨show ρ z < 2 by linarith, hmem hz⟩)
    have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
        (fun a : ℝ × C.Decomposed => (a.2, φ a.1 (ρ a.2))) (s, z) :=
      contMDiffAt_snd.prodMk (hφ.contMDiff.contMDiffAt.comp (s, z)
        ((contMDiffAt_fst.prodMk_space ((hE.contMDiff.contMDiffAt).comp (s, z) contMDiffAt_snd))))
    refine (hL.comp (s, z) hin).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (s, z)).eventually
      ((isOpen_lt hE.contMDiff.continuous continuous_const).mem_nhds hz)] with a ha
    exact if_pos ha
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (s, z)).eventually
      ((isOpen_lt continuous_const hE.contMDiff.continuous).mem_nhds
        (show (1 / 2 : ℝ) < ρ z by linarith))] with a ha
    exact hE.pushAlong_of_le (hid a.1) (le_of_lt ha)

variable {φ : ℝ → ℝ} (hid : ∀ r, 1 / 2 ≤ r → φ r = r)
  (hmem : ∀ r, 0 < r → r < 1 → φ r ∈ Ioo (0 : ℝ) 1) (hφ : ContDiff ℝ ∞ φ)

include hid hmem

/-- A push moves the end function by its profile. -/
theorem apply_pushAlong (z : C.Decomposed) : ρ (pushAlong ρ L φ z) = φ (ρ z) := by
  unfold pushAlong
  split_ifs with h
  · exact hE.apply_line z (by linarith) _
      ⟨(hmem _ (hE.pos z) h).1, by linarith [(hmem _ (hE.pos z) h).2]⟩
  · exact (hid _ (by linarith)).symm

omit hid in
/-- Going back along the line undoes a push. -/
theorem line_pushAlong {z : C.Decomposed} (hz : ρ z < 2) :
    L (pushAlong ρ L φ z) (ρ z) = z := by
  have hr : ρ z ∈ Ioo (0 : ℝ) 2 := ⟨hE.pos z, hz⟩
  unfold pushAlong
  split_ifs with h
  · rw [hE.line_line z hz _ ⟨(hmem _ (hE.pos z) h).1, by linarith [(hmem _ (hE.pos z) h).2]⟩ _ hr,
      hE.line_self z hz]
  · exact hE.line_self z hz

/-- A push with increasing profile is injective. -/
theorem injective_pushAlong (hm : StrictMonoOn φ (Ioi 0)) : Injective (pushAlong ρ L φ) := by
  intro z z' h
  have he : ρ z = ρ z' := hm.injOn (hE.pos z) (hE.pos z')
    (by rw [← hE.apply_pushAlong hid hmem z, h, hE.apply_pushAlong hid hmem z'])
  by_cases hz : ρ z < 2
  · rw [← hE.line_pushAlong hmem hz, h, he, hE.line_pushAlong hmem (he ▸ hz)]
  · rwa [hE.pushAlong_of_le hid (by linarith), hE.pushAlong_of_le hid (by linarith)] at h

include hφ

/-- A push is smooth. -/
theorem contMDiff_pushAlong : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pushAlong ρ L φ) := fun z =>
  ContMDiffAt.comp (g := fun a : ℝ × C.Decomposed => pushAlong ρ L φ a.2)
    (f := fun w : C.Decomposed => ((0 : ℝ), w)) z
    (hE.contMDiffAt_pushAlong (φ := fun _ => φ) (fun _ => hid) (hφ.comp contDiff_snd) fun h =>
      ⟨(hmem _ (hE.pos z) h).1, by linarith [(hmem _ (hE.pos z) h).2]⟩)
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- A push with profile of positive derivative has injective differentials. -/
theorem injective_mfderiv_pushAlong (hd : ∀ r, 0 < r → 0 < deriv φ r) (z : C.Decomposed) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pushAlong ρ L φ) z) := by
  set f := pushAlong ρ L φ
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (hE.contMDiff_pushAlong hid hmem hφ z).mdifferentiableAt (by simp)
  have hρ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ z := (hE.contMDiff z).mdifferentiableAt (by simp)
  by_cases hz : ρ z < 1
  swap
  · have : f =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_lt continuous_const hE.contMDiff.continuous).mem_nhds
        (show (1 / 2 : ℝ) < ρ z by linarith)] with w hw
      exact hE.pushAlong_of_le hid (le_of_lt hw)
    rw [this.mfderiv_eq, mfderiv_id]
    exact injective_id
  refine (injective_iff_map_eq_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)).2 fun v hv => ?_
  -- the end function is moved by the profile
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (ρ ∘ f) z v = 0 := by
    rw [mfderiv_comp_apply z ((hE.contMDiff _).mdifferentiableAt (by simp)) hf, hv, map_zero]
  rw [show ρ ∘ f = φ ∘ ρ from funext (hE.apply_pushAlong hid hmem),
    mfderiv_comp_apply z ((hφ.differentiable (by simp)).differentiableAt.mdifferentiableAt) hρ,
    mfderiv_eq_fderiv] at h1
  have hlin : ∀ w : ℝ, fderiv ℝ φ (ρ z) w = w • deriv φ (ρ z) := fun w => by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  have hρv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ z v = 0 :=
    (smul_eq_zero.1 ((hlin _).symm.trans h1)).resolve_right (hd _ (hE.pos z)).ne'
  -- going back along the line undoes it
  have hp := hmem _ (hE.pos z) hz
  have hO : IsOpen ({w | ρ w < 2} ×ˢ Ioo (0 : ℝ) 2) :=
    (isOpen_lt hE.contMDiff.continuous continuous_const).prod isOpen_Ioo
  have hL : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ)
      (fun b : C.Decomposed × ℝ => L b.1 b.2) (f z, ρ z) :=
    (hE.contMDiffOn_line.contMDiffAt (hO.mem_nhds (show (f z, ρ z) ∈ _ ×ˢ _ from
      ⟨show ρ (f z) < 2 by rw [hE.apply_pushAlong hid hmem]; linarith [hp.2],
        hE.pos z, by linarith⟩))).mdifferentiableAt (by simp)
  have hpair : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun w => (f w, ρ w)) z :=
    hf.prodMk hρ
  have h2 := mfderiv_comp_apply z (g := fun b : C.Decomposed × ℝ => L b.1 b.2) hL hpair v
  rw [Filter.EventuallyEq.mfderiv_eq (f := id) (by
      filter_upwards [(isOpen_lt hE.contMDiff.continuous continuous_const).mem_nhds
        (show ρ z < 2 by linarith)] with w hw
      exact hE.line_pushAlong hmem hw), mfderiv_id, mfderiv_prodMk hf hρ] at h2
  refine h2.trans ?_
  exact (congrArg _ (Prod.ext hv hρv)).trans (map_zero _)

omit hid hmem hφ in
/-- **The push off the ends**: a smooth open embedding of the decomposed surface onto the part
where the end function exceeds `δ`, the identity away from the ends, that keeps the positive
frames of the level zero. -/
theorem exists_push {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ f : C.Decomposed → C.Decomposed, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧
      Topology.IsOpenEmbedding f ∧ range f = {z | δ < ρ z} ∧
      (∀ z, 1 / 2 ≤ ρ z → f z = z) ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) ∧
      ∀ z, IsPositiveFrame o (D.inclusion (C.proj (f z))) ![D.field (D.inclusion (C.proj (f z))),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => D.inclusion (C.proj (f w))) z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => D.inclusion (C.proj (f w))) z Complex.I] := by
  have hδ0 := hδ.1
  set σ : ℝ → ℝ := fun r => δ * stretch 1 (r / δ)
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.mul ((contDiff_stretch 1).comp (contDiff_id.div_const δ))
  have hσid : ∀ r, 1 / 2 ≤ r → σ r = r := fun r hr => by
    simp only [σ]
    rw [stretch_of_le one_pos (by rw [le_div_iff₀ hδ0]; linarith [hδ.2]),
      mul_div_cancel₀ _ hδ0.ne']
  have hσlow : ∀ r, 0 < r → δ < σ r := fun r hr => by
    have := one_lt_stretch one_pos (div_pos hr hδ0)
    exact lt_mul_of_one_lt_right hδ0 this
  have hσd : ∀ r, 0 < deriv σ r := fun r => by
    have h : HasDerivAt σ (δ * (deriv (stretch 1) (r / δ) * (1 / δ))) r :=
      ((((contDiff_stretch 1).differentiable (by simp)) _).hasDerivAt.comp r
        ((hasDerivAt_id r).div_const δ)).const_mul δ
    rw [h.deriv]
    exact mul_pos hδ0 (mul_pos (deriv_stretch_pos one_pos _) (one_div_pos.2 hδ0))
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσd
  have hσmem : ∀ r, 0 < r → r < 1 → σ r ∈ Ioo (0 : ℝ) 1 := fun r h0 h1 =>
    ⟨hδ0.trans (hσlow r h0), (hσm h1).trans_eq (hσid 1 (by norm_num))⟩
  set f := pushAlong ρ L σ
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := hE.contMDiff_pushAlong hσid hσmem hσ
  have hfi : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) :=
    hE.injective_mfderiv_pushAlong hσid hσmem hσ fun r _ => hσd r
  have hld : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z := fun z => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hf y) ⟨hfi z, ?_⟩
    exact (LinearMap.injective_iff_surjective
      (f := ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) : ℂ →ₗ[ℝ] ℂ))).1 (hfi z)
  refine ⟨f, hf, IsLocalHomeomorph.isOpenEmbedding_of_injective
    (IsLocalDiffeomorph.isLocalHomeomorph hld)
    (hE.injective_pushAlong hσid hσmem (hσm.strictMonoOn _)), ?_,
    fun z hz => hE.pushAlong_of_le hσid hz, hfi, fun z => ?_⟩
  · ext w
    refine ⟨?_, fun (hw : δ < ρ w) => ?_⟩
    · rintro ⟨z, rfl⟩
      show δ < ρ (f z)
      rw [hE.apply_pushAlong hσid hσmem]
      exact hσlow _ (hE.pos z)
    by_cases hw1 : ρ w < 1
    swap
    · exact ⟨w, hE.pushAlong_of_le hσid (by linarith)⟩
    obtain ⟨t, ht, he⟩ := surjOn_stretch one_pos
      (show ρ w / δ ∈ Ioi (1 : ℝ) from (one_lt_div hδ0).2 hw)
    have hσt : σ (δ * t) = ρ w := by
      simp only [σ]
      rw [mul_div_cancel_left₀ _ hδ0.ne', he, mul_div_cancel₀ _ hδ0.ne']
    have ht0 : 0 < δ * t := mul_pos hδ0 ht
    have ht1 : δ * t < 1 := hσm.lt_iff_lt.1 (by rw [hσt, hσid 1 (by norm_num)]; exact hw1)
    refine ⟨L w (δ * t), ?_⟩
    have hr : δ * t ∈ Ioo (0 : ℝ) 2 := ⟨ht0, by linarith⟩
    show pushAlong ρ L σ (L w (δ * t)) = w
    rw [pushAlong, if_pos (by rw [hE.apply_line w (by linarith) _ hr]; exact ht1),
      hE.apply_line w (by linarith) _ hr, hσt,
      hE.line_line w (by linarith) _ hr _ ⟨hE.pos w, by linarith⟩, hE.line_self w (by linarith)]
  -- the pushes between this one and the identity keep the frame independent
  set φ : ℝ → ℝ → ℝ := fun s r => (1 - s) * σ r + s * r with hφ
  have hφd : ContDiff ℝ ∞ fun a : ℝ × ℝ => φ a.1 a.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hσ.comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_snd)
  have hφid : ∀ s r, 1 / 2 ≤ r → φ s r = r := fun s r hr => by
    simp only [hφ, hσid r hr]
    ring
  have hφmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, 0 < r → r < 1 → φ s r ∈ Ioo (0 : ℝ) 1 :=
    fun s hs r h0 h1 => (convex_Ioo (0 : ℝ) 1) (hσmem r h0 h1) ⟨h0, h1⟩ (by linarith [hs.2])
      hs.1 (by ring)
  have hφpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, 0 < r → 0 < deriv (φ s) r := fun s hs r _ => by
    have h : HasDerivAt (φ s) ((1 - s) * deriv σ r + s * 1) r :=
      (((hσ.differentiable (by simp)) r).hasDerivAt.const_mul _).add
        ((hasDerivAt_id r).const_mul s)
    rw [h.deriv]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hσd r
    · nlinarith [hσd r, hs.2]
  have hφs : ∀ s, ContDiff ℝ ∞ (φ s) := fun s =>
    (contDiff_const.mul hσ).add (contDiff_const.mul contDiff_id)
  set G : ℝ × C.Decomposed → M := fun a => D.inclusion (C.proj (pushAlong ρ L (φ a.1) a.2))
  have hG : ∀ s : Icc (0 : ℝ) 1, ∀ w, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) ∞ G
      ((s : ℝ), w) := fun s w =>
    (D.contMDiff.comp C.contMDiff_proj_real).contMDiffAt.comp _
      (hE.contMDiffAt_pushAlong hφid hφd fun h =>
        ⟨(hφmem _ s.2 _ (hE.pos w) h).1, by linarith [(hφmem _ s.2 _ (hE.pos w) h).2]⟩)
  have hdf : ∀ s : Icc (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (pushAlong ρ L (φ (s : ℝ))) z := fun s =>
    (hE.contMDiff_pushAlong (hφid _) (hφmem _ s.2) (hφs _) z).mdifferentiableAt (by simp)
  have hchain : ∀ (s : Icc (0 : ℝ) 1) (u : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => G ((s : ℝ), w)) z u =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (C.proj (pushAlong ρ L (φ (s : ℝ)) z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj (pushAlong ρ L (φ (s : ℝ)) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pushAlong ρ L (φ (s : ℝ))) z u)) := fun s u => by
    rw [show (fun w => G ((s : ℝ), w)) = D.inclusion ∘ (C.proj ∘ pushAlong ρ L (φ (s : ℝ)))
        from rfl]
    exact (mfderiv_comp_apply z (D.contMDiff.mdifferentiableAt (by simp))
      ((C.contMDiff_proj_real.mdifferentiableAt (by simp)).comp z (hdf s)) u).trans
      (congrArg _ (mfderiv_comp_apply z (C.contMDiff_proj_real.mdifferentiableAt (by simp))
        (hdf s) u))
  let v : ∀ s : Icc (0 : ℝ) 1, Fin 3 → TangentSpace (𝓡∂ 3) (G ((s : ℝ), z)) := fun s =>
    ![D.field (G ((s : ℝ), z)), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => G ((s : ℝ), w)) z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => G ((s : ℝ), w)) z Complex.I]
  have hslice : ∀ (u : ℂ) (s : Icc (0 : ℝ) 1), ContinuousAt (fun s : Icc (0 : ℝ) 1 =>
      (⟨G ((s : ℝ), z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => G ((s : ℝ), w)) z u⟩ :
        TangentBundle (𝓡∂ 3) M)) s := fun u s₀ => by
    set J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)
    obtain ⟨W, hWG, hW, hsW⟩ : ∃ W : Set (ℝ × C.Decomposed), ContMDiffOn J (𝓡∂ 3) 1 G W ∧
        IsOpen W ∧ ((s₀ : ℝ), z) ∈ W := by
      obtain ⟨W, hW, hWo, hmW⟩ := eventually_nhds_iff.1
        ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hG s₀ z).of_le (m := 1) (by simp)))
      exact ⟨W, fun a ha => (hW a ha).contMDiffWithinAt, hWo, hmW⟩
    let g : Icc (0 : ℝ) 1 → TangentBundle J (ℝ × C.Decomposed) := fun s =>
      ⟨((s : ℝ), z), ((0 : ℝ), u)⟩
    have hg : Continuous g := by
      have h1 : Continuous fun s : Icc (0 : ℝ) 1 => (⟨(s : ℝ), (0 : ℝ)⟩ :
          TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (IB := 𝓘(ℝ, ℝ))
          (n := (∞ : ℕ∞ω))).continuous.comp continuous_subtype_val
      exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (M := ℝ)
        (M' := C.Decomposed) (n := (∞ : ℕ∞ω))).continuous.comp
          (h1.prodMk (continuous_const (y := (⟨z, u⟩ : TangentBundle 𝓘(ℝ, ℂ) C.Decomposed))))
    have hT := ((hWG.contMDiffOn_tangentMapWithin (m := 0) (by simp)
      hW.uniqueMDiffOn).continuousOn.continuousAt
        ((hW.preimage (FiberBundle.continuous_proj (ℝ × ℂ)
          (TangentSpace J (M := ℝ × C.Decomposed)))).mem_nhds (show (g s₀).proj ∈ W from hsW))).comp
        hg.continuousAt
    refine hT.congr ?_
    filter_upwards [(continuous_subtype_val.prodMk
      (continuous_const (y := z))).continuousAt.preimage_mem_nhds (hW.mem_nhds hsW)] with s hs
    simp only [comp_apply, tangentMapWithin, g]
    rw [mfderivWithin_of_isOpen hW hs]
    refine congrArg (Bundle.TotalSpace.mk (G ((s : ℝ), z))) ?_
    have h2 := mfderiv_comp_apply z ((hG s z).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := (s : ℝ))).prodMk
        (mdifferentiableAt_id (I := 𝓘(ℝ, ℂ)) (x := z))) u
    rw [mfderiv_prod_right] at h2
    exact h2.symm
  have hv : ∀ i s, ContinuousAt (fun s : Icc (0 : ℝ) 1 =>
      (⟨G ((s : ℝ), z), v s i⟩ : TangentBundle (𝓡∂ 3) M)) s := fun i s => by
    fin_cases i
    · exact D.isGradientLike.1.continuous.continuousAt.comp
        (ContinuousAt.comp (g := G) (f := fun s : Icc (0 : ℝ) 1 => ((s : ℝ), z))
          (hG s z).continuousAt
          (continuous_subtype_val.prodMk (continuous_const (y := z))).continuousAt)
    · exact hslice (1 : ℂ) s
    · exact hslice Complex.I s
  have key : ∀ (q : D.Surface) (A : ℂ →L[ℝ] ℂ), Injective A →
      frameDet ![D.field (D.inclusion q), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion q (A 1),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion q (A Complex.I)] ≠ 0 ∧
      (IsPositiveFrame o (D.inclusion q) ![D.field (D.inclusion q),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion q (A 1),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion q (A Complex.I)] ↔
        0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re) := fun q A hA => by
    exact frame_map_iff (l := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion q) (D.positive q) hA
  have hne : ∀ s, frameDet (v s) ≠ 0 := fun s => by
    simp only [v, hchain]
    refine (key (C.proj (pushAlong ρ L (φ (s : ℝ)) z))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj (pushAlong ρ L (φ (s : ℝ)) z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (pushAlong ρ L (φ (s : ℝ))) z)) fun x y hxy =>
      hE.injective_mfderiv_pushAlong (hφid _) (hφmem _ s.2) (hφs _) (hφpos _ s.2) z
        ((C.mfderiv_proj_pos (pushAlong ρ L (φ (s : ℝ)) z) _ rfl).1 hxy)).1
  have hone : pushAlong ρ L (φ 1) = id := funext fun w => by
    unfold pushAlong
    split_ifs with h
    · simp only [hφ, sub_self, zero_mul, one_mul, zero_add]
      exact hE.line_self w (by linarith)
    · rfl
  have hstart : IsPositiveFrame o (G (((⟨1, by norm_num⟩ : Icc (0 : ℝ) 1) : ℝ), z))
      (v ⟨1, by norm_num⟩) := by
    have hid' : ∀ u : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun w => G ((1 : ℝ), w)) z u =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (C.proj z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj z u) := fun u => by
      rw [show (fun w => G ((1 : ℝ), w)) = D.inclusion ∘ C.proj from funext fun w =>
          congrArg (fun f => D.inclusion (C.proj (f w))) hone]
      exact mfderiv_comp_apply z (D.contMDiff.mdifferentiableAt (by simp))
        (C.contMDiff_proj_real.mdifferentiableAt (by simp)) u
    obtain ⟨hinj, hdet⟩ := C.mfderiv_proj_pos z _ rfl
    have h := (key (C.proj z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj z) hinj).2.2 hdet
    refine (isPositiveFrame_congr (show G ((1 : ℝ), z) = D.inclusion (C.proj z) from
      congrArg (fun f => D.inclusion (C.proj (f z))) hone) fun i => ?_).2 h
    fin_cases i
    · exact congrArg (fun f => (show EuclideanSpace ℝ (Fin 3) from
        D.field (D.inclusion (C.proj (f z))))) hone
    · exact hid' 1
    · exact hid' Complex.I
  have hzero : pushAlong ρ L (φ 0) = f := funext fun w => by
    simp [f, pushAlong, hφ]
  have := isPositiveFrame_of_preconnectedSpace hv hne hstart ⟨0, by norm_num⟩
  simp only [v, G] at this
  rw [hzero] at this
  exact this

end IsEndFunction

end BalancedDiagram

end Sutured
