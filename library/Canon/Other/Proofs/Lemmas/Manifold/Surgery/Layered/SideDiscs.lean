import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.BandExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collars of the sides of a middle surface and discs bounded by the cores of the saddles

The unstable manifold of a saddle of index one, cut off at the middle surface, is a smooth disc in
the side below. It is parametrised by the unstable plane of a linear chart, continued by the flow,
and then moved along the flow by a time which is constant near the saddle and makes the unit
circle the core of the band. The discs of different saddles are disjoint, and reversing the flow
gives the discs above.

## Main results

* `HeegaardFlow.MiddleSurface.isSideCollar_comp`: the collar, read on any copy of the surface;
* `HeegaardFlow.MiddleSurface.SaddleBands.boundDisjointDiscsIn_lowSide`: cores bound disjoint
  discs below;
* `HeegaardFlow.MiddleSurface.boundDisjointDiscsIn_highSide`: cores of the reversed surface, above.
-/

noncomputable section

open Set Filter Function Real Topology
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}

/-- Read on a diffeomorphic surface, the collar is a collar of the side below. -/
theorem isSideCollar_comp (m : H.MiddleSurface) {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier) :
    IsSideCollar (m.collar ∘ f.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)) m.lowSide := by
  set P := f.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  refine ⟨fun z => (P.isLocalDiffeomorph z).comp _ _ (m.isLocalDiffeomorph _),
    m.injective.comp P.injective, fun p t => m.isSideCollar.mem_iff (f p) t, m.isOpen_lowSide, ?_⟩
  rw [m.closure_lowSide.1, image_comp]
  congr 1
  ext ⟨q, s⟩
  exact ⟨fun hs => ⟨(f.symm q, s), ⟨mem_univ _, hs.2⟩, Prod.ext (f.apply_symm_apply q) rfl⟩,
    fun ⟨z, hz, e⟩ => ⟨mem_univ _, e ▸ hz.2⟩⟩

/-- Read on a surface by an orientation-preserving map, the collar preserves orientations. -/
theorem isOrientationPreserving_comp (m : H.MiddleSurface) {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {o : ManifoldOrientation (𝓡 2) F} {f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier}
    (hf : IsOrientationPreserving o m.surface.orientation f) :
    IsOrientationPreserving (o.prod ManifoldOrientation.real) M.orientation
      (m.collar ∘ f.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)) := fun z =>
  PreservesOrientationAt.comp (g := m.collar)
    (o' := m.surface.orientation.prod ManifoldOrientation.real) (m.preservesOrientation _)
    (IsOrientationPreserving.prodMap hf (fun t => preservesOrientationAt_id t)
      (f.mdifferentiable (by simp)) mdifferentiable_id z)
    (m.isLocalDiffeomorph.mdifferentiable (by simp) _)
    ((f.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).mdifferentiable (by simp) _)

/-- The unstable plane of a linear chart of index one, read in the complex numbers. -/
private def unstablePlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![0, Complex.reCLM, Complex.imCLM])

private theorem unstablePlane_apply (z : ℂ) :
    unstablePlane z = WithLp.toLp 2 ![0, z.re, z.im] := by
  ext l; fin_cases l <;> simp [unstablePlane]

private theorem linFlow_unstablePlane (t : ℝ) (z : ℂ) :
    linFlow 1 t (unstablePlane z) = unstablePlane (exp t • z) := by
  ext l; fin_cases l <;> simp [unstablePlane_apply, morseSign, Complex.exp_re]

private theorem unstablePlane_mem_coordBox {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    unstablePlane z ∈ coordBox r := fun l => by
  fin_cases l
  · simpa [unstablePlane_apply] using (norm_nonneg z).trans hz
  · simpa [unstablePlane_apply] using (Complex.abs_re_le_norm z).trans hz
  · simpa [unstablePlane_apply] using (Complex.abs_im_le_norm z).trans hz

private theorem unstablePlane_injective : Injective unstablePlane := fun z z' h =>
  Complex.ext
    (by simpa [unstablePlane_apply] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h)
    (by simpa [unstablePlane_apply] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h)

namespace SaddleBands

/-- The core of the band of a saddle of index one bounds a smooth disc in the side below, made up
of the saddle and of orbits through the core. -/
theorem boundsSmoothDiscIn_unstable (B : m.SaddleBands) (q : H.zeros 1) :
    BoundsSmoothDiscIn (m.lowSide ∩ insert q.1 (m.collar '' ((B.core q).range ×ˢ univ)))
      ((fun p => m.collar (p, 0)) '' (B.core q).range) := by
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 m.surface.carrier := IsManifold.of_le (n := ∞) (by simp)
  set φ := B.chart q
  set r := B.radius q
  have hc := B.isLinearChart q
  have hr : 0 < r := B.radius_pos q
  have hsub := B.box_subset q
  set h : ℝ → ℝ := fun x => B.height q (x, 0)
  have hh : ContDiff ℝ ∞ h := (B.contDiff_height q).comp (contDiff_id.prodMk contDiff_const)
  have hper : Periodic h 1 := fun x => by simpa using B.height_add_int q x 0 1
  obtain ⟨C, hC⟩ := (hper.compact_of_continuous one_ne_zero hh.continuous).bddAbove
  replace hC : ∀ x, h x ≤ C := fun x => hC (mem_range_self x)
  -- the plane, continued by the flow
  set k : ℂ → ℝ := fun z => √(1 + ‖z‖ ^ 2)
  have hk : ∀ z, 0 < k z := fun z => by positivity
  have hkz : ∀ z, ‖z‖ ≤ k z := fun z => le_sqrt_of_sq_le (by linarith)
  have hks : ContDiff ℝ ∞ k :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity
  have hbox : ∀ z, unstablePlane ((r / 2 / k z) • z) ∈ coordBox r := fun z => by
    refine unstablePlane_mem_coordBox ?_
    rw [norm_smul, norm_of_nonneg (by have := hk z; positivity), div_mul_eq_mul_div,
      div_le_iff₀ (hk z)]
    nlinarith [hkz z, hk z]
  set P : ℂ → M.carrier := fun z =>
    H.flow (log (k z)) (φ.symm (unstablePlane ((r / 2 / k z) • z)))
  have hPs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ P := fun z =>
    H.isFlow.contMDiff.contMDiffAt.comp z <| ((hks.log fun z => (hk z).ne').contMDiff z).prodMk <|
      ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
        (φ.open_target.mem_nhds (hsub (hbox z)))).comp z
      (unstablePlane.contDiff.comp
        ((contDiff_const.div hks fun z => (hk z).ne').smul contDiff_id)).contMDiff.contMDiffAt
  have hP : ∀ w : ℂ, P (Complex.exp w) =
      m.collar (B.core q (w.im / (2 * π)), w.re + h (w.im / (2 * π))) := fun w => by
    set z := Complex.exp w
    have he : linFlow 1 (w.re - log (k z))
        (saddleTube r B.thickness (w.im / (2 * π), 0)) = unstablePlane ((r / 2 / k z) • z) := by
      have e : 2 * π * (w.im / (2 * π)) = w.im := by field_simp
      ext l
      fin_cases l <;>
        simp [unstablePlane_apply, saddleTube, morseSign, z, e, exp_sub, exp_log (hk z),
          Complex.exp_re, Complex.exp_im] <;> ring
    change H.flow (log (k z)) (φ.symm (unstablePlane ((r / 2 / k z) • z))) = _
    rw [← he, ← hc.flow_symm H.isFlow H.contMDiff_field hsub
      (saddleRing_subset_coordBox hr (saddleTube_zero_mem _)) (he ▸ hbox z),
      ← H.isFlow.map_add, ← B.collar_band_height, m.flow_collar]
    simp only [add_sub_cancel]
    rfl
  have hP0 : ∀ z, ‖z‖ < 1 → P z = φ.symm (unstablePlane ((r / 2) • z)) := fun z hz => by
    have hb : unstablePlane ((r / 2) • z) ∈ coordBox r := unstablePlane_mem_coordBox (by
      rw [norm_smul, norm_of_nonneg (by positivity)]; nlinarith)
    have e : linFlow 1 (log (k z)) (unstablePlane ((r / 2 / k z) • z)) =
        unstablePlane ((r / 2) • z) := by
      rw [linFlow_unstablePlane, exp_log (hk z), smul_smul, mul_div_cancel₀ _ (hk z).ne']
    change H.flow _ _ = _
    rw [hc.flow_symm H.isFlow H.contMDiff_field hsub (hbox z) (e ▸ hb), e]
  -- the time
  set χ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  set A : ℂ → ℝ := fun z => (m.coords (P z)).2 - log ‖z‖
  set θ : ℂ → ℝ := fun z => -C + χ (‖z‖ ^ 2) * (C - A z)
  have hA : ∀ w, A (Complex.exp w) = h (w.im / (2 * π)) := fun w => by
    simp [A, hP, Complex.norm_exp]
  have hχ0 : ∀ z : ℂ, ‖z‖ ^ 2 ≤ 1 / 2 → θ z = -C := fun z hz => by
    simp [θ, χ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * ‖z‖ ^ 2 - 1 ≤ 0)]
  have hnhds : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ ^ 2 < 1 / 2 :=
    (continuous_norm.pow 2).continuousAt.eventually_lt_const (by norm_num)
  have hθ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ θ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact (contMDiffAt_const (c := -C)).congr_of_eventuallyEq
        (hnhds.mono fun y hy => hχ0 y hy.le)
    have hmem : P z ∈ range m.collar := by
      rw [← Complex.exp_log hz, hP]; exact mem_range_self _
    have hAs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ A z :=
      (contMDiffAt_snd.comp z ((m.contMDiffAt_coords hmem).comp z (hPs z))).sub
        (((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).contMDiffAt)
    exact contMDiffAt_const.add (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).contMDiff z).mul
      (contMDiffAt_const.sub hAs))
  set d : ℂ → M.carrier := fun z => H.flow (θ z) (P z)
  have hds : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d := H.isFlow.contMDiff.comp (hθ.prodMk hPs)
  -- the disc in the collar
  set F : ℝ → ℝ → ℝ := fun x s => s + (1 - χ (exp s ^ 2)) * (h x - C)
  have hFm : ∀ x, Monotone fun s => (1 - χ (exp s ^ 2)) * (h x - C) := fun x a b hab =>
    mul_le_mul_of_nonpos_right (sub_le_sub_left (Real.smoothTransition.monotone (by gcongr)) 1)
      (sub_nonpos.2 (hC x))
  have hF : ∀ x, StrictMono (F x) := fun x => strictMono_id.add_monotone (hFm x)
  have hF0 : ∀ x, F x 0 = 0 := fun x => by
    simp [F, χ, show (2 : ℝ) - 1 = 1 by norm_num]
  set G : ℂ → m.surface.carrier × ℝ := fun w =>
    (B.core q (w.im / (2 * π)), F (w.im / (2 * π)) w.re)
  have hd : ∀ w, d (Complex.exp w) = m.collar (G w) := fun w => by
    simp only [d, θ, hP, hA, Complex.norm_exp, m.flow_collar, G, F]
    congr 2
    ring
  have hd0 : d 0 = q.1 := by
    have h0 : φ.symm 0 = q.1 := by rw [← hc.map_center, φ.left_inv hc.mem_source]
    simp only [d, hP0 0 (by simp), smul_zero, map_zero, h0]
    exact H.toLinearZeroFlow.flow_zero_eq q.2 _
  have hq0 : q.1 ∉ range m.collar := fun e => (m.mem_range_iff.1 e).1
    (.inr ⟨q.1, q.2, tendsto_const_nhds.congr fun s =>
      (H.toLinearZeroFlow.flow_zero_eq q.2 s).symm⟩)
  have hlog : ∀ z : ℂ, z ≠ 0 → d z = m.collar (G (Complex.log z)) := fun z hz => by
    rw [← hd, Complex.exp_log hz]
  refine ⟨d, hds, fun z _ => ?_, fun z _ z' _ e => ?_, ?_, ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · -- at the saddle the disc is linear in the chart
      set g : M.carrier → EuclideanSpace ℝ (Fin 3) := fun y => φ (H.flow C y)
      set L := unstablePlane.comp ((r / 2) • ContinuousLinearMap.id ℝ ℂ)
      have he : g ∘ d =ᶠ[𝓝 0] L := by
        filter_upwards [hnhds] with y hy
        have h1 : ‖y‖ < 1 := by nlinarith [norm_nonneg y]
        simp only [g, d, comp_apply, hχ0 y hy.le, hP0 y h1]
        rw [← H.isFlow.map_add, add_neg_cancel, H.isFlow.map_zero,
          φ.right_inv (hsub (unstablePlane_mem_coordBox (by
            rw [norm_smul, norm_of_nonneg (by positivity)]; nlinarith)))]
        rfl
      have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (d 0) := by
        refine (((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
          (φ.open_source.mem_nhds ?_)).comp _
          ((H.isFlow.contMDiff_time C).contMDiffAt)).mdifferentiableAt (by simp)
        rw [hd0, H.toLinearZeroFlow.flow_zero_eq q.2]
        exact hc.mem_source
      have hD : differential 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (g ∘ d) 0 = L := by
        rw [differential, he.mfderiv_eq, mfderiv_eq_fderiv]
        exact L.fderiv
      rw [differential_comp hg (hds.mdifferentiableAt (by simp))] at hD
      intro v v' e
      have hv : L v = L v' := by
        rw [← hD]
        exact congrArg (differential (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (d 0)) e
      exact smul_right_injective ℂ (half_pos hr).ne' (unstablePlane_injective hv)
    -- elsewhere it is the collar over the core
    obtain ⟨w, rfl⟩ : ∃ w, Complex.exp w = z := ⟨_, Complex.exp_log hz⟩
    set x := w.im / (2 * π)
    have hxl' : HasFDerivAt (fun v : ℂ => v.im / (2 * π)) ((2 * π)⁻¹ • Complex.imCLM) w :=
      ((2 * π)⁻¹ • Complex.imCLM).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun v => div_eq_inv_mul v.im (2 * π))
    have hxl := hxl'.hasMFDerivAt
    have h1 := ((B.core q).contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt.comp w hxl
    have hFs : ContDiff ℝ ∞ fun v : ℂ => F (v.im / (2 * π)) v.re :=
      Complex.reCLM.contDiff.add ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul ((contDiff_exp.comp Complex.reCLM.contDiff).pow 2)).sub
          contDiff_const))).mul ((hh.comp (Complex.imCLM.contDiff.div_const _)).sub contDiff_const))
    have h2 := (hFs.differentiable (by simp) w).hasFDerivAt
    set t' := fderiv ℝ (fun v : ℂ => F (v.im / (2 * π)) v.re) w
    have hpos : 1 ≤ t' 1 := by
      have h3 : HasDerivAt (fun s : ℝ => F x (w.re + s) - s) (t' 1 - 1) 0 := by
        refine HasDerivAt.sub ?_ (hasDerivAt_id 0)
        have := h2.hasLineDerivAt (1 : ℂ)
        simpa [HasLineDerivAt, x] using this
      have hmono : Monotone fun s : ℝ => F x (w.re + s) - s := fun a b hab => by
        have := hFm x (by linarith : w.re + a ≤ w.re + b)
        simp only [F]
        linarith
      have := h3.deriv ▸ hmono.deriv_nonneg (x := 0)
      linarith
    have hG : HasMFDerivAt 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ)) G w _ := h1.prodMk h2.hasMFDerivAt
    have hinj : Injective (differential 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ)) G w) := by
      rw [differential, hG.mfderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hv
      have him : v.im = 0 := by
        by_contra hne
        refine (B.core q).immersion x ?_
        let Dc : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (B.core q).toFun x
        have e1' : Dc (((2 * π)⁻¹ * v.im) • (1 : ℝ)) = 0 := by
          rw [smul_eq_mul, mul_one]
          exact e1
        rw [map_smul, smul_eq_zero] at e1'
        exact e1'.resolve_left (mul_ne_zero (by positivity) hne)
      have e2' : t' (v.re • (1 : ℂ)) = 0 := by
        rwa [show v.re • (1 : ℂ) = v from Complex.ext (by simp) (by simp [him])]
      rw [map_smul, smul_eq_mul, mul_eq_zero] at e2'
      exact Complex.ext (e2'.resolve_right (by linarith)) him
    have hcomp : differential 𝓘(ℝ, ℂ) (𝓡 3) (d ∘ Complex.exp) w =
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar (G w)).comp
          (differential 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ)) G w) := by
      rw [show d ∘ Complex.exp = m.collar ∘ G from funext hd]
      exact differential_comp (m.isLocalDiffeomorph.mdifferentiable (by simp) _)
        hG.mdifferentiableAt
    have hexp := (Complex.hasStrictDerivAt_exp w).hasDerivAt.complexToReal_fderiv
    rw [differential_comp (hds.mdifferentiableAt (by simp))
      hexp.differentiableAt.mdifferentiableAt] at hcomp
    intro v v' e
    have hsur : ∀ v : ℂ, ∃ u, differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Complex.exp w u = v := fun v =>
      ⟨v / Complex.exp w, by
        rw [differential, mfderiv_eq_fderiv, hexp.fderiv]
        simp [mul_div_cancel₀ _ (Complex.exp_ne_zero w)]⟩
    obtain ⟨u, rfl⟩ := hsur v
    obtain ⟨u', rfl⟩ := hsur v'
    have e' := (DFunLike.congr_fun hcomp u).symm.trans (e.trans (DFunLike.congr_fun hcomp u'))
    rw [hinj ((bijective_differential (m.isLocalDiffeomorph _) (by simp)).1 e')]
  · rcases eq_or_ne z 0 with rfl | hz <;> rcases eq_or_ne z' 0 with rfl | hz'
    · rfl
    · exact absurd ⟨_, (hlog z' hz').symm.trans (e.symm.trans hd0)⟩ hq0
    · exact absurd ⟨_, (hlog z hz).symm.trans (e.trans hd0)⟩ hq0
    · rw [hlog z hz, hlog z' hz'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (m.injective e)
      simp only [G] at e1 e2
      obtain ⟨n, hn⟩ := (B.core q).injective_mod _ _ e1
      have hFx : ∀ s, F ((Complex.log z).im / (2 * π) + n) s =
          F ((Complex.log z).im / (2 * π)) s := fun s => by
        simp only [F, h, B.height_add_int]
      rw [hn, hFx] at e2
      have hre := (hF _).injective e2
      rw [← Complex.exp_log hz, ← Complex.exp_log hz', Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-n, Complex.ext (by simp [hre]) ?_⟩
      field_simp at hn
      simp
      linarith
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      refine ⟨_, mem_range_self ((Complex.log z).im / (2 * π)), ?_⟩
      rw [hlog z (by rintro rfl; simp at h1)]
      simp [G, Complex.log_re, h1, hF0]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨Complex.exp ((2 * π * x : ℝ) * Complex.I),
        mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), ?_⟩
      rw [hd]
      simp [G, hF0, pi_ne_zero]
  · rintro _ ⟨z, hz, rfl⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨.inl (.inr ⟨q.1, q.2, by
        rw [hd0]; exact tendsto_const_nhds.congr fun s =>
          (H.toLinearZeroFlow.flow_zero_eq q.2 s).symm⟩), .inl hd0⟩
    · refine ⟨.inr ⟨G (Complex.log z), ⟨mem_univ _, ?_⟩, (hlog z hz0).symm⟩,
        .inr ⟨G (Complex.log z), ⟨mem_range_self _, mem_univ _⟩, (hlog z hz0).symm⟩⟩
      have := hF ((Complex.log z).im / (2 * π))
        (log_neg (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hz))
      rwa [hF0, ← Complex.log_re] at this

/-- The cores of different saddles bound disjoint discs in the side below. -/
theorem boundDisjointDiscsIn_lowSide (B : m.SaddleBands) {n : ℕ} {e : Fin n → H.zeros 1}
    (he : Injective e) :
    BoundDisjointDiscsIn m.lowSide
      fun i => (fun p => m.collar (p, 0)) '' (B.core (e i)).range := by
  refine ⟨fun i => insert (e i).1 (m.collar '' ((B.core (e i)).range ×ˢ univ)),
    fun i j hij => disjoint_left.2 ?_, fun i => ⟨?_, B.boundsSmoothDiscIn_unstable (e i)⟩⟩
  · have hq : ∀ q : H.zeros 1, q.1 ∉ range m.collar := fun q h => (m.mem_range_iff.1 h).1
      (.inr ⟨q.1, q.2, tendsto_const_nhds.congr fun s =>
        (H.toLinearZeroFlow.flow_zero_eq q.2 s).symm⟩)
    rintro x (rfl | ⟨z, hz, rfl⟩) (h | ⟨z', hz', h⟩)
    · exact hij (he (Subtype.ext h))
    · exact hq _ ⟨z', h⟩
    · exact hq _ ⟨z, h⟩
    · exact disjoint_left.1 (B.disjoint_range_core (he.ne hij)) hz.1
        (m.injective h ▸ hz'.1)
  · rintro _ ⟨p, hp, rfl⟩
    exact .inr ⟨(p, 0), ⟨hp, mem_univ _⟩, rfl⟩

end SaddleBands

/-- The cores of different saddles of the reversed surface bound disjoint discs in the side
above. -/
theorem boundDisjointDiscsIn_highSide (B : m.reverse.SaddleBands) {n : ℕ}
    {e : Fin n → H.reverse.zeros 1} (he : Injective e) :
    BoundDisjointDiscsIn m.highSide
      fun i => (fun p => m.collar (p, 0)) '' (B.core (e i)).range := by
  have h := B.boundDisjointDiscsIn_lowSide he
  have e₁ : m.reverse.lowSide = m.highSide := m.lowSide_reverse.trans m.closure_lowSide.2
  rw [e₁] at h
  have e₀ : (fun p => m.reverse.collar (p, 0)) = fun p : m.surface.carrier => m.collar (p, 0) :=
    funext fun p => (m.reverse_collar p 0).trans (by rw [neg_zero])
  exact (congrArg (fun f : m.surface.carrier → M.carrier => BoundDisjointDiscsIn m.highSide
    fun i => f '' (B.core (e i)).range) e₀).mp h

end Canon.HeegaardFlow.MiddleSurface
