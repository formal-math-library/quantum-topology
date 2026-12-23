/-
The equation in a chart of a holomorphic curve does not depend on the coordinates off the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.ImmersedSection
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# The equation in a chart

A chart of a holomorphic curve consists of its points, and of a frame of the normal directions. The
coefficients of the linearised equation in the chart are those of an almost complex structure in
coordinates near the curve. We show that the points and the frame determine them.

## Main result

* `SeibergWitten.VortexSurface.IsSurfaceChart.eq_of_eventuallyEq`: **the coefficients depend on the
  points and on the frame only.**
-/

open Filter Function Manifold Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The coefficients in other coordinates, which agree with the given ones to first order along the
curve. -/
private theorem coefficients_eq {J J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {φ : ℂ × ℂ → ℂ × ℂ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ (z, 0)) (hJ : DifferentiableAt ℝ J (z, 0))
    (hJ' : DifferentiableAt ℝ J' (z, 0)) (h0 : ∀ᶠ x in 𝓝 z, φ (x, 0) = (x, 0))
    (h1 : ∀ᶠ x in 𝓝 z, ∀ b : ℂ, fderiv ℝ φ (x, 0) (0, b) = (0, b))
    (h : ∀ᶠ x in 𝓝 (z, 0), ∀ a, fderiv ℝ φ x (J' x a) = J (φ x) (fderiv ℝ φ x a))
    (hj : (J (z, 0) (1, 0)).2 = 0) : curveLead J' z = curveLead J z ∧
      curveTurn J' z = curveTurn J z ∧ curveTerm J' z = curveTerm J z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) (z, 0) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs : IsSymmSndFDerivAt ℝ φ (z, 0) := hφ.isSymmSndFDerivAt (by simp)
  have hi : HasFDerivAt (fun x : ℂ => (x, (0 : ℂ))) (.inl ℝ ℂ ℂ) z := hasFDerivAt_prodMk_left z 0
  have hz : φ (z, 0) = (z, 0) := h0.self_of_nhds
  -- the first derivative is the identity
  have h2 (a : ℂ × ℂ) : fderiv ℝ φ (z, 0) a = a := by
    have h2 : HasFDerivAt (fun x : ℂ => φ (x, 0)) _ z :=
      HasFDerivAt.comp (f := fun x : ℂ => (x, (0 : ℂ))) z
        (hφ.differentiableAt two_ne_zero).hasFDerivAt hi
    have h3 := congrArg (· a.1) (h2.unique (hi.congr_of_eventuallyEq h0))
    calc fderiv ℝ φ (z, 0) a = fderiv ℝ φ (z, 0) (a.1, 0) + fderiv ℝ φ (z, 0) (0, a.2) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      _ = a := by
          rw [h1.self_of_nhds]
          refine (congrArg (· + ((0, a.2) : ℂ × ℂ)) h3).trans ?_
          simp
  have h3 : J' (z, 0) = J (z, 0) := ContinuousLinearMap.ext fun a => by
    have h3 := h.self_of_nhds a
    rwa [h2, h2, hz] at h3
  -- the mixed second derivatives vanish
  have h4 (a b : ℂ) : fderiv ℝ (fderiv ℝ φ) (z, 0) (0, b) (a, 0) = 0 := by
    have h4 : HasFDerivAt (fun x : ℂ => fderiv ℝ φ (x, 0) (0, b)) _ z :=
      (ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((0, b) : ℂ × ℂ)).hasFDerivAt.comp z
        (HasFDerivAt.comp (f := fun x : ℂ => (x, (0 : ℂ))) z hD.hasFDerivAt hi)
    rw [hs.eq (0, b) (a, 0)]
    exact congrArg (· a) (h4.unique ((hasFDerivAt_const ((0, b) : ℂ × ℂ) z).congr_of_eventuallyEq
      (h1.mono fun x hx => hx b)))
  have h5 (b : ℂ) : fderiv ℝ J' (z, 0) (0, b) (1, 0) = fderiv ℝ J (z, 0) (0, b) (1, 0) := by
    have h5 : HasFDerivAt (fun x => fderiv ℝ φ x (J' x (1, 0))) _ (z, 0) :=
      hD.hasFDerivAt.clm_apply ((ContinuousLinearMap.apply ℝ (ℂ × ℂ)
        ((1, 0) : ℂ × ℂ)).hasFDerivAt.comp (z, 0) hJ'.hasFDerivAt)
    have h6 : HasFDerivAt (fun x => J (φ x) (fderiv ℝ φ x (1, 0))) _ (z, 0) :=
      (HasFDerivAt.comp (z, 0) (hz.symm ▸ hJ.hasFDerivAt)
        (hφ.differentiableAt two_ne_zero).hasFDerivAt).clm_apply
        ((ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((1, 0) : ℂ × ℂ)).hasFDerivAt.comp (z, 0)
          hD.hasFDerivAt)
    have h7 := congrArg (· (0, b))
      (h5.unique (h6.congr_of_eventuallyEq (h.mono fun x hx => hx (1, 0))))
    have h8 : J' (z, 0) (1, 0) = ((J (z, 0) (1, 0)).1, 0) := by
      rw [h3]
      exact Prod.ext rfl hj
    simp [h2, h8, h4, hz] at h7
    exact h7
  refine ⟨?_, ?_, ?_⟩
  · rw [curveLead, curveLead, h3]
  · rw [curveTurn, curveTurn, h3]
  · ext1 b
    exact congrArg Prod.snd (h5 b)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ} {K K' : ℝ}
  {U U' : Set ℂ} {F F' : ℂ → ℝ × Y} {E E' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' B B' C C' : ℂ → ℂ →L[ℝ] ℂ}

/-- The coordinates near a point of a chart are a local diffeomorphism, and on the curve their
derivative is known. -/
private theorem IsSurfaceChart.exists_chart (h : IsSurfaceChart he v K U F E A B C) {z : ℂ}
    (hz : z ∈ U) : ∃ N G J, IsComplexChart he v N G J ∧ (z, 0) ∈ N ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G (z, 0) ∧
      (∀ x, (x, 0) ∈ N → G (x, 0) = F x ∧ ∀ a b : ℂ,
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (x, 0) (a, b) :
          ℝ × EuclideanSpace ℝ (Fin 3)) =
          (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F x a : ℝ × EuclideanSpace ℝ (Fin 3)) +
            tangentVector e (F x) (E x b)) ∧
      A z = curveLead J z ∧ B z = curveTurn J z ∧ C z = curveTerm J z := by
  obtain ⟨N, G, J, hG, hzN, hN⟩ := h.exists_isComplexChart z hz
  have hi (x : ℂ) : HasFDerivAt (fun x : ℂ => (x, (0 : ℂ))) (.inl ℝ ℂ ℂ) x :=
    hasFDerivAt_prodMk_left x 0
  have hs (x : ℂ × ℂ) (hx : x ∈ N) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G x :=
    hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx)
  have h1 (x : ℂ) (hx : (x, 0) ∈ N) (a b : ℂ) :
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (x, 0) (a, b) : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F x a : ℝ × EuclideanSpace ℝ (Fin 3)) +
          tangentVector e (F x) (E x b) := by
    have h2 : F =ᶠ[𝓝 x] fun x => G (x, 0) := by
      filter_upwards [(hi x).continuousAt.eventually (hG.isOpen.mem_nhds hx)] with y hy
      exact (hN y hy).2.1.symm
    have h3 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F x a =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (x, 0) (a, 0) := by
      rw [h2.mfderiv_eq]
      exact congrArg (· a) (((hs _ hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        (hi x).hasMFDerivAt).mfderiv
    let L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (x, 0)
    have h4 : L (a, b) = L (a, 0) + L (0, b) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact h4.trans (congrArg₂ (· + ·) h3.symm ((hN x hx).2.2.1 b))
  refine ⟨N, G, J, hG, hzN, ?_, fun x hx => ⟨(hN x hx).2.1, h1 x hx⟩, (hN z hzN).2.2.2⟩
  have h2 : Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨q, hq⟩ := surjective_tangentVector (he := he) (p := F z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a.1)
    have h3 : q + E z a.2 = 0 := by
      refine injective_tangentVector he (p := F z) ?_
      have h3 := tangentVector_smul_add_smul (e := e) (F z) 1 1 q (E z a.2)
      have h4 := tangentVector_smul_add_smul (e := e) (F z) 0 0 0 0
      simp only [one_smul, zero_smul, zero_add] at h3 h4
      rw [h3, h4, hq]
      exact (h1 z hzN a.1 a.2).symm.trans ha
    have h4 := (h.norm_le z hz a.1 a.2 q hq.symm).1
    rwa [h3, norm_zero, mul_zero, norm_le_zero_iff] at h4
  have h3 : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hG.isOpen.mem_nhds hzN) hs)
    ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3
      (f := (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0)).toLinearMap)).1 h2⟩

/-- **The coefficients of the equation** in a chart of a holomorphic curve depend on the points and
on the frame only. -/
theorem IsSurfaceChart.eq_of_eventuallyEq (h : IsSurfaceChart he v K U F E A B C)
    (h' : IsSurfaceChart he v K' U' F' E' A' B' C') {z : ℂ} (hz : z ∈ U) (hz' : z ∈ U')
    (hF : F' =ᶠ[𝓝 z] F) (hE : E' =ᶠ[𝓝 z] E)
    (hv : ∃ a : ℂ, leftMul he (v (F z).1) (F z).2
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a) :
    A' z = A z ∧ B' z = B z ∧ C' z = C z := by
  obtain ⟨N, G, J, hG, hzN, ⟨Φ, hzΦ, hΦ⟩, hN, hA, hB, hC⟩ := h.exists_chart hz
  obtain ⟨N', G', J', hG', hzN', -, hN', hA', hB', hC'⟩ := h'.exists_chart hz'
  rw [hA, hB, hC, hA', hB', hC']
  have hinj (x : ℂ × ℂ) (hx : x ∈ Φ.source) :
      Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x) := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G x := ⟨Φ, hx, hΦ⟩
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective
  -- the change of the coordinates
  let φ (x : ℂ × ℂ) : ℂ × ℂ := Φ.symm (G' x)
  have hΦG (x : ℂ × ℂ) (hx : x ∈ Φ.source) : Φ.symm (G x) = x := by
    rw [hΦ hx]
    exact Φ.left_inv hx
  have hGG (x : ℂ) (hx : (x, 0) ∈ N) (hx' : (x, 0) ∈ N') (hxF : F' x = F x) :
      G' (x, 0) = G (x, 0) := by rw [(hN' x hx').1, (hN x hx).1, hxF]
  have hz0 := hGG z hzN hzN' hF.self_of_nhds
  have hφz : φ (z, 0) = (z, 0) := (congrArg Φ.symm hz0).trans (hΦG _ hzΦ)
  let O : Set (ℂ × ℂ) := N' ∩ G' ⁻¹' Φ.target
  have hO : IsOpen O := hG'.contMDiffOn.continuousOn.isOpen_inter_preimage hG'.isOpen Φ.open_target
  have hzO : (z, 0) ∈ O := ⟨hzN', by
    rw [mem_preimage, hz0, hΦ hzΦ]
    exact Φ.map_source hzΦ⟩
  have hφ (x : ℂ × ℂ) (hx : x ∈ O) : ContDiffAt ℝ ∞ φ x :=
    ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hx.2)).comp x
      (hG'.contMDiffOn.contMDiffAt (hG'.isOpen.mem_nhds hx.1))).contDiffAt
  have hφG (x : ℂ × ℂ) (hx : x ∈ O) : φ x ∈ Φ.source ∧ G (φ x) = G' x := by
    have h1 : φ x ∈ Φ.source := Φ.symm.map_source hx.2
    exact ⟨h1, (hΦ h1).trans (Φ.right_inv hx.2)⟩
  have hd (x : ℂ × ℂ) (hx : x ∈ O) (a : ℂ × ℂ) :
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (φ x) (fderiv ℝ φ x a) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G' x a := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G (φ x) :=
      ⟨Φ, (hφG x hx).1, hΦ⟩
    have h2 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((hφ x hx).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    exact (congrArg (· a) (h2.congr_of_eventuallyEq
      (eventually_of_mem (hO.mem_nhds hx) fun y hy => (hφG y hy).2.symm)).mfderiv).symm
  have hc : ContinuousAt (fun x : ℂ => (x, (0 : ℂ))) z := by fun_prop
  have hx : ∀ᶠ x in 𝓝 z, ((x, (0 : ℂ)) ∈ N ∩ (O ∩ Φ.source)) ∧ F' x = F x ∧ E' x = E x :=
    (hc.eventually ((hG.isOpen.inter (hO.inter Φ.open_source)).mem_nhds ⟨hzN, hzO, hzΦ⟩)).and
      (hF.and hE)
  have hφ0 (x : ℂ) (hx : (x, (0 : ℂ)) ∈ N ∩ (O ∩ Φ.source)) (hxF : F' x = F x) :
      φ (x, 0) = (x, 0) :=
    (congrArg Φ.symm (hGG x hx.1 hx.2.1.1 hxF)).trans (hΦG _ hx.2.2)
  refine coefficients_eq (contDiffAt_infty.1 (hφ _ hzO) 2)
    ((hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hzN)).differentiableAt (by simp))
    ((hG'.contDiffOn.contDiffAt (hG'.isOpen.mem_nhds hzN')).differentiableAt (by simp))
    (hx.mono fun x hx => hφ0 x hx.1 hx.2.1) (hx.mono fun x hx b => ?_) ?_ ?_
  · obtain ⟨hx, hxF, hxE⟩ := hx
    refine hinj _ hx.2.2 ?_
    have h1 := hd (x, 0) hx.2.1 (0, b)
    rw [hφ0 x hx hxF] at h1
    have h2 (F : ℂ → ℝ × Y) : (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F x (0 : ℂ) :
      ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := map_zero _
    exact h1.trans (((hN' x hx.2.1.1).2 0 b).trans ((congrArg₂ (· + ·) ((h2 F').trans (h2 F).symm)
      (by rw [hxF, hxE])).trans ((hN x hx.1).2 0 b).symm))
  · filter_upwards [hO.mem_nhds hzO, (hφ _ hzO).continuousAt.eventually
      (hφz.symm ▸ hG.isOpen.mem_nhds hzN)] with x hx hxN a
    refine hinj _ (hφG x hx).1 ?_
    have h1 := hG'.leftMul_apply x hx.1 a
    rw [← hd x hx, ← hd x hx, ← (hφG x hx).2] at h1
    exact h1.symm.trans (hG.leftMul_apply (φ x) hxN _)
  · obtain ⟨a, ha⟩ := hv
    have h1 (a : ℂ) : (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) (a, (0 : ℂ)) :
        ℝ × EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a := by
      refine ((hN z hzN).2 a 0).trans ((congrArg _ ?_).trans (add_zero _))
      have h3 := tangentVector_smul_add_smul (e := e) (F z) 0 0 0 0
      simp only [zero_smul, zero_add] at h3
      rw [map_zero]
      exact h3
    have h2 := hG.leftMul_apply (z, 0) hzN (1, 0)
    rw [(hN z hzN).1] at h2
    refine congrArg Prod.snd (hinj _ hzΦ (h2.symm.trans (((congrArg _ (h1 1)).trans ha).trans
      (h1 a).symm)))

end SeibergWitten.VortexSurface
