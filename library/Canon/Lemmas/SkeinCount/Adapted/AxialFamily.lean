/-
Changes of adapted coordinates by diffeomorphisms of the real space.
-/
import Canon.Geometry.SkeinCount.Crossing
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SkeinCount.Adapted.Family

/-!
# Changes of adapted coordinates

A diffeomorphism of `ℝ³` which preserves the orientation and the direction of the third axis, acting
on the real parts alone, carries adapted coordinates to adapted coordinates.

## Main definitions

* `SkeinsOnBranes.IsAxialFamily`: smooth families of such diffeomorphisms between open sets.
* `SkeinsOnBranes.onRealPart`: the action on `ℂ³`.

## Main results

* `SkeinsOnBranes.IsAxialFamily.isAdaptedChart`, `SkeinsOnBranes.IsAxialFamily.isMovingChart`: the
  new coordinates are adapted, and move continuously with their first derivatives.
-/

open Set Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The maps `ψ t` from the open sets `V t` of `ℝ³` onto the sets `W t` are an **axial family**:
they are diffeomorphisms, smooth in `t` and the point together, which preserve the orientation and
the direction of the third axis. -/
structure IsAxialFamily (T : Set ℝ) (V W : ℝ → Set (Fin 3 → ℝ)) (ψ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) :
    Prop where
  isOpen : IsOpen {q : ℝ × (Fin 3 → ℝ) | q.1 ∈ T ∧ q.2 ∈ V q.1}
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => ψ q.1 q.2) {q | q.1 ∈ T ∧ q.2 ∈ V q.1}
  bijOn : ∀ t ∈ T, BijOn (ψ t) (V t) (W t)
  det_pos : ∀ t ∈ T, ∀ v ∈ V t, 0 < (fderiv ℝ (ψ t) v).det
  axial : ∀ t ∈ T, ∀ v ∈ V t, ∃ r : ℝ, fderiv ℝ (ψ t) v (Pi.single 2 1) = Pi.single 2 r

/-- The action of a map of `ℝ³` on the real parts. -/
def onRealPart (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  realIncl (ψ (realCoord z)) + (z - realIncl (realCoord z))

theorem onRealPart_re (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ) (z : Fin 3 → ℂ) (i : Fin 3) :
    (onRealPart ψ z i).re = ψ (realCoord z) i := by
  simp [onRealPart, realIncl, realCoord]

theorem onRealPart_im (ψ : (Fin 3 → ℝ) → Fin 3 → ℝ) (z : Fin 3 → ℂ) (i : Fin 3) :
    (onRealPart ψ z i).im = (z i).im := by
  simp [onRealPart, realIncl]

/-- The space `ℂ³` as the product of the real and the imaginary parts. -/
def partsEquiv : (Fin 3 → ℂ) ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) where
  toFun z := (fun i => (z i).re, fun i => (z i).im)
  map_add' _ _ := rfl
  map_smul' r z := by ext i <;> simp
  invFun p i := ⟨p.1 i, p.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The derivative of the action of a map with the derivative `D`. -/
def derivOnRealPart (D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  realIncl ∘L D ∘L realCoord + (ContinuousLinearMap.id ℝ (Fin 3 → ℂ) - realIncl ∘L realCoord)

theorem hasFDerivAt_onRealPart {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    {z : Fin 3 → ℂ} (h : HasFDerivAt ψ D (realCoord z)) :
    HasFDerivAt (onRealPart ψ) (derivOnRealPart D) z :=
  (realIncl.hasFDerivAt.comp z (h.comp z realCoord.hasFDerivAt)).add
    ((hasFDerivAt_id z).sub (realIncl ∘L realCoord).hasFDerivAt)

theorem contDiffAt_onRealPart {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {z : Fin 3 → ℂ}
    (h : ContDiffAt ℝ ∞ ψ (realCoord z)) : ContDiffAt ℝ ∞ (onRealPart ψ) z :=
  (realIncl.contDiff.contDiffAt.comp z (h.comp z realCoord.contDiff.contDiffAt)).add
    (contDiffAt_id.sub (realIncl ∘L realCoord).contDiff.contDiffAt)

theorem derivOnRealPart_single (D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) {r : ℝ}
    (hr : D (Pi.single 2 1) = Pi.single 2 r) (a : ℝ) :
    derivOnRealPart D (Pi.single 2 (a : ℂ)) = Pi.single 2 ((r * a : ℝ) : ℂ) := by
  have h1 : realIncl (Pi.single 2 a) = Pi.single 2 (a : ℂ) := by
    funext i
    fin_cases i <;> simp [realIncl]
  have h2 : D (Pi.single 2 a) = Pi.single 2 (r * a) := by
    rw [show (Pi.single 2 a : Fin 3 → ℝ) = a • Pi.single 2 1 by simp [← Pi.single_smul], map_smul,
      hr, ← Pi.single_smul, smul_eq_mul, mul_comm]
  rw [← h1, derivOnRealPart]
  simp only [add_apply, ContinuousLinearMap.comp_apply, realCoord_realIncl, h2, sub_apply,
    ContinuousLinearMap.id_apply, sub_self, add_zero]
  funext i
  fin_cases i <;> simp [realIncl]

/-- The action on the real parts has the determinant of the given map. -/
theorem det_derivOnRealPart (D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) :
    (derivOnRealPart D).det = D.det := by
  have h : partsEquiv.toLinearMap ∘ₗ (derivOnRealPart D).toLinearMap ∘ₗ
      partsEquiv.symm.toLinearMap = (D : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ).prodMap LinearMap.id := by
    refine LinearMap.ext fun p => Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show (realIncl (D p.1) i + (partsEquiv.symm p i - realIncl p.1 i)).re = D p.1 i
      simp [realIncl, partsEquiv]
    · show (realIncl (D p.1) i + (partsEquiv.symm p i - realIncl p.1 i)).im = p.2 i
      simp [realIncl, partsEquiv]
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj _ partsEquiv]
  refine (congrArg LinearMap.det h).trans ?_
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]

namespace IsAxialFamily

variable {T : Set ℝ} {V W Z : ℝ → Set (Fin 3 → ℝ)} {ψ φ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}

theorem isOpen_apply (h : IsAxialFamily T V W ψ) {t : ℝ} (ht : t ∈ T) : IsOpen (V t) := by
  convert h.isOpen.preimage (Continuous.prodMk_right t) using 1
  ext v
  simp [ht]

theorem contDiffAt (h : IsAxialFamily T V W ψ) {t : ℝ} (ht : t ∈ T) {v : Fin 3 → ℝ} (hv : v ∈ V t) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => ψ q.1 q.2) (t, v) :=
  h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ⟨ht, hv⟩)

theorem contDiffAt_apply (h : IsAxialFamily T V W ψ) {t : ℝ} (ht : t ∈ T) {v : Fin 3 → ℝ}
    (hv : v ∈ V t) : ContDiffAt ℝ ∞ (ψ t) v :=
  (h.contDiffAt ht hv).comp v (contDiffAt_const.prodMk contDiffAt_id)

/-- Axial families can be composed. -/
theorem comp (h : IsAxialFamily T V W ψ) (h' : IsAxialFamily T W Z φ) :
    IsAxialFamily T V Z fun t => φ t ∘ ψ t where
  isOpen := h.isOpen
  contDiffOn := h'.contDiffOn.comp (contDiffOn_fst.prodMk h.contDiffOn)
    fun q hq => ⟨hq.1, (h.bijOn q.1 hq.1).mapsTo hq.2⟩
  bijOn t ht := (h'.bijOn t ht).comp (h.bijOn t ht)
  det_pos t ht v hv := by
    have hw := (h.bijOn t ht).mapsTo hv
    rw [fderiv_comp v ((h'.contDiffAt_apply ht hw).differentiableAt (by simp))
      ((h.contDiffAt_apply ht hv).differentiableAt (by simp))]
    refine (mul_pos (h'.det_pos t ht _ hw) (h.det_pos t ht v hv)).trans_eq ?_
    exact (LinearMap.det_comp _ _).symm
  axial t ht v hv := by
    have hw := (h.bijOn t ht).mapsTo hv
    obtain ⟨r, hr⟩ := h.axial t ht v hv
    obtain ⟨r', hr'⟩ := h'.axial t ht _ hw
    refine ⟨r * r', ?_⟩
    rw [fderiv_comp v ((h'.contDiffAt_apply ht hw).differentiableAt (by simp))
      ((h.contDiffAt_apply ht hv).differentiableAt (by simp)), ContinuousLinearMap.comp_apply, hr,
      show (Pi.single 2 r : Fin 3 → ℝ) = r • Pi.single 2 1 by simp [← Pi.single_smul], map_smul,
      hr', ← Pi.single_smul, smul_eq_mul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- **An axial family carries adapted coordinates to adapted coordinates.** -/
theorem isAdaptedChart (h : IsAxialFamily T V (fun _ => univ) ψ) {t : ℝ} (ht : t ∈ T) {s : ℝ}
    {U : Set X} {Φ : X → Fin 3 → ℂ} (hΦ : B.IsAdaptedChart s U Φ) :
    B.IsAdaptedChart s (U ∩ Φ ⁻¹' (realCoord ⁻¹' V t)) (onRealPart (ψ t) ∘ Φ) := by
  have hd {z : Fin 3 → ℂ} (hz : realCoord z ∈ V t) :=
    hasFDerivAt_onRealPart ((h.contDiffAt_apply ht hz).differentiableAt (by simp)).hasFDerivAt
  have hVo := (h.isOpen_apply ht).preimage realCoord.continuous
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hΦ.isPointChart
  refine BraneFamily.IsPointChart.isAdaptedChart
    ⟨h3.continuousOn.isOpen_inter_preimage h1 hVo, ⟨mapsTo_univ _ _, ?_, ?_⟩, ?_, fun x hx => ?_,
      fun x hx => (h5 x hx.1).trans ?_, fun m hm => ?_, fun w hw => ?_, fun x hx hxL h0 h1 => ?_⟩
    fun m hm => ?_
  · intro x hx y hy hxy
    refine h2.injOn hx.1 hy.1 (funext fun i => Complex.ext ?_ ?_)
    · exact congrFun ((h.bijOn t ht).injOn hx.2 hy.2 (funext fun i =>
        (onRealPart_re _ _ _).symm.trans ((congrArg Complex.re (congrFun hxy i)).trans
          (onRealPart_re _ _ _)))) i
    · exact (onRealPart_im _ _ _).symm.trans
        ((congrArg Complex.im (congrFun hxy i)).trans (onRealPart_im _ _ _))
  · intro z _
    obtain ⟨v, hv, hvz⟩ := (h.bijOn t ht).surjOn (mem_univ (realCoord z))
    obtain ⟨x, hx, hxv⟩ := h2.surjOn (mem_univ fun i => (⟨v i, (z i).im⟩ : ℂ))
    have hxr : realCoord (Φ x) = v := by rw [hxv]; rfl
    refine ⟨x, ⟨hx, mem_preimage.2 (mem_preimage.2 (hxr.symm ▸ hv))⟩, funext fun i =>
      Complex.ext ?_ ?_⟩
    · rw [Function.comp_apply, onRealPart_re, hxr, hvz]
      rfl
    · rw [Function.comp_apply, onRealPart_im, hxv]
  · exact fun x hx => (ContMDiffAt.comp x (contDiffAt_onRealPart
      (h.contDiffAt_apply ht hx.2)).contMDiffAt
        (hΦ.isPointChart.contMDiffAt hx.1)).contMDiffWithinAt
  · refine Manifold.Orientation.PreservesAt.ofModel_comp _ (h4 x hx.1) ?_ (hd hx.2).differentiableAt
      (hΦ.isPointChart.mdifferentiableAt hx.1)
    rw [(hd hx.2).fderiv, det_derivOnRealPart]
    exact h.det_pos t ht _ hx.2
  · simp only [Function.comp_apply, onRealPart_im]
  · obtain ⟨r, hr, hrd⟩ := h6 m hm.1
    obtain ⟨r', hr'⟩ := h.axial t ht _ hm.2
    have hr0 : r' ≠ 0 := by
      rintro rfl
      have h1 := (LinearMap.equivOfDetNeZero _ (h.det_pos t ht _ hm.2).ne').injective
        (hr'.trans ((Pi.single_zero 2).trans (map_zero _).symm))
      simpa using congrFun h1 2
    have hΦm : MDifferentiableAt IM 𝓘(ℝ, Fin 3 → ℂ) (fun m => Φ (B.map s m)) m :=
      (hΦ.isPointChart.mdifferentiableAt hm.1).comp m
        ((B.contMDiff_map_time s).mdifferentiableAt (by simp))
    have hc := (HasMFDerivAt.comp m (hd hm.2).hasMFDerivAt hΦm.hasMFDerivAt).mfderiv
    exact ⟨r' * r, mul_ne_zero hr0 hr, (DFunLike.congr_fun hc _).trans
      ((congrArg (derivOnRealPart _) hrd).trans (derivOnRealPart_single _ hr' r))⟩
  · simpa only [Function.comp_apply, onRealPart_im] using h7 w hw.1
  · simp only [Function.comp_apply, onRealPart_im] at h0 h1
    exact h8 x hx.1 hxL h0 h1
  · have e : (fun m' i => ((onRealPart (ψ t) ∘ Φ) (B.map s m') i).re) =
        ψ t ∘ fun m' i => (Φ (B.map s m') i).re :=
      funext fun m' => funext fun i => onRealPart_re _ _ _
    rw [e]
    exact Manifold.Orientation.PreservesAt.ofModel_comp _ (hΦ.preservesAt_map hm.1)
      (h.det_pos t ht _ hm.2) ((h.contDiffAt_apply ht hm.2).differentiableAt (by simp))
      ((hΦ.contMDiffAt_lagrangianCoord hm.1).mdifferentiableAt (by simp))

/-- The derivatives are continuous in `t` and the point together. -/
theorem continuousOn_fderiv (h : IsAxialFamily T V W ψ) :
    ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => fderiv ℝ (ψ q.1) q.2) {q | q.1 ∈ T ∧ q.2 ∈ V q.1} := by
  refine ((h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen (by simp)).clm_comp
    (continuousOn_const (c := .inr ℝ ℝ (Fin 3 → ℝ)))).congr fun q hq => ?_
  exact (((h.contDiffAt hq.1 hq.2).differentiableAt (by simp)).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right q.1 q.2)).fderiv

/-- **An axial family carries moving charts to moving charts.** -/
theorem isMovingChart (h : IsAxialFamily T V (fun _ => univ) ψ) {C : BraneFamily σ IM M}
    {P : Type*} {time : P → ℝ} {γ : ℝ → P} {T₀ : Set ℝ} (hT : T ⊆ T₀) {U : ℝ → Set X}
    {Φ : ℝ → X → Fin 3 → ℂ} (hΦ : IsMovingChart C time γ T₀ U Φ) :
    IsMovingChart C time γ T (fun t => U t ∩ Φ t ⁻¹' (realCoord ⁻¹' V t))
      fun t => onRealPart (ψ t) ∘ Φ t := by
  obtain ⟨h1, h2, h3⟩ := hΦ
  have hc : ContinuousOn (fun q : ℝ × X => Φ q.1 q.2) {q | q.1 ∈ T₀ ∧ q.2 ∈ U q.1} :=
    continuous_fst.comp_continuousOn (h3.comp
      (f := fun q : ℝ × X => (q.1, Bundle.zeroSection E (TangentSpace 𝓘(ℝ, E)) q.2))
      (continuous_fst.prodMk ((Bundle.Trivialization.continuous_zeroSection ℝ).comp
        continuous_snd)).continuousOn fun q hq => hq)
  refine ⟨fun t ht => h.isAdaptedChart ht (h1 t (hT ht)), ?_, ?_⟩
  · convert (continuousOn_fst.prodMk
      (realCoord.continuous.comp_continuousOn hc)).isOpen_inter_preimage h2 h.isOpen using 1
    ext q
    exact ⟨fun hq => ⟨⟨hT hq.1, hq.2.1⟩, hq.1, hq.2.2⟩, fun hq => ⟨hq.2.1, hq.1.2, hq.2.2⟩⟩
  · let S : Set (ℝ × TangentBundle 𝓘(ℝ, E) X) :=
      {q | q.1 ∈ T ∧ q.2.proj ∈ U q.1 ∩ Φ q.1 ⁻¹' (realCoord ⁻¹' V q.1)}
    have h4 := h3.mono (t := S) fun q hq => ⟨hT hq.1, hq.2.1⟩
    have h5 := continuousOn_fst.prodMk (realCoord.continuous.comp_continuousOn h4.fst)
    have hm : MapsTo (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (q.1, realCoord (Φ q.1 q.2.proj))) S
        {q | q.1 ∈ T ∧ q.2 ∈ V q.1} := fun q hq => ⟨hq.1, hq.2.2⟩
    have h6 := h.contDiffOn.continuousOn.comp h5 hm
    have h7 := h.continuousOn_fderiv.comp h5 hm
    refine (((realIncl.continuous.comp_continuousOn h6).add (h4.fst.sub
      ((realIncl ∘L realCoord).continuous.comp_continuousOn h4.fst))).prodMk
        ((realIncl.continuous.comp_continuousOn (h7.clm_apply
          (realCoord.continuous.comp_continuousOn h4.snd))).add (h4.snd.sub
            ((realIncl ∘L realCoord).continuous.comp_continuousOn h4.snd)))).congr
              fun q hq => Prod.ext rfl ?_
    have h8 := HasMFDerivAt.comp q.2.proj (hasFDerivAt_onRealPart ((h.contDiffAt_apply hq.1
      hq.2.2).differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt
        ((h1 q.1 (hT hq.1)).isPointChart.mdifferentiableAt hq.2.1).hasMFDerivAt
    exact DFunLike.congr_fun h8.mfderiv q.2.2

end IsAxialFamily

end SkeinsOnBranes
