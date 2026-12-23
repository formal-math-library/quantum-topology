import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# A band twisted along a thin band

The band `a` squeezed to half-width `h` is `a.thin h`. Near a point where the core of a band `e`
runs along a fibre of `a`, the thickened bands of `e` and of its image under twists along `a.thin h`
are read in the coordinates of `a`, where the twist is a shear.

## Main results

* `SignedBand.twist_thin_apply`, `SignedBand.map_twist_thin_band`;
* `LayerCollar.snd_eq_of_fderiv_eq`, `LayerCollar.fderiv_thickBand_twisted`.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

namespace SignedBand

/-- The band squeezed across by the factor `h`. -/
def thin (a : SignedBand F) {h : ℝ} (hh : h ≠ 0) : SignedBand F where
  band q := a.band (q.1, h * q.2)
  isAnnularBand :=
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (h • ContinuousLinearMap.snd ℝ ℝ ℝ)
    { contMDiff := a.isAnnularBand.contMDiff.comp L.contDiff.contMDiff
      periodic := fun x s => a.isAnnularBand.periodic x (h * s)
      injective_mod := fun p q e => by
        obtain ⟨h2, h1⟩ := a.isAnnularBand.injective_mod _ _ e
        exact ⟨mul_left_cancel₀ hh h2, h1⟩
      bijective_mfderiv := fun q => by
        have hL : Injective L := fun x y e => by
          simpa [L, Prod.ext_iff, hh] using e
        rw [show (fun q : ℝ × ℝ => a.band (q.1, h * q.2)) = a.band ∘ L from
          funext fun q => by simp [L],
          mfderiv_comp q (f := L) (a.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
          L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
        exact (a.isAnnularBand.bijective_mfderiv _).comp
          ⟨hL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL⟩ }
  sign := a.sign

variable (a : SignedBand F) {h : ℝ} (hh : h ≠ 0)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The core does not change when the band is squeezed. -/
theorem thin_core_range : (a.thin hh).core.range = a.core.range := by
  simp only [SimpleClosedCurve.range]
  exact congrArg range (funext fun t => show a.band (t, h * 0) = a.band (t, 0) by rw [mul_zero])

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A twist along the squeezed band is a shear in the coordinates of the band. -/
theorem twist_thin_apply (n : ℤ) (t s : ℝ) :
    Band.twist (a.thin hh).band n (a.band (t, s)) = a.band (t + n * Band.step (s / h), s) := by
  have h1 := Band.twist_apply (a.thin hh).isAnnularBand n (t, s / h)
  simpa [thin, Band.shear, mul_div_cancel₀ _ hh] using h1

omit [IsManifold (𝓡 2) ∞ F] in
/-- Two twists along the squeezed band carry a band to its image under the double twist. -/
theorem map_twist_thin_band (e : SignedBand F) (q : ℝ × ℝ) :
    ((e.map (a.thin hh).twist).map (a.thin hh).twist).band q =
      Band.twist (a.thin hh).band (2 * (a.sign : ℤ)) (e.band q) := by
  rw [two_mul, Band.twist_add (a.thin hh).isAnnularBand]
  rfl

end SignedBand

namespace LayerCollar

variable (c : LayerCollar F)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The level is kept when one thickened band is read in another. -/
theorem snd_eq_of_fderiv_eq (a e : SignedBand F) {q r v w : (ℝ × ℝ) × ℝ}
    (hqr : c.thickBand e 0 q = c.thickBand a 0 r)
    (hvw : fderiv ℝ (c.thickBand e 0) q v = fderiv ℝ (c.thickBand a 0) r w) : w.2 = v.2 := by
  have hT := c.contDiff_thickBand a 0
  have hE := c.contDiff_thickBand e 0
  have hTd := c.injective_fderiv_thickBand a 0 r
  let L := (LinearEquiv.ofBijective (fderiv ℝ (c.thickBand a 0) r).toLinearMap ⟨hTd,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      hTd⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (c.thickBand a 0)
      (L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) r :=
    (hT.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v <;> rfl)
  set P := he.toOpenPartialHomeomorph (c.thickBand a 0)
  have hz : (fun x => (P.symm (c.thickBand e 0 x)).2) =ᶠ[𝓝 q] fun x => x.2 := by
    filter_upwards [hE.continuous.continuousAt.preimage_mem_nhds (P.open_target.mem_nhds
      (hqr ▸ P.map_source he.mem_toOpenPartialHomeomorph_source))] with x hx
    have := Prod.ext_iff.1 (c.injective (P.right_inv hx :))
    simpa using this.2
  have h1 : HasFDerivAt P.symm (L.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ)
      (c.thickBand e 0 q) := hqr ▸ he.to_localInverse.hasFDerivAt
  have h2 := hasFDerivAt_snd.comp q (h1.comp q (hE.differentiable (by simp) q).hasFDerivAt)
  have h3 := DFunLike.congr_fun
    (h2.unique (hasFDerivAt_snd.congr_of_eventuallyEq hz)) v
  simpa [hvw, show L.symm (fderiv ℝ (c.thickBand a 0) r w) = w from L.symm_apply_apply w] using h3

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Where the core of `e` runs along a fibre of `a`, the differential of the twisted thickened band
is that of `a` after a shear. -/
theorem fderiv_thickBand_twisted (a e X : SignedBand F) {h : ℝ} (hh : h ≠ 0) (n : ℤ)
    (hX : ∀ q, X.band q = Band.twist (a.thin hh).band n (e.band q)) {u g : ℝ}
    (hu : e.band (u, 0) = a.band (0, g)) {v w : (ℝ × ℝ) × ℝ}
    (hvw : fderiv ℝ (c.thickBand e 0) ((u, 0), 0) v =
      fderiv ℝ (c.thickBand a 0) ((0, g), 0) w) :
    fderiv ℝ (c.thickBand X 0) ((u, 0), 0) v =
      fderiv ℝ (c.thickBand a 0) ((n * Band.step (g / h), g), 0)
        ((w.1.1 + n * (deriv Band.step (g / h) / h) * w.1.2, w.1.2), w.2) := by
  have hT := c.contDiff_thickBand a 0
  have hE := c.contDiff_thickBand e 0
  have hqr : c.thickBand e 0 ((u, 0), 0) = c.thickBand a 0 ((0, g), 0) := by simp [thickBand, hu]
  have hTd := c.injective_fderiv_thickBand a 0 ((0, g), 0)
  let L := (LinearEquiv.ofBijective (fderiv ℝ (c.thickBand a 0) ((0, g), 0)).toLinearMap ⟨hTd,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      hTd⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (c.thickBand a 0)
      (L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) ((0, g), 0) :=
    (hT.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v <;> rfl)
  set P := he.toOpenPartialHomeomorph (c.thickBand a 0)
  set S : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun x => ((x.1.1 + n * Band.step (x.1.2 / h), x.1.2), x.2)
  have hS : HasFDerivAt S
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
          ((n : ℝ) * (deriv Band.step (g / h) / h)) •
            (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) |>.prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) ((0, g), 0) := by
    have h12 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.1.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
        (((0, g), 0) : (ℝ × ℝ) × ℝ) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
    have h11 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.1.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
        (((0, g), 0) : (ℝ × ℝ) × ℝ) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt
    have hd : HasDerivAt (fun s => (n : ℝ) * Band.step (s / h))
        ((n : ℝ) * (deriv Band.step (g / h) / h)) g := by
      have := (((Band.contDiff_step.differentiable (by simp) (g / h)).hasDerivAt.comp g
        ((hasDerivAt_id g).div_const h))).const_mul (n : ℝ)
      simpa [comp_def, div_eq_mul_inv] using this
    exact ((h11.add (hd.comp_hasFDerivAt (((0, g), 0) : (ℝ × ℝ) × ℝ) h12)).prodMk h12).prodMk
      hasFDerivAt_snd
  have hsrc := he.mem_toOpenPartialHomeomorph_source
  have hP0 : P.symm (c.thickBand e 0 ((u, 0), 0)) = ((0, g), 0) := hqr ▸ P.left_inv hsrc
  have heq : c.thickBand X 0 =ᶠ[𝓝 ((u, 0), 0)]
      fun x => c.thickBand a 0 (S (P.symm (c.thickBand e 0 x))) := by
    filter_upwards [hE.continuous.continuousAt.preimage_mem_nhds (P.open_target.mem_nhds
      (hqr ▸ P.map_source hsrc))] with x hx
    have hxx : c.thickBand a 0 (P.symm (c.thickBand e 0 x)) = c.thickBand e 0 x := P.right_inv hx
    set ξ := P.symm (c.thickBand e 0 x)
    obtain ⟨hb, hz⟩ := Prod.ext_iff.1 (c.injective hxx)
    simp only at hb hz
    show c.toFun (X.band x.1, 0 + x.2) =
      c.toFun (a.band (ξ.1.1 + n * Band.step (ξ.1.2 / h), ξ.1.2), 0 + ξ.2)
    rw [hX, ← hb, ← hz, ← Prod.mk.eta (p := ξ.1), SignedBand.twist_thin_apply]
  have h1 : HasFDerivAt P.symm (L.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ)
      (c.thickBand e 0 ((u, 0), 0)) := hqr ▸ he.to_localInverse.hasFDerivAt
  have h2 := h1.comp (((u, 0), 0) : (ℝ × ℝ) × ℝ) (hE.differentiable (by simp) _).hasFDerivAt
  have h3 := (hT.differentiable (by simp) _).hasFDerivAt.comp (((u, 0), 0) : (ℝ × ℝ) × ℝ)
    (HasFDerivAt.comp (((u, 0), 0) : (ℝ × ℝ) × ℝ) (g := S) (hP0.symm ▸ hS) h2)
  rw [heq.fderiv_eq, show fderiv ℝ (fun x => c.thickBand a 0 (S (P.symm (c.thickBand e 0 x)))) _ = _
    from h3.fderiv]
  simp [hvw, hP0, S, show L.symm (fderiv ℝ (c.thickBand a 0) ((0, g), 0) w) = w from
    L.symm_apply_apply w]

end LayerCollar

end Canon
