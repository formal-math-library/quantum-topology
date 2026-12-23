/-
Thickened surfaces are smoothly fibred over a copy of the surface charted over the half-plane.
-/
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# Thickened surfaces over a half-plane chart of the surface

Let `F'` be a surface without boundary, with any model, and `j` a diffeomorphism of `F'` onto a
surface `F` charted over the half-plane.  The thickened surface `F' × ℝ` is smoothly fibred over
`F` by `x ↦ j x.1`, and a system of cores in the level `F' × {0}` has regular shadows without
crossings.

## Main results

* `Skein.Fibred.isRegularOver_of_section`: cores in the image of a smooth section of a smooth
  map have regular shadows without crossings.
* `Skein.Fibred.isSmoothlyFibred_thickened`: the thickened surface is smoothly fibred over a
  half-plane copy of the surface.
* `Skein.Fibred.isRegularOver_thickened_level`: cores in the level `F' × {0}` are simple.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {p : M → F} {s : F → M}

/-- **Cores in a smooth section are simple.**  A system of cores which lies in the image of a
smooth section `s` of a smooth map `p` has regular shadows without crossings. -/
theorem isRegularOver_of_section (hp : ContMDiff I J ∞ p) (hs : ContMDiff J I ∞ s)
    (o : Manifold.Orientation I M) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hcs : ∀ i t, c i t = s (p (c i t))) :
    IsRegularOver o p c univ ∧ crossingSet p c = ∅ := by
  have hinj : ∀ i j t t', p (c i t) = p (c j t') → i = j ∧ ∃ k : ℤ, t' = t + k := by
    intro i j t t' h
    refine hc.2.2.2.1 i j t t' ?_
    rw [hcs i t, hcs j t', h]
  refine ⟨⟨fun e ψ h i t _ hsrc h0 => ?_,
    fun e ψ h i j t t' _ _ hij hne => absurd (hinj i j t t' hij) hne,
    fun i j k t t' t'' _ hij _ => Or.inl (hinj i j t t' hij)⟩, ?_⟩
  · -- the velocity of the shadow does not vanish
    have hr : c i t ∈ range ψ := h.mem_range (c i t) (hc.2.2.2.2 i t) hsrc
    obtain ⟨hΓ, -⟩ := h.deriv_chart_shadow (hc.1 i).contMDiffAt hr
    have hpc : Continuous fun t => p (c i t) := (hp.comp (hc.1 i)).continuous
    have hev : ∀ᶠ t' in 𝓝 t, p (c i t') ∈ e.source :=
      hpc.continuousAt.eventually (e.open_source.mem_nhds hsrc)
    have hevr : ∀ᶠ t' in 𝓝 t, c i t' ∈ range ψ := by
      filter_upwards [hev] with t' ht'
      exact h.mem_range (c i t') (hc.2.2.2.2 i t') ht'
    have hγeq : (fun t => e (p (c i t))) =ᶠ[𝓝 t]
        fun t => Reidemeister.shadowL (fibreInv ψ (c i t)) := by
      filter_upwards [hevr] with t' ht'
      exact h.chart_proj_fibreInv ht'
    have hγd : DifferentiableAt ℝ (fun t => e (p (c i t))) t := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hγeq
      exact Reidemeister.shadowL.differentiableAt.comp t (hΓ.differentiableAt (by simp))
    have hW : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ fun v => s (e.symm v) :=
      hs.comp (h.contMDiff_symm hp)
    have hceq : c i =ᶠ[𝓝 t] (fun v => s (e.symm v)) ∘ fun t => e (p (c i t)) := by
      filter_upwards [hev] with t' ht'
      show c i t' = s (e.symm (e (p (c i t'))))
      rw [e.left_inv ht', ← hcs i t']
    have hcomp : mfderiv 𝓘(ℝ, ℝ) I ((fun v => s (e.symm v)) ∘ fun t => e (p (c i t))) t =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun v => s (e.symm v))
          (e (p (c i t)))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c i t))) t) :=
      mfderiv_comp t (hW.mdifferentiable (by simp) _) hγd.mdifferentiableAt
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => e (p (c i t))) t
        (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [mfderiv_eq_fderiv]
      exact h0
    have h5 : mfderiv 𝓘(ℝ, ℝ) I (c i) t (1 : ℝ) = 0 := by
      rw [hceq.mfderiv_eq, hcomp]
      exact (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun v => s (e.symm v))
        (e (p (c i t)))) h4).trans (map_zero _)
    have h6 : (1 : ℝ) = 0 := hc.2.2.1 i t (h5.trans (map_zero _).symm)
    exact one_ne_zero h6
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨i, j, t, t', h1, h2, hne⟩
    exact hne (hinj i j t t' (h1.trans h2.symm))

end Section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F' : Type*}
  [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F'] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **A thickened surface is smoothly fibred over a half-plane copy of the surface.**  For a
surface `F'` without boundary and a diffeomorphism `j` of `F'` onto a surface `F` charted over
the half-plane, the map `x ↦ j x.1` from the thickened surface `F' × ℝ` to `F` is smoothly
fibred. -/
theorem isSmoothlyFibred_thickened (hE : Module.finrank ℝ E' = 2) [BoundarylessManifold J F']
    (o' : Manifold.Orientation J F') (j : F' ≃ₘ^∞⟮J, 𝓡∂ 2⟯ F) :
    IsSmoothlyFibred (thickenedOrientation o') fun x : F' × ℝ => j x.1 := by
  have hp : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun x : F' × ℝ => j x.1 :=
    j.contMDiff.comp contMDiff_fst
  have hs : ContMDiff (𝓡∂ 2) (J.prod 𝓘(ℝ, ℝ)) ∞ fun y : F => ((j.symm y, (0 : ℝ)) : F' × ℝ) :=
    j.symm.contMDiff.prodMk contMDiff_const
  refine ⟨fun x hx => ?_, fun e ψ h => ⟨?_, ?_⟩⟩
  · obtain ⟨e, ψ, h, hxe⟩ := isFibred_fst hE o' x hx
    refine ⟨j.toHomeomorph.symm.transOpenPartialHomeomorph e, ψ,
      ⟨h.target_eq, h.contMDiff, h.preserves, h.injective, h.isInteriorPoint, fun q => ?_,
        fun y hy hpy => ?_⟩, ?_⟩
    · show j (ψ q).1 = j (e.symm !₂[q 0, q 1])
      rw [← h.proj q]
    · refine h.mem_range y hy ?_
      have hy' : j.symm (j y.1) ∈ e.source := hpy
      rwa [j.symm_apply_apply] at hy'
    · show j.symm (j x.1) ∈ e.source
      rw [j.symm_apply_apply]
      exact hxe
  · have hr : ∀ y ∈ e.source, ((j.symm y, (0 : ℝ)) : F' × ℝ) ∈ range ψ := fun y hy =>
      h.mem_range (j.symm y, 0) BoundarylessManifold.isInteriorPoint (by
        show j (j.symm y) ∈ e.source
        rw [j.apply_symm_apply]
        exact hy)
    have h1 : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞
        (fun y => Reidemeister.shadowL (fibreInv ψ ((j.symm y, (0 : ℝ)) : F' × ℝ)))
        e.source := by
      intro y hy
      have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun y => fibreInv ψ ((j.symm y, (0 : ℝ)) : F' × ℝ)) y :=
        (h.contMDiffAt_fibreInv (hr y hy)).comp y hs.contMDiffAt
      exact (Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp y h2).contMDiffWithinAt
    refine h1.congr fun y hy => ?_
    rw [← h.chart_proj_fibreInv (hr y hy)]
    show e y = e (j (j.symm y))
    rw [j.apply_symm_apply]
  · exact (h.contMDiff_symm hp).contMDiffOn

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Cores in a level of a thickened surface are simple.**  A system of cores in the level
`F' × {0}` of the thickened surface has regular shadows without crossings in a half-plane copy
`F` of the surface. -/
theorem isRegularOver_thickened_level [BoundarylessManifold J F'] (o' : Manifold.Orientation J F')
    (j : F' ≃ₘ^∞⟮J, 𝓡∂ 2⟯ F) {n : ℕ} {c : Fin n → ℝ → F'}
    (hc : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) fun i s => (c i s, (0 : ℝ))) :
    IsRegularOver (thickenedOrientation o') (fun x : F' × ℝ => j x.1)
        (fun i s => (c i s, (0 : ℝ))) univ ∧
      crossingSet (fun x : F' × ℝ => j x.1) (fun i s => (c i s, (0 : ℝ))) = ∅ := by
  have hp : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun x : F' × ℝ => j x.1 :=
    j.contMDiff.comp contMDiff_fst
  have hs : ContMDiff (𝓡∂ 2) (J.prod 𝓘(ℝ, ℝ)) ∞ fun y : F => ((j.symm y, (0 : ℝ)) : F' × ℝ) :=
    j.symm.contMDiff.prodMk contMDiff_const
  refine isRegularOver_of_section hp hs (thickenedOrientation o') hc fun i t => ?_
  show ((c i t, (0 : ℝ)) : F' × ℝ) = (j.symm (j (c i t)), 0)
  rw [j.symm_apply_apply]

end Skein.Fibred
