/-
An isotopy of curves off the punctures extends to the closed surface.
-/
import Canon.Lemmas.Knot.IsotopyFlow
import Canon.Lemmas.Knot.IsotopyVelocityField
import Canon.Lemmas.Surface.SmoothMulticurve
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Isotopy extension fixing the punctures

A smooth family of links of a closed manifold which stays in an open set for the times of `[0, 1]`
is followed by a smooth family of diffeomorphisms which fixes the other points.  So an isotopy of
an open surface that moves finitely many closed curves gives, when the surface lies in a closed
one, an isotopy of the closed surface that fixes the punctures and moves the curves alike.

## Main statements

* `Skein.RogerYang.ArcDetermined.exists_diffeomorph_family_of_links`: isotopy extension.
* `Skein.RogerYang.ArcDetermined.exists_ambient_of_smoothIsotopic`: the extension to the closed
  surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace Skein.RogerYang.ArcDetermined

open IsotopyFlow

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {n : ℕ}

/-- **Smooth isotopy extension.**  A smooth family of links in an open set of a closed manifold is
followed by a smooth family of diffeomorphisms which fixes the other points. -/
theorem exists_diffeomorph_family_of_links (F : ℝ → Knot.Link I M n)
    (hF : Knot.Link.IsSmoothFamily F) {U : Set M} (hU : IsOpen U)
    (hFU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, F u i t ∈ U) :
    ∃ h : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => h p.1 p.2) ∧
      (∀ x, h 0 x = x) ∧ (∀ t, ∀ x ∉ U, h t x = x) ∧ ∀ i t, h 1 (F 0 i t) = F 1 i t := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set G : ℝ → Knot.Link I M n := fun u => F (Real.smoothTransition u) with hG
  have hGs : Knot.Link.IsSmoothFamily G :=
    Knot.Link.IsSmoothFamily.comp hF Real.smoothTransition.contDiff
  obtain ⟨s, hs, hs1, hs2, hs3⟩ := IsotopyExtension.exists_velocity_section hGs hU
    fun u i t => hFU _ (hσ u) i t
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_contDiff_cutoff
  let W : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) y := fun y => χ y.1 • s y
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun y => (⟨y, W y⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    ContMDiff.smul_section (hχ.contMDiff.comp contMDiff_fst) hs
  obtain ⟨Θ, hΘ, hΘ0, hΘint, hΘadd, -, -, hΘuniq⟩ :=
    Manifold.exists_contMDiff_flow hW (K := Icc (-2 : ℝ) 3 ×ˢ (univ : Set M))
      (isCompact_Icc.prod isCompact_univ)
      (fun y _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod I))
      (fun y hy => by
        change χ y.1 • s y = 0
        rw [hχ0 _ fun h => hy ⟨h, mem_univ _⟩, zero_smul])
  -- the time moves at unit speed
  have hfst : ∀ (y : ℝ × M) (t : ℝ), y.1 ∈ Ioo (-1 : ℝ) 2 → y.1 + t ∈ Ioo (-1 : ℝ) 2 →
      (Θ t y).1 = y.1 + t := by
    intro y t hy ht
    have hg : ∀ t, HasDerivAt (fun t => (Θ t y).1) (χ (Θ t y).1) t := fun t => by
      refine (hasDerivAt_fst_of_isMIntegralCurve (hΘint y) t).congr_deriv ?_
      show χ (Θ t y).1 * (show ℝ × E from s (Θ t y)).1 = χ (Θ t y).1
      rw [hs1, mul_one]
    have := eq_add_of_hasDerivAt_cutoff hχ hχ1 hχ0 hg (t := t) (by simpa [hΘ0] using hy)
      (by simpa [hΘ0] using ht)
    simpa [hΘ0] using this
  have hsmall : ∀ u : ℝ, Real.smoothTransition u ∈ Ioo (-1 : ℝ) 2 := fun u =>
    ⟨by linarith [(hσ u).1], by linarith [(hσ u).2]⟩
  -- a curve tangent to the field is an orbit
  have horbit : ∀ γ : ℝ → M,
      (∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u => (u, γ u)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (s (u, γ u)))) →
      ∀ u ∈ Ioo (-1 : ℝ) 2, Θ u (0, γ 0) = (u, γ u) := by
    intro γ hγ u hu
    have hint : IsMIntegralCurveOn (fun u => (u, γ u)) W (Ioo (-1 : ℝ) 2) := by
      intro u hu
      have := (hγ u).hasMFDerivWithinAt (s := Ioo (-1 : ℝ) 2)
      have he : W (u, γ u) = s (u, γ u) := by
        show χ u • s (u, γ u) = _
        rw [hχ1 u ⟨hu.1.le, hu.2.le⟩, one_smul]
      rwa [← he] at this
    exact (hΘuniq _ (-1) 2 (by norm_num) hint u hu).symm
  let h : ℝ → M ≃ₘ⟮I, I⟯ M := fun u =>
    { toFun := fun x => (Θ (Real.smoothTransition u) (0, x)).2
      invFun := fun x => (Θ (-Real.smoothTransition u) (Real.smoothTransition u, x)).2
      left_inv := fun x => by
        have e : Θ (Real.smoothTransition u) (0, x) =
            (Real.smoothTransition u, (Θ (Real.smoothTransition u) (0, x)).2) := Prod.ext
          (by simpa using hfst (0, x) _ (by norm_num) (by simpa using hsmall u)) rfl
        dsimp only
        rw [← e, ← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun x => by
        have e : Θ (-Real.smoothTransition u) (Real.smoothTransition u, x) =
            ((0 : ℝ), (Θ (-Real.smoothTransition u) (Real.smoothTransition u, x)).2) := Prod.ext
          (by
            simpa using hfst (Real.smoothTransition u, x) (-Real.smoothTransition u) (hsmall u)
              (by simp)) rfl
        dsimp only
        rw [← e, ← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := contMDiff_snd.comp (hΘ.comp
        (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)))
      contMDiff_invFun := contMDiff_snd.comp (hΘ.comp
        (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))) }
  refine ⟨h, contMDiff_snd.comp (hΘ.comp
    ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_const.prodMk contMDiff_snd))), fun x => ?_, fun u x hx => ?_, fun i t => ?_⟩
  · show (Θ (Real.smoothTransition 0) (0, x)).2 = x
    rw [Real.smoothTransition.zero, hΘ0]
  · show (Θ (Real.smoothTransition u) (0, x)).2 = x
    refine congrArg Prod.snd (horbit (fun _ => x) (fun v => ?_) _ (hsmall u))
    have e : (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (s (v, x) : ℝ × E) :=
      id_prod_eq_smulRight (E := E) (hs1 _) (hs3 v x hx)
    exact e ▸ (hasMFDerivAt_id v).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x v)
  · show (Θ (Real.smoothTransition 1) (0, F 0 i t)).2 = F 1 i t
    have h1 := horbit (fun u => G u i t) (fun u => ?_) 1 (by norm_num)
    · simp only [hG, Real.smoothTransition.zero, Real.smoothTransition.one] at h1
      rw [Real.smoothTransition.one, h1]
    · have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u' => G u' i t) u :=
        ((hGs i).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
      have e : (ContinuousLinearMap.id ℝ ℝ).prod
          (mfderiv 𝓘(ℝ, ℝ) I (fun u' => G u' i t) u : ℝ →L[ℝ] E) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (s (u, G u i t) : ℝ × E) :=
        id_prod_eq_smulRight (E := E) (hs1 _) (hs2 u i t)
      exact e ▸ (hasMFDerivAt_id u).prodMk hd.hasMFDerivAt

end Extension

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [CompactSpace Sbar]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **An isotopy of the open surface extends to the closed one.**  If an isotopy of the surface
`F`, smoothly embedded as an open subset of the closed surface, carries finitely many disjoint
smooth simple closed curves onto `C'`, then an isotopy of the closed surface which fixes the
other points does the same. -/
theorem exists_ambient_of_smoothIsotopic {ι₀ : F → Sbar} (hι : IsOpenEmbedding ι₀)
    (hs : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι₀) (hd : ∀ y, Injective (mfderiv (𝓡∂ 2) (𝓡 2) ι₀ y))
    {N : ℕ} {C : Fin N → Set F} (hC : ∀ i, Surface.IsSmoothSimpleClosedCurve (C i))
    (hdis : Pairwise (Disjoint on C)) {C' : Set F}
    (hiso : Surface.SmoothIsotopic (⋃ i, C i) C') :
    ∃ h : ℝ → Sbar ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sbar,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × Sbar => h p.1 p.2) ∧
      (∀ x, h 0 x = x) ∧ (∀ t, ∀ x ∉ range ι₀, h t x = x) ∧
      h 1 '' (ι₀ '' ⋃ i, C i) = ι₀ '' C' := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := hiso
  choose γ hγs hγp hγd hγi _ hγr using hC
  set D : ℝ → F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F := fun u => SurfaceDiagram.timeDiffeo Φ hΦ u with hD
  have h2π : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hscale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t / (2 * Real.pi) :=
    (contDiff_id.div_const _).contMDiff
  let L : ℝ → Knot.Link (𝓡 2) Sbar N := fun u =>
    { toFun := fun i t => ι₀ (D u (γ i (t / (2 * Real.pi))))
      contMDiff' := fun i => hs.comp ((D u).contMDiff.comp ((hγs i).comp hscale))
      periodic' := fun i t => by
        show ι₀ (D u (γ i ((t + 2 * Real.pi) / (2 * Real.pi)))) = _
        rw [add_div, div_self h2π, hγp]
      mfderiv_ne_zero' := fun i t => by
        have e1 : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t / (2 * Real.pi)) t) := by
          rw [mfderiv_eq_fderiv]
          refine (injective_iff_map_eq_zero (fderiv ℝ (fun t : ℝ => t / (2 * Real.pi)) t)).2
            fun (v : ℝ) hv => ?_
          rw [fderiv_eq_smul_deriv] at hv
          simpa [h2π] using hv
        have hg1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => D u (γ i s)) (t / (2 * Real.pi)) :=
          ((D u).contMDiff.comp (hγs i)).mdifferentiableAt (by simp)
        have e2 : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => D u (γ i s))
            (t / (2 * Real.pi))) := by
          rw [show (fun s => D u (γ i s)) = D u ∘ γ i from rfl,
            mfderiv_comp _ ((D u).mdifferentiable (by simp) _)
              ((hγs i).mdifferentiableAt (by simp))]
          exact (((D u).mfderivToContinuousLinearEquiv (by simp) _).injective).comp (hγd i _)
        have e3 : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
            (fun t => ι₀ (D u (γ i (t / (2 * Real.pi))))) t) := by
          rw [show (fun t => ι₀ (D u (γ i (t / (2 * Real.pi))))) =
              ι₀ ∘ (fun s => D u (γ i s)) ∘ fun t : ℝ => t / (2 * Real.pi) from rfl,
            mfderiv_comp t (hs.mdifferentiableAt (by simp))
              (hg1.comp t (hscale.mdifferentiableAt (by simp))),
            mfderiv_comp t hg1 (hscale.mdifferentiableAt (by simp))]
          exact (hd _).comp (e2.comp e1)
        intro h0
        exact one_ne_zero (α := ℝ) (e3 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h0]; rfl))
      injective' := fun i j a b e => by
        have e' : γ i (a / (2 * Real.pi)) = γ j (b / (2 * Real.pi)) :=
          (D u).injective (hι.injective e)
        by_cases hij : i = j
        · subst hij
          obtain ⟨k, hk⟩ := hγi i _ _ e'
          refine ⟨rfl, -k, ?_⟩
          field_simp at hk
          push_cast
          linarith
        · have hdd : Disjoint (range (γ i)) (range (γ j)) := by
            rw [hγr i, hγr j]
            exact hdis hij
          exact absurd ⟨_, e'.symm⟩ (disjoint_left.1 hdd (mem_range_self (a / (2 * Real.pi)))) }
  have hL : Knot.Link.IsSmoothFamily L := fun i => hs.comp (contMDiff_snd.comp
    (Φ.contMDiff.comp (contMDiff_fst.prodMk ((hγs i).comp (hscale.comp contMDiff_snd)))))
  obtain ⟨h, hh, h0, hfix, h1⟩ := exists_diffeomorph_family_of_links L hL hι.isOpen_range
    fun _ _ _ _ => mem_range_self _
  refine ⟨h, hh, h0, hfix, ?_⟩
  have hD0 : ∀ y, D 0 y = y := fun y => by simp [hD, hΦ0 y]
  have key : ∀ i s, h 1 (ι₀ (γ i s)) = ι₀ (D 1 (γ i s)) := fun i s => by
    have := h1 i (s * (2 * Real.pi))
    simpa [L, hD0, mul_div_cancel_right₀ _ h2π] using this
  rw [← hΦ1]
  simp only [image_iUnion, ← hγr, ← range_comp]
  exact iUnion_congr fun i => congrArg range (funext fun s => key i s)

end Skein.RogerYang.ArcDetermined
