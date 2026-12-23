/-
The variation of a family of holomorphic forms along a motion.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.VariationLocal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv

/-!
# The variation of holomorphic forms along a motion

A smooth family of forms `Ω τ`, holomorphic for the curves of the times near `t`, has along a
field `V` the variation `∂_t Ω + d (Ω(V))`.  In a holomorphic coordinate of time `t` it is
`h dw + d (f v)`, with `h` holomorphic, `f` the coefficient of `Ω t` and `v` the speed of the
coordinate family along `V`.

## Main definitions and results

* `FarTopology.ConformalBlocks.IsSmoothFormFamilyAt`: smoothness of a family of forms at a time.
* `FarTopology.ConformalBlocks.formVariation`: the variation along a field.
* `FarTopology.ConformalBlocks.exists_formVariation_coefficient`: its coefficient.
-/

open Set Filter StableMappingClass.Moduli BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

section Definitions

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The family `Ω` of one-forms is smooth near `(t, x)`: in the chart at `x` it depends smoothly on
time and point near there. -/
def IsSmoothFormFamilyNear (Ω : ℝ → CovectorField X) (t : ℝ) (x : X) : Prop :=
  ∃ U ∈ 𝓝 (t, extChartAt (𝓡 2) x x),
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (Ω p.1 ((extChartAt (𝓡 2) x).symm p.2)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (extChartAt (𝓡 2) x).symm p.2)) U

/-- The family `Ω` of one-forms is smooth at the time `t`: in each chart it depends smoothly on
time and point near that time. -/
def IsSmoothFormFamilyAt (Ω : ℝ → CovectorField X) (t : ℝ) : Prop :=
  ∀ x, IsSmoothFormFamilyNear Ω t x

/-- The variation of a family of forms along a field: the derivative in time plus the differential
of its value on the field. -/
def formVariation (Ω : ℝ → CovectorField X) (t : ℝ) (V : ∀ y : X, TangentSpace (𝓡 2) y) :
    CovectorField X := fun y =>
  deriv (fun τ => (Ω τ y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) t +
    coordinateDifferential (fun y' => Ω t y' (V y')) y

end Definitions

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The differential of the inverse of a coordinate inverts that of the coordinate. -/
theorem mfderiv_symm_coordinateDifferential {e : OpenPartialHomeomorph S.carrier ℂ}
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hb : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y)) {w : ℂ}
    (hw : w ∈ e.target) :
    (∀ a, coordinateDifferential e (e.symm w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w a) = a) ∧
      ∀ u, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w (coordinateDifferential e (e.symm w) u) = u := by
  have hy := e.map_target hw
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e (e.symm w) :=
    (he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) e.symm w :=
    ((contMDiffOn_symm_of_bijective he hb).contMDiffAt
      (e.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
  have h1 : ∀ a, coordinateDifferential e (e.symm w) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w a) = a := by
    intro a
    have h := mfderiv_comp_apply (x := w) (g := e) (f := e.symm) hd hd' a
    have hev : ((e : S.carrier → ℂ) ∘ e.symm) =ᶠ[𝓝 w] id := by
      filter_upwards [e.open_target.mem_nhds hw] with x hx using e.right_inv hx
    rw [hev.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  exact ⟨h1, fun u => (hb _ hy).1 (h1 _)⟩

/-- A function on the surface read in a coordinate has as differential its differential after that
of the inverse coordinate. -/
theorem coordinateDifferential_eq_fderiv {e : OpenPartialHomeomorph S.carrier ℂ}
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {y : S.carrier} (hy : y ∈ e.source)
    {g : S.carrier → ℂ} {G : ℂ → ℂ} (hG : DifferentiableAt ℝ G (e y))
    (hgG : ∀ᶠ x in 𝓝 y, g x = G (e x)) (u : TangentSpace (𝓡 2) y) :
    coordinateDifferential g y u = fderiv ℝ G (e y) (coordinateDifferential e y u) := by
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e y :=
    (he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  unfold coordinateDifferential
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := g) (f := G ∘ e) hgG]
  refine (mfderiv_comp_apply y hG.mdifferentiableAt hd u).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- A smooth family of forms is smooth in every coordinate. -/
theorem IsSmoothFormFamilyNear.contDiffOn_coordinate {Ω : ℝ → CovectorField S.carrier} {t : ℝ}
    {e : OpenPartialHomeomorph S.carrier ℂ} {w₀ : ℂ}
    (hΩ : IsSmoothFormFamilyNear Ω t (e.symm w₀))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hb : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y))
    (hw₀ : w₀ ∈ e.target) :
    ∃ O : Set (ℝ × ℂ), IsOpen O ∧ (t, w₀) ∈ O ∧ (∀ p ∈ O, p.2 ∈ e.target) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ =>
        (Ω p.1 (e.symm p.2)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm p.2)) O := by
  set x := e.symm w₀
  set φ := extChartAt (𝓡 2) x
  obtain ⟨U, hU, hA⟩ := hΩ
  obtain ⟨U', hU'U, hU'o, hU'c⟩ := mem_nhds_iff.1 hU
  have hsym := contMDiffOn_symm_of_bijective he hb
  set T := e.target ∩ e.symm ⁻¹' φ.source
  have hTo : IsOpen T := by
    simpa [T, φ, extChartAt_source] using
      e.isOpen_inter_preimage_symm (chartAt (EuclideanSpace ℝ (Fin 2)) x).open_source
  set g : ℂ → EuclideanSpace ℝ (Fin 2) := φ ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g T := contMDiffOn_iff_contDiffOn.1
    (((contMDiffOn_extChartAt (x := x)).mono (by simp [φ])).comp (hsym.mono inter_subset_left)
      fun w hw => hw.2)
  set O := (univ ×ˢ T) ∩ (fun p : ℝ × ℂ => (p.1, g p.2)) ⁻¹' U'
  have hO : IsOpen O := (continuousOn_fst.prodMk (hg.continuousOn.comp continuousOn_snd
    fun p hp => hp.2)).isOpen_inter_preimage (isOpen_univ.prod hTo) hU'o
  refine ⟨O, hO, ⟨⟨trivial, hw₀, mem_extChartAt_source x⟩, hU'c⟩, fun p hp => hp.1.2.1, ?_⟩
  have hdg : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => fderiv ℝ g p.2) O :=
    (hg.fderiv_of_isOpen hTo (by simp)).comp contDiffOn_snd fun p hp => hp.1.2
  refine (((hA.mono hU'U).comp (contDiffOn_fst.prodMk (hg.comp contDiffOn_snd fun p hp => hp.1.2))
    fun p hp => hp.2).clm_comp hdg).congr fun p hp => ?_
  obtain ⟨⟨-, hw, hwφ⟩, -⟩ := hp
  have hgt : g p.2 ∈ φ.target := φ.map_source hwφ
  have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (g p.2) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hgt)).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g p.2 :=
    ((hg.differentiableOn (by simp)).differentiableAt (hTo.mem_nhds ⟨hw, hwφ⟩)).mdifferentiableAt
  have hev : (e.symm : ℂ → S.carrier) =ᶠ[𝓝 p.2] φ.symm ∘ g := by
    filter_upwards [hTo.mem_nhds ⟨hw, hwφ⟩] with w hw' using (φ.left_inv hw'.2).symm
  refine ContinuousLinearMap.ext fun a => ?_
  show Ω p.1 (e.symm p.2) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm p.2 a) =
    Ω p.1 (φ.symm (g p.2))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) φ.symm (g p.2) (fderiv ℝ g p.2 a))
  rw [show φ.symm (g p.2) = e.symm p.2 from φ.left_inv hwφ, hev.mfderiv_eq]
  refine congrArg (Ω p.1 (e.symm p.2)) ?_
  refine (mfderiv_comp_apply _ hd1 hd2 a).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

variable {T : MarkedSurface} {m : ℕ}

/-- The family `Ω` of forms is holomorphic for the curves `c` near `(t, x)`: it is smooth there
and, at the times near `t`, holomorphic on one open set about `x`. -/
def IsHolomorphicFamilyNear (c : ℝ → PointedCurve T m) (Ω : ℝ → CovectorField T.surface.carrier)
    (t : ℝ) (x : T.surface.carrier) : Prop :=
  IsSmoothFormFamilyNear Ω t x ∧ ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ᶠ τ in 𝓝 t,
    letI := (c τ).complexStructure.chartedSpace
    IsHolomorphicFormOn (Ω τ) O

/-- A smooth family of everywhere holomorphic forms is holomorphic near every point. -/
theorem IsSmoothFormFamilyAt.isHolomorphicFamilyNear {c : ℝ → PointedCurve T m} {t : ℝ}
    {Ω : ℝ → CovectorField T.surface.carrier} (hΩ : IsSmoothFormFamilyAt Ω t)
    (hhol : ∀ᶠ τ in 𝓝 t,
      letI := (c τ).complexStructure.chartedSpace
      Ω τ ∈ holomorphicForms T.surface.carrier) (x : T.surface.carrier) :
    IsHolomorphicFamilyNear c Ω t x :=
  ⟨hΩ x, univ, isOpen_univ, mem_univ x, hhol⟩

/-- **The coefficient of the variation in a coordinate of time `t`.** -/
theorem exists_formVariation_coefficient {c : ℝ → PointedCurve T m} {t : ℝ}
    {Ω : ℝ → CovectorField T.surface.carrier} {x : T.surface.carrier}
    (hΩ : IsHolomorphicFamilyNear c Ω t x)
    {z : ℝ → T.surface.carrier → ℂ}
    (hz : PointedCurve.IsCoordinateFamilyAt c z t x)
    {e : OpenPartialHomeomorph T.surface.carrier ℂ}
    (hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (c t).complexStructure.Curve)
    (hes : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) (hx : x ∈ e.source) :
    ∃ (W : Set ℂ) (h f : ℂ → ℂ), IsOpen W ∧ e x ∈ W ∧ W ⊆ e.target ∧
      DifferentiableOn ℂ h W ∧ DifferentiableOn ℂ f W ∧
      (∀ w ∈ W, ∀ u, Ω t (e.symm w) u = f w * coordinateDifferential (z t) (e.symm w) u) ∧
      ∀ (V : ∀ y : T.surface.carrier, TangentSpace (𝓡 2) y) (v : ℂ → ℂ), ∀ w ∈ W,
        DifferentiableAt ℂ v w →
        (v =ᶠ[𝓝 w] fun s => PointedCurve.flowSpeed z t V (e.symm s)) →
        MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => Ω t y (V y)) (e.symm w) ∧
          ∀ u, formVariation Ω t V (e.symm w) u =
            (h w + deriv (fun s => f s * v s) w) * coordinateDifferential e (e.symm w) u := by
  have hb : ∀ y ∈ e.source, Function.Bijective (coordinateDifferential e y) := fun y hy =>
    bijective_coordinateDifferential_of_preservesAt
      ((c t).complexStructure.preservesAt_of_mem_maximalAtlas hem hy
        ((hes.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)))
  have hw₀ : e x ∈ e.target := e.map_source hx
  obtain ⟨U, hU, hzs, hzhol, hzb⟩ := hz
  obtain ⟨U', hU'U, hU'o, hU'c⟩ := mem_nhds_iff.1 hU
  obtain ⟨hsmooth, V₀, hV₀, hxV₀, hhol⟩ := hΩ
  obtain ⟨I, hI, hIo, hIt⟩ := eventually_nhds_iff.1 hhol
  rw [← e.left_inv hx] at hsmooth
  obtain ⟨O₁', hO₁o', hO₁m', hO₁t', hA'⟩ := hsmooth.contDiffOn_coordinate hes hb hw₀
  set O₁ := O₁' ∩ univ ×ˢ (e.target ∩ e.symm ⁻¹' V₀)
  have hO₁o : IsOpen O₁ :=
    hO₁o'.inter (isOpen_univ.prod (e.isOpen_inter_preimage_symm hV₀))
  have hO₁m : (t, e x) ∈ O₁ :=
    ⟨hO₁m', trivial, hw₀, show e.symm (e x) ∈ V₀ by rwa [e.left_inv hx]⟩
  have hO₁t : ∀ p ∈ O₁, p.2 ∈ e.target := fun p hp => hO₁t' p hp.1
  have hO₁V : ∀ p ∈ O₁, e.symm p.2 ∈ V₀ := fun p hp => hp.2.2.2
  have hA := hA'.mono (inter_subset_left : O₁ ⊆ O₁')
  set A : ℝ × ℂ → ℂ →L[ℝ] ℂ := fun p =>
    (Ω p.1 (e.symm p.2)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm p.2)
  set Z : ℝ × ℂ → ℂ := fun p => z p.1 (e.symm p.2)
  have hsym := contMDiffOn_symm_of_bijective hes hb
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × ℂ => (p.1, e.symm p.2)) (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hsym.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
  set O₂ := (univ ×ˢ e.target) ∩ (fun p : ℝ × ℂ => (p.1, e.symm p.2)) ⁻¹' U'
  have hO₂o : IsOpen O₂ :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.open_target) hU'o
  have hO₂m : (t, e x) ∈ O₂ :=
    ⟨⟨trivial, hw₀⟩, show (t, e.symm (e x)) ∈ U' by rwa [e.left_inv hx]⟩
  have hZ : ContDiffOn ℝ ∞ Z O₂ :=
    contMDiffOn_iff_contDiffOn.1 (hzs.comp (hj.mono inter_subset_left) fun p hp => hU'U hp.2)
  have hdZ : ContinuousOn (fun p => fderiv ℝ Z p (0, 1)) O₂ :=
    ((hZ.fderiv_of_isOpen hO₂o (m := ∞) (by simp)).continuousOn).clm_apply continuousOn_const
  set O₃ := O₂ ∩ (fun p => fderiv ℝ Z p (0, 1)) ⁻¹' {0}ᶜ
  set O := O₁ ∩ O₃ ∩ I ×ˢ univ
  have hOo : IsOpen O :=
    (hO₁o.inter (hdZ.isOpen_inter_preimage hO₂o isOpen_compl_singleton)).inter
      (hIo.prod isOpen_univ)
  -- the slices of `Z`
  have hzd : ∀ p ∈ O₂, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z p.1) (e.symm p.2) := fun p hp =>
    ((hzs.contMDiffAt (Filter.mem_of_superset (hU'o.mem_nhds hp.2) hU'U)).comp (e.symm p.2)
      (f := fun y : T.surface.carrier => (p.1, y))
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hZslice : ∀ p ∈ O₂, ∀ a, fderiv ℝ Z p (0, a) =
      coordinateDifferential (z p.1) (e.symm p.2) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm p.2 a) := by
    rintro ⟨τ, s⟩ hp a
    have h1 : HasFDerivAt (fun w => Z (τ, w))
        ((fderiv ℝ Z (τ, s)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) s :=
      ((hZ.contDiffAt (hO₂o.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp s
        (hasFDerivAt_prodMk_right τ s)
    have h2 := mfderiv_comp_apply (x := s) (g := z τ) (f := e.symm) (hzd _ hp)
      ((hsym.contMDiffAt (e.open_target.mem_nhds hp.1.2)).mdifferentiableAt (by simp)) a
    rw [mfderiv_eq_fderiv] at h2
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L a) h1.fderiv).symm.trans h2
  have hmem : (t, e x) ∈ O := by
    refine ⟨⟨hO₁m, hO₂m, fun h0 => ?_⟩, hIt, trivial⟩
    have h := hZslice _ hO₂m 1
    simp only [mem_singleton_iff] at h0
    rw [h0] at h
    obtain ⟨h1, -⟩ := mfderiv_symm_coordinateDifferential hes hb hw₀
    set u₀ := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm (e x) (1 : ℂ) with hu₀
    have hinj := hzb.1
    rw [← e.left_inv hx] at hinj
    have hu : u₀ = 0 := hinj (h.symm.trans
      (map_zero (coordinateDifferential (z t) (e.symm (e x)))).symm)
    have h2 := h1 (1 : ℂ)
    rw [← hu₀, hu, map_zero] at h2
    exact zero_ne_one h2
  -- forms of the type of `dz`, closed
  have hprop : ∀ p ∈ O, ∃ b : ℂ, ∀ u, Ω p.1 (e.symm p.2) u =
      b * coordinateDifferential (z p.1) (e.symm p.2) u := by
    rintro ⟨τ, w⟩ ⟨⟨hp₁, hp, hne⟩, hτ, -⟩
    let := (c τ).complexStructure.chartedSpace
    set y := e.symm w
    set χ := chartAt ℂ (M := (c τ).complexStructure.Curve) y
    have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (c τ).complexStructure.Curve :=
      IsManifold.chart_mem_maximalAtlas (M := (c τ).complexStructure.Curve) y
    have hyχ : y ∈ χ.source := mem_chart_source ℂ (M := (c τ).complexStructure.Curve) y
    have hd : MDifferentiableAt (M := T.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ y :=
      (((c τ).complexStructure.contMDiffOn_chart χ
        (chart_mem_atlas ℂ (M := (c τ).complexStructure.Curve) y)).contMDiffAt
          (χ.open_source.mem_nhds hyχ)).mdifferentiableAt (by simp)
    obtain ⟨a, ha⟩ := (c τ).complexStructure.exists_eq_mul_of_mdifferentiableAt hχ hyχ hd
      (hzhol τ y (hU'U hp.2))
    have ha0 : a ≠ 0 := fun h0 => hne (by
      show fderiv ℝ Z (τ, w) (0, 1) = 0
      rw [hZslice _ hp, ha, h0, zero_mul])
    obtain ⟨g, -, hg⟩ := hI τ hτ χ hχ
    refine ⟨g (χ y) / a, fun u => ?_⟩
    rw [ha u, ← mul_assoc, div_mul_cancel₀ _ ha0]
    exact hg y ⟨hyχ, hO₁V _ hp₁⟩ u
  have htype : ∀ p ∈ O, ∀ u, A p u * fderiv ℝ Z p (0, 1) = A p 1 * fderiv ℝ Z p (0, u) := by
    intro p hp u
    obtain ⟨b, hb'⟩ := hprop p hp
    have hA1 : ∀ a, A p a = b * fderiv ℝ Z p (0, a) := fun a => by
      rw [hZslice p hp.1.2.1]
      exact hb' _
    rw [hA1, hA1]
    ring
  have hclosed : ∀ p ∈ O, ∀ a b, fderiv ℝ A p (0, a) b = fderiv ℝ A p (0, b) a := by
    rintro ⟨τ, w⟩ hp a b
    let := (c τ).complexStructure.chartedSpace
    have := (c τ).complexStructure.isRiemannSurface
    obtain ⟨P', P, hyP, hP⟩ := IsHolomorphicFormOn.exists_isPrimitiveOn
      (c τ).complexStructure.hasRegularCharts (c τ).complexStructure.contMDiffOn_chart hV₀
      (hI τ hp.2.1) (hO₁V _ hp.1.1)
    set Q := e.target ∩ e.symm ⁻¹' P'
    have hQ : IsOpen Q := e.isOpen_inter_preimage_symm hP.isOpen
    have hPs : ContDiffOn ℝ ∞ (P ∘ e.symm) Q := contMDiffOn_iff_contDiffOn.1
      (hP.smooth.comp (hsym.mono inter_subset_left) fun w hw => hw.2)
    have hAQ : ∀ s ∈ Q, A (τ, s) = fderiv ℝ (P ∘ e.symm) s := fun s hs => by
      refine ContinuousLinearMap.ext fun u => ?_
      have h2 := mfderiv_comp_apply (x := s) (g := P) (f := e.symm) (hP.mdifferentiableAt hs.2)
        ((hsym.contMDiffAt (e.open_target.mem_nhds hs.1)).mdifferentiableAt (by simp)) u
      rw [mfderiv_eq_fderiv] at h2
      show Ω τ (e.symm s) _ = _
      rw [hP.eq_differential _ hs.2]
      exact h2.symm
    have hwQ : w ∈ Q := ⟨hO₁t _ hp.1.1, hyP⟩
    have h1 : HasFDerivAt (fun s => A (τ, s))
        ((fderiv ℝ A (τ, w)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
      ((hA.contDiffAt (hO₁o.mem_nhds hp.1.1)).differentiableAt (by simp)).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_right τ w)
    have h2 : fderiv ℝ (fun s => A (τ, s)) w = fderiv ℝ (fderiv ℝ (P ∘ e.symm)) w :=
      Filter.EventuallyEq.fderiv_eq (eventually_of_mem (hQ.mem_nhds hwQ) hAQ)
    have hs := (hPs.contDiffAt (hQ.mem_nhds hwQ)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact
        WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    have h3 := hs a b
    rw [← h2, h1.fderiv] at h3
    exact h3
  set W := (fun w => (t, w)) ⁻¹' O
  have hWo : IsOpen W := hOo.preimage (Continuous.prodMk_right t)
  have hZt : DifferentiableOn ℂ (fun w => Z (t, w)) W := fun w hw => by
    have hwt : w ∈ e.target := hO₁t _ hw.1.1
    refine (mdifferentiableAt_iff_differentiableAt.1 ?_).differentiableWithinAt
    exact MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := (c t).complexStructure.Curve) w
      (g := z t) (f := e.symm) (hzhol t (e.symm w) (hU'U hw.1.2.1.2))
      (((contMDiffOn_symm_of_mem_maximalAtlas hem).contMDiffAt
        (e.open_target.mem_nhds hwt)).mdifferentiableAt (by simp))
  obtain ⟨h, hh, hf, hmain⟩ := exists_variation_coefficient (A := A) (Z := Z) hOo
    (hA.mono fun p hp => hp.1.1) (hZ.mono fun p hp => hp.1.2.1) (fun p hp => hp.1.2.2) htype
    hclosed hWo (fun w hw => hw) hZt
  have hval : ∀ w ∈ W, ∀ u, Ω t (e.symm w) u =
      A (t, w) 1 / fderiv ℝ Z (t, w) (0, 1) * coordinateDifferential (z t) (e.symm w) u := by
    intro w hw u
    have hne : fderiv ℝ Z (t, w) (0, 1) ≠ 0 := hw.1.2.2
    obtain ⟨b, hb'⟩ := hprop (t, w) hw
    have e1 : A (t, w) 1 = b * fderiv ℝ Z (t, w) (0, 1) := by
      rw [hZslice _ hw.1.2.1]
      exact hb' _
    rw [e1, mul_div_assoc, div_self hne, mul_one, hb']
  refine ⟨W, h, _, hWo, hmem, fun w hw => hO₁t _ hw.1.1, hh, hf, hval, fun V v w hw hv hev => ?_⟩
  have hwt : w ∈ e.target := hO₁t _ hw.1.1
  set y := e.symm w
  have hy : y ∈ e.source := e.map_target hwt
  set G : ℂ → ℂ := fun s =>
    A (t, s) 1 / fderiv ℝ Z (t, s) (0, 1) * (v s - fderiv ℝ Z (t, s) (1, 0))
  have hGd : DifferentiableAt ℝ G w := by
    refine ((hf.differentiableAt (hWo.mem_nhds hw)).restrictScalars ℝ).mul
      ((hv.restrictScalars ℝ).sub ?_)
    exact DifferentiableAt.comp w (f := fun s => (t, s))
      (g := fun p => fderiv ℝ Z p (1, 0))
      ((((hZ.fderiv_of_isOpen hO₂o (m := ∞) (by simp)).contDiffAt
        (hO₂o.mem_nhds hw.1.2.1)).differentiableAt (by simp)).clm_apply
          (differentiableAt_const _))
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have hgG : ∀ᶠ y' in 𝓝 y, Ω t y' (V y') = G (e y') := by
    have hc : ContinuousAt e y := e.continuousAt hy
    have hey : e y = w := e.right_inv hwt
    filter_upwards [e.open_source.mem_nhds hy,
      hc.eventually (hey.symm ▸ (eventually_of_mem (hWo.mem_nhds hw) fun s hs => hs).and hev)]
      with y' hy' ⟨hyW, hyv⟩
    have hzτ : HasDerivAt (fun τ => z τ y') (fderiv ℝ Z (t, e y') (1, 0)) t := by
      have h := ((hZ.contDiffAt (hO₂o.mem_nhds hyW.1.2.1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, e y'))
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (e y')))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
      show z τ y' = z τ (e.symm (e y'))
      rw [e.left_inv hy']
    have h := hval (e y') hyW (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm (e y')
      (coordinateDifferential e y' (V y')))
    have hinv := (mfderiv_symm_coordinateDifferential hes hb (e.map_source hy')).2
    rw [e.left_inv hy'] at h hinv
    rw [hinv] at h
    rw [h]
    show _ = _ * (v (e y') - _)
    rw [hyv, PointedCurve.flowSpeed, e.left_inv hy', hzτ.deriv]
    exact congrArg (fun r : ℂ => A (t, e y') 1 / fderiv ℝ Z (t, e y') (0, 1) * r)
      (add_sub_cancel_left (fderiv ℝ Z (t, e y') (1, 0)) _).symm
  have hey : e y = w := e.right_inv hwt
  refine ⟨((hey.symm ▸ hGd).mdifferentiableAt.comp y
    ((hes.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      ).congr_of_eventuallyEq hgG, fun u => ?_⟩
  have hdt : deriv (fun τ => (Ω τ y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) t =
      (fderiv ℝ A (t, w) (1, 0)).comp
        (coordinateDifferential e y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
    let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := coordinateDifferential e y
    have h := ((hA.contDiffAt (hO₁o.mem_nhds hw.1.1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, w))
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
    refine (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ ℂ).flip d
      ).hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq
        (Eventually.of_forall fun τ => ?_) |>.deriv
    refine ContinuousLinearMap.ext fun u => ?_
    show Ω τ y u = Ω τ y (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e.symm w (coordinateDifferential e y u))
    rw [(mfderiv_symm_coordinateDifferential hes hb hwt).2]
  have hdg : coordinateDifferential (fun y' => Ω t y' (V y')) y u =
      fderiv ℝ G w (coordinateDifferential e y u) := by
    rw [coordinateDifferential_eq_fderiv hes hy (hey.symm ▸ hGd) hgG, hey]
  show deriv (fun τ => (Ω τ y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) t u +
    coordinateDifferential (fun y' => Ω t y' (V y')) y u = _
  rw [hdt, hdg]
  exact hmain v w hw hv _

end FarTopology.ConformalBlocks

end
