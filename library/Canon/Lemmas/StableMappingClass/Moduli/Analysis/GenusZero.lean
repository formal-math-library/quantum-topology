/-
Compact Riemann surfaces without holomorphic forms are spheres.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SimplePole

/-!
# Surfaces of genus zero

On a connected compact Riemann surface without holomorphic forms a function with one simple pole
takes every value once, without ramification.  Two such surfaces with a pole on each are
biholomorphic by a map that is any given affine map in these functions.

## Main results

* `IsAffineCoordinate`, `exists_isAffineCoordinate`, `exists_biholomorph_of_isAffineCoordinate`.
-/

open Set Filter Topology RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- A function whose derivative in the chart at a point does not vanish has a holomorphic right
inverse through the point. -/
theorem exists_rightInverse {v : X → ℂ} {y : X}
    (hv : AnalyticAt ℂ (v ∘ (chartAt ℂ y).symm) (chartAt ℂ y y))
    (hd : deriv (v ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0) :
    ∃ w : ℂ → X, w (v y) = y ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w (v y) ∧
      ∀ᶠ z in 𝓝 (v y), v (w z) = z := by
  set φ := chartAt ℂ y
  set F := v ∘ φ.symm
  set a := φ y
  have ha : a ∈ φ.target := mem_chart_target ℂ y
  have hFa : F a = v y := by simp [F, a, φ.left_inv (mem_chart_source ℂ y)]
  have hs := hv.hasStrictDerivAt
  let loc := HasStrictDerivAt.localInverse F _ a hs hd
  have hloca : loc (v y) = a := by
    have := HasStrictFDerivAt.localInverse_apply_image (hs.hasStrictFDerivAt_equiv hd)
    rwa [hFa] at this
  have hlocd : HasStrictDerivAt loc (deriv F a)⁻¹ (v y) := hFa ▸ hs.to_localInverse hd
  refine ⟨φ.symm ∘ loc, by simp [hloca, a, φ.left_inv (mem_chart_source ℂ y)], ?_, ?_⟩
  · refine MDifferentiableAt.comp (I' := 𝓘(ℂ)) (v y) ?_
      (mdifferentiableAt_iff_differentiableAt.2 hlocd.hasDerivAt.differentiableAt)
    rw [hloca]
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
      ).mdifferentiableOn (n := ω) (by simp) a ha).mdifferentiableAt (φ.open_target.mem_nhds ha)
  · have := (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse
    rw [hFa] at this
    exact this

/-- The function `f` on the surface takes every value once off `p`, where it has a simple pole and
the value `0`, and it and its inverse have holomorphic inverses. -/
structure IsAffineCoordinate (f : X → ℂ) (p : X) : Prop where
  /-- Every value is taken once. -/
  existsUnique : ∀ c, ∃! x, x ≠ p ∧ f x = c
  /-- The value at the pole carries no information. -/
  apply_pole : f p = 0
  /-- The function is holomorphic off the pole. -/
  mdifferentiableAt : ∀ x ≠ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x
  /-- It has holomorphic right inverses off the pole. -/
  rightInverse : ∀ x ≠ p, ∃ w : ℂ → X, w (f x) = x ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w (f x) ∧
    ∀ᶠ z in 𝓝 (f x), f (w z) = z
  /-- Its inverse is holomorphic at the pole. -/
  inv_mdifferentiableAt : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => (f x)⁻¹) p
  /-- Its inverse has a holomorphic right inverse at the pole. -/
  inv_rightInverse : ∃ w : ℂ → X, w 0 = p ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), (f (w z))⁻¹ = z
  /-- It does not vanish next to the pole. -/
  eventually_ne_zero : ∀ᶠ x in 𝓝[≠] p, f x ≠ 0

/-- **A surface without holomorphic forms has an affine coordinate** with any given pole. -/
theorem exists_isAffineCoordinate [CompactSpace X] [ConnectedSpace X]
    (h0 : Module.finrank ℂ (holomorphicOneForms X) = 0) (p : X) :
    ∃ f : X → ℂ, IsAffineCoordinate f p := by
  classical
  obtain ⟨f₀, hf₀, hf₀d, hf₀p⟩ := exists_order_eq_neg_one (p := p) fun θ hθ => by
    have := Module.finrank_zero_iff.1 h0
    rw [show θ = 0 from congrArg Subtype.val
      (Subsingleton.elim (⟨θ, hθ⟩ : holomorphicOneForms X) 0)]
    rfl
  let f := Function.update f₀ p 0
  have hfp : f p = 0 := Function.update_self ..
  have hfx : ∀ x ≠ p, f =ᶠ[𝓝 x] f₀ := fun x hx => by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Function.update_of_ne hy _ _
  have hfd : ∀ x ≠ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hx =>
    (hf₀d x hx).congr_of_eventuallyEq (hfx x hx)
  have han : ∀ x ≠ p, AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := fun x hx =>
    analyticAt_chart (mem_chart_source ℂ x)
      (eventually_of_mem (isOpen_ne.mem_nhds hx) hfd)
  set φ := chartAt ℂ p
  set a := φ p
  have heq : f ∘ φ.symm =ᶠ[𝓝[≠] a] f₀ ∘ φ.symm := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds (mem_chart_target ℂ p))] with w hwa hwt
    show Function.update f₀ p 0 (φ.symm w) = f₀ (φ.symm w)
    refine Function.update_of_ne (fun h => hwa ?_) _ _
    rw [← φ.right_inv hwt, h]
    rfl
  have hmero : MeromorphicOn f univ := fun x _ => by
    rcases eq_or_ne x p with rfl | hx
    · exact (hf₀ x trivial).congr heq.symm
    · exact (han x hx).meromorphicAt
  have hord : RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_congr heq).trans hf₀p
  have hex := existsUnique_eq_of_order_eq_neg_one hmero hfd hord
  -- the inverse at the pole
  obtain ⟨g, hg, hg0, hev⟩ := (meromorphicOrderAt_eq_int_iff (hmero p trivial)).1 hord
  set G := fun w => (w - a) / g w
  have hGa : AnalyticAt ℂ G a := (analyticAt_id.sub analyticAt_const).div hg hg0
  have hGd : deriv G a = (g a)⁻¹ := by
    have := ((hasDerivAt_id a).sub_const a).fun_div hg.differentiableAt.hasDerivAt hg0
    simp only [id_eq, sub_self, one_mul, zero_mul, sub_zero] at this
    rw [this.deriv, sq, div_mul_cancel_left₀ hg0]
  have hGeq : (fun x => (f x)⁻¹) ∘ φ.symm =ᶠ[𝓝 a] G := by
    rw [EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
    refine ⟨?_, by simp [G, a, φ.left_inv (mem_chart_source ℂ p), hfp]⟩
    filter_upwards [hev] with w hw
    simp only [Function.comp_apply] at hw ⊢
    rw [hw, smul_eq_mul, zpow_neg_one, mul_inv, inv_inv, ← div_eq_mul_inv]
  have hinv : AnalyticAt ℂ ((fun x => (f x)⁻¹) ∘ φ.symm) a := hGa.congr hGeq.symm
  refine ⟨f, hex, hfp, hfd, fun y hy => exists_rightInverse (han y hy) ?_,
    mdifferentiableAt_of_comp_symm hinv.differentiableAt, ?_, ?_⟩
  · set ψ := chartAt ℂ y
    have hS : IsOpen (ψ.target ∩ ψ.symm ⁻¹' {p}ᶜ) :=
      ψ.isOpen_inter_preimage_symm isOpen_compl_singleton
    refine deriv_ne_zero_of_injOn hS (fun w hw => DifferentiableAt.differentiableWithinAt ?_)
      (fun v hv w hw h => ψ.symm.injOn hv.1 hw.1 ((hex _).unique ⟨hv.2, h⟩ ⟨hw.2, rfl⟩))
      ⟨mem_chart_target ℂ y, by simpa [ψ, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]⟩
    exact (analyticAt_comp_symm ⟨ψ, chart_mem_atlas ℂ y⟩ hw.1
      (eventually_of_mem (isOpen_ne.mem_nhds hw.2) hfd)).differentiableAt
  · obtain ⟨w, hw, hwd, hwe⟩ := exists_rightInverse (v := fun x => (f x)⁻¹) hinv
      (by rw [hGeq.deriv_eq, hGd]; exact inv_ne_zero hg0)
    simp only [hfp, inv_zero] at hw hwd hwe
    exact ⟨w, hw, hwd, hwe⟩
  · have hne : ∀ᶠ z in 𝓝[≠] a, G z ≠ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (hg.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hg0)), self_mem_nhdsWithin]
        with z hz hza using div_ne_zero (sub_ne_zero.2 hza) hz
    rw [eventually_nhdsWithin_iff] at hne ⊢
    filter_upwards [(φ.continuousAt (mem_chart_source ℂ p)).eventually (hne.and hGeq),
      φ.open_source.mem_nhds (mem_chart_source ℂ p)] with y ⟨hy, hy'⟩ hys hyp
    intro h
    refine hy (fun h' => hyp (φ.injOn hys (mem_chart_source ℂ p) h')) ?_
    rw [← hy']
    simp [φ.left_inv hys, h]

/-- **Surfaces with affine coordinates are biholomorphic**, by a map which is a given affine map in
the coordinates. -/
theorem exists_biholomorph_of_isAffineCoordinate {f : X → ℂ} {p : X} {h : Y → ℂ} {q : Y}
    (hf : IsAffineCoordinate f p) (hh : IsAffineCoordinate h q) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    ∃ e : RiemannSurface.Biholomorph X Y, e.toEquiv p = q ∧
      ∀ x ≠ p, e.toEquiv x ≠ q ∧ h (e.toEquiv x) = α * f x + β := by
  classical
  have key : ∀ {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {f : X → ℂ} {p : X} {h : Y → ℂ}
      {q : Y}, IsAffineCoordinate f p → IsAffineCoordinate h q → ∀ {α : ℂ}, α ≠ 0 → ∀ β : ℂ,
      ∃ e : X → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ e p = q ∧
        ∀ x ≠ p, e x ≠ q ∧ h (e x) = α * f x + β := by
    intro X Y _ _ _ _ _ _ f p h q hf hh α hα β
    choose e he heu using fun c => hh.existsUnique c
    let E : X → Y := fun x => if x = p then q else e (α * f x + β)
    have hE : ∀ x ≠ p, E x ≠ q ∧ h (E x) = α * f x + β := fun x hx => by
      simp only [E, if_neg hx]
      exact he _
    have hEp : E p = q := if_pos rfl
    refine ⟨E, fun x => ?_, hEp, hE⟩
    rcases eq_or_ne x p with rfl | hx
    · obtain ⟨w, hw0, hwd, hwe⟩ := hh.inv_rightInverse
      set u := fun y => (f y)⁻¹
      have hu0 : u x = 0 := by simp [u, hf.apply_pole]
      have hM : DifferentiableAt ℂ (fun z => z / (α + β * z)) 0 :=
        differentiableAt_id.div ((differentiableAt_id.const_mul β).const_add α) (by simpa using hα)
      have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w ∘ (fun z => z / (α + β * z)) ∘ u) x :=
        MDifferentiableAt.comp_of_eq x hwd
          ((mdifferentiableAt_iff_differentiableAt.2 hM).comp_of_eq x hf.inv_mdifferentiableAt hu0)
          (by simp [hu0])
      refine hcomp.congr_of_eventuallyEq ?_
      rw [EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
      refine ⟨?_, by simp [hEp, hu0, hw0]⟩
      have hcont : ContinuousAt ((fun z => z / (α + β * z)) ∘ u) x :=
        ContinuousAt.comp (by rw [hu0]; exact hM.continuousAt) hf.inv_mdifferentiableAt.continuousAt
      have hlim : Tendsto ((fun z => z / (α + β * z)) ∘ u) (𝓝[≠] x) (𝓝 0) := by
        have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
        simpa [hu0] using this
      have hden : ∀ᶠ y in 𝓝[≠] x, α + β * u y ≠ 0 := nhdsWithin_le_nhds
        (((continuousAt_const.add (continuousAt_const.mul
          hf.inv_mdifferentiableAt.continuousAt))).preimage_mem_nhds
            (isOpen_ne.mem_nhds (show α + β * u x ≠ 0 by simpa [hu0] using hα)))
      filter_upwards [hlim.eventually hwe, hf.eventually_ne_zero, hden, self_mem_nhdsWithin]
        with y hy hfy hdy hyx
      simp only [Function.comp_apply] at hy ⊢
      have hval : u y / (α + β * u y) = (α * f y + β)⁻¹ := by
        simp only [u] at hdy ⊢
        field_simp at hdy ⊢
      rw [hval] at hy ⊢
      have hne : α * f y + β ≠ 0 := fun h => by
        rw [h, inv_zero, div_eq_zero_iff] at hval
        simp [u, hfy, hdy] at hval
      refine (if_neg hyx).trans (heu _ _ ⟨fun hq => ?_, inv_injective hy⟩).symm
      rw [hq, hh.apply_pole, inv_zero] at hy
      exact hne (inv_eq_zero.1 hy.symm)
    · obtain ⟨w, hw, hwd, hwe⟩ := hh.rightInverse (E x) (hE x hx).1
      rw [(hE x hx).2] at hw hwd hwe
      have hA : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => α * f y + β) x :=
        (mdifferentiableAt_const.mul (hf.mdifferentiableAt x hx)).add mdifferentiableAt_const
      refine (hwd.comp_of_eq x hA rfl).congr_of_eventuallyEq ?_
      have hwq : ∀ᶠ y in 𝓝 x, w (α * f y + β) ≠ q :=
        (hwd.continuousAt.comp_of_eq hA.continuousAt rfl).preimage_mem_nhds
          (isOpen_ne.mem_nhds (by simpa [hw] using (hE x hx).1))
      filter_upwards [hA.continuousAt.eventually hwe, hwq, isOpen_ne.mem_nhds hx] with y hy hyq hyp
      exact (if_neg hyp).trans (heu _ _ ⟨hyq, hy⟩).symm
  obtain ⟨e, hed, hep, he⟩ := key hf hh hα β
  obtain ⟨e', hed', hep', he'⟩ := key hh hf (inv_ne_zero hα) (-β / α)
  have hl : ∀ x, e' (e x) = x := fun x => by
    rcases eq_or_ne x p with rfl | hx
    · rw [hep, hep']
    · refine (hf.existsUnique (f x)).unique ⟨(he' _ (he x hx).1).1, ?_⟩ ⟨hx, rfl⟩
      rw [(he' _ (he x hx).1).2, (he x hx).2]
      field_simp
      ring
  have hr : ∀ y, e (e' y) = y := fun y => by
    rcases eq_or_ne y q with rfl | hy
    · rw [hep', hep]
    · refine (hh.existsUnique (h y)).unique ⟨(he _ (he' y hy).1).1, ?_⟩ ⟨hy, rfl⟩
      rw [(he _ (he' y hy).1).2, (he' y hy).2]
      field_simp
      ring
  exact ⟨⟨⟨e, e', hl, hr⟩, hed, hed'⟩, hep, he⟩

end StableMappingClass.Moduli
