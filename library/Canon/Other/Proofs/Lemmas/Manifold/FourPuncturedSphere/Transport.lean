import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Rotation
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Circle
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The four-punctured sphere through a plane chart

A surface with four marked points is read in a chart by the whole plane whose image misses one
marked point and which puts the other three at `-1`, `0`, `1`. A diffeomorphism fixing the four
points becomes one of the plane. If its class there is a parabolic twist word, it fixes, up to
isotopy, an essential curve of the surface.

## Main results

* `Canon.FourPuncturedSphere.IsPlaneChart.hasPeriodicCurve`: the periodic curve.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

namespace Canon.FourPuncturedSphere

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- An injective continuous map on an open subset of the plane into a surface has open image. -/
theorem isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → M} (hf : ContinuousOn f U)
    (hinj : InjOn f U) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set χ := chartAt (EuclideanSpace ℝ (Fin 2)) (f x) with hχ
  let e := Complex.orthonormalBasisOneI.repr
  have hV : IsOpen (U ∩ f ⁻¹' χ.source) := hf.isOpen_inter_preimage hU χ.open_source
  have hW : IsOpen (e '' (U ∩ f ⁻¹' χ.source)) := e.toHomeomorph.isOpenMap _ hV
  have hg : ContinuousOn (fun v => χ (f (e.symm v))) (e '' (U ∩ f ⁻¹' χ.source)) := by
    refine (χ.continuousOn.comp
      (hf.mono (inter_subset_left (t := f ⁻¹' χ.source))) ?_).comp e.symm.continuous.continuousOn ?_
    · exact fun z hz => hz.2
    · rintro _ ⟨z, hz, rfl⟩
      simpa using hz
  have hgi : InjOn (fun v => χ (f (e.symm v))) (e '' (U ∩ f ⁻¹' χ.source)) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    simp only [LinearIsometryEquiv.symm_apply_apply] at h
    rw [hinj hz.1 hw.1 (χ.injOn hz.2 hw.2 h)]
  have hopen := isOpen_image_of_continuousOn_injOn hW hg hgi
  rw [image_image] at hopen
  simp only [LinearIsometryEquiv.symm_apply_apply] at hopen
  have htarget : (fun z => χ (f z)) '' (U ∩ f ⁻¹' χ.source) ⊆ χ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact χ.map_source hz.2
  refine Filter.mem_of_superset
    ((χ.isOpen_image_symm_of_subset_target hopen htarget).mem_nhds ?_) ?_
  · exact ⟨χ (f x), ⟨x, ⟨hx, mem_chart_source _ _⟩, rfl⟩, χ.left_inv (mem_chart_source _ _)⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz.1, (χ.left_inv hz.2).symm⟩

/-- A plane chart of a surface with four marked points. -/
structure IsPlaneChart (ψ : ℂ → M) (P : Finset M) : Prop where
  /-- The chart is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ
  /-- The chart is an open embedding. -/
  isOpenEmbedding : Topology.IsOpenEmbedding ψ
  /-- Its differentials are bijective. -/
  bijective_mfderiv : ∀ z, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ z)
  /-- It misses one marked point and puts the others at the three points of the plane. -/
  exists_infinity : ∃ p, range ψ = {p}ᶜ ∧ (P : Set M) = insert p (ψ '' (points : Set ℂ))

namespace IsPlaneChart

variable {ψ : ℂ → M} {P : Finset M} (hψ : IsPlaneChart ψ P)
include hψ

omit [IsManifold (𝓡 2) ∞ M] in
/-- The inverse of the chart is smooth on its range. -/
theorem contMDiffAt_invFun {x : M} (hx : x ∈ range ψ) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.invFun ψ) x := by
  obtain ⟨z, rfl⟩ := hx
  exact Canon.contMDiffAt_invFun hψ.contMDiff hψ.isOpenEmbedding (hψ.bijective_mfderiv z)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The point of the plane read off from the image of a point under a diffeomorphism. -/
theorem apply_mem_range (f : M ≃ₜ M) (hf : ∀ p ∈ P, f p = p) (z : ℂ) : f (ψ z) ∈ range ψ := by
  obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
  rw [hr]
  intro he
  have hp : p ∈ (P : Set M) := hP ▸ mem_insert _ _
  have : ψ z = p := f.injective (by rw [hf p hp]; exact he)
  have hz : ψ z ∈ range ψ := mem_range_self z
  rw [hr, this] at hz
  exact hz rfl

/-- A diffeomorphism fixing the marked points, read in the chart. -/
def read (f : M ≃ₜ M) (hf : ∀ p ∈ P, f p = p) : ℂ ≃ₜ ℂ :=
  have hf' : ∀ p ∈ P, f.symm p = p := fun p hp => by rw [f.symm_apply_eq, hf p hp]
  have hc : ∀ (g : M ≃ₜ M), (∀ p ∈ P, g p = p) →
      Continuous fun z => Function.invFun ψ (g (ψ z)) := fun g hg =>
    continuous_iff_continuousAt.2 fun z => (hψ.contMDiffAt_invFun
      (hψ.apply_mem_range g hg z)).continuousAt.comp (f := fun z => g (ψ z))
        ((g.continuous.comp hψ.isOpenEmbedding.continuous).continuousAt)
  { toFun := fun z => Function.invFun ψ (f (ψ z))
    invFun := fun z => Function.invFun ψ (f.symm (ψ z))
    left_inv := fun z => by
      show Function.invFun ψ (f.symm (ψ (Function.invFun ψ (f (ψ z))))) = z
      rw [Function.invFun_eq (hψ.apply_mem_range f hf z), f.symm_apply_apply,
        Function.leftInverse_invFun hψ.isOpenEmbedding.injective]
    right_inv := fun z => by
      show Function.invFun ψ (f (ψ (Function.invFun ψ (f.symm (ψ z))))) = z
      rw [Function.invFun_eq (hψ.apply_mem_range f.symm hf' z), f.apply_symm_apply,
        Function.leftInverse_invFun hψ.isOpenEmbedding.injective]
    continuous_toFun := hc f hf
    continuous_invFun := hc f.symm hf' }

omit [IsManifold (𝓡 2) ∞ M] in
/-- The chart carries the map read in it to the map. -/
theorem apply_read (f : M ≃ₜ M) (hf : ∀ p ∈ P, f p = p) (z : ℂ) :
    ψ (IsPlaneChart.read hψ f hf z) = f (ψ z) :=
  Function.invFun_eq (hψ.apply_mem_range f hf z)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The map read in the chart fixes the three points. -/
theorem read_apply_point (f : M ≃ₜ M) (hf : ∀ p ∈ P, f p = p) {q : ℂ} (hq : q ∈ points) :
    IsPlaneChart.read hψ f hf q = q := by
  obtain ⟨p, -, hP⟩ := hψ.exists_infinity
  apply hψ.isOpenEmbedding.injective
  rw [hψ.apply_read f hf, hf]
  rw [← Finset.mem_coe, hP]
  exact mem_insert_of_mem _ ⟨q, hq, rfl⟩

variable {oc : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ} {o : ManifoldOrientation (𝓡 2) M}

/-- A marked diffeomorphism fixing the marked points, as one of the plane with three points. -/
def readMarked (hor : IsOrientationPreserving oc o ψ) (f : markedDiffeomorphismGroup o (P : Set M))
    (hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p) : markedDiffeomorphismGroup oc (points : Set ℂ) :=
  ⟨hψ.read f hf, by
    have hsm : ∀ (g : M ≃ₜ M) (_ : ContMDiff (𝓡 2) (𝓡 2) ∞ g) (hg : ∀ p ∈ P, g p = p),
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => Function.invFun ψ (g (ψ z)) := fun g hgs hg z =>
      (hψ.contMDiffAt_invFun (hψ.apply_mem_range g hg z)).comp z
        ((hgs.comp hψ.contMDiff) z)
    have hf' : ∀ p ∈ P, (f : M ≃ₜ M).symm p = p := fun p hp => by
      rw [Homeomorph.symm_apply_eq, hf p hp]
    refine ⟨⟨hsm _ f.2.1.1 hf, hsm _ f.2.1.2 hf'⟩, fun z => ?_, ?_⟩
    · have hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (IsPlaneChart.read hψ f hf) z :=
        (hsm _ f.2.1.1 hf).mdifferentiableAt (by simp)
      have e : ψ ∘ IsPlaneChart.read hψ f hf = (f : M ≃ₜ M) ∘ ψ := funext (hψ.apply_read _ hf)
      have hd : differential 𝓘(ℝ, ℂ) (𝓡 2) ψ (IsPlaneChart.read hψ f hf z) ∘L
          differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (IsPlaneChart.read hψ f hf) z =
          differential (𝓡 2) (𝓡 2) (f : M ≃ₜ M) (ψ z) ∘L differential 𝓘(ℝ, ℂ) (𝓡 2) ψ z := by
        refine ((mfderiv_comp z (hψ.contMDiff.mdifferentiableAt (by simp)) hr).symm.trans ?_).trans
          (mfderiv_comp (f := ψ) (g := ((f : M ≃ₜ M) : M → M)) z
            (f.2.1.1.mdifferentiableAt (by simp)) (hψ.contMDiff.mdifferentiableAt (by simp)))
        rw [e]
      refine PreservesOrientation.of_comp_left (hor (IsPlaneChart.read hψ f hf z)) ?_
      have h := (hor z).comp (f.2.2.1 (ψ z))
      rw [← ContinuousLinearMap.toLinearMap_comp] at h ⊢
      rw [hd, hψ.apply_read]
      exact h
    · exact (image_congr fun q hq => hψ.read_apply_point _ hf (Finset.mem_coe.1 hq)).trans
        (image_id' _)⟩

/-- The image of a curve of the plane under the chart after a diffeomorphism of the plane. -/
def pushCurve (g : ℂ ≃ₜ ℂ) (hg : g ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ)
    (c : SimpleClosedCurve 𝓘(ℝ, ℂ) ℂ) : SimpleClosedCurve (𝓡 2) M where
  toFun t := ψ (g (c t))
  contMDiff_toFun := hψ.contMDiff.comp (hg.1.comp c.contMDiff_toFun)
  periodic t := congrArg (fun z => ψ (g z)) (c.periodic t)
  injective_mod s t h := c.injective_mod s t (g.injective (hψ.isOpenEmbedding.injective h))
  immersion t h := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (c t) := hg.1.mdifferentiableAt (by simp)
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c.toFun t :=
      c.contMDiff_toFun.mdifferentiableAt (by simp)
    have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => ψ (g (c u))) t =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ (g (c t))).comp ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (c t)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c.toFun t)) := by
      rw [← mfderiv_comp t hd hc]
      exact mfderiv_comp t (hψ.contMDiff.mdifferentiableAt (by simp)) (hd.comp t hc)
    rw [e1] at h
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (c t)) :=
      (bijective_differential_of_leftInverse hd (hg.2.mdifferentiableAt (by simp))
        g.symm_apply_apply).injective
    exact c.immersion t (hinj (((hψ.bijective_mfderiv _).injective
      (h.trans (map_zero _).symm)).trans (map_zero _).symm))

omit [IsManifold (𝓡 2) ∞ M] in
/-- The image of the circle around two of the points is essential on the surface. -/
theorem isEssentialRel_pushCurve [T2Space M] {h : ℂ ≃ₜ ℂ}
    (hh : h ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hoff : ∀ z, ‖z - a‖ = r → h z ∉ points)
    (htwo : (points.filter fun p => ‖h.symm p - a‖ < r).card = 2) :
    (hψ.pushCurve h hh (SimpleClosedCurve.roundCircle a r hr.ne')).IsEssentialRel (P : Set M) := by
  obtain ⟨p, hrng, hP⟩ := hψ.exists_infinity
  have hpψ : ∀ z, ψ z ≠ p := fun z hz => by
    have := mem_range_self (f := ψ) z
    rw [hrng, hz] at this
    exact this rfl
  have hcirc : (hψ.pushCurve h hh (SimpleClosedCurve.roundCircle a r hr.ne')).range =
      (fun z => ψ (h z)) '' sphere a r := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨_, ?_, rfl⟩
      simp [SimpleClosedCurve.roundCircle, SimpleClosedCurve.norm_unitCircle, abs_of_pos hr]
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere, dist_eq_norm] at hz
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, z = a + r * Complex.exp (θ * Complex.I) := by
        refine ⟨Complex.arg (z - a), ?_⟩
        conv_rhs => rw [← hz]
        rw [Complex.norm_mul_exp_arg_mul_I]
        ring
      refine ⟨θ / (2 * Real.pi), ?_⟩
      show ψ (h (a + r * SimpleClosedCurve.unitCircle.toFun (θ / (2 * Real.pi)))) = ψ (h z)
      rw [hθ]
      congr 4
      show Complex.exp _ = _
      congr 1
      push_cast
      field_simp
  refine ⟨?_, fun f hf hfc hsub => ?_, fun f _ _ hfb => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty, hcirc, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzP
    rw [hP] at hzP
    rcases hzP with hzp | ⟨q, hq, hqz⟩
    · exact hpψ _ hzp
    · rw [mem_sphere, dist_eq_norm] at hz
      exact hoff z hz (by rw [← hψ.isOpenEmbedding.injective hqz]; exact hq)
  · -- the open disc fills one of the two sides
    set C := (hψ.pushCurve h hh (SimpleClosedCurve.roundCircle a r hr.ne')).range
    classical
    let g : ℂ → M := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else p
    have hgf : ∀ z : closedBall (0 : ℂ) 1, g z = f z := fun z => by
      simp only [g, dif_pos z.2, Subtype.coe_eta]
    have hgc : ContinuousOn g (ball 0 1) := by
      refine ContinuousOn.mono ?_ ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.continuous.congr fun z => (hgf z).symm
    have hgi : InjOn g (ball 0 1) := fun z hz w hw e => by
      have := hf.injective ((hgf ⟨z, ball_subset_closedBall hz⟩).symm.trans
        (e.trans (hgf ⟨w, ball_subset_closedBall hw⟩)))
      exact congrArg Subtype.val this
    have hW : IsOpen (g '' ball 0 1) := isOpen_image_of_injOn isOpen_ball hgc hgi
    have hWc : IsConnected (g '' ball 0 1) :=
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, by simp⟩).image g hgc
    have hWC : g '' ball 0 1 ⊆ Cᶜ := by
      rintro _ ⟨z, hz, rfl⟩ hmem
      rw [← hfc] at hmem
      obtain ⟨w, hw, hwz⟩ := hmem
      rw [show g z = f ⟨z, ball_subset_closedBall hz⟩ from hgf ⟨z,
        ball_subset_closedBall hz⟩] at hwz
      rw [hf.injective hwz] at hw
      rw [mem_ball, dist_zero_right] at hz
      exact hz.ne hw
    have hWcl : range f ∩ Cᶜ ⊆ g '' ball 0 1 := by
      rintro _ ⟨⟨z, rfl⟩, hz⟩
      refine ⟨z, ?_, hgf z⟩
      rw [mem_ball, dist_zero_right]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun he => hz ?_
      rw [← hfc]
      exact ⟨z, he, rfl⟩
    let Si := (fun z => ψ (h z)) '' ball a r
    let So := insert p ((fun z => ψ (h z)) '' (closedBall a r)ᶜ)
    have hcont : Continuous fun z => ψ (h z) := hψ.isOpenEmbedding.continuous.comp h.continuous
    have hinj : Function.Injective fun z => ψ (h z) :=
      hψ.isOpenEmbedding.injective.comp h.injective
    have hSi : IsPreconnected Si :=
      (convex_ball a r).isPreconnected.image _ hcont.continuousOn
    have hSo : IsPreconnected So := by
      have hout : IsPreconnected ((fun z => ψ (h z)) '' (closedBall a r)ᶜ) := by
        refine IsPreconnected.image ?_ _ hcont.continuousOn
        have : (closedBall a r)ᶜ = (fun q : ℝ × Circle => a + q.1 * q.2) '' (Ioi r ×ˢ univ) := by
          ext z
          constructor
          · intro hz
            rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hz
            refine ⟨(‖z - a‖, Circle.exp (Complex.arg (z - a))), ⟨hz, mem_univ _⟩, ?_⟩
            simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
          · rintro ⟨⟨s, u⟩, ⟨hs, -⟩, rfl⟩
            simp only [mem_Ioi] at hs
            rw [mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hr.trans hs)]
            exact not_le.2 hs
        rw [this]
        exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
      refine hout.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
      rw [mem_closure_iff_nhds]
      intro V hV
      have hK : IsClosed ((fun z => ψ (h z)) '' closedBall a r) :=
        ((isCompact_closedBall a r).image hcont).isClosed
      have hV' : V ∩ ((fun z => ψ (h z)) '' closedBall a r)ᶜ ∈ 𝓝 p := Filter.inter_mem hV
        (hK.isOpen_compl.mem_nhds (by rintro ⟨z, -, hz⟩; exact hpψ _ hz))
      obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 hV'
      set χ := chartAt (EuclideanSpace ℝ (Fin 2)) p
      have hne : ∃ y ∈ O, y ≠ p := by
        by_contra hall
        push Not at hall
        have hsing : χ '' (χ.source ∩ O) = {χ p} := by
          ext v
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [hall y hy.2]
            rfl
          · rintro rfl
            exact ⟨p, ⟨mem_chart_source _ _, hpO⟩, rfl⟩
        have ho : IsOpen ({χ p} : Set (EuclideanSpace ℝ (Fin 2))) :=
          hsing ▸ χ.isOpen_image_source_inter hOo
        exact not_isOpen_singleton _ ho
      obtain ⟨y, hyO, hyp⟩ := hne
      have hyr : y ∈ range ψ := by rw [hrng]; exact hyp
      obtain ⟨w, rfl⟩ := hyr
      refine ⟨ψ w, (hO hyO).1, h.symm w, fun hmem => (hO hyO).2 ⟨_, hmem, ?_⟩, ?_⟩ <;> simp
    have hcover : Cᶜ ⊆ Si ∪ So := by
      intro x hx
      rcases eq_or_ne x p with rfl | hne
      · exact Or.inr (mem_insert _ _)
      obtain ⟨w, rfl⟩ : x ∈ range ψ := by rw [hrng]; exact hne
      rw [hcirc] at hx
      rcases lt_trichotomy (dist (h.symm w) a) r with hlt | heq | hgt
      · exact Or.inl ⟨_, hlt, by simp⟩
      · exact absurd ⟨_, heq, by simp⟩ hx
      · exact Or.inr (mem_insert_of_mem _ ⟨_, by simpa using hgt, by simp⟩)
    have hSiC : Si ⊆ Cᶜ := by
      rw [hcirc]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      rw [hinj e] at hw
      exact (mem_ball.1 hz).ne hw
    have hSoC : So ⊆ Cᶜ := by
      rw [hcirc]
      rintro x (rfl | ⟨z, hz, rfl⟩) ⟨w, hw, e⟩
      · exact hpψ _ e
      · rw [hinj e] at hw
        exact hz (mem_closedBall.2 (le_of_eq hw))
    have key : ∀ S, IsPreconnected S → S ⊆ Cᶜ → (g '' ball 0 1 ∩ S).Nonempty →
        S ⊆ g '' ball 0 1 := fun S hS hSC hne => by
      by_contra hnot
      obtain ⟨x, hxS, hx⟩ := not_subset.1 hnot
      obtain ⟨y, hy⟩ := hS _ _ hW (isCompact_range hf.continuous).isClosed.isOpen_compl
        (fun y hy => (em (y ∈ range f)).imp (fun h' => hWcl ⟨h', hSC hy⟩) id)
        (hne.mono fun y hy => ⟨hy.2, hy.1⟩) ⟨x, hxS, fun h' => hx (hWcl ⟨h', hSC hxS⟩)⟩
      obtain ⟨z, hz, rfl⟩ := hy.2.1
      exact hy.2.2 ⟨⟨z, ball_subset_closedBall hz⟩, (hgf _).symm⟩
    have hmemP : ∀ q ∈ points, ψ q ∈ (P : Set M) := fun q hq => by
      rw [hP]; exact mem_insert_of_mem _ ⟨q, hq, rfl⟩
    have hgr : g '' ball 0 1 ⊆ range f := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, ball_subset_closedBall hz⟩, (hgf _).symm⟩
    obtain ⟨x, hx⟩ := hWc.nonempty
    rcases hcover (hWC hx) with hxS | hxS
    · obtain ⟨u, v, huv, huv'⟩ := Finset.card_eq_two.1 htwo
      have hin : ∀ q, q ∈ ({u, v} : Finset ℂ) → ψ q ∈ range f ∩ (P : Set M) := fun q hq => by
        rw [← huv', Finset.mem_filter] at hq
        exact ⟨hgr (key Si hSi hSiC ⟨x, hx, hxS⟩ ⟨h.symm q,
          by rw [mem_ball, dist_eq_norm]; exact hq.2, by simp⟩), hmemP q hq.1⟩
      exact huv (hψ.isOpenEmbedding.injective (hsub (hin u (by simp)) (hin v (by simp))))
    · obtain ⟨q, hq⟩ : (points.filter fun p => ¬ ‖h.symm p - a‖ < r).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_filter_add_card_filter_not (s := points)
          (fun p => ‖h.symm p - a‖ < r)
        have h3 : points.card = 3 := Finset.card_eq_three.2
          ⟨-1, 0, 1, by norm_num, by norm_num, by norm_num, rfl⟩
        omega
      rw [Finset.mem_filter, not_lt] at hq
      have hqout : r < ‖h.symm q - a‖ := lt_of_le_of_ne hq.2 fun e =>
        hoff (h.symm q) e.symm (by simpa using hq.1)
      have hsub' := key So hSo hSoC ⟨x, hx, hxS⟩
      exact hpψ q (hsub ⟨hgr (hsub' (mem_insert_of_mem _ ⟨h.symm q,
          by rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]; exact hqout, by simp⟩)),
          hmemP q hq.1⟩
        ⟨hgr (hsub' (mem_insert _ _)), hP ▸ mem_insert _ _⟩)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, subset_empty_iff,
      image_eq_empty] at hfb
    exact absurd hfb (Set.Nonempty.ne_empty ⟨(1, 1), rfl⟩)

/-- **The periodic curve.** A mapping class one of whose positive powers is, in the chart, a
parabolic twist word fixes an essential curve up to isotopy. -/
theorem hasPeriodicCurve [T2Space M] (hor : IsOrientationPreserving oc o ψ)
    {φ : MappingClassGroup o (P : Set M)} {m : ℕ} (hm : 0 < m)
    (f : markedDiffeomorphismGroup o (P : Set M)) (hfφ : MappingClassGroup.mk o _ f = φ ^ m)
    (hf : ∀ p ∈ P, (f : M ≃ₜ M) p = p) {w : FreeGroup Bool} (hw : TwistMonodromy.IsParabolic w)
    (hfw : twistHom oc w = MappingClassGroup.mk oc _ (hψ.readMarked hor f hf)) :
    HasPeriodicCurve φ := by
  obtain ⟨v, hv, h, a, hh, hfix, htwo⟩ := exists_fixed_circle oc hw
  set g := hψ.readMarked hor f hf
  have hgv : MappingClassGroup.mk oc _ g = MappingClassGroup.mk oc _ v := by rw [← hfw, hv]
  obtain ⟨F, G, hF, hG, hGF, hFG, hPF, hF0, hF1⟩ := MappingClassGroup.mk_eq_mk_iff.1 hgv
  let K : ℝ → ℂ ≃ₜ ℂ := fun s =>
    { toFun := fun z => (g : ℂ ≃ₜ ℂ) (F (1 - s, z))
      invFun := fun z => G (1 - s, (g : ℂ ≃ₜ ℂ).symm z)
      left_inv := fun z => by simp [hGF]
      right_inv := fun z => by simp [hFG]
      continuous_toFun := (g : ℂ ≃ₜ ℂ).continuous.comp
        (hF.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_invFun := hG.continuous.comp
        (continuous_const.prodMk (g : ℂ ≃ₜ ℂ).symm.continuous) }
  have hK : ∀ s, K s ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ := fun s =>
    ⟨g.2.1.1.comp (hF.comp (contMDiff_const.prodMk contMDiff_id)),
      hG.comp (contMDiff_const.prodMk g.2.1.2)⟩
  let c := hψ.pushCurve h hh (SimpleClosedCurve.roundCircle a (6 / 5) (by norm_num))
  let Φ : ℝ → SimpleClosedCurve (𝓡 2) M := fun s =>
    hψ.pushCurve (K s * h) (mul_mem (hK s) hh)
      (SimpleClosedCurve.roundCircle a (6 / 5) (by norm_num))
  have hcirc : ∀ t : ℝ,
      ‖(SimpleClosedCurve.roundCircle a (6 / 5) (by norm_num)).toFun t - a‖ = 6 / 5 := fun t => by
    simp [SimpleClosedCurve.roundCircle, SimpleClosedCurve.norm_unitCircle]
  refine ⟨m, hm, f, hfφ, c, Φ 1,
    hψ.isEssentialRel_pushCurve hh (by norm_num) (fun z hz => (hfix z hz).2) htwo, ?_,
    Φ, ?_, fun s => ?_, funext fun t => ?_, rfl⟩
  · show range _ = _
    rw [SimpleClosedCurve.range, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show ψ ((g : ℂ ≃ₜ ℂ) (F (1 - 1, _))) = (f : M ≃ₜ M) (ψ _)
    rw [sub_self, hF0]
    exact hψ.apply_read _ hf _
  · exact hψ.contMDiff.comp (g.2.1.1.comp (hF.comp ((contMDiff_const.sub contMDiff_fst).prodMk
      ((hh.1.comp (SimpleClosedCurve.roundCircle a (6 / 5) (by norm_num)).contMDiff_toFun).comp
        contMDiff_snd))))
  · rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ hmem
    obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
    rw [hP] at hmem
    rcases hmem with hp | ⟨q, hq, hqe⟩
    · have : p ∈ range ψ := ⟨_, hp⟩
      rw [hr] at this
      exact this rfl
    · refine (hfix _ (hcirc t)).2 ?_
      have he : (g : ℂ ≃ₜ ℂ) (F (1 - s, h _)) = q := (hψ.isOpenEmbedding.injective hqe).symm
      have h1 : F (1 - s, h _) = q := (g : ℂ ≃ₜ ℂ).injective
        (he.trans (hψ.read_apply_point _ hf (Finset.mem_coe.1 hq)).symm)
      have h2 : h ((SimpleClosedCurve.roundCircle a (6 / 5) (by norm_num)).toFun t) = q := by
        rw [← hGF (1 - s) (h _), h1]
        exact (congrArg (fun z => G (1 - s, z)) (hPF (1 - s) q hq).symm).trans (hGF _ _)
      rw [h2]
      exact Finset.mem_coe.1 hq
  · show ψ ((g : ℂ ≃ₜ ℂ) (F (1 - 0, h _))) = ψ (h _)
    rw [sub_zero, hF1]
    simp [(hfix _ (hcirc t)).1]

end IsPlaneChart

end Canon.FourPuncturedSphere

end
