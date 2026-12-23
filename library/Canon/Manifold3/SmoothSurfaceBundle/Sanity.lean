/-
Tests for smooth surface bundles over the circle.
-/
import Canon.Lemmas.CircleFibration.SmoothTorus
import Canon.Manifold3.Models.SolidTorus
import Canon.Manifold3.SmoothlyFibred
import Canon.Manifold3.SmoothSurfaceBundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tests for `Manifold3.IsSmoothSurfaceBundle`

* Link: a class is smoothly fibred exactly when such a bundle induces it.
* Properties: a bundle is smooth and open; on a compact nonempty manifold it is surjective.
* Fibres: on a compact manifold each fibre is homeomorphic to a compact smooth surface.
* Examples: the projections of the solid torus, with disc fibre, and of the three-torus, with
  torus fibre; the squared projection of the three-torus, a bundle with non-trivial monodromy,
  which exchanges the two components of its fibre, so that it is no product over the circle.
* Non-examples: a constant map; a map constant on one of two components; the projection of the
  three-torus without a point, a smooth submersion that is not locally trivial; the projection of
  the three-torus turned by `|Im w|`, which is a topological bundle with tori as fibres and is not
  smooth; the projection followed by the homeomorphism `z ↦ z exp (i Im z)` of the circle, a
  smooth map and topological bundle that is no submersion over `-1`.
-/

namespace Manifold3.SmoothSurfaceBundleSanity

open Bundle Topology
open scoped Manifold ContDiff

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {f : N → Circle}

/-- Link.  A class is smoothly fibred exactly when some smooth surface bundle induces it. -/
theorem isSmoothlyFibred_iff {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    IsSmoothlyFibred φ ↔ ∃ p : C(N, Circle), IsSmoothSurfaceBundle p ∧
      ∀ γ, Circle.windingNumber (p x₀) (FundamentalGroup.map p x₀ γ) = φ γ :=
  Iff.rfl

/-- Property.  A smooth surface bundle is a smooth map. -/
theorem contMDiff (h : IsSmoothSurfaceBundle f) : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ f := by
  intro x
  obtain ⟨F, _, _, _, e, hb, he, -⟩ := h (f x)
  have hx : x ∈ e.source := e.mem_source.2 hb
  have hfst : ContMDiffAt (𝓡∂ 3) (𝓡 1) ∞ (fun y => (e y).1) x :=
    contMDiff_fst.contMDiffAt.comp x (he.contMDiffAt (e.open_source.mem_nhds hx))
  refine hfst.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact (e.coe_fst hy).symm

/-- Property.  A smooth surface bundle is an open map. -/
theorem isOpenMap (h : IsSmoothSurfaceBundle f) : IsOpenMap f :=
  isOpenMap_iff_nhds_le.2 fun x => by
    obtain ⟨F, _, _, _, e, hb, -, -⟩ := h (f x)
    exact (e.map_proj_nhds (e.mem_source.2 hb)).ge

/-- Property.  On a compact nonempty manifold a smooth surface bundle is surjective. -/
theorem surjective [CompactSpace N] [Nonempty N] (h : IsSmoothSurfaceBundle f) :
    Function.Surjective f := by
  have h1 : IsClopen (Set.range f) :=
    ⟨(isCompact_range (contMDiff h).continuous).isClosed, (isOpenMap h).isOpen_range⟩
  exact Set.range_eq_univ.1 (h1.eq_univ (Set.range_nonempty f))

/-- Property.  On a compact manifold every fibre of a smooth surface bundle is homeomorphic to a
compact smooth surface. -/
theorem exists_compact_surface_fibre [CompactSpace N] (h : IsSmoothSurfaceBundle f) (b : Circle) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) ∞ F), CompactSpace F ∧ Nonempty (f ⁻¹' {b} ≃ₜ F) := by
  obtain ⟨F, iT, iC, iM, e, hb, -, -⟩ := h b
  have : CompactSpace (f ⁻¹' {b} : Set N) :=
    isCompact_iff_compactSpace.1
      (isClosed_singleton.preimage (contMDiff h).continuous).isCompact
  exact ⟨F, iT, iC, iM, (e.preimageSingletonHomeomorph hb).compactSpace,
    ⟨e.preimageSingletonHomeomorph hb⟩⟩

/-- The trivialisation of the projection of the solid torus over the whole circle. -/
noncomputable def angleTrivialization :
    Trivialization (Manifold.ClosedBall 2) SolidTorus.angle where
  toOpenPartialHomeomorph := SolidTorus.ofProd.symm.toHomeomorph.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := Set.univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- Example.  The projection of the solid torus, with the disc as fibre. -/
theorem isSmoothSurfaceBundle_solidTorus : IsSmoothSurfaceBundle SolidTorus.angle :=
  fun b => ⟨Manifold.ClosedBall 2, inferInstance, inferInstance, inferInstance,
    angleTrivialization, Set.mem_univ b, SolidTorus.ofProd.symm.contMDiff.contMDiffOn,
    SolidTorus.ofProd.contMDiff.contMDiffOn⟩

/-- Example.  The projection of the three-torus, with the torus as fibre. -/
theorem isSmoothSurfaceBundle_threeTorus :
    IsSmoothSurfaceBundle Manifold.ThreeTorusOverHalfSpace.proj :=
  fun b => ⟨Manifold.TorusOverHalfSpace, inferInstance, inferInstance, inferInstance,
    Manifold.ThreeTorusOverHalfSpace.trivialization, Set.mem_univ b,
    Manifold.ThreeTorusOverHalfSpace.contMDiffOn_trivialization⟩

/-- The three-torus over the half-space. -/
abbrev Torus : Type := Manifold.ThreeTorusOverHalfSpace

/-- A point of the three-torus. -/
noncomputable def point : Torus :=
  Manifold.ThreeTorusOverHalfSpace.ofProd (1, Manifold.TorusOverHalfSpace.mk 1 1)

/-- The square of the projection of the three-torus. -/
noncomputable def squared (p : Torus) : Circle :=
  Manifold.ThreeTorusOverHalfSpace.proj p * Manifold.ThreeTorusOverHalfSpace.proj p

/-- The square root with positive real part. -/
noncomputable def root (u : Circle) : Circle :=
  Circle.exp (Complex.arg (u : ℂ) / 2)

/-- The root squares to the point. -/
theorem root_mul_root (u : Circle) : root u * root u = u := by
  rw [root, ← Circle.exp_add, add_halves]
  exact Circle.exp_arg u

/-- Off `-1` the root has positive real part. -/
theorem root_re_pos {u : Circle} (hu : (u : ℂ) ∈ Complex.slitPlane) : 0 < ((root u : ℂ)).re := by
  rw [root, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h1 := Complex.neg_pi_lt_arg (u : ℂ)
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi (u : ℂ)) (Complex.slitPlane_arg_ne_pi hu)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- A square lies off `-1` exactly when the point has non-zero real part. -/
theorem mul_self_mem_slitPlane_iff (v : Circle) :
    ((v * v : Circle) : ℂ) ∈ Complex.slitPlane ↔ (v : ℂ).re ≠ 0 := by
  have hn := Circle.normSq_coe v
  rw [Complex.normSq_apply] at hn
  rw [Circle.coe_mul, Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im]
  constructor
  · rintro (h | h) h0
    · rw [h0] at h
      nlinarith [mul_self_nonneg (v : ℂ).im]
    · exact h (by rw [h0]; ring)
  · intro h
    by_cases hi : (v : ℂ).im = 0
    · exact Or.inl (by rw [hi]; nlinarith [mul_self_pos.2 h])
    · exact Or.inr (by
        rw [show (v : ℂ).re * (v : ℂ).im + (v : ℂ).im * (v : ℂ).re = 2 * ((v : ℂ).re * (v : ℂ).im)
          by ring]
        exact mul_ne_zero two_ne_zero (mul_ne_zero h hi))

/-- The two signs, one for each component of the fibre. -/
noncomputable def sign : Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace → Circle :=
  Sum.elim (fun _ => 1) fun _ => Circle.exp Real.pi

/-- The complex value of a half turn. -/
theorem coe_exp_pi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The trivialisation of the squared projection off `-b * b`. -/
noncomputable def squaredTrivialization (b : Circle) :
    Trivialization (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace) squared where
  toFun p := (squared p,
    if 0 < ((Manifold.ThreeTorusOverHalfSpace.proj p * b⁻¹ : Circle) : ℂ).re then
      Sum.inl (Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).2
    else Sum.inr (Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).2)
  invFun q := Manifold.ThreeTorusOverHalfSpace.ofProd
    (sign q.2 * root (q.1 * (b * b)⁻¹) * b, Sum.elim id id q.2)
  source := squared ⁻¹' {w | ((w * (b * b)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  target := {w : Circle | ((w * (b * b)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane} ×ˢ Set.univ
  map_source' p hp := ⟨hp, trivial⟩
  map_target' q hq := by
    have h : squared (Manifold.ThreeTorusOverHalfSpace.ofProd
        (sign q.2 * root (q.1 * (b * b)⁻¹) * b, Sum.elim id id q.2)) = q.1 := by
      have hs : sign q.2 * sign q.2 = 1 := by
        rcases q.2 with t | t <;> refine Circle.ext ?_ <;> simp [sign]
      simp only [squared, Manifold.ThreeTorusOverHalfSpace.proj, ContinuousMap.coe_mk,
        Diffeomorph.symm_apply_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (sign q.2), hs, one_mul, root_mul_root,
        inv_mul_cancel_right]
    rw [Set.mem_preimage, h]
    exact hq.1
  left_inv' p hp := by
    set v : Circle := Manifold.ThreeTorusOverHalfSpace.proj p * b⁻¹ with hv
    have hu : squared p * (b * b)⁻¹ = v * v := by
      rw [squared, hv, mul_inv, mul_mul_mul_comm]
    have hre : (v : ℂ).re ≠ 0 := (mul_self_mem_slitPlane_iff v).1 (hu ▸ hp)
    have hr := root_re_pos (hu ▸ hp : ((v * v : Circle) : ℂ) ∈ Complex.slitPlane)
    have hrr : (root (v * v) : ℂ) = v ∨ (root (v * v) : ℂ) = -v := mul_self_eq_mul_self_iff.1 (by
      rw [← Circle.coe_mul, ← Circle.coe_mul, root_mul_root])
    have hp' : Manifold.ThreeTorusOverHalfSpace.ofProd (v * b,
        (Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).2) = p := by
      rw [hv, inv_mul_cancel_right]
      exact Manifold.ThreeTorusOverHalfSpace.ofProd.apply_symm_apply p
    simp only [hu]
    split_ifs with h
    · have : root (v * v) = v := by
        rcases hrr with h1 | h1
        · exact Circle.ext h1
        · rw [h1, Complex.neg_re] at hr
          linarith
      simpa [sign, this] using hp'
    · have : Circle.exp Real.pi * root (v * v) = v := by
        rcases hrr with h1 | h1
        · rw [h1] at hr
          exact absurd hr h
        · exact Circle.ext (by rw [Circle.coe_mul, coe_exp_pi, h1]; simp)
      simpa [sign, this] using hp'
  right_inv' q hq := by
    obtain ⟨w, x⟩ := q
    have hr := root_re_pos hq.1
    have hw : ∀ c : Circle, c * c = 1 →
        c * root (w * (b * b)⁻¹) * b * (c * root (w * (b * b)⁻¹) * b) = w := fun c hc => by
      rw [mul_mul_mul_comm, mul_mul_mul_comm c, hc, one_mul, root_mul_root, inv_mul_cancel_right]
    rcases x with t | t
    · have h1 := hw 1 (one_mul 1)
      simp only [one_mul] at h1
      simp [squared, Manifold.ThreeTorusOverHalfSpace.proj, sign, hr, h1, -mul_inv_rev]
    · have h1 := hw (Circle.exp Real.pi) (Circle.ext (by simp))
      have h2 : ¬ 0 < ((Circle.exp Real.pi * root (w * (b * b)⁻¹) : Circle) : ℂ).re := by
        rw [Circle.coe_mul, coe_exp_pi]
        simp [hr.le, -mul_inv_rev]
      simp [squared, Manifold.ThreeTorusOverHalfSpace.proj, sign, h1, -mul_inv_rev, -Circle.coe_exp,
        -Circle.coe_mul, h2]
  open_source := (Complex.isOpen_slitPlane.preimage (by fun_prop)).preimage
    (Manifold.ThreeTorusOverHalfSpace.proj.continuous.mul
      Manifold.ThreeTorusOverHalfSpace.proj.continuous)
  open_target := (Complex.isOpen_slitPlane.preimage (by fun_prop)).prod isOpen_univ
  continuousOn_toFun := by
    have hv : Continuous fun p : Torus =>
        ((Manifold.ThreeTorusOverHalfSpace.proj p * b⁻¹ : Circle) : ℂ).re := by fun_prop
    have ht := continuous_snd.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.continuous
    refine ((Manifold.ThreeTorusOverHalfSpace.proj.continuous.mul
      Manifold.ThreeTorusOverHalfSpace.proj.continuous).continuousOn).prodMk ?_
    refine ContinuousOn.if (fun p hp => ?_) ((continuous_inl.comp ht).continuousOn)
      ((continuous_inr.comp ht).continuousOn)
    exfalso
    have h0 : (0 : ℝ) = ((Manifold.ThreeTorusOverHalfSpace.proj p * b⁻¹ : Circle) : ℂ).re :=
      frontier_lt_subset_eq continuous_const hv hp.2
    refine (mul_self_mem_slitPlane_iff _).1 ?_ h0.symm
    have := hp.1
    rwa [Set.mem_preimage, Set.mem_ofPred_eq, squared, mul_inv, mul_mul_mul_comm] at this
  continuousOn_invFun := by
    refine Manifold.ThreeTorusOverHalfSpace.ofProd.continuous.comp_continuousOn ?_
    have hsign : Continuous sign := continuous_const.sumElim continuous_const
    have hel : Continuous (Sum.elim id id :
        Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace → _) :=
      continuous_id.sumElim continuous_id
    refine ((((hsign.comp continuous_snd).continuousOn).mul ?_).mul continuousOn_const).prodMk
      (hel.comp continuous_snd).continuousOn
    intro q hq
    refine (Circle.exp.continuous.continuousAt.comp
      (ContinuousAt.div_const ?_ 2)).continuousWithinAt
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hq.1) (by fun_prop)
  baseSet := {w | ((w * (b * b)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  open_baseSet := Complex.isOpen_slitPlane.preimage (by fun_prop)
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- Example.  The squared projection of the three-torus is a smooth surface bundle with two tori
as fibre. -/
theorem isSmoothSurfaceBundle_squared : IsSmoothSurfaceBundle squared := by
  intro b
  set a : Circle := root b with ha
  refine ⟨_, inferInstance, inferInstance, inferInstance, squaredTrivialization a, ?_, ?_, ?_⟩
  · show ((b * (a * a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [ha, root_mul_root, mul_inv_cancel, Circle.coe_one]
    exact Complex.one_mem_slitPlane
  · intro p hp
    have hproj : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ Manifold.ThreeTorusOverHalfSpace.proj :=
      contMDiff_fst.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff
    have ht : ContMDiff (𝓡∂ 3) (𝓡∂ 2) ∞
        fun p : Torus => (Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).2 :=
      contMDiff_snd.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff
    let v : Torus → ℝ := fun p =>
      ((Manifold.ThreeTorusOverHalfSpace.proj p * a⁻¹ : Circle) : ℂ).re
    have hv : Continuous v := by fun_prop
    have hne : v p ≠ 0 := (mul_self_mem_slitPlane_iff _).1 (by
      have h : ((squared p * (a * a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := hp
      rwa [squared, mul_inv, mul_mul_mul_comm] at h)
    have hsq : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ squared := hproj.mul hproj
    refine ContMDiffAt.contMDiffWithinAt (hsq.contMDiffAt.prodMk ?_)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ((ContMDiff.inr.comp ht).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hv continuous_const).mem_nhds h] with y hy
      exact if_neg (not_lt.2 hy.le)
    · refine ((ContMDiff.inl.comp ht).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hv).mem_nhds h] with y hy
      exact if_pos hy
  · intro q hq
    have hmul : ContMDiffAt ((𝓡 1).prod (𝓡∂ 2)) (𝓡 1) ∞
        (fun q : Circle × (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace) =>
          q.1 * (a * a)⁻¹) q :=
      contMDiffAt_fst.mul contMDiffAt_const
    refine ContMDiffAt.contMDiffWithinAt
      (Manifold.ThreeTorusOverHalfSpace.ofProd.contMDiff.contMDiffAt.comp q ?_)
    have hsign : ContMDiff (𝓡∂ 2) (𝓡 1) ∞ sign := contMDiff_const.sumElim contMDiff_const
    have hel : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Sum.elim id id :
        Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace → _) :=
      contMDiff_id.sumElim contMDiff_id
    refine (((hsign.comp contMDiff_snd).contMDiffAt.mul ?_).mul contMDiffAt_const).prodMk
      (hel.comp contMDiff_snd).contMDiffAt
    have harg : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im / 2)
        (((q.1 * (a * a)⁻¹ : Circle)) : ℂ) :=
      ((Complex.imCLM.contDiff.contDiffAt).comp _
        ((Complex.contDiffAt_log hq.1).restrict_scalars ℝ)).div_const 2
    have hw : ContMDiffAt ((𝓡 1).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : Circle × (Manifold.TorusOverHalfSpace ⊕ Manifold.TorusOverHalfSpace) =>
          ((q.1 * (a * a)⁻¹ : Circle) : ℂ)) q :=
      haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      (contMDiff_coe_sphere (E := ℂ) (n := 1)).contMDiffAt.comp q hmul
    exact (contMDiff_circleExp.contMDiffAt.comp q
      (harg.contMDiffAt.comp q hw)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp [root, Complex.log_im])

/-- The squared projection has no trivialisation over the whole circle: it is no product. -/
theorem squared_baseSet_ne_univ {F : Type} [TopologicalSpace F] (e : Trivialization F squared) :
    e.baseSet ≠ Set.univ := by
  intro h
  have : ConnectedSpace Torus :=
    Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.surjective.connectedSpace
      Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.continuous
  have hsrc : ∀ p : Torus, p ∈ e.source := fun p => e.mem_source.2 (h ▸ Set.mem_univ _)
  have hsurj : Function.Surjective fun p => (e p).2 := fun x =>
    ⟨e.toOpenPartialHomeomorph.symm (1, x), congrArg Prod.snd
      (e.apply_symm_apply (x := (1, x)) (e.mem_target.2 (h ▸ Set.mem_univ _)))⟩
  have hc : Continuous fun p => (e p).2 := continuous_snd.comp
    (continuousOn_univ.1 (e.toOpenPartialHomeomorph.continuousOn.mono fun p _ => hsrc p))
  have : ConnectedSpace F := hsurj.connectedSpace hc
  have : ConnectedSpace (squared ⁻¹' {1} : Set Torus) :=
    (e.preimageSingletonHomeomorph (h ▸ Set.mem_univ _)).symm.surjective.connectedSpace
      (e.preimageSingletonHomeomorph (h ▸ Set.mem_univ _)).symm.continuous
  let g : (squared ⁻¹' {1} : Set Torus) → ℝ := fun p =>
    ((Manifold.ThreeTorusOverHalfSpace.proj p.1 : Circle) : ℂ).re
  let t₀ : Manifold.TorusOverHalfSpace := Manifold.TorusOverHalfSpace.mk 1 1
  have hg : ∀ c : Circle, c * c = 1 → (c : ℂ).re ∈ Set.range g := fun c hc =>
    ⟨⟨Manifold.ThreeTorusOverHalfSpace.ofProd (c, t₀), by
      simp [squared, Manifold.ThreeTorusOverHalfSpace.proj, hc]⟩, by
        simp [g, Manifold.ThreeTorusOverHalfSpace.proj]⟩
  have h0 : (0 : ℝ) ∈ Set.range g := by
    refine (isPreconnected_range (by fun_prop : Continuous g)).Icc_subset
      (hg (Circle.exp Real.pi) (Circle.ext (by simp))) (hg 1 (one_mul 1)) ?_
    simp
  obtain ⟨⟨p, hp⟩, hp0⟩ := h0
  have hn := Circle.normSq_coe (Manifold.ThreeTorusOverHalfSpace.proj p)
  have h2 := congrArg (fun z : Circle => (z : ℂ).re)
    (show Manifold.ThreeTorusOverHalfSpace.proj p * Manifold.ThreeTorusOverHalfSpace.proj p = 1
      from hp)
  rw [Complex.normSq_apply] at hn
  simp only [g] at hp0
  simp only [Circle.coe_mul, Complex.mul_re, Circle.coe_one, Complex.one_re, hp0] at h2 hn
  nlinarith

/-- Non-example.  A constant map of the three-torus is no bundle. -/
theorem not_isSmoothSurfaceBundle_const :
    ¬ IsSmoothSurfaceBundle (fun _ : Torus => (1 : Circle)) := by
  intro h
  have : Nonempty Torus := ⟨point⟩
  have : CompactSpace Torus :=
    Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.compactSpace
  obtain ⟨x, hx⟩ := surjective h (Circle.exp Real.pi)
  have := congrArg (fun z : Circle => (z : ℂ).re) hx
  simp [Circle.coe_exp] at this
  norm_num at this

/-- The map of two three-tori that is constant on the first and the projection on the second. -/
noncomputable def halfConst : Torus ⊕ Torus → Circle :=
  Sum.elim (fun _ => Circle.exp Real.pi) Manifold.ThreeTorusOverHalfSpace.proj

/-- Non-example.  A map that is a projection on one component and constant on the other is no
bundle, though it is one over the circle without the constant value. -/
theorem not_isSmoothSurfaceBundle_halfConst : ¬ IsSmoothSurfaceBundle halfConst := by
  intro h
  have h1 : IsOpen ({Circle.exp Real.pi} : Set Circle) := by
    have := isOpenMap h _ (isOpen_range_inl (X := Torus) (Y := Torus))
    convert this using 1
    ext z
    refine ⟨fun hz => ⟨Sum.inl point, ⟨_, rfl⟩, hz.symm⟩, ?_⟩
    rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    rfl
  have := IsClopen.eq_univ ⟨isClosed_singleton, h1⟩ (Set.singleton_nonempty _)
  have h2 : (1 : Circle) = Circle.exp Real.pi :=
    Set.mem_singleton_iff.1 (this ▸ Set.mem_univ _)
  have := congrArg (fun z : Circle => (z : ℂ).re) h2
  simp [Circle.coe_exp] at this
  norm_num at this

/-- The three-torus without the point `(1, (1, 1))`. -/
noncomputable def punctured : TopologicalSpace.Opens Torus :=
  haveI : T1Space Torus := Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.t1Space
  ⟨{point}ᶜ, isOpen_compl_singleton⟩

/-- The projection of the three-torus without a point. -/
noncomputable def puncturedProj (p : punctured) : Circle :=
  Manifold.ThreeTorusOverHalfSpace.proj p.1

/-- Non-example.  The projection of the three-torus without a point is a submersion that is not
locally trivial: one fibre is not compact and its neighbours are. -/
theorem not_isSmoothSurfaceBundle_puncturedProj : ¬ IsSmoothSurfaceBundle puncturedProj := by
  intro h
  have : T2Space Torus := Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.t2Space
  have : CompactSpace Torus := Manifold.ThreeTorusOverHalfSpace.homeomorphProd.symm.compactSpace
  obtain ⟨F, _, _, _, e, hb, -, -⟩ := h 1
  -- the base set holds a second point
  obtain ⟨b, hbe, hb1⟩ : ∃ b ∈ e.baseSet, b ≠ (1 : Circle) := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((Circle.exp.continuous.tendsto' 0 1 Circle.exp_zero) (e.open_baseSet.mem_nhds hb))
    refine ⟨Circle.exp (min (ε / 2) 1), hball ?_, fun h1 => ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) one_pos)]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
      have h0 : (0 : ℝ) < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
      have h2 := min_le_right (ε / 2) 1
      have hπ := Real.two_le_pi
      rw [hk] at h0 h2
      rcases le_or_gt k 0 with h3 | h3
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast h3
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h3
        nlinarith
  have hbc : IsCompact (puncturedProj ⁻¹' {b}) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have : Subtype.val '' (puncturedProj ⁻¹' {b}) =
        Manifold.ThreeTorusOverHalfSpace.proj ⁻¹' {b} := by
      ext x
      refine ⟨fun ⟨y, hy, hx⟩ => hx ▸ hy, fun hx => ⟨⟨x, fun hxp => ?_⟩, hx, rfl⟩⟩
      have hx' : Manifold.ThreeTorusOverHalfSpace.proj x = b := hx
      rw [Set.mem_singleton_iff.1 hxp] at hx'
      exact hb1 (hx'.symm.trans (by simp [point, Manifold.ThreeTorusOverHalfSpace.proj]))
    rw [this]
    exact (isClosed_singleton.preimage
      Manifold.ThreeTorusOverHalfSpace.proj.continuous).isCompact
  have : CompactSpace (puncturedProj ⁻¹' {b}) := isCompact_iff_compactSpace.1 hbc
  have h1c : IsCompact (puncturedProj ⁻¹' {1}) := isCompact_iff_compactSpace.2
    ((e.preimageSingletonHomeomorph hbe).trans
      (e.preimageSingletonHomeomorph hb).symm).compactSpace
  -- the missing point is a limit of the fibre over `1`
  let γ : ℝ → Torus := fun t => Manifold.ThreeTorusOverHalfSpace.ofProd
    (1, Manifold.TorusOverHalfSpace.mk (Circle.exp t) 1)
  have hγ : Continuous γ := Manifold.ThreeTorusOverHalfSpace.ofProd.continuous.comp
    (continuous_const.prodMk (Manifold.TorusOverHalfSpace.ofProd.continuous.comp
      (Circle.exp.continuous.prodMk continuous_const)))
  have hγ0 : γ 0 = point := by simp [γ, point]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      γ t ∈ Subtype.val '' (puncturedProj ⁻¹' {1}) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with t ht
    refine ⟨⟨γ t, fun hp => ?_⟩, by simp [puncturedProj, γ,
      Manifold.ThreeTorusOverHalfSpace.proj], rfl⟩
    have h1 := congrArg
      (fun x : Torus => (Manifold.TorusOverHalfSpace.ofProd.symm
        (Manifold.ThreeTorusOverHalfSpace.ofProd.symm x).2).1)
      (Set.mem_singleton_iff.1 hp)
    simp [γ, point, Manifold.TorusOverHalfSpace.mk] at h1
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
    have hπ := Real.two_le_pi
    rcases le_or_gt k 0 with h3 | h3
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h3
      nlinarith [ht.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h3
      nlinarith [ht.2]
  obtain ⟨⟨y, hy⟩, -, hy'⟩ := ((h1c.image continuous_subtype_val).isClosed).mem_of_tendsto
    (hγ.tendsto' 0 point hγ0 |>.mono_left nhdsWithin_le_nhds) hev
  exact hy hy'

/-- The projection of the three-torus turned by `|Im w|`, for the coordinate `w` of the second
circle. -/
noncomputable def turned (p : Torus) : Circle :=
  Manifold.ThreeTorusOverHalfSpace.proj p *
    Circle.exp |((Manifold.TorusOverHalfSpace.ofProd.symm
      (Manifold.ThreeTorusOverHalfSpace.ofProd.symm p).2).1 : ℂ).im|

/-- Non-example.  The turned projection is locally trivial with tori as fibres, but it is not
smooth, so it is no smooth surface bundle. -/
theorem not_isSmoothSurfaceBundle_turned : ¬ IsSmoothSurfaceBundle turned := by
  intro h
  have hc : ContMDiff 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun t : ℝ => (Circle.exp t, (1 : Circle)) :=
    (contMDiff_circleExp).prodMk contMDiff_const
  have hT := (contMDiff h).comp (Manifold.ThreeTorusOverHalfSpace.ofProd.contMDiff.comp
    ((contMDiff_const (c := (1 : Circle))).prodMk
      (Manifold.TorusOverHalfSpace.ofProd.contMDiff.comp hc)))
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hC := (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hT
  have hd : DifferentiableAt ℝ (fun t : ℝ => Real.sin |Real.sin t|) 0 := by
    have := (Complex.imCLM.differentiableAt).comp (0 : ℝ)
      ((hC.contDiff.differentiable (by simp)).differentiableAt (x := 0))
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change _ = Complex.im ((turned (Manifold.ThreeTorusOverHalfSpace.ofProd
      (1, Manifold.TorusOverHalfSpace.ofProd (Circle.exp t, 1))) : Circle) : ℂ)
    simp [turned, Manifold.ThreeTorusOverHalfSpace.proj, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
  have hmin : IsLocalMin (fun t : ℝ => Real.sin |Real.sin t|) 0 :=
    Filter.Eventually.of_forall fun t => by
      simpa using Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (Real.sin t))
        ((Real.abs_sin_le_one t).trans (by linarith [Real.two_le_pi]))
  have h0 : HasDerivAt (fun t : ℝ => Real.sin |Real.sin t|) 0 0 := by
    simpa [hmin.deriv_eq_zero] using hd.hasDerivAt
  have h1 : HasDerivWithinAt (fun t : ℝ => Real.sin |Real.sin t|) 1 (Set.Icc 0 1) 0 := by
    have := ((Real.hasDerivAt_sin (Real.sin 0)).comp (0 : ℝ) (Real.hasDerivAt_sin 0))
    simp only [Real.sin_zero, Real.cos_zero, mul_one] at this
    refine this.hasDerivWithinAt.congr (fun t ht => ?_) (by simp)
    simp only [Function.comp_apply]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (ht.2.trans (by linarith [Real.two_le_pi])))]
  have := (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) 0 (by simp)).eq_deriv _ h1
    h0.hasDerivWithinAt
  norm_num at this

/-- The projection of the three-torus followed by the homeomorphism `z ↦ z exp (i Im z)` of
the circle, whose derivative at `-1` is zero. -/
noncomputable def warped (p : Torus) : Circle :=
  Manifold.ThreeTorusOverHalfSpace.proj p *
    Circle.exp ((Manifold.ThreeTorusOverHalfSpace.proj p : Circle) : ℂ).im

/-- Non-example.  The warped projection is smooth and locally trivial, but no section over a
neighbourhood of `-1` is smooth, so it is no smooth surface bundle. -/
theorem not_isSmoothSurfaceBundle_warped : ¬ IsSmoothSurfaceBundle warped := by
  intro h
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨F, _, _, _, e, hb, -, he⟩ := h (Circle.exp Real.pi)
  let x₁ : Torus := Manifold.ThreeTorusOverHalfSpace.ofProd
    (Circle.exp Real.pi, Manifold.TorusOverHalfSpace.mk 1 1)
  have hp₁ : Manifold.ThreeTorusOverHalfSpace.proj x₁ = Circle.exp Real.pi := by
    simp [x₁, Manifold.ThreeTorusOverHalfSpace.proj]
  have hw₁ : warped x₁ = Circle.exp Real.pi := by simp [warped, hp₁]
  have hx₁ : x₁ ∈ e.source := e.mem_source.2 (hw₁ ▸ hb)
  let x : F := (e x₁).2
  have hex : (Circle.exp Real.pi, x) = e x₁ :=
    Prod.ext ((e.coe_fst hx₁).trans hw₁).symm rfl
  have hmem : (Circle.exp Real.pi, x) ∈ e.target := e.mem_target.2 hb
  let q : ℝ → ℂ := fun t =>
    (Manifold.ThreeTorusOverHalfSpace.proj (e.toOpenPartialHomeomorph.symm (Circle.exp t, x)) :
      Circle)
  have hqπ : q Real.pi = -1 := by
    have : e.toOpenPartialHomeomorph.symm (Circle.exp Real.pi, x) = x₁ := by
      rw [hex]
      exact e.toOpenPartialHomeomorph.left_inv hx₁
    simp only [q]
    rw [this, hp₁, coe_exp_pi]
  have hproj : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ Manifold.ThreeTorusOverHalfSpace.proj :=
    contMDiff_fst.comp Manifold.ThreeTorusOverHalfSpace.ofProd.symm.contMDiff
  have hsec : ContMDiff 𝓘(ℝ) ((𝓡 1).prod (𝓡∂ 2)) ∞ fun t : ℝ => (Circle.exp t, x) :=
    contMDiff_circleExp.prodMk contMDiff_const
  have hq : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ q Real.pi :=
    ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hproj).contMDiffAt.comp Real.pi
      ((he.contMDiffAt (e.open_target.mem_nhds hmem)).comp Real.pi hsec.contMDiffAt)
  have hd := ((contMDiffAt_iff_contDiffAt.1 hq).differentiableAt (by simp)).hasDerivAt
  have hl := hd.mul
    (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt Real.pi hd).ofReal_comp.mul_const Complex.I).cexp)
  have hr : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (Real.pi * Complex.I) * (1 * Complex.I)) Real.pi :=
    ((hasDerivAt_id Real.pi).ofReal_comp.mul_const Complex.I).cexp
  have hev : (fun t : ℝ => Complex.exp (t * Complex.I)) =ᶠ[nhds Real.pi]
      fun t => q t * Complex.exp ((q t).im * Complex.I) := by
    filter_upwards [Circle.exp.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hb)] with t ht
    have := congrArg (fun z : Circle => (z : ℂ))
      (e.proj_symm_apply ((e.mem_target (x := (Circle.exp t, x))).2 ht))
    simpa [warped, q, Circle.coe_exp] using this.symm
  have := congrArg Complex.im ((hl.congr_of_eventuallyEq hev).unique hr)
  simp [hqπ, Complex.exp_pi_mul_I] at this

end Manifold3.SmoothSurfaceBundleSanity
