import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The real axis is framed for every framing of the plane

Let `τ` be a framing of the complex plane: a continuous family of real-linear isomorphisms `τ_x`
of the plane, one for each point `x`.  The Gauss map of the real axis sends the point `x` of the
axis to the line orthogonal to `τ_x 1`.  It is continuous, because the framing is, and the axis
contracts to the origin; so the Gauss map is homotopic to the constant map at its value at the
origin, and the real axis is a framed submanifold of the framed plane whatever the framing is.
The continuity of the framing in the point is what makes this work: a family of isomorphisms
that jumps along the axis has a Gauss map that jumps.

## Main results

* `HigherTangle.StableFraming.continuous_equivAt_apply`: a framing of a vector space, applied to
  a fixed vector, depends continuously on the point.
* `HigherTangle.StableFraming.gaussPlane_realAxis`: the Gauss plane of the real axis.
* `HigherTangle.nonempty_framing_realAxis`: the real axis is framed, with the Gauss plane at the
  origin as its base line.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

namespace HigherTangle

open StarProjection Module

/-- A framing of a vector space, as a manifold modelled on itself, applied to a fixed vector of
the space and a fixed vector of the stabilising space, depends continuously on the point. -/
theorem StableFraming.continuous_equivAt_apply {E W V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (τ : StableFraming 𝓘(ℝ, E) E W V) (v : E) (w : W) :
    Continuous fun x : E => τ.equivAt x (v, w) := by
  have h1 : Continuous fun x : E =>
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm (x, v), w) :
        TangentBundle 𝓘(ℝ, E) E × W) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).prodMk continuous_const
  exact τ.2.1.comp h1

/-- The real axis of the complex plane is the real line spanned by `1`. -/
theorem realAxis_eq_span : {z : ℂ | z.im = 0} = ((ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ) : Set ℂ) := by
  ext z
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨z.re, Complex.ext (by simp) (by simp [h])⟩
  · rintro ⟨a, rfl⟩
    simp

/-- The orthogonal complement of the real axis is a line. -/
theorem finrank_orthogonal_span_one : finrank ℝ (ℝ ∙ (1 : ℂ))ᗮ = 1 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (1 : ℂ))
  rw [finrank_span_singleton one_ne_zero, Complex.finrank_real_complex] at h
  omega

/-- The tangent space of the real axis at each of its points is the real axis. -/
theorem tangentSpaceAt_realAxis {x : ℂ} (hx : x.im = 0) :
    tangentSpaceAt 𝓘(ℝ, ℂ) {z : ℂ | z.im = 0} x = ℝ ∙ (1 : ℂ) := by
  rw [tangentSpaceAt_self, realAxis_eq_span]
  refine tangentSpace_submodule _ ?_
  rw [← SetLike.mem_coe, ← realAxis_eq_span]
  exact hx

/-- The Gauss plane of the real axis at the point `x`, for a framing `τ` of the plane, is the
line orthogonal to the image of `1` under `τ_x`. -/
theorem StableFraming.gaussPlane_realAxis (τ : StableFraming 𝓘(ℝ, ℂ) ℂ (Fin 0 → ℝ) ℂ) {x : ℂ}
    (hx : x.im = 0) :
    τ.gaussPlane {z : ℂ | z.im = 0} x = (ℝ ∙ τ.equivAt x ((1 : ℂ), 0))ᗮ := by
  have h : ((tangentSpaceAt 𝓘(ℝ, ℂ) {z : ℂ | z.im = 0} x).prod ⊤).map
      (τ.equivAt x : TangentSpace 𝓘(ℝ, ℂ) x × (Fin 0 → ℝ) →ₗ[ℝ] ℂ) =
      ℝ ∙ τ.equivAt x ((1 : ℂ), 0) := by
    rw [tangentSpaceAt_realAxis hx]
    have hsmul : ∀ (a : ℝ) (w : Fin 0 → ℝ), τ.equivAt x (a • (1 : ℂ), w) =
        a • τ.equivAt x ((1 : ℂ), 0) := fun a w => by
      rw [← map_smul]
      exact congrArg (τ.equivAt x) (Prod.ext rfl (Subsingleton.elim _ _))
    ext u
    rw [Submodule.mem_map, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨(v : ℂ), w⟩, ⟨(hv : v ∈ (ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ)), -⟩, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨a, (hsmul a w).symm⟩
    · rintro ⟨a, rfl⟩
      have ha : a • (1 : ℂ) ∈ (ℝ ∙ (1 : ℂ) : Submodule ℝ ℂ) :=
        Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
      exact ⟨(a • (1 : ℂ), 0), ⟨ha, trivial⟩, hsmul a 0⟩
  rw [StableFraming.gaussPlane, h]

/-- For a non-zero complex number `g`, the number `-g / conj g` lies on the unit circle. -/
theorem norm_neg_div_conj {g : ℂ} (hg : g ≠ 0) : ‖-g / conj g‖ = 1 := by
  rw [norm_div, norm_neg, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hg)]

/-- For a non-zero complex number `g`, the projection `lineProj (-g / conj g)` is the orthogonal
projection onto the line orthogonal to `g`. -/
theorem range_lineProj_neg_div_conj {g : ℂ} (hg : g ≠ 0) :
    (lineProj (-g / conj g)).range = (ℝ ∙ g)ᗮ := by
  have hP := isStarProjection_lineProj (norm_neg_div_conj hg)
  have hcg : conj g ≠ 0 := (map_ne_zero _).mpr hg
  have key : ∀ u : ℂ, lineProj (-g / conj g) u = u ↔ inner ℝ g u = 0 := by
    intro u
    rw [lineProj_apply, Complex.inner]
    constructor
    · intro h
      have h2 : conj g * u + g * conj u = 0 := by
        field_simp at h
        linear_combination -h
      have h3 := congrArg Complex.re h2
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.zero_re] at h3
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith
    · intro h
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
      have h2 : conj g * u + g * conj u = 0 := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.zero_re]
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.zero_im]
          ring
      field_simp
      linear_combination -h2
  ext u
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · rintro ⟨y, rfl⟩
    refine (key _).mp ?_
    have := congrArg (fun f : ℂ →L[ℝ] ℂ => f y) hP.isIdempotentElem.eq
    simpa using this
  · intro h
    exact ⟨u, (key u).mpr h⟩

/-- The real axis is a framed submanifold of codimension one of the complex plane for every
framing `τ` of the plane, with the Gauss plane at the origin as its base line: the Gauss map of
the axis is continuous, because the framing is, and the axis contracts to the origin. -/
theorem nonempty_framing_realAxis (τ : StableFraming 𝓘(ℝ, ℂ) ℂ (Fin 0 → ℝ) ℂ) :
    Nonempty (Framing τ 1 {z : ℂ | z.im = 0} (τ.gaussPlane {z : ℂ | z.im = 0} 0)) := by
  set g : ℂ → ℂ := fun x => τ.equivAt x ((1 : ℂ), 0) with hg
  have hg0 : ∀ x, g x ≠ 0 := by
    intro x h
    have h1 := (τ.equivAt x).injective (h.trans (map_zero (τ.equivAt x)).symm)
    have h2 : (1 : ℂ) = 0 := congrArg Prod.fst h1
    exact one_ne_zero h2
  have hgc : Continuous g := τ.continuous_equivAt_apply 1 0
  have hc : Continuous fun x : ℂ => -g x / conj (g x) :=
    hgc.neg.div (Complex.continuous_conj.comp hgc) fun x => (map_ne_zero _).mpr (hg0 x)
  refine ⟨{
    isSubmanifold := fun x _ => by
      obtain ⟨F, hF⟩ :=
        exists_isLocalEquation_submodule (ℝ ∙ (1 : ℂ)) finrank_orthogonal_span_one x
      refine ⟨F, isLocalEquationAt_self_iff.mpr ?_⟩
      rw [realAxis_eq_span]
      exact hF
    toFun := fun x t =>
      ⟨lineProj (-g ((1 - (t : ℝ)) • (x : ℂ)) / conj (g ((1 - (t : ℝ)) • (x : ℂ)))),
        isStarProjection_lineProj (norm_neg_div_conj (hg0 _)),
        finrank_range_lineProj (norm_neg_div_conj (hg0 _))⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_lineProj.comp (hc.comp ?_)
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst)
    map_zero := fun x => by
      show (lineProj _).range = _
      rw [range_lineProj_neg_div_conj (hg0 _), τ.gaussPlane_realAxis x.2]
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, hg]
    map_one := fun x => by
      show (lineProj _).range = _
      rw [range_lineProj_neg_div_conj (hg0 _), τ.gaussPlane_realAxis (x := 0) Complex.zero_im]
      simp only [Set.Icc.coe_one, sub_self, zero_smul, hg] }⟩

end HigherTangle
