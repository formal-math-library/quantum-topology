/-
Tests for oriented mapping tori of diffeomorphisms.
-/
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Manifold3.MappingTorus.NotSmooth
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Tests for `Manifold3.IsMappingTorus`

* The helper `Manifold3.realLine`: the orientation of the line in which positive numbers are
  positive.
* A computed model: the integers form a manifold of dimension zero, and the real line is the
  mapping torus of their shift `n ↦ n + 1` through the map `(n, t) ↦ t - n`.  The maps
  `(n, t) ↦ n - t` (orientation reversed), `(n, t) ↦ t` (fibres too large) and `(n, t) ↦ t + n`
  (gluing in the wrong direction) do not exhibit the line as this mapping torus: among the maps
  `(n, t) ↦ u * t + v * n` exactly those with `u > 0` and `v = -u` do.  The line is not the
  mapping torus of the identity of the integers.  Followed by the increasing bijection
  `s ↦ 2 s + s |s|`, which is not smooth, the map `(n, t) ↦ t - n` stops exhibiting it.
* Properties: the gluing rule and the fibres of a presenting map; the description of the
  mapping torus by the orbits of the integers on `S × ℝ`, without the quotient space; the
  inclusion of the fibre is homotopic to its composite with the diffeomorphism; uniqueness up to
  orientation-preserving diffeomorphism; the orientation is determined by the presenting map;
  the diffeomorphism has to preserve the orientation of the fibre; dimension; compactness; the
  inverse diffeomorphism and the reversed orientations.
* Existence: the mapping torus of an orientation-preserving diffeomorphism of any oriented
  manifold, carried by the topological mapping torus.
* Closed surfaces: every integer matrix of determinant one acts on the torus by an
  orientation-preserving diffeomorphism, which has a compact oriented mapping torus; among
  these is the elliptic involution, of order two.  Exchanging the two factors of the torus
  reverses orientation, and this diffeomorphism has no oriented mapping torus.
* Products with the circle: `S × Circle`, with the counterclockwise circle, is the mapping torus
  of the identity of `S` through `(x, t) ↦ (x, exp (2πit))`, and not with the clockwise circle
  or through the map that winds twice;
  the mapping tori of the identity are exactly the oriented manifolds diffeomorphic to this
  product; the three-torus is the mapping torus of the identity of the torus.
-/

namespace Manifold3

open scoped Manifold ContDiff Topology
open Module

section RealLine

/-- Value. The standard orientation of the real line is the orientation of every basis of the
line whose vector is a positive number. -/
theorem realLine_toFun_eq_of_pos (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) (hb : ∀ i, 0 < b i)
    (t : ℝ) : realLine.toFun t = b.orientation := by
  change ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation =
    b.orientation
  rw [Basis.orientation_eq_iff_det_pos]
  have hcard : Fintype.card (Fin (finrank ℝ ℝ)) = 1 := by simp
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hcard
  have huniq : ∀ i : Fin (finrank ℝ ℝ), i = i₀ := hi₀
  rw [Basis.det_apply, Matrix.det_eq_elem_of_card_eq_one hcard i₀]
  simp only [Basis.toMatrix_apply, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    Basis.singleton_repr]
  exact hb i₀

/-- Value. Translations of the line preserve its standard orientation and the reflection
`t ↦ -t` reverses it. -/
theorem realLine_preserves_add_reverses_neg (s : ℝ) :
    realLine.Preserves realLine (fun t : ℝ => t + s) ∧
      realLine.Reverses realLine (fun t : ℝ => -t) :=
  ⟨fun t => preservesAt_realLine_add s t, fun t => preservesAt_neg_realLine_neg t⟩

end RealLine

section IntegerModel

open IntegerModel

attribute [local instance] IntegerModel.chartedSpace IntegerModel.isManifold

/-- Example, computed. The real line is the mapping torus of the shift `n ↦ n + 1` of the
integers (a manifold of dimension zero, every point with the sign `+`): the map
`(n, t) ↦ t - n` glues `(n, t)` to `(n + 1, t + 1)` and to nothing else, is a local
diffeomorphism, and is increasing in `t`. -/
theorem isMappingTorusMap_integerShift :
    IsMappingTorusMap IntegerModel.orientation IntegerModel.shift realLine
      (fun a : ℤ × ℝ => a.2 - a.1) := by
  have h : (fun a : ℤ × ℝ => a.2 - a.1) = affine 1 (-1) := by
    funext a
    simp only [affine]
    ring
  rw [h]
  exact ⟨exists_homeomorph_affine one_ne_zero, isLocalDiffeomorph_affine (-1) one_ne_zero,
    preserves_affine_of_pos (-1) one_pos _⟩

/-- Example, computed, with the orientation of the line given independently: the line oriented
by any basis whose vector is a positive number is the mapping torus of the shift of the
integers through `(n, t) ↦ t - n`. -/
theorem isMappingTorusMap_integerShift_basis (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ)
    (hb : ∀ i, 0 < b i) :
    IsMappingTorusMap IntegerModel.orientation IntegerModel.shift
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation) (fun a : ℤ × ℝ => a.2 - a.1) := by
  have h : Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) b.orientation = realLine :=
    Manifold.Orientation.ext fun t => (realLine_toFun_eq_of_pos b hb t).symm
  rw [h]
  exact isMappingTorusMap_integerShift

/-- Non-example. The map `(n, t) ↦ n - t` has the right fibres and is a local diffeomorphism,
but it reverses orientation: it does not exhibit the line as the mapping torus of the shift. -/
theorem not_isMappingTorusMap_integerShift_reversed :
    ¬ IsMappingTorusMap IntegerModel.orientation IntegerModel.shift realLine
      (fun a : ℤ × ℝ => a.1 - a.2) := by
  have h : (fun a : ℤ × ℝ => (a.1 : ℝ) - a.2) = affine (-1) 1 := by
    funext a
    simp only [affine]
    ring
  rw [h]
  intro hq
  exact (hq.preserves ((0 : ℤ), (0 : ℝ))).not_neg
    (preserves_neg_affine_of_neg 1 (by norm_num) _ ((0 : ℤ), (0 : ℝ)))

/-- Non-example. The projection `(n, t) ↦ t` is an orientation-preserving local
diffeomorphism onto the line, but it identifies too much: it is not the quotient map of the
mapping torus of the shift. -/
theorem not_isMappingTorusMap_integerShift_snd :
    ¬ IsMappingTorusMap IntegerModel.orientation IntegerModel.shift realLine
      (fun a : ℤ × ℝ => a.2) := by
  have h : (fun a : ℤ × ℝ => a.2) = affine 1 0 := by
    funext a
    simp [affine]
  rw [h]
  intro hq
  exact not_exists_homeomorph_affine (by norm_num) hq.1

/-- Non-example, direction of the gluing. The map `(n, t) ↦ t + n` glues `(n, t)` to
`(n - 1, t + 1)`; it presents the mapping torus of the inverse shift, not of the shift. -/
theorem not_isMappingTorusMap_integerShift_add :
    ¬ IsMappingTorusMap IntegerModel.orientation IntegerModel.shift realLine
      (fun a : ℤ × ℝ => a.2 + a.1) := by
  have h : (fun a : ℤ × ℝ => a.2 + (a.1 : ℝ)) = affine 1 1 := by
    funext a
    simp [affine]
  rw [h]
  intro hq
  exact not_exists_homeomorph_affine (by norm_num) hq.1

/-- Example. The real line with its standard orientation is the mapping torus of the shift of
the integers. -/
theorem isMappingTorus_integerShift :
    IsMappingTorus IntegerModel.orientation IntegerModel.shift realLine :=
  ⟨_, isMappingTorusMap_integerShift⟩

/-- Value, computed. Take the integers with the shift `n ↦ n + 1`, every point having the sign
`+` (the empty basis of its tangent space is positive). The real line with its standard
orientation is the mapping torus of the shift, and the maps `(n, t) ↦ u * t + v * n` which
exhibit it as such are exactly the maps `(n, t) ↦ u * (t - n)` with `u > 0`: the orientation
fixes the sign of `u`, and the direction of the gluing gives `v = -u` and excludes `v = u`. -/
theorem isMappingTorus_integerShift_and_map_iff :
    (∀ n : ℤ, IntegerModel.shift n = n + 1) ∧
      (∀ n : ℤ, IntegerModel.orientation.toFun n =
        (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation) ∧
      IsMappingTorus IntegerModel.orientation IntegerModel.shift realLine ∧
      ∀ u v : ℝ, IsMappingTorusMap IntegerModel.orientation IntegerModel.shift realLine
        (fun a : ℤ × ℝ => u * a.2 + v * a.1) ↔ 0 < u ∧ v = -u := by
  refine ⟨fun _ => rfl, fun _ => rfl, isMappingTorus_integerShift, fun u v => ⟨fun h => ?_, ?_⟩⟩
  · have h' : IsMappingTorusMap IntegerModel.orientation IntegerModel.shift realLine
        (affine u v) := h
    have hv : v = -u := by
      by_contra hv
      exact not_exists_homeomorph_affine hv h'.1
    refine ⟨?_, hv⟩
    rcases lt_trichotomy u 0 with hu | hu | hu
    · exact absurd (preserves_neg_affine_of_neg v hu _ ((0 : ℤ), (0 : ℝ)))
        (h'.preserves ((0 : ℤ), (0 : ℝ))).not_neg
    · obtain ⟨a, ha⟩ := h'.surjective 1
      simp [affine, hv, hu] at ha
    · exact hu
  · rintro ⟨hu, rfl⟩
    exact ⟨exists_homeomorph_affine hu.ne', isLocalDiffeomorph_affine (-u) hu.ne',
      preserves_affine_of_pos (-u) hu _⟩

/-- Non-example. The real line is not the mapping torus of the identity of the integers, which
is a disjoint union of circles: the mapping torus of the identity maps continuously onto the
integers, and the line is connected. -/
theorem not_isMappingTorus_integerRefl :
    ¬ IsMappingTorus IntegerModel.orientation (Diffeomorph.refl (𝓡 0) ℤ ∞) realLine := by
  rintro ⟨q, ⟨e, -⟩, -⟩
  have hinv : ∀ a : ℤ × ℝ, (fun b : ℤ × ℝ => b.1)
      ((Diffeomorph.refl (𝓡 0) ℤ ∞).toHomeomorph a.1, a.2 + 1) = (fun b : ℤ × ℝ => b.1) a :=
    fun a => rfl
  have hc : Continuous (MappingTorusB.lift (Diffeomorph.refl (𝓡 0) ℤ ∞).toHomeomorph
      (fun b : ℤ × ℝ => b.1) hinv ∘ e.symm) :=
    (MappingTorusB.continuous_lift _ hinv continuous_fst).comp e.symm.continuous
  have key := PreconnectedSpace.constant inferInstance hc
    (x := e (MappingTorusB.mk _ ((0 : ℤ), (0 : ℝ))))
    (y := e (MappingTorusB.mk _ ((1 : ℤ), (0 : ℝ))))
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply, MappingTorusB.lift_mk] at key
  exact zero_ne_one key

/-- Non-example, smoothness. The map `(n, t) ↦ φ (t - n)`, `φ s = 2 s + s |s|`, has the right
fibres and a positive derivative, but it is not smooth: it presents the mapping torus of the shift
only up to a diffeomorphism of class `C¹`. -/
theorem not_isMappingTorusMap_integerShift_notSmooth :
    ¬ IsMappingTorusMap IntegerModel.orientation IntegerModel.shift realLine
      (fun a : ℤ × ℝ => 2 * (a.2 - a.1) + (a.2 - a.1) * |a.2 - (a.1 : ℝ)|) := by
  intro hq
  have hs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 0).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℤ), t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hk : ContDiff ℝ ∞ fun s : ℝ => 2 * s + s * |s| := by
    have := contMDiff_iff_contDiff.1 (hq.2.1.contMDiff.comp hs)
    simpa [Function.comp_def] using this
  have hd : deriv (fun s : ℝ => 2 * s + s * |s|) = fun s => 2 + 2 * |s| :=
    funext fun s => (hasDerivAt_two_mul_add_mul_abs s).deriv
  have h2 := (contDiff_infty_iff_deriv.1 hk).2.differentiable (by simp) 0
  rw [hd] at h2
  exact not_differentiableAt_abs_zero (by simpa using (h2.sub_const 2).const_mul (1 / 2 : ℝ))

end IntegerModel

section Properties

variable {E₂ H₂ E H E' H' : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {oS : Manifold.Orientation J S} {f : S ≃ₘ^∞⟮J, J⟯ S} {oM : Manifold.Orientation I M}
  {oM' : Manifold.Orientation I' M'} {q : S × ℝ → M} {q' : S × ℝ → M'}

/-- Property, the gluing. A presenting map sends `(f x, t + 1)` and `(x, t)` to the same point:
the end `S × {0}` of the cylinder is glued to the end `S × {1}` by `x ↦ f x`. -/
theorem isMappingTorusMap_apply_apply_add_one (h : IsMappingTorusMap oS f oM q) (x : S)
    (t : ℝ) : q (f x, t + 1) = q (x, t) :=
  h.apply_apply_add_one x t

/-- Property, the fibre and the monodromy. For a presenting map `q`, the inclusion
`x ↦ q (x, 0)` of the fibre `S` is homotopic to its composite with `f`, through the maps
`x ↦ q (f x, s)`, `0 ≤ s ≤ 1`. -/
theorem isMappingTorusMap_exists_homotopy (h : IsMappingTorusMap oS f oM q) :
    ∃ H : C(unitInterval × S, M),
      (∀ x, H (0, x) = q (f x, 0)) ∧ ∀ x, H (1, x) = q (x, 0) := by
  have hq : Continuous q := h.isPresentation.continuous
  refine ⟨⟨fun p => q (f p.2, (p.1 : ℝ)), hq.comp ((f.continuous.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))⟩, fun x => rfl, fun x => ?_⟩
  simpa using h.apply_apply_add_one x 0

/-- Property, the fibre and the monodromy. A mapping torus `M` of `f` has a presenting map `q`
which glues `(x, t)` to `(f x, t + 1)`, and the inclusion `x ↦ q (x, 0)` of the fibre `S` is
homotopic to its composite with `f`. -/
theorem isMappingTorus_exists_homotopy (h : IsMappingTorus oS f oM) :
    ∃ q : S × ℝ → M, IsMappingTorusMap oS f oM q ∧ (∀ x t, q (f x, t + 1) = q (x, t)) ∧
      ∃ H : C(unitInterval × S, M), (∀ x, H (0, x) = q (f x, 0)) ∧ ∀ x, H (1, x) = q (x, 0) := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq, hq.apply_apply_add_one, isMappingTorusMap_exists_homotopy hq⟩

/-- Property, the fibres. A presenting map is onto, and two points have the same image exactly
when one is obtained from the other by the action `n • (x, t) = (f ^ n x, t + n)` of an
integer. -/
theorem isMappingTorusMap_surjective_and_apply_eq_iff (h : IsMappingTorusMap oS f oM q) :
    Function.Surjective q ∧
      ∀ a b : S × ℝ, q a = q b ↔ ∃ n : ℤ, b = ((f.toHomeomorph ^ n) a.1, a.2 + n) :=
  ⟨h.surjective, fun _ _ => h.apply_eq_iff⟩

/-- Property. Characterisation of presenting maps without the quotient space: the continuous
open surjections `S × ℝ → M` whose fibres are the orbits of the integers, which are smooth local
diffeomorphisms and preserve orientation. -/
theorem isMappingTorusMap_iff_fibres :
    IsMappingTorusMap oS f oM q ↔
      (Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
        ∀ a b : S × ℝ, q a = q b ↔ ∃ n : ℤ, b = ((f.toHomeomorph ^ n) a.1, a.2 + n)) ∧
      IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q ∧ (oS.prod realLine).Preserves oM q := by
  rw [isMappingTorusMap_iff]
  refine and_congr_left' ⟨fun h => ⟨h.continuous, h.isOpenMap, h.surjective, fun a b =>
    h.apply_eq_iff.trans (MappingTorusB.sameOrbit_iff _ a b)⟩, fun h => ?_⟩
  exact MappingTorusB.IsPresentation.of_isOpenMap h.1 h.2.1 h.2.2.1 fun a b =>
    (h.2.2.2 a b).trans (MappingTorusB.sameOrbit_iff _ a b).symm

/-- Property, the description of the source. `M` is the mapping torus of `f` exactly when some
map `S × ℝ → M` is onto, has as its fibres the orbits of the action
`n • (x, t) = (f ^ n x, t + n)` of the integers, is a smooth local diffeomorphism and carries
the product orientation of `S × ℝ` to the orientation of `M`. -/
theorem isMappingTorus_iff_exists_fibres :
    IsMappingTorus oS f oM ↔ ∃ q : S × ℝ → M, Function.Surjective q ∧
      (∀ a b : S × ℝ, q a = q b ↔ ∃ n : ℤ, b = ((f.toHomeomorph ^ n) a.1, a.2 + n)) ∧
      IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q ∧ (oS.prod realLine).Preserves oM q := by
  refine exists_congr fun q => ?_
  rw [isMappingTorusMap_iff_fibres]
  constructor
  · rintro ⟨⟨-, -, hs, hf⟩, hl, hp⟩
    exact ⟨hs, hf, hl, hp⟩
  · rintro ⟨hs, hf, hl, hp⟩
    exact ⟨⟨hl.contMDiff.continuous, hl.isOpenMap, hs, hf⟩, hl, hp⟩

/-- Property, uniqueness. Two presentations of the mapping torus of the same diffeomorphism
differ by an orientation-preserving diffeomorphism of the targets. -/
theorem isMappingTorusMap_exists_diffeomorph (h : IsMappingTorusMap oS f oM q)
    (h' : IsMappingTorusMap oS f oM' q') :
    ∃ d : M ≃ₘ^∞⟮I, I'⟯ M', d ∘ q = q' ∧ oM.Preserves oM' d :=
  h.exists_diffeomorph h'

/-- Property. The orientation of the mapping torus is determined by the presenting map. -/
theorem isMappingTorusMap_orientation_unique {oM₂ : Manifold.Orientation I M}
    (h : IsMappingTorusMap oS f oM q) (h₂ : IsMappingTorusMap oS f oM₂ q) : oM = oM₂ :=
  h.preserves.eq_of_surjective h₂.preserves h.surjective

/-- Property. The oriented manifolds that are mapping tori of `f` form one class under
orientation-preserving diffeomorphism. -/
theorem isMappingTorus_iff_exists_diffeomorph (h : IsMappingTorus oS f oM) :
    IsMappingTorus oS f oM' ↔ ∃ d : M ≃ₘ^∞⟮I, I'⟯ M', oM.Preserves oM' d :=
  h.iff_exists_diffeomorph

/-- Property. A mapping torus of `f` is homeomorphic to the topological mapping torus of
`f`. -/
theorem isMappingTorus_nonempty_homeomorph (h : IsMappingTorus oS f oM) :
    Nonempty (MappingTorusB f.toHomeomorph ≃ₜ M) := by
  obtain ⟨q, ⟨e, -⟩, -⟩ := h
  exact ⟨e⟩

/-- Property. Only orientation-preserving diffeomorphisms have an oriented mapping torus. -/
theorem isMappingTorus_preserves (h : IsMappingTorus oS f oM) : oS.Preserves oS f :=
  h.preserves_self

/-- Property, dimension. The mapping torus of a diffeomorphism of a manifold of dimension `n`
has dimension `n + 1`; in particular that of a surface diffeomorphism is a three-manifold. -/
theorem isMappingTorus_finrank_eq [Nonempty S] (h : IsMappingTorus oS f oM) :
    finrank ℝ E = finrank ℝ E₂ + 1 := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨A, -, -⟩ := hq.preserves (x, (0 : ℝ))
  have h1 : finrank ℝ (E₂ × ℝ) = finrank ℝ E := A.finrank_eq
  rw [← h1, Module.finrank_prod, finrank_self]

/-- Property. The mapping torus of a diffeomorphism of a compact manifold is compact. -/
theorem isMappingTorus_compactSpace [CompactSpace S] (h : IsMappingTorus oS f oM) :
    CompactSpace M :=
  h.compactSpace

/-- Property, convention. Running the real line backwards turns a presentation of the mapping
torus of `f` into one of the mapping torus of the inverse of `f` with the opposite
orientation: gluing `(x, 1)` to `(f x, 0)` gives the reversed manifold. -/
theorem isMappingTorusMap_symm (h : IsMappingTorusMap oS f oM q) :
    IsMappingTorusMap oS f.symm (-oM) (fun a => q (a.1, -a.2)) :=
  h.symm

/-- Property, convention. The mapping torus of the inverse of `f` is the mapping torus of `f`
with the opposite orientation. -/
theorem isMappingTorus_symm_iff' : IsMappingTorus oS f.symm oM ↔ IsMappingTorus oS f (-oM) :=
  isMappingTorus_symm_iff

/-- Property. Reversing the orientation of the fibre reverses that of the mapping torus. -/
theorem isMappingTorus_neg_iff' : IsMappingTorus (-oS) f oM ↔ IsMappingTorus oS f (-oM) :=
  isMappingTorus_neg_iff

end Properties

section Existence

variable {E₂ H₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  {oS : Manifold.Orientation J S} {f : S ≃ₘ^∞⟮J, J⟯ S}

/-- Example, existence. For every orientation-preserving diffeomorphism `f` of an oriented
manifold `S`, the topological mapping torus of `f`, with the smooth structure pushed forward
from `S × ℝ`, has an orientation for which its quotient map exhibits it as the mapping torus
of `f`. -/
theorem exists_isMappingTorusMap_mk (hf : oS.Preserves oS f) :
    ∃ oM : Manifold.Orientation (J.prod 𝓘(ℝ, ℝ)) (MappingTorusB f.toHomeomorph),
      IsMappingTorusMap oS f oM (MappingTorusB.mk f.toHomeomorph) := by
  obtain ⟨oM, hoM, -⟩ := MappingTorusB.existsUnique_orientation oS f hf _
  exact ⟨oM, ⟨Homeomorph.refl _, rfl⟩, MappingTorusB.isLocalDiffeomorph_mk f, hoM⟩

/-- Property. A diffeomorphism of an oriented manifold has an oriented mapping torus if and
only if it preserves the orientation. -/
theorem exists_isMappingTorus_iff :
    (∃ oM : Manifold.Orientation (J.prod 𝓘(ℝ, ℝ)) (MappingTorusB f.toHomeomorph),
      IsMappingTorus oS f oM) ↔ oS.Preserves oS f :=
  ⟨fun ⟨_, h⟩ => h.preserves_self, fun hf =>
    (exists_isMappingTorusMap_mk hf).imp fun _ h => ⟨_, h⟩⟩

end Existence

section Torus

/-- Example, closed surfaces.  For an integer matrix of determinant one with rows `(a, b)` and
`(c, d)`, the diffeomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus
`Circle × Circle` preserves the standard orientation, and its topological mapping torus, which
is compact, carries an orientation for which it is the oriented mapping torus. -/
theorem exists_isMappingTorus_torus {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ (f : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
      (oM : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (MappingTorusB f.toHomeomorph)),
      (∀ z w : Circle, f (z, w) = (z ^ a * w ^ b, z ^ c * w ^ d)) ∧
        IsMappingTorus Surface.torusOrientation f oM ∧
        CompactSpace (MappingTorusB f.toHomeomorph) := by
  have hp : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph h) :=
    Surface.preserves_torusOrientation_linMap (by omega)
  obtain ⟨oM, hoM, -⟩ := MappingTorusB.existsUnique_orientation Surface.torusOrientation
    (Torus.linDiffeomorph h) hp _
  have hM : IsMappingTorus Surface.torusOrientation (Torus.linDiffeomorph h) oM :=
    ⟨_, ⟨Homeomorph.refl _, rfl⟩, MappingTorusB.isLocalDiffeomorph_mk _, hoM⟩
  exact ⟨Torus.linDiffeomorph h, oM, fun z w => rfl, hM, hM.compactSpace⟩

/-- Example, finite order.  The elliptic involution `(z, w) ↦ (z⁻¹, w⁻¹)` of the torus, a
diffeomorphism of order two, has an oriented mapping torus. -/
theorem exists_isMappingTorus_ellipticInvolution :
    ∃ (f : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
      (oM : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (MappingTorusB f.toHomeomorph)),
      (∀ z w : Circle, f (z, w) = (z⁻¹, w⁻¹)) ∧ (∀ x, f (f x) = x) ∧
        IsMappingTorus Surface.torusOrientation f oM := by
  obtain ⟨f, oM, hf, hM, -⟩ :=
    exists_isMappingTorus_torus (a := -1) (b := 0) (c := 0) (d := -1) (by norm_num)
  have hf' : ∀ z w : Circle, f (z, w) = (z⁻¹, w⁻¹) := fun z w => by simp [hf]
  exact ⟨f, oM, hf', fun x => by rw [← Prod.mk.eta (p := x), hf', hf', inv_inv, inv_inv], hM⟩

/-- Non-example.  Exchanging the two factors of the torus reverses its orientation, so no
oriented manifold is the mapping torus of this diffeomorphism. -/
theorem not_isMappingTorus_torus_swap {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (oM : Manifold.Orientation I M) :
    ¬ IsMappingTorus Surface.torusOrientation
      (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞) oM := fun h =>
  (h.preserves_self ((1 : Circle), (1 : Circle))).not_neg
    (Surface.reverses_torusOrientation_swap ((1 : Circle), (1 : Circle)))

end Torus

section ProductCircle

variable {E₂ H₂ E H : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Example, computed. The product `S × Circle` of an oriented manifold `S` with the
counterclockwise circle is the mapping torus of the identity of `S`, through the map
`(x, t) ↦ (x, exp (2πit))`. -/
theorem isMappingTorusMap_prod_circleOrientation (oS : Manifold.Orientation J S) :
    IsMappingTorusMap oS (Diffeomorph.refl J S ∞) (oS.prod Surface.circleOrientation)
      (fun a : S × ℝ => (a.1, Circle.exp (2 * Real.pi * a.2))) :=
  isMappingTorusMap_prod_circle oS Surface.preserves_circleExp

/-- Non-example. With the clockwise circle the same map reverses orientation: it does not
exhibit the product as the mapping torus of the identity. -/
theorem not_isMappingTorusMap_prod_neg_circleOrientation [Nonempty S]
    (oS : Manifold.Orientation J S) :
    ¬ IsMappingTorusMap oS (Diffeomorph.refl J S ∞) (oS.prod (-Surface.circleOrientation))
      (fun a : S × ℝ => (a.1, Circle.exp (2 * Real.pi * a.2))) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S›
  have h' := h.preserves (x, (0 : ℝ))
  rw [Manifold.Orientation.prod_neg] at h'
  exact ((isMappingTorusMap_prod_circleOrientation oS).preserves (x, (0 : ℝ))).not_neg h'

/-- Non-example. The map `(x, t) ↦ (x, exp (4πit))` is unchanged by the gluing of the identity
and is a local diffeomorphism, but it winds twice: it identifies too much. -/
theorem not_isMappingTorusMap_prod_circle_twice [Nonempty S] (oS : Manifold.Orientation J S) :
    ¬ IsMappingTorusMap oS (Diffeomorph.refl J S ∞) (oS.prod Surface.circleOrientation)
      (fun a : S × ℝ => (a.1, Circle.exp (4 * Real.pi * a.2))) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨n, hn⟩ := ((isMappingTorusMap_surjective_and_apply_eq_iff h).2 (x, 0) (x, 1 / 2)).1 (by
    simp only [mul_zero, Circle.exp_zero]
    rw [show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Circle.exp_two_pi])
  have h1 : (1 / 2 : ℝ) = 0 + n := congrArg Prod.snd hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Example, computed, with its presenting map. The product of `S` with the counterclockwise
circle is the mapping torus of the identity of `S`; the map `(x, t) ↦ (x, exp (2πit))` exhibits
it as such, and does not when the circle is taken clockwise. -/
theorem isMappingTorus_prod_circleOrientation_and_map [Nonempty S]
    (oS : Manifold.Orientation J S) :
    IsMappingTorus oS (Diffeomorph.refl J S ∞) (oS.prod Surface.circleOrientation) ∧
      IsMappingTorusMap oS (Diffeomorph.refl J S ∞) (oS.prod Surface.circleOrientation)
        (fun a : S × ℝ => (a.1, Circle.exp (2 * Real.pi * a.2))) ∧
      ¬ IsMappingTorusMap oS (Diffeomorph.refl J S ∞) (oS.prod (-Surface.circleOrientation))
        (fun a : S × ℝ => (a.1, Circle.exp (2 * Real.pi * a.2))) :=
  ⟨⟨_, isMappingTorusMap_prod_circleOrientation oS⟩, isMappingTorusMap_prod_circleOrientation oS,
    not_isMappingTorusMap_prod_neg_circleOrientation oS⟩

/-- Value. The mapping tori of the identity of `S` are exactly the oriented manifolds which
are diffeomorphic, by an orientation-preserving diffeomorphism, to the product of `S` with the
counterclockwise circle. -/
theorem isMappingTorus_refl_iff {oS : Manifold.Orientation J S}
    {oM : Manifold.Orientation I M} :
    IsMappingTorus oS (Diffeomorph.refl J S ∞) oM ↔
      ∃ d : (S × Circle) ≃ₘ^∞⟮J.prod (𝓡 1), I⟯ M,
        (oS.prod Surface.circleOrientation).Preserves oM d :=
  IsMappingTorus.iff_exists_diffeomorph ⟨_, isMappingTorusMap_prod_circleOrientation oS⟩

/-- Example, a closed surface. The three-torus, the product of the torus with the circle, is
the mapping torus of the identity of the torus. -/
theorem isMappingTorus_threeTorus :
    IsMappingTorus Surface.torusOrientation
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞)
      (Surface.torusOrientation.prod Surface.circleOrientation) :=
  ⟨_, isMappingTorusMap_prod_circleOrientation Surface.torusOrientation⟩

end ProductCircle

end Manifold3
