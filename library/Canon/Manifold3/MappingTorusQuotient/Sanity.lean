/-
Tests for the mapping torus of a diffeomorphism given by its projection.
-/
import Canon.Manifold3.MappingTorusQuotient
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.ModelChange
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Tests for `Manifold3.IsMappingTorusQuotient` and `Manifold3.realLineOrientation`

* The standard orientation of the real line: its value on the bases of the line, the maps
  `t ↦ t + s` and `t ↦ -t`.
* A computed model: the integers form a manifold of dimension zero, and the real line is the
  mapping torus of their shift `n ↦ n + 1` through the projections `(n, t) ↦ t - n` and
  `(n, t) ↦ n - t`, of which only the first carries the product orientation to the standard
  one.  The maps `(n, t) ↦ t` (fibres too large), `(n, t) ↦ t + n` (gluing in the wrong
  direction) and `(n, t) ↦ max (3 (t - n)) (t - n)` (the right quotient map, with a corner) are
  not projections for the shift, and the line is not the mapping torus of the identity of the
  integers.
* Properties: the gluing rule, the fibres and the freeness of the action; the characterisation
  by fibres; fundamental domains; the inclusion of the fibre is homotopic to its composite with
  the diffeomorphism, and the two induce naturally isomorphic functors between fundamental
  groupoids; uniqueness up to diffeomorphism; dimension; compactness, connectedness
  and the Hausdorff property; the inverse diffeomorphism.
* Existence: the topological mapping torus with the smooth structure pushed forward from
  `S × ℝ`.  The mapping tori of the identity of `S` are the manifolds diffeomorphic to
  `S × Circle`.
  The quotient of `S × Circle` by the involution `(m, z) ↦ (τ m, -z)` is the mapping torus
  of an involution `τ` of `S`.
* Orientations: the mapping torus of an orientation-preserving diffeomorphism of an oriented
  manifold has exactly one orientation to which the projection carries the product orientation,
  and only orientation-preserving diffeomorphisms have one; this is the relation
  `Manifold3.IsMappingTorus`.
* Surfaces: every orientation-preserving diffeomorphism of a compact Hausdorff oriented surface
  has a mapping torus that is a compact Hausdorff oriented three-manifold modelled on Euclidean
  three-space.
* The torus: every integer matrix of determinant one acts on the torus by an
  orientation-preserving diffeomorphism, with a compact oriented mapping torus; the three-torus
  is the mapping torus of the identity; exchanging the two factors of the torus reverses
  orientation, and the mapping torus of this diffeomorphism has no orientation compatible with
  its projection.
-/

namespace Manifold3

open scoped Manifold ContDiff Topology
open Module

section RealLine

/-- Value. The standard orientation of the real line is, at every point, the orientation of
every basis of the line whose vector is a positive number. -/
theorem realLineOrientation_toFun_eq_of_pos (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ)
    (hb : ∀ i, 0 < b i) (t : ℝ) : realLineOrientation.toFun t = b.orientation := by
  change ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation =
    b.orientation
  rw [Basis.orientation_eq_iff_det_pos]
  have hcard : Fintype.card (Fin (finrank ℝ ℝ)) = 1 := by simp
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hcard
  rw [Basis.det_apply, Matrix.det_eq_elem_of_card_eq_one hcard i₀]
  simp only [Basis.toMatrix_apply, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    Basis.singleton_repr]
  exact hb i₀

/-- Value. The standard orientation of the real line is not the orientation of a basis whose
vector is a negative number. -/
theorem realLineOrientation_toFun_ne_of_neg (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ)
    (hb : ∀ i, b i < 0) (t : ℝ) : realLineOrientation.toFun t ≠ b.orientation := by
  change ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation ≠
    b.orientation
  rw [Ne, Basis.orientation_eq_iff_det_pos]
  have hcard : Fintype.card (Fin (finrank ℝ ℝ)) = 1 := by simp
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 hcard
  rw [Basis.det_apply, Matrix.det_eq_elem_of_card_eq_one hcard i₀]
  simp only [Basis.toMatrix_apply, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    Basis.singleton_repr]
  exact not_lt.2 (hb i₀).le

/-- Value. Translations of the line preserve its standard orientation. -/
theorem realLineOrientation_preserves_add (s : ℝ) :
    realLineOrientation.Preserves realLineOrientation (fun t : ℝ => t + s) :=
  fun t => preservesAt_realLine_add s t

/-- Value. The reflection `t ↦ -t` of the line reverses its standard orientation, and does not
preserve it. -/
theorem realLineOrientation_reverses_neg :
    realLineOrientation.Reverses realLineOrientation (fun t : ℝ => -t) ∧
      ¬ realLineOrientation.Preserves realLineOrientation (fun t : ℝ => -t) :=
  ⟨fun t => preservesAt_neg_realLine_neg t, fun h =>
    (h 0).not_neg (preservesAt_neg_realLine_neg 0)⟩

/-- Link. This is the orientation of the line that orients thickened surfaces and oriented
mapping tori elsewhere in the library. -/
theorem realLineOrientation_eq_realLine : realLineOrientation = realLine :=
  rfl

end RealLine

section IntegerModel

open IntegerModel

attribute [local instance] IntegerModel.chartedSpace IntegerModel.isManifold

/-- Example, computed. The real line is the mapping torus of the shift `n ↦ n + 1` of the
integers, a manifold of dimension zero: the map `(n, t) ↦ t - n` glues `(n, t)` to
`(n + 1, t + 1)` and to nothing else, and is a local diffeomorphism. -/
theorem isMappingTorusQuotient_integerShift :
    IsMappingTorusQuotient 𝓘(ℝ, ℝ) IntegerModel.shift (fun a : ℤ × ℝ => a.2 - a.1) := by
  have h : (fun a : ℤ × ℝ => a.2 - a.1) = affine 1 (-1) := by
    funext a
    simp only [affine]
    ring
  rw [h]
  exact ⟨exists_homeomorph_affine one_ne_zero, isLocalDiffeomorph_affine (-1) one_ne_zero⟩

/-- Example, computed. The projection `(n, t) ↦ t - n` carries the product of the orientation
of the integers in which every point is positive and the standard orientation of the line to
the standard orientation of the line. -/
theorem preserves_integerShift :
    (IntegerModel.orientation.prod realLineOrientation).Preserves realLineOrientation
      (fun a : ℤ × ℝ => a.2 - a.1) := by
  have h : (fun a : ℤ × ℝ => a.2 - a.1) = affine 1 (-1) := by
    funext a
    simp only [affine]
    ring
  rw [h]
  exact preserves_affine_of_pos (-1) one_pos _

/-- Example, computed. The map `(n, t) ↦ n - t` is a projection onto the mapping torus of the
shift as well, but it reverses orientation: it exhibits the line with the opposite orientation
as the oriented mapping torus. -/
theorem isMappingTorusQuotient_integerShift_reversed :
    IsMappingTorusQuotient 𝓘(ℝ, ℝ) IntegerModel.shift (fun a : ℤ × ℝ => (a.1 : ℝ) - a.2) ∧
      ¬ (IntegerModel.orientation.prod realLineOrientation).Preserves realLineOrientation
        (fun a : ℤ × ℝ => (a.1 : ℝ) - a.2) := by
  have h : (fun a : ℤ × ℝ => (a.1 : ℝ) - a.2) = affine (-1) (-(-1)) := by
    funext a
    simp only [affine]
    ring
  rw [h]
  refine ⟨⟨exists_homeomorph_affine (by norm_num), isLocalDiffeomorph_affine _ (by norm_num)⟩,
    fun hq => ?_⟩
  exact (hq ((0 : ℤ), (0 : ℝ))).not_neg
    (preserves_neg_affine_of_neg _ (by norm_num) _ ((0 : ℤ), (0 : ℝ)))

/-- Non-example. The map `(n, t) ↦ t` is a local diffeomorphism onto the line, but it
identifies too much: it is not the projection onto the mapping torus of the shift. -/
theorem not_isMappingTorusQuotient_integerShift_snd :
    ¬ IsMappingTorusQuotient 𝓘(ℝ, ℝ) IntegerModel.shift (fun a : ℤ × ℝ => a.2) := by
  have h : (fun a : ℤ × ℝ => a.2) = affine 1 0 := by
    funext a
    simp [affine]
  rw [h]
  intro hq
  exact not_exists_homeomorph_affine (by norm_num) hq.1

/-- Non-example, direction of the gluing. The map `(n, t) ↦ t + n` glues `(n, t)` to
`(n - 1, t + 1)`: it is the projection onto the mapping torus of the inverse shift, not of the
shift. -/
theorem not_isMappingTorusQuotient_integerShift_add :
    ¬ IsMappingTorusQuotient 𝓘(ℝ, ℝ) IntegerModel.shift (fun a : ℤ × ℝ => a.2 + a.1) := by
  have h : (fun a : ℤ × ℝ => a.2 + (a.1 : ℝ)) = affine 1 1 := by
    funext a
    simp [affine]
  rw [h]
  intro hq
  exact not_exists_homeomorph_affine (by norm_num) hq.1

/-- Non-example. No map exhibits the real line as the mapping torus of the identity of the
integers, which is a disjoint union of circles: that mapping torus maps continuously onto the
integers, and the line is connected. -/
theorem not_isMappingTorusQuotient_integerRefl (q : ℤ × ℝ → ℝ) :
    ¬ IsMappingTorusQuotient 𝓘(ℝ, ℝ) (Diffeomorph.refl (𝓡 0) ℤ ∞) q := by
  rintro ⟨⟨e, -⟩, -⟩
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

/-- Example, the topological quotient. The map `(n, t) ↦ max (3 (t - n)) (t - n)` is the
quotient map of the mapping torus of the shift followed by a homeomorphism onto the line. -/
theorem exists_homeomorph_integerShift_corner :
    ∃ e : MappingTorusB IntegerModel.shift.toHomeomorph ≃ₜ ℝ,
      (fun a : ℤ × ℝ => max (3 * (a.2 - a.1)) (a.2 - a.1)) =
        e ∘ MappingTorusB.mk IntegerModel.shift.toHomeomorph := by
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_affine (u := 1) one_ne_zero
  let g : ℝ ≃ₜ ℝ :=
    { toFun := fun s => max (3 * s) s
      invFun := fun s => min (s / 3) s
      left_inv := fun s => by
        beta_reduce
        rcases le_total 0 s with hs | hs
        · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
          ring
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      right_inv := fun s => by
        beta_reduce
        rcases le_total 0 s with hs | hs
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
          ring
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e₀.trans g, funext fun a => ?_⟩
  have h1 : e₀ (MappingTorusB.mk IntegerModel.shift.toHomeomorph a) = a.2 - a.1 := by
    have h2 := congrFun he₀ a
    simp only [affine, Function.comp_apply] at h2
    rw [← h2]
    ring
  change _ = max (3 * e₀ (MappingTorusB.mk IntegerModel.shift.toHomeomorph a))
    (e₀ (MappingTorusB.mk IntegerModel.shift.toHomeomorph a))
  rw [h1]

/-- Non-example, the smooth structure. The map `(n, t) ↦ max (3 (t - n)) (t - n)`, which is the
quotient map of the mapping torus of the shift followed by a homeomorphism, has a corner along
`t = n`: it is not a projection onto the mapping torus. -/
theorem not_isMappingTorusQuotient_integerShift_corner :
    ¬ IsMappingTorusQuotient 𝓘(ℝ, ℝ) IntegerModel.shift
      (fun a : ℤ × ℝ => max (3 * (a.2 - a.1)) (a.2 - a.1)) := by
  intro hq
  have hs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 0).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ => ((0 : ℤ), t)) :=
    contMDiff_const.prodMk contMDiff_id
  have hk : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : ℝ => max (3 * (t - ((0 : ℤ) : ℝ))) (t - ((0 : ℤ) : ℝ))) :=
    hq.2.contMDiff.comp hs
  have hd : DifferentiableAt ℝ
      (fun t : ℝ => max (3 * (t - ((0 : ℤ) : ℝ))) (t - ((0 : ℤ) : ℝ))) 0 :=
    (contMDiff_iff_contDiff.1 hk).differentiable (by simp) 0
  have habs : (abs : ℝ → ℝ) =
      fun t => max (3 * (t - ((0 : ℤ) : ℝ))) (t - ((0 : ℤ) : ℝ)) - 2 * t := by
    funext t
    simp only [Int.cast_zero, sub_zero]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos ht, max_eq_right (by linarith)]
      ring
  refine not_differentiableAt_abs_zero ?_
  rw [habs]
  exact hd.sub (differentiableAt_id.const_mul 2)

end IntegerModel

section Properties

variable {E₂ H₂ E H E' H' : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {f : S ≃ₘ^∞⟮J, J⟯ S} {q : S × ℝ → M} {q' : S × ℝ → M'}

/-- Property. A projection onto the mapping torus is a quotient map whose fibres are the orbits
of the integers: it presents the topological mapping torus. -/
theorem isMappingTorusQuotient_isPresentation (h : IsMappingTorusQuotient I f q) :
    MappingTorusB.IsPresentation f.toHomeomorph q :=
  MappingTorusB.isPresentation_iff_exists_homeomorph.2 h.1

/-- Property, the gluing. A projection sends `(f x, t + 1)` and `(x, t)` to the same point:
the end `S × {0}` of the cylinder `S × [0, 1]` is glued to the end `S × {1}` by `x ↦ f x`. -/
theorem isMappingTorusQuotient_apply_apply_add_one (h : IsMappingTorusQuotient I f q) (x : S)
    (t : ℝ) : q (f x, t + 1) = q (x, t) :=
  (isMappingTorusQuotient_isPresentation h).apply_apply_add_one x t

/-- Property, the fibres. A projection is onto, and two points have the same image exactly
when one is obtained from the other by the action `n • (x, t) = (f ^ n x, t + n)` of an
integer. -/
theorem isMappingTorusQuotient_surjective_and_apply_eq_iff (h : IsMappingTorusQuotient I f q) :
    Function.Surjective q ∧
      ∀ a b : S × ℝ, q a = q b ↔ ∃ n : ℤ, b = ((f.toHomeomorph ^ n) a.1, a.2 + n) :=
  ⟨(isMappingTorusQuotient_isPresentation h).surjective, fun a b =>
    (isMappingTorusQuotient_isPresentation h).apply_eq_iff.trans
      (MappingTorusB.sameOrbit_iff _ a b)⟩

omit [IsManifold J ∞ S] in
/-- Property. The action of the integers on `S × ℝ` is free: only the integer `0` fixes a
point. -/
theorem eq_zero_of_zpow_apply_eq (f : S ≃ₘ^∞⟮J, J⟯ S) (n : ℤ) (x : S) (t : ℝ)
    (h : ((f.toHomeomorph ^ n) x, t + n) = (x, t)) : n = 0 :=
  MappingTorusB.eq_zero_of_shift_apply_eq f.toHomeomorph (n := n) (a := (x, t)) h

/-- Property. Characterisation of the projections without the quotient space: they are the
continuous open surjections `S × ℝ → M` whose fibres are the orbits of the integers and which
are smooth local diffeomorphisms. -/
theorem isMappingTorusQuotient_iff_fibres :
    IsMappingTorusQuotient I f q ↔
      (Continuous q ∧ IsOpenMap q ∧ Function.Surjective q ∧
        ∀ a b : S × ℝ, q a = q b ↔ ∃ n : ℤ, b = ((f.toHomeomorph ^ n) a.1, a.2 + n)) ∧
      IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q := by
  refine and_congr_left' ⟨fun h => ?_, fun h => ?_⟩
  · have hp := MappingTorusB.isPresentation_iff_exists_homeomorph.2 h
    exact ⟨hp.continuous, hp.isOpenMap, hp.surjective, fun a b =>
      hp.apply_eq_iff.trans (MappingTorusB.sameOrbit_iff _ a b)⟩
  · exact MappingTorusB.isPresentation_iff_exists_homeomorph.1
      (MappingTorusB.IsPresentation.of_isOpenMap h.1 h.2.1 h.2.2.1 fun a b =>
        (h.2.2.2 a b).trans (MappingTorusB.sameOrbit_iff _ a b).symm)

/-- Property, fundamental domain. Every point of the mapping torus is the image of exactly one
point of the strip `S × [s, s + 1)`. -/
theorem isMappingTorusQuotient_bijOn_Ico (h : IsMappingTorusQuotient I f q) (s : ℝ) :
    Set.BijOn q {a : S × ℝ | a.2 ∈ Set.Ico s (s + 1)} Set.univ :=
  (isMappingTorusQuotient_isPresentation h).bijOn_Ico s

/-- Property, the cylinder. The mapping torus is the cylinder `S × [0, 1]` with its ends
glued: the restriction of a projection to the cylinder is a quotient map, and its only
identifications are `(x, 0) ∼ (f x, 1)`. -/
theorem isMappingTorusQuotient_restrict_Icc (h : IsMappingTorusQuotient I f q) :
    Topology.IsQuotientMap (fun a : S × Set.Icc (0 : ℝ) 1 => q (a.1, (a.2 : ℝ))) ∧
      ∀ (x y : S) (t s : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
        (q (x, t) = q (y, s) ↔
          (x = y ∧ t = s) ∨ (t = 0 ∧ s = 1 ∧ y = f x) ∨ (t = 1 ∧ s = 0 ∧ x = f y)) :=
  ⟨(isMappingTorusQuotient_isPresentation h).isQuotientMap_restrict_Icc, fun _ _ _ _ ht hs =>
    (isMappingTorusQuotient_isPresentation h).apply_eq_iff_of_mem_Icc ht hs⟩

/-- Property. A projection onto the mapping torus is a covering map. -/
theorem isMappingTorusQuotient_isCoveringMap (h : IsMappingTorusQuotient I f q) :
    IsCoveringMap q :=
  (isMappingTorusQuotient_isPresentation h).isCoveringMap

/-- Property, the fibre and the monodromy. For a projection `q`, the inclusion `x ↦ q (x, 0)`
of the fibre `S` is homotopic to its composite with `f`, through the maps `x ↦ q (f x, s)`,
`0 ≤ s ≤ 1`. -/
theorem isMappingTorusQuotient_exists_homotopy (h : IsMappingTorusQuotient I f q) :
    ∃ F : C(unitInterval × S, M),
      (∀ x, F (0, x) = q (f x, 0)) ∧ ∀ x, F (1, x) = q (x, 0) := by
  have hq : Continuous q := (isMappingTorusQuotient_isPresentation h).continuous
  refine ⟨⟨fun p => q (f p.2, (p.1 : ℝ)), hq.comp ((f.continuous.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))⟩, fun x => rfl, fun x => ?_⟩
  simpa using isMappingTorusQuotient_apply_apply_add_one h x 0

/-- Property, fundamental groups. The inclusion `x ↦ q (x, 0)` of the fibre and its composite
with `f` induce naturally isomorphic functors between fundamental groupoids; this is the form
without base points of the statement that the homomorphisms which the two maps induce on
fundamental groups are conjugate. -/
theorem isMappingTorusQuotient_nonempty_natIso (h : IsMappingTorusQuotient I f q) :
    ∃ i j : C(S, M), (∀ x, i x = q (x, 0)) ∧ (∀ x, j x = q (f x, 0)) ∧
      Nonempty (FundamentalGroupoid.map j ≅ FundamentalGroupoid.map i) := by
  obtain ⟨F⟩ := (isMappingTorusQuotient_isPresentation h).homotopic_slice
  have e := CategoryTheory.asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso F)
  exact ⟨_, _, fun _ => rfl, fun _ => rfl, ⟨e⟩⟩

/-- Property, uniqueness. Two projections onto mapping tori of the same diffeomorphism differ
by a diffeomorphism of the targets: the mapping torus, with its smooth structure, is determined
by the diffeomorphism. -/
theorem isMappingTorusQuotient_exists_diffeomorph (h : IsMappingTorusQuotient I f q)
    (h' : IsMappingTorusQuotient I' f q') : ∃ d : M ≃ₘ^∞⟮I, I'⟯ M', d ∘ q = q' := by
  have hp := isMappingTorusQuotient_isPresentation h
  have hp' := isMappingTorusQuotient_isPresentation h'
  let d₀ : M ≃ₜ M' := hp.homeomorph hp'
  have hd₀ : ∀ a, d₀ (q a) = q' a := hp.homeomorph_apply hp'
  have hd₀' : ∀ a, d₀.symm (q' a) = q a := fun a => by
    rw [Homeomorph.symm_apply_eq, hd₀]
  have hcomp : (d₀ : M → M') ∘ q = q' := funext hd₀
  have hcomp' : (d₀.symm : M' → M) ∘ q' = q := funext hd₀'
  have hs : ContMDiff I I' ∞ d₀ := by
    rw [← h.2.contMDiff_comp_iff hp.surjective, hcomp]
    exact h'.2.contMDiff
  have hs' : ContMDiff I' I ∞ d₀.symm := by
    rw [← h'.2.contMDiff_comp_iff hp'.surjective, hcomp']
    exact h.2.contMDiff
  exact ⟨⟨d₀.toEquiv, hs, hs'⟩, hcomp⟩

/-- Property. A projection followed by a diffeomorphism of the target is a projection. -/
theorem isMappingTorusQuotient_comp_diffeomorph (h : IsMappingTorusQuotient I f q)
    (d : M ≃ₘ^∞⟮I, I'⟯ M') : IsMappingTorusQuotient I' f (d ∘ q) :=
  ⟨MappingTorusB.isPresentation_iff_exists_homeomorph.1
    ((isMappingTorusQuotient_isPresentation h).homeomorph_comp d.toHomeomorph), fun a =>
    IsLocalDiffeomorphAt.comp (K := I') (P := M') (h.2 a) (d.isLocalDiffeomorph (q a))⟩

/-- Property, dimension. The mapping torus of a diffeomorphism of a manifold of dimension `n`
has dimension `n + 1`; in particular that of a surface diffeomorphism is a three-manifold. -/
theorem isMappingTorusQuotient_finrank_eq [FiniteDimensional ℝ E₂] [Nonempty S]
    (h : IsMappingTorusQuotient I f q) : finrank ℝ E = finrank ℝ E₂ + 1 := by
  obtain ⟨x⟩ := ‹Nonempty S›
  have hb : Function.Bijective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I q (x, (0 : ℝ))) :=
    (h.2 (x, (0 : ℝ))).bijective_mfderiv (by simp)
  have h1 : finrank ℝ (E₂ × ℝ) = finrank ℝ E :=
    (LinearEquiv.ofBijective
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I q (x, (0 : ℝ))).toLinearMap hb).finrank_eq
  rw [← h1, Module.finrank_prod, finrank_self]

/-- Property. The mapping torus of a diffeomorphism of a compact manifold is compact, that of
a connected manifold is connected, and that of a Hausdorff manifold is Hausdorff: the mapping
torus of a diffeomorphism of a closed surface is a closed three-manifold. -/
theorem isMappingTorusQuotient_compactSpace_connectedSpace_t2Space [CompactSpace S]
    [ConnectedSpace S] [T2Space S] (h : IsMappingTorusQuotient I f q) :
    CompactSpace M ∧ ConnectedSpace M ∧ T2Space M :=
  ⟨(isMappingTorusQuotient_isPresentation h).compactSpace,
    (isMappingTorusQuotient_isPresentation h).connectedSpace,
    (isMappingTorusQuotient_isPresentation h).t2Space⟩

/-- Property, convention. Running the real line backwards turns a projection onto the mapping
torus of `f` into a projection onto the mapping torus of the inverse of `f`: gluing `(x, 1)`
to `(f x, 0)` gives the same manifold. -/
theorem isMappingTorusQuotient_symm (h : IsMappingTorusQuotient I f q) :
    IsMappingTorusQuotient I f.symm (fun a => q (a.1, -a.2)) := by
  let ρ : (S × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), J.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    (Diffeomorph.refl J S ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
  have hq : (fun a : S × ℝ => q (a.1, -a.2)) = q ∘ ρ := rfl
  refine ⟨MappingTorusB.isPresentation_iff_exists_homeomorph.1
    (isMappingTorusQuotient_isPresentation h).inv, ?_⟩
  rw [hq]
  exact fun a => IsLocalDiffeomorphAt.comp (K := I) (P := M) (ρ.isLocalDiffeomorph a)
    (h.2 (ρ a))

/-- Example, existence. Every diffeomorphism `f` of a manifold `S` has a mapping torus: the
quotient space of `S × ℝ`, with the smooth structure pushed forward from `S × ℝ`, and its
quotient map. -/
theorem isMappingTorusQuotient_mk (f : S ≃ₘ^∞⟮J, J⟯ S) :
    IsMappingTorusQuotient (J.prod 𝓘(ℝ, ℝ)) f (MappingTorusB.mk f.toHomeomorph) :=
  ⟨⟨Homeomorph.refl _, rfl⟩, MappingTorusB.isLocalDiffeomorph_mk f⟩

/-- Example, a manifold given independently. The product `S × Circle` is the mapping torus of
the identity of `S`, through the projection `(x, t) ↦ (x, exp (2πit))`. -/
theorem isMappingTorusQuotient_prod_circle :
    IsMappingTorusQuotient (J.prod (𝓡 1)) (Diffeomorph.refl J S ∞)
      (fun a : S × ℝ => (a.1, Circle.exp (2 * Real.pi * a.2))) :=
  ⟨MappingTorusB.isPresentation_iff_exists_homeomorph.1 (MappingTorusB.isPresentation_prod_circle S),
    (Diffeomorph.refl J S ∞).isLocalDiffeomorph.prodMap
      (Manifold.isLocalDiffeomorph_circleExp_mul (by positivity))⟩

/-- Property. The mapping tori of the identity of `S` are the manifolds diffeomorphic to
`S × Circle`. -/
theorem exists_isMappingTorusQuotient_refl_iff :
    (∃ q : S × ℝ → M, IsMappingTorusQuotient I (Diffeomorph.refl J S ∞) q) ↔
      Nonempty ((S × Circle) ≃ₘ^∞⟮J.prod (𝓡 1), I⟯ M) :=
  ⟨fun ⟨_, hq⟩ =>
    let ⟨d, _⟩ := isMappingTorusQuotient_exists_diffeomorph isMappingTorusQuotient_prod_circle hq
    ⟨d⟩,
    fun ⟨d⟩ => ⟨_, isMappingTorusQuotient_comp_diffeomorph isMappingTorusQuotient_prod_circle d⟩⟩

/-- Example, the quotient by a free involution. Let `τ` be a diffeomorphism of `S` with
`τ ∘ τ = id`, and let `π : S × Circle → M` present `M` as the quotient of `S × Circle` by the
involution `(m, z) ↦ (τ m, -z)`: a surjective local diffeomorphism whose fibres are its orbits.
Then `M` is the mapping torus of `τ`, through the projection `(x, t) ↦ π (x, exp (πit))`. -/
theorem isMappingTorusQuotient_involution {τ : S ≃ₘ^∞⟮J, J⟯ S} (hτ : ∀ x, τ (τ x) = x)
    {π : S × Circle → M} (hπ : IsLocalDiffeomorph (J.prod (𝓡 1)) I ∞ π)
    (hs : Function.Surjective π)
    (hfib : ∀ a b : S × Circle, π a = π b ↔
      b = a ∨ (b.1 = τ a.1 ∧ (b.2 : ℂ) = -(a.2 : ℂ))) :
    IsMappingTorusQuotient I τ (fun a : S × ℝ => π (a.1, Circle.exp (Real.pi * a.2))) := by
  have hg : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod (𝓡 1)) ∞
      (fun a : S × ℝ => (a.1, Circle.exp (Real.pi * a.2))) :=
    (Diffeomorph.refl J S ∞).isLocalDiffeomorph.prodMap
      (Manifold.isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero)
  have hq : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞
      (fun a : S × ℝ => π (a.1, Circle.exp (Real.pi * a.2))) := fun a =>
    IsLocalDiffeomorphAt.comp I M (hg a) (hπ _)
  have h2 : τ.toHomeomorph * τ.toHomeomorph = 1 := Homeomorph.ext hτ
  have he : ∀ k : ℤ, τ.toHomeomorph ^ (2 * k) = 1 := fun k => by
    rw [zpow_mul, zpow_two, h2, one_zpow]
  have ho : ∀ k : ℤ, τ.toHomeomorph ^ (2 * k + 1) = τ.toHomeomorph := fun k => by
    rw [zpow_add_one, he, one_mul]
  have hneg : ∀ t : ℝ, (Circle.exp (Real.pi * (t + 1)) : ℂ) = -(Circle.exp (Real.pi * t) : ℂ) :=
    fun t => by
      rw [mul_add, mul_one, Circle.exp_add, Circle.coe_mul, Circle.coe_exp (Real.pi),
        Complex.exp_pi_mul_I, mul_neg_one]
  refine isMappingTorusQuotient_iff_fibres.2 ⟨⟨hq.contMDiff.continuous, hq.isOpenMap, ?_, ?_⟩, hq⟩
  · intro y
    obtain ⟨⟨x, z⟩, rfl⟩ := hs y
    exact ⟨(x, Complex.arg z / Real.pi), by
      simp only [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]⟩
  · intro a b
    rw [hfib]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
        refine ⟨2 * m, Prod.ext ?_ ?_⟩
        · rw [he]; exact h1
        · have : b.2 = a.2 + 2 * m := by
            have hpi := Real.pi_ne_zero
            field_simp at hm ⊢
            linarith
          simpa using this
      · rw [← hneg] at h2
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h2)
        refine ⟨2 * m + 1, Prod.ext ?_ ?_⟩
        · rw [ho]; exact h1
        · have : b.2 = a.2 + (2 * m + 1) := by
            have hpi := Real.pi_ne_zero
            field_simp at hm ⊢
            linarith
          simpa using this
    · rintro ⟨n, rfl⟩
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · refine Or.inl (Prod.ext ?_ ?_)
        · rw [he]; rfl
        · exact Circle.exp_eq_exp.2 ⟨k, by push_cast; ring⟩
      · refine Or.inr ⟨by rw [ho]; rfl, ?_⟩
        rw [← hneg]
        exact congrArg _ (Circle.exp_eq_exp.2 ⟨k, by push_cast; ring⟩)

end Properties

section Orientation

variable {E₂ H₂ E H : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {oS : Manifold.Orientation J S} {oM : Manifold.Orientation I M}
  {f : S ≃ₘ^∞⟮J, J⟯ S} {q : S × ℝ → M}

/-- Property, the orientation of a mapping torus. If `f` preserves an orientation of `S`, its
mapping torus has exactly one orientation to which the projection carries the product of the
orientation of `S` and the standard orientation of the line. -/
theorem isMappingTorusQuotient_existsUnique_orientation (h : IsMappingTorusQuotient I f q)
    (hf : oS.Preserves oS f) :
    ∃! o : Manifold.Orientation I M, (oS.prod realLineOrientation).Preserves o q := by
  have hp := isMappingTorusQuotient_isPresentation h
  refine Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    h.2 hp.surjective fun a b hab => ?_
  obtain ⟨n, rfl⟩ := hp.apply_eq_iff.1 hab
  exact ⟨MappingTorusB.shift f.toHomeomorph n, rfl,
    Filter.Eventually.of_forall fun z => hp.apply_shift n z,
    ((MappingTorusB.contMDiff_shift f n) a).mdifferentiableAt (by simp),
    MappingTorusB.preserves_shift hf _ n a⟩

/-- Property. Only orientation-preserving diffeomorphisms have a mapping torus with an
orientation to which the projection carries the product orientation. -/
theorem isMappingTorusQuotient_preserves_self (h : IsMappingTorusQuotient I f q)
    (ho : (oS.prod realLineOrientation).Preserves oM q) : oS.Preserves oS f :=
  IsMappingTorusMap.preserves_self (oM := oM) (q := q) ⟨h.1, h.2, ho⟩

/-- Link. The oriented manifold `M` is the mapping torus of `f` in the sense of
`Manifold3.IsMappingTorus` exactly when some projection onto the mapping torus carries the
product orientation of `S × ℝ` to the orientation of `M`. -/
theorem isMappingTorus_iff_exists_isMappingTorusQuotient :
    IsMappingTorus oS f oM ↔
      ∃ q : S × ℝ → M, IsMappingTorusQuotient I f q ∧
        (oS.prod realLineOrientation).Preserves oM q :=
  ⟨fun ⟨q, h1, h2, h3⟩ => ⟨q, ⟨h1, h2⟩, h3⟩, fun ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q, h1, h2, h3⟩⟩

end Orientation

section Euclidean

/-- Example, the source's kind. Every orientation-preserving diffeomorphism of a compact
Hausdorff oriented surface has a mapping torus that is a compact Hausdorff three-manifold
modelled on Euclidean three-space, with an orientation to which the projection carries the
product orientation: the quotient space, its charts followed by a linear isomorphism of
`ℝ² × ℝ` onto `ℝ³`. -/
theorem exists_isMappingTorusQuotient_euclidean.{u} {S : Type u} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (f : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S)
    (hf : oS.Preserves oS f) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (p : S × ℝ → M),
      CompactSpace M ∧ T2Space M ∧ IsMappingTorusQuotient (𝓡 3) f p ∧
        (oS.prod realLineOrientation).Preserves o p := by
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq hrank
  let ψ : OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)
      (EuclideanSpace ℝ (Fin 3)) := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ψ ψ.source :=
    Manifold.contMDiffOn_of_model_eq (Φ := L) (U := Set.univ) L.continuous.continuousOn
      L.contDiff.contDiffOn (Set.subset_univ _) fun _ _ => rfl
  have hψ' : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ ψ.symm ψ.target :=
    Manifold.contMDiffOn_of_model_eq (Φ := L.symm) (U := Set.univ)
      L.symm.continuous.continuousOn L.symm.contDiff.contDiffOn (Set.subset_univ _)
      fun _ _ => rfl
  have h : ∀ x : MappingTorusB f.toHomeomorph,
      chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) x x ∈ ψ.source := fun _ => Set.mem_univ _
  have hM : IsManifold (𝓡 3) ∞ (Manifold.ModelChange ψ (MappingTorusB f.toHomeomorph) h) :=
    Manifold.ModelChange.isManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) hψ hψ' _ h
  have hq := isMappingTorusQuotient_comp_diffeomorph (isMappingTorusQuotient_mk f)
    (Manifold.ModelChange.diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) hψ hψ' _ h)
  obtain ⟨o, ho, -⟩ := isMappingTorusQuotient_existsUnique_orientation hq hf
  exact ⟨Manifold.ModelChange ψ (MappingTorusB f.toHomeomorph) h, inferInstance, inferInstance,
    hM, o, _, inferInstance, inferInstance, hq, ho⟩

end Euclidean

section Torus

/-- Example, closed surfaces.  For an integer matrix of determinant one with rows `(a, b)` and
`(c, d)`, the diffeomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus
`Circle × Circle` preserves the standard orientation; the quotient space of its mapping torus is
compact, and its quotient map is a projection onto the mapping torus which carries the product
orientation to an orientation of the quotient. -/
theorem exists_isMappingTorusQuotient_torus {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ (f : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
      (oM : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (MappingTorusB f.toHomeomorph)),
      (∀ z w : Circle, f (z, w) = (z ^ a * w ^ b, z ^ c * w ^ d)) ∧
        IsMappingTorusQuotient (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) f
          (MappingTorusB.mk f.toHomeomorph) ∧
        (Surface.torusOrientation.prod realLineOrientation).Preserves oM
          (MappingTorusB.mk f.toHomeomorph) ∧
        CompactSpace (MappingTorusB f.toHomeomorph) := by
  have hp : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Torus.linDiffeomorph h) :=
    Surface.preserves_torusOrientation_linMap (by omega)
  have hq := isMappingTorusQuotient_mk (Torus.linDiffeomorph h)
  obtain ⟨oM, hoM, -⟩ := isMappingTorusQuotient_existsUnique_orientation hq hp
  exact ⟨Torus.linDiffeomorph h, oM, fun z w => rfl, hq, hoM,
    (isMappingTorusQuotient_compactSpace_connectedSpace_t2Space hq).1⟩

/-- Example.  The three-torus `(Circle × Circle) × Circle` is the mapping torus of the identity
of the torus. -/
theorem isMappingTorusQuotient_threeTorus :
    IsMappingTorusQuotient (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞)
      (fun a : (Circle × Circle) × ℝ => (a.1, Circle.exp (2 * Real.pi * a.2))) :=
  isMappingTorusQuotient_prod_circle

/-- Non-example.  Exchanging the two factors of the torus is a diffeomorphism that reverses
orientation: it has a mapping torus, but no orientation of it is compatible with the product
orientation through a projection. -/
theorem not_preserves_torus_swap {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (oM : Manifold.Orientation I M)
    (q : (Circle × Circle) × ℝ → M)
    (hq : IsMappingTorusQuotient I (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞) q) :
    ¬ (Surface.torusOrientation.prod realLineOrientation).Preserves oM q := fun h =>
  (isMappingTorusQuotient_preserves_self hq h ((1 : Circle), (1 : Circle))).not_neg
    (Surface.reverses_torusOrientation_swap ((1 : Circle), (1 : Circle)))

end Torus

end Manifold3
