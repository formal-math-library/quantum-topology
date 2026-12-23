/-
Tests for surgery along a cut.
-/
import Canon.Manifold.CutSurgery
import Canon.Lemmas.Manifold.CutSurgery
import Canon.Lemmas.Manifold.CutSurgeryUnique

/-!
# Tests for `Manifold.IsCutSurgery`

* First properties: a bicollar is injective on the closed collar and maps its closed subsets to
  closed subsets; the support of the gluing map lies in the interior of `E` and its copy in `M`
  is closed; the result of a surgery has no boundary.
* The gluing rule: in the result, the point `x` of the lower side of the cut is glued to the
  point `f x` of the upper side.
* Uniqueness: two results of the same surgery are diffeomorphic, compatibly with the inclusions
  and the collar maps; the values of the maps that the definition does not use play no role.
* Examples: the identity of `E × ℝ` is a bicollar of `E`; surgery with the identity as gluing map
  gives `M` itself, and then the inclusion is a diffeomorphism; surgery on the product `E × ℝ`
  along `E × {0}` with any gluing map `f` gives `E × ℝ` again, the upper half being twisted by
  the inverse of `f`; the plane cut along the horizontal axis and glued again after
  multiplication by two.
* Non-examples in the plane, for multiplication by two: the untwisted plane, the plane twisted
  the wrong way, and a collar map that slips along the new copy of the axis; folding the lower
  half plane onto the upper one is not a bicollar of the axis.
* Values of the maps used in the examples: the half twist, multiplication by two and the slip
  along the axis.
-/

namespace Manifold

open Set Function Topology
open scoped Manifold ContDiff

section Properties

variable {EM HM EE HE : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {I : ModelWithCorners ℝ EM HM} {J : ModelWithCorners ℝ EE HE}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E] {c : E × ℝ → M}

/-- A bicollar is injective on the closed collar `E × [-1, 1]`. -/
theorem IsBicollar.injOn_closedCollar (h : IsBicollar I J c) :
    InjOn c ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1) :=
  h.injOn

/-- The hypersurface is closed in `M`: a bicollar maps `E × {0}` onto a closed subset. -/
theorem IsBicollar.isClosed_image_zero (h : IsBicollar I J c) :
    IsClosed (c '' ((univ : Set E) ×ˢ ({0} : Set ℝ))) :=
  h.isClosed_image (isClosed_univ.prod isClosed_singleton)
    (prod_mono subset_rfl (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩))

/-- The support of the identity is empty. -/
theorem movedSupport_refl_eq_empty : movedSupport (Diffeomorph.refl J E ∞) = ∅ :=
  movedSupport_refl

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ E]
  {f : Diffeomorph J J E E ∞}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM M'] [IsManifold I ∞ M']
  {ι : M → M'} {φ : E × ℝ → M'}

/-- The support of the gluing map of a surgery is disjoint from the boundary of `E`. -/
theorem IsCutSurgery.movedSupport_subset_interior (h : IsCutSurgery I J c f ι φ) :
    movedSupport f ⊆ J.interior E :=
  h.support_subset_interior

/-- The set along which `M` is cut, the copy in `M` of the support of the gluing map, is
closed. -/
theorem IsCutSurgery.isClosed_cut (h : IsCutSurgery I J c f ι φ) :
    IsClosed (c '' (movedSupport f ×ˢ ({0} : Set ℝ))) :=
  h.isClosed_image_support

/-- Trivial twist. Surgery with the identity as gluing map gives `M` itself, with the identity
as inclusion and the bicollar as collar map. -/
theorem isCutSurgery_refl_id (hc : IsBicollar I J c) :
    IsCutSurgery I J c (Diffeomorph.refl J E ∞) id c :=
  isCutSurgery_refl hc

/-- Trivial twist. If the gluing map is the identity, the inclusion is a diffeomorphism of `M`
onto the result, whatever the two charts are. -/
theorem IsCutSurgery.inclusion_diffeomorph_of_refl
    (h : IsCutSurgery I J c (Diffeomorph.refl J E ∞) ι φ) :
    ∃ Ψ : Diffeomorph I I M M' ∞, ⇑Ψ = ι :=
  h.exists_diffeomorph_of_refl

/-- The result of a surgery on a manifold without boundary has no boundary. -/
theorem IsCutSurgery.boundaryless_result (h : IsCutSurgery I J c f ι φ) :
    BoundarylessManifold I M' :=
  h.boundarylessManifold

/-- The gluing rule, lower side. In the result of a surgery, a point that approaches `x` in `E`
from the lower side of the collar, along `t ↦ c (x, t)` with `t < 0`, arrives at the point
`φ (x, 0)`. -/
theorem IsCutSurgery.tendsto_inclusion_lower (h : IsCutSurgery I J c f ι φ) {x : E}
    (hx : x ∈ J.interior E) :
    Filter.Tendsto (fun t : ℝ => ι (c (x, t))) (𝓝[<] 0) (𝓝 (φ (x, 0))) :=
  h.tendsto_lower hx

/-- The gluing rule, upper side. In the result of a surgery, a point that approaches `f x` in
`E` from the upper side of the collar, along `t ↦ c (f x, t)` with `t > 0`, arrives at the same
point `φ (x, 0)`: the point `x` of the lower side is glued to the point `f x` of the upper
side. -/
theorem IsCutSurgery.tendsto_inclusion_upper (h : IsCutSurgery I J c f ι φ) {x : E}
    (hx : x ∈ J.interior E) :
    Filter.Tendsto (fun t : ℝ => ι (c (f x, t))) (𝓝[>] 0) (𝓝 (φ (x, 0))) :=
  h.tendsto_upper hx

/-- Uniqueness. Two manifolds obtained from `M` by surgery along the same bicollar with the same
gluing map are diffeomorphic, by a diffeomorphism that matches the two inclusions off the cut
and the two collar maps on the open collar. -/
theorem IsCutSurgery.diffeomorph_unique
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace HM M''] [IsManifold I ∞ M'']
    {ι' : M → M''} {φ' : E × ℝ → M''}
    (h : IsCutSurgery I J c f ι φ) (h' : IsCutSurgery I J c f ι' φ') :
    ∃ Ψ : Diffeomorph I I M' M'' ∞,
      (∀ y ∉ c '' (movedSupport f ×ˢ ({0} : Set ℝ)), Ψ (ι y) = ι' y) ∧
      ∀ p ∈ J.interior E ×ˢ Ioo (-1 : ℝ) 1, Ψ (φ p) = φ' p :=
  h.exists_diffeomorph h'

/-- Values that are not used. Changing the bicollar outside the closed collar, the inclusion on
the cut and the collar map outside the open collar does not change the relation. -/
theorem IsCutSurgery.of_eqOn {c' : E × ℝ → M} {ι' : M → M'} {φ' : E × ℝ → M'}
    (h : IsCutSurgery I J c f ι φ) (hc : EqOn c' c ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1))
    (hι : EqOn ι' ι (c '' (movedSupport f ×ˢ ({0} : Set ℝ)))ᶜ)
    (hφ : EqOn φ' φ (J.interior E ×ˢ Ioo (-1 : ℝ) 1)) : IsCutSurgery I J c' f ι' φ' :=
  h.congr hc hι hφ

end Properties

section HalfTwist

variable {E : Type*}

/-- The half twist of `E × ℝ` by a map `g` of `E` is the identity on the closed lower half. -/
theorem halfTwist_apply_of_nonpos (g : E → E) (x : E) {t : ℝ} (ht : t ≤ 0) :
    halfTwist g (x, t) = (x, t) :=
  halfTwist_of_nonpos g ht

/-- The half twist of `E × ℝ` by a map `g` of `E` applies `g` on the open upper half. -/
theorem halfTwist_apply_of_pos (g : E → E) (x : E) {t : ℝ} (ht : 0 < t) :
    halfTwist g (x, t) = (g x, t) :=
  halfTwist_of_pos g ht

end HalfTwist

section Product

variable {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {J : ModelWithCorners ℝ EE HE} {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]

/-- Example. In the product `E × ℝ` the identity is a bicollar of `E`, placed as `E × {0}`. -/
theorem isBicollar_id_prod : IsBicollar (J.prod 𝓘(ℝ)) J (id : E × ℝ → E × ℝ) :=
  isBicollar_id J E

variable [IsManifold J ∞ E] [BoundarylessManifold J E]

/-- Example. Surgery on the product `E × ℝ` along `E × {0}` with gluing map `f` gives `E × ℝ`
again: the lower half is included as it is and the upper half after the twist by the inverse
of `f`. -/
theorem isCutSurgery_prod_halfTwist (f : Diffeomorph J J E E ∞) :
    IsCutSurgery (J.prod 𝓘(ℝ)) J id f (halfTwist f.symm) id :=
  isCutSurgery_halfTwist f

/-- Every manifold obtained from the product `E × ℝ` by surgery along `E × {0}`, with any
gluing map, is diffeomorphic to `E × ℝ`. -/
theorem IsCutSurgery.nonempty_diffeomorph_prod {f : Diffeomorph J J E E ∞}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (ModelProd HE ℝ) M']
    [IsManifold (J.prod 𝓘(ℝ)) ∞ M'] {ι : E × ℝ → M'} {φ : E × ℝ → M'}
    (h : IsCutSurgery (J.prod 𝓘(ℝ)) J id f ι φ) :
    Nonempty (Diffeomorph (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) (E × ℝ) M' ∞) :=
  let ⟨Ψ, _⟩ := (isCutSurgery_halfTwist f).exists_diffeomorph h
  ⟨Ψ⟩

end Product

section Plane

/-- The diffeomorphism `lineDoubling` of the line is multiplication by two. -/
theorem lineDoubling_apply_eq (x : ℝ) : lineDoubling x = x * 2 :=
  lineDoubling_apply x

/-- The inverse of `lineDoubling` is division by two. -/
theorem lineDoubling_symm_apply_eq (x : ℝ) : lineDoubling.symm x = x / 2 := by
  rw [lineDoubling_symm_apply, div_eq_mul_inv]

/-- The map `axisSlip` of the plane doubles the points of the horizontal axis. -/
theorem axisSlip_apply_zero (x : ℝ) : axisSlip (x, 0) = (x * 2, 0) :=
  axisSlip_zero x

/-- The map `axisSlip` of the plane fixes the points off the horizontal axis. -/
theorem axisSlip_apply_of_ne (x : ℝ) {t : ℝ} (ht : t ≠ 0) : axisSlip (x, t) = (x, t) :=
  axisSlip_of_ne ht

/-- Non-example. Folding the lower half plane onto the upper one, `(x, t) ↦ (x, |t|)`, is a
collar of the horizontal axis on one side only, not a bicollar: it is not injective on the
closed collar. -/
theorem not_isBicollar_abs :
    ¬ IsBicollar (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (fun p : ℝ × ℝ => (p.1, |p.2|)) := by
  intro h
  have h1 : ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (-1 : ℝ)) :=
    h.injOn (show ((0 : ℝ), (1 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_univ _, by norm_num, by norm_num⟩)
      (show ((0 : ℝ), (-1 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_univ _, by norm_num, by norm_num⟩)
      (show ((0 : ℝ), |(1 : ℝ)|) = ((0 : ℝ), |(-1 : ℝ)|) by norm_num)
  have h2 : (1 : ℝ) = -1 := congrArg Prod.snd h1
  norm_num at h2

/-- Multiplication by two on the line moves every point but `0`: its support is the line. -/
theorem movedSupport_lineDoubling_eq_univ : movedSupport lineDoubling = univ :=
  movedSupport_lineDoubling

/-- Example. The plane cut along the horizontal axis and glued again after multiplication by
two: the result is the plane, the upper half plane being included after division by two. -/
theorem isCutSurgery_plane_lineDoubling :
    IsCutSurgery (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) id lineDoubling (halfTwist lineDoubling.symm) id :=
  isCutSurgery_halfTwist lineDoubling

/-- Non-example. The plane with the identity as inclusion is not the result of the surgery
with multiplication by two: the two sides are glued without the twist. -/
theorem not_isCutSurgery_plane_lineDoubling_id :
    ¬ IsCutSurgery (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) id lineDoubling id id := by
  intro h
  have h1 := h.2.2.2.2.2.2.2.2.1 1 (by simp [ModelWithCorners.interior_eq_univ]) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have h2 : (1 : ℝ) = lineDoubling 1 := congrArg Prod.fst h1
  rw [lineDoubling_apply] at h2
  norm_num at h2

/-- Non-example. Twisting the upper half plane by multiplication by two, and not by its
inverse, is not the result of the surgery with multiplication by two. -/
theorem not_isCutSurgery_plane_lineDoubling_halfTwist_lineDoubling :
    ¬ IsCutSurgery (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) id lineDoubling (halfTwist lineDoubling) id := by
  intro h
  have h1 := h.2.2.2.2.2.2.2.2.1 1 (by simp [ModelWithCorners.interior_eq_univ]) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [id, id,
    halfTwist_of_pos _ (show (0 : ℝ) < ((lineDoubling 1, (1 / 2 : ℝ)) : ℝ × ℝ).2 by norm_num)]
    at h1
  have h2 : (1 : ℝ) = lineDoubling (lineDoubling 1) := congrArg Prod.fst h1
  rw [lineDoubling_apply, lineDoubling_apply] at h2
  norm_num at h2

/-- Non-example. A collar map that is the identity off the horizontal axis and slips along the
new copy of the axis is not a chart of the result: it is not continuous. -/
theorem not_isCutSurgery_plane_lineDoubling_axisSlip :
    ¬ IsCutSurgery (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) id lineDoubling (halfTwist lineDoubling.symm)
      axisSlip := by
  intro h
  have h1 := h.2.2.2.2.1 ⟨((1 : ℝ), (0 : ℝ)),
    ⟨by simp [ModelWithCorners.interior_eq_univ], by norm_num, by norm_num⟩⟩
  exact not_continuousAt_axisSlip h1.contMDiffAt.continuousAt

/-- Non-example. The bicollar of a surgery embeds the closed band `E × [-1, 1]`, the end levels
included. The map of the plane that is the identity above the level `-1` and moves the level
`-1` onto the level `1` is not the bicollar of a surgery on the horizontal axis, not even with
the identity as gluing map, as inclusion and as collar map: it sends `(0, -1)` and `(0, 1)` to
the same point. -/
theorem not_isCutSurgery_plane_of_collar_end :
    ¬ IsCutSurgery (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : ℝ × ℝ => (p.1, if p.2 ≤ -1 then (1 : ℝ) else p.2))
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞) id id := by
  intro h
  have h1 := h.1.injOn
    (show ((0 : ℝ), (-1 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 from
      ⟨mem_univ _, by norm_num, by norm_num⟩)
    (show ((0 : ℝ), (1 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 from
      ⟨mem_univ _, by norm_num, by norm_num⟩)
    (by norm_num)
  have h2 : (-1 : ℝ) = 1 := congrArg Prod.snd h1
  norm_num at h2

end Plane

end Manifold
