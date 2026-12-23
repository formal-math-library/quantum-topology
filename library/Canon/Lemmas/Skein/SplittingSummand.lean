/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.SplittingHom
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.Skein.SummandPair
import Canon.Lemmas.Skein.SummandTransverse

/-!
# The splitting homomorphism of a surface with an untouched part

Let `pr : S₀ → S` glue two boundary edges `a` and `b` of the surface `S₀`, and let `S₀` be the
disjoint union of a part `X` that contains the two edges and a part `Y`: there are complementary
summands `jX : X → S₀` and `jY : Y → S₀` (`Skein.IsSummand`).  Then `S` is the disjoint union of
the glued part `X'`, with a projection `prX : X → X'`, and the same `Y`.  The stated skein
modules of `S₀` and `S` are the tensor products of those of their parts
(`Skein.StatedSkein.exists_linearEquiv_tmul_boundaryPart`), and the splitting homomorphism `θ`
of `pr` is the splitting homomorphism `θX` of `prX` tensored with the identity of the stated
skein module of `Y`: a lift of a stated tangle of `S` is a lift of its part over `X'` together
with its part over `Y`, unchanged.

Hence `θ` is injective as soon as `θX ⊗ id` is injective.  Nothing is asked of the part `Y`: it
may have closed components, or components without an ideal triangulation.

## Main statements

* `Skein.IsSplittingHom.mem_lifts_iff_boundaryPart`: the lifts of a stated tangle, through their
  parts.
* `Skein.IsSplittingHom.bijOn_boundaryPart_lifts`: the part over `X` is a bijection from the
  lifts of a stated tangle onto the lifts of its part over `X'`.
* `Skein.IsSplittingHom.comp_eq_rTensor_comp`: the splitting homomorphism is `θX ⊗ id` through
  the tensor decompositions.
* `Skein.IsSplittingHom.injective_of_isSummand`: the injectivity criterion.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

universe u

noncomputable section

namespace Skein

variable {S₀ S X X' Y : Type u}
  [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] [IsManifold (𝓡∂ 2) ∞ X']
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y]
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S}
  {oX : Manifold.Orientation (𝓡∂ 2) X} {oX' : Manifold.Orientation (𝓡∂ 2) X'}
  {oY : Manifold.Orientation (𝓡∂ 2) Y}
  {jX : X → S₀} {rX : S₀ → X} {jY : Y → S₀} {rY : S₀ → Y}
  {jX' : X' → S} {rX' : S → X'} {jY' : Y → S} {rY' : S → Y}
  {pr : S₀ → S} {prX : X → X'}

/-! ### The lifts of a stated tangle and their parts -/

/-- **The lifts of a stated tangle, through their parts.**  Let the surface `S₀` be the disjoint
union of the summands `X` and `Y`, and the surface `S` that of `X'` and `Y`, and let
`pr : S₀ → S` be `prX : X → X'` on `X` and the identity on `Y`.  A stated tangle `T₀` of `S₀` is
a lift along `pr` of the stated tangle `T` of `S` exactly when its part over `X` is a lift along
`prX` of the part of `T` over `X'` and its part over `Y` is the part of `T` over `Y`. -/
theorem IsSplittingHom.mem_lifts_iff_boundaryPart (hX : IsSummand oX o₀ jX rX)
    (hY : IsSummand oY o₀ jY rY) (hc : IsCompl (range jX) (range jY))
    (hX' : IsSummand oX' o jX' rX') (hY' : IsSummand oY o jY' rY')
    (hd' : Disjoint (range jX') (range jY')) (hprX : ∀ x, pr (jX x) = jX' (prX x))
    (hprY : ∀ y, pr (jY y) = jY' y) {T : StatedSurfaceTangle (𝓡∂ 2) S}
    {T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀} :
    T₀ ∈ IsSplittingHom.lifts pr T ↔
      T₀.boundaryPart hX ∈ IsSplittingHom.lifts prX (T.boundaryPart hX') ∧
        T₀.boundaryPart hY = T.boundaryPart hY' := by
  constructor
  · rintro ⟨hB, hs1, hs2⟩
    refine ⟨⟨fun _ => ?_, fun _ l p hp => ?_, fun _ _ l p q hpq hh => ?_⟩,
      Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
    · ext p
      change (jX p.1, p.2) ∈ T₀.1.1 ↔ (jX' (prX p.1), p.2) ∈ T.1.1
      rw [hB (), ← hprX]
      exact Iff.rfl
    · change (jX p.1, p.2) ∈ T₀.1.2 l ↔ (jX' (prX p.1), p.2) ∈ T.1.2 l
      rw [← hprX]
      exact hs1 () l (jX p.1, p.2) (by
        change pr (jX p.1) ∈ _
        rw [hprX]
        exact hX'.boundary _ hp)
    · exact hs2 () () l (jX p.1, p.2) (jX q.1, q.2) (by
        change pr (jX p.1) = pr (jX q.1)
        rw [hprX, hprX]
        exact congrArg jX' hpq) hh
    · ext p
      change (jY p.1, p.2) ∈ T₀.1.1 ↔ (jY' p.1, p.2) ∈ T.1.1
      rw [hB (), ← hprY]
      exact Iff.rfl
    · ext p
      change (jY p.1, p.2) ∈ T₀.1.2 l ↔ (jY' p.1, p.2) ∈ T.1.2 l
      by_cases hb : jY' p.1 ∈ (𝓡∂ 2).boundary S
      · rw [← hprY]
        exact hs1 () l (jY p.1, p.2) (by
          change pr (jY p.1) ∈ _
          rw [hprY]
          exact hb)
      · refine ⟨fun h => absurd (hY'.boundary _ (hY.mem_boundary_iff.1 ?_)) hb,
          fun h => absurd (T.fst_mem_of_mem_ends h) hb⟩
        exact T₀.fst_mem_of_mem_ends h
  · rintro ⟨⟨hB, hs1, hs2⟩, eY⟩
    have hbX : ∀ (x : X) (t : ℝ), (jX x, t) ∈ T₀.1.1 ↔ (pr (jX x), t) ∈ T.1.1 := by
      intro x t
      have h1 : (jX x, t) ∈ T₀.1.1 ↔ (x, t) ∈ (T₀.boundaryPart hX).1.1 := Iff.rfl
      rw [h1, hB (), hprX]
      exact Iff.rfl
    have hbY : ∀ (y : Y) (t : ℝ), (jY y, t) ∈ T₀.1.1 ↔ (pr (jY y), t) ∈ T.1.1 := by
      intro y t
      have h1 : (jY y, t) ∈ T₀.1.1 ↔ (y, t) ∈ (T₀.boundaryPart hY).1.1 := Iff.rfl
      rw [h1, eY, hprY]
      exact Iff.rfl
    have heY : ∀ (y : Y) (t : ℝ) (l : ℤˣ),
        (jY y, t) ∈ T₀.1.2 l ↔ (pr (jY y), t) ∈ T.1.2 l := by
      intro y t l
      have h1 : (jY y, t) ∈ T₀.1.2 l ↔ (y, t) ∈ (T₀.boundaryPart hY).1.2 l := Iff.rfl
      rw [h1, eY, hprY]
      exact Iff.rfl
    refine ⟨fun _ => ?_, fun _ l p hp => ?_, fun _ _ l p q hpq hh => ?_⟩
    · ext ⟨z, t⟩
      rcases mem_range_or_of_isCompl hc z with ⟨⟨x, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩
      · exact hbX x t
      · exact hbY y t
    · obtain ⟨z, t⟩ := p
      rcases mem_range_or_of_isCompl hc z with ⟨⟨x, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩
      · have hbd : prX x ∈ (𝓡∂ 2).boundary X' := by
          refine hX'.mem_boundary_iff.1 ?_
          rw [← hprX]
          exact hp
        have h1 : (jX x, t) ∈ T₀.1.2 l ↔ (x, t) ∈ (T₀.boundaryPart hX).1.2 l := Iff.rfl
        rw [h1, hs1 () l (x, t) hbd]
        change (jX' (prX x), t) ∈ T.1.2 l ↔ (pr (jX x), t) ∈ T.1.2 l
        rw [hprX]
      · exact heY y t l
    · obtain ⟨z, t⟩ := p
      obtain ⟨z', t'⟩ := q
      obtain rfl : t = t' := hh
      rcases mem_range_or_of_isCompl hc z with ⟨⟨x, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩ <;>
        rcases mem_range_or_of_isCompl hc z' with ⟨⟨x', rfl⟩, -⟩ | ⟨⟨y', rfl⟩, -⟩
      · have hxx : prX x = prX x' := hX'.injective (by rw [← hprX, ← hprX]; exact hpq)
        exact hs2 () () l (x, t) (x', t) hxx rfl
      · exact absurd (show jX' (prX x) = jY' y' by rw [← hprX, ← hprY]; exact hpq) fun h =>
          disjoint_left.1 hd' ⟨prX x, rfl⟩ ⟨y', h.symm⟩
      · exact absurd (show jX' (prX x') = jY' y by rw [← hprX, ← hprY]; exact hpq.symm) fun h =>
          disjoint_left.1 hd' ⟨prX x', rfl⟩ ⟨y, h.symm⟩
      · obtain rfl : y = y' := hY'.injective (by rw [← hprY, ← hprY]; exact hpq)
        exact Iff.rfl

/-- **The part over the touched summand is a bijection on the lifts.**  In the situation of
`Skein.IsSplittingHom.mem_lifts_iff_boundaryPart`, taking the part over `X` is a bijection from
the lifts along `pr` of a stated tangle `T` of `S` onto the lifts along `prX` of the part of `T`
over `X'`. -/
theorem IsSplittingHom.bijOn_boundaryPart_lifts (hX : IsSummand oX o₀ jX rX)
    (hY : IsSummand oY o₀ jY rY) (hc : IsCompl (range jX) (range jY))
    (hX' : IsSummand oX' o jX' rX') (hY' : IsSummand oY o jY' rY')
    (hd' : Disjoint (range jX') (range jY')) (hprX : ∀ x, pr (jX x) = jX' (prX x))
    (hprY : ∀ y, pr (jY y) = jY' y) (T : StatedSurfaceTangle (𝓡∂ 2) S) :
    BijOn (fun T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀ => T₀.boundaryPart hX)
      (IsSplittingHom.lifts pr T) (IsSplittingHom.lifts prX (T.boundaryPart hX')) := by
  have hiff := fun T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀ =>
    IsSplittingHom.mem_lifts_iff_boundaryPart hX hY hc hX' hY' hd' hprX hprY (T := T) (T₀ := T₀)
  refine ⟨fun T₀ h => ((hiff T₀).1 h).1, fun T₀ h T₀' h' e => ?_, fun T₁ hT₁ => ?_⟩
  · exact StatedTangle.eq_of_boundaryPart_eq hX hY hc e
      (((hiff T₀).1 h).2.trans ((hiff T₀').1 h').2.symm)
  · obtain ⟨U, hU, hU'⟩ :=
      StatedTangle.exists_union_of_isSummand hX hY hc.disjoint T₁ (T.boundaryPart hY')
    obtain ⟨eX, eY⟩ := StatedTangle.boundaryPart_eq_of_union hX hY hc.disjoint hU hU'
    exact ⟨U, (hiff U).2 ⟨eX.symm ▸ hT₁, eY⟩, eX⟩

omit [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] in
/-- **The part over the glued summand of a transverse tangle is transverse.**  Let `X` and `X'`
be summands of the surfaces `S₀` and `S`, and let `pr : S₀ → S` restrict to `prX : X → X'`.  If
the set `a` lies in `X` and its image under `pr` does not meet the boundary of `S`, then the
part over `X'` of a stated tangle of `S` that is vertically transverse to `pr '' a` is
vertically transverse to the image under `prX` of the part of `a` in `X`. -/
theorem IsSplittingHom.isVerticallyTransverse_boundaryPart [T2Space X']
    (hX' : IsSummand oX' o jX' rX') (hprX : ∀ x, pr (jX x) = jX' (prX x)) {a : Set S₀}
    (ha : a ⊆ range jX) (hdisj : Disjoint (pr '' a) ((𝓡∂ 2).boundary S))
    {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsVerticallyTransverse (pr '' a)) :
    (T.boundaryPart hX').IsVerticallyTransverse (prX '' (jX ⁻¹' a)) := by
  have hset : jX' ⁻¹' (pr '' a) = prX '' (jX ⁻¹' a) := by
    ext x'
    constructor
    · rintro ⟨s, hs, hsx⟩
      obtain ⟨x, rfl⟩ := ha hs
      rw [hprX] at hsx
      exact ⟨x, hs, hX'.injective hsx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨jX x, hx, hprX x⟩
  rw [← hset]
  exact (hX'.isJointlyVerticallyTransverse_of_eq_preimage hX'.preimage_boundary
    (c := fun _ : Unit => pr '' a) (fun _ => hdisj)
    (hT.isJointlyVerticallyTransverse fun _ => rfl)
    (T₁ := T.boundaryPart hX') rfl).isVerticallyTransverse ()

/-! ### The splitting homomorphism -/

variable {R : Type*} [CommRing R] {r : Rˣ} {a b : Set S₀}
  {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r}
  {θX : StatedSkein oX' R r →ₐ[R] StatedSkein oX R r}

/-- **The splitting homomorphism is the splitting homomorphism of the touched part tensored
with the identity.**  Let `pr : S₀ → S` glue the boundary edges `a` and `b` of `S₀`, let `S₀` be
the disjoint union of the summands `X` and `Y` and `S` that of `X'` and `Y`, and let `pr` be
`prX : X → X'` on `X`, which glues the parts of `a` and `b` in `X`, and the identity on `Y`.
Let `θ` and `θX` be the splitting homomorphisms of `pr` and `prX`, and let `e₀` and `e` be
linear maps from the stated skein modules of `S₀` and `S` to the tensor products of those of
their summands which send the class of a stated tangle to the tensor product of the classes of
its parts.  Then `e₀ ∘ θ = (θX ⊗ id) ∘ e`. -/
theorem IsSplittingHom.comp_eq_rTensor_comp (hX : IsSummand oX o₀ jX rX)
    (hY : IsSummand oY o₀ jY rY) (hc : IsCompl (range jX) (range jY))
    (hX' : IsSummand oX' o jX' rX') (hY' : IsSummand oY o jY' rY')
    (hd' : Disjoint (range jX') (range jY')) (hprX : ∀ x, pr (jX x) = jX' (prX x))
    (hprY : ∀ y, pr (jY y) = jY' y) (hθ : IsSplittingHom a b pr θ)
    (hθX : IsSplittingHom (jX ⁻¹' a) (jX ⁻¹' b) prX θX)
    {e₀ : StatedSkein o₀ R r →ₗ[R] StatedSkein oX R r ⊗[R] StatedSkein oY R r}
    (he₀ : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S₀, e₀ (StatedSkein.mk o₀ R r T) =
      StatedSkein.mk oX R r (T.boundaryPart hX) ⊗ₜ[R] StatedSkein.mk oY R r (T.boundaryPart hY))
    {e : StatedSkein o R r →ₗ[R] StatedSkein oX' R r ⊗[R] StatedSkein oY R r}
    (he : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, e (StatedSkein.mk o R r T) =
      StatedSkein.mk oX' R r (T.boundaryPart hX') ⊗ₜ[R]
        StatedSkein.mk oY R r (T.boundaryPart hY')) :
    e₀ ∘ₗ θ.toLinearMap = θX.toLinearMap.rTensor (StatedSkein oY R r) ∘ₗ e := by
  have hg := hθ.1
  have := hg.t2Space
  have := hθX.1.t2Space
  -- the edge `a` lies in the touched summand
  have ha : a ⊆ range jX := by
    obtain ⟨x₀, -, hax₀⟩ := hg.1
    obtain ⟨x, hx, hax⟩ := hθX.1.1
    have hxa : jX x ∈ a := by
      have h1 : x ∈ jX ⁻¹' a := hax ▸ mem_connectedComponentIn hx
      exact h1
    have hpre : IsPreconnected a := hax₀ ▸ isPreconnected_connectedComponentIn
    exact hpre.subset_isClopen hX.isClopen_range ⟨jX x, hxa, x, rfl⟩
  have hdisj : Disjoint (pr '' a) ((𝓡∂ 2).boundary S) :=
    ((𝓡∂ 2).disjoint_interior_boundary (M := S)).mono_left hg.image_subset_interior
  refine StatedSkein.linearMap_ext o R r fun T => ?_
  obtain ⟨T', hiso, hT'⟩ :=
    StatedTangle.exists_isotopicB_isWallTransverse (by simp) o hg.isWallCurve T
  have hTv : T'.IsVerticallyTransverse (pr '' a) :=
    (StatedTangle.isWallTransverse_iff hg.isPreconnected_image T').1 hT'
  rw [StatedSkein.mk_eq_of_isotopic hiso]
  change e₀ (θ (StatedSkein.mk o R r T')) =
    θX.toLinearMap.rTensor (StatedSkein oY R r) (e (StatedSkein.mk o R r T'))
  rw [hθ.2 T' hTv, he, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    hθX.2 _ (IsSplittingHom.isVerticallyTransverse_boundaryPart hX' hprX ha hdisj hTv)]
  have hbij := IsSplittingHom.bijOn_boundaryPart_lifts hX hY hc hX' hY' hd' hprX hprY T'
  have hfin := IsSplittingHom.finite_lifts pr T'
  have hfinX := IsSplittingHom.finite_lifts prX (T'.boundaryPart hX')
  have h1 : e₀ (∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T', StatedSkein.mk o₀ R r T₀) =
      ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T', StatedSkein.mk oX R r (T₀.boundaryPart hX) ⊗ₜ[R]
        StatedSkein.mk oY R r (T'.boundaryPart hY') := by
    refine (AddMonoidHom.map_finsum_mem _ e₀.toAddMonoidHom hfin).trans ?_
    refine finsum_mem_congr rfl fun T₀ hT₀ => ?_
    change e₀ (StatedSkein.mk o₀ R r T₀) = _
    rw [he₀, ((IsSplittingHom.mem_lifts_iff_boundaryPart hX hY hc hX' hY' hd' hprX hprY).1
      hT₀).2]
  have h2 : (∑ᶠ T₁ ∈ IsSplittingHom.lifts prX (T'.boundaryPart hX'), StatedSkein.mk oX R r T₁)
        ⊗ₜ[R] StatedSkein.mk oY R r (T'.boundaryPart hY') =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts prX (T'.boundaryPart hX'), StatedSkein.mk oX R r T₁ ⊗ₜ[R]
        StatedSkein.mk oY R r (T'.boundaryPart hY') :=
    AddMonoidHom.map_finsum_mem _ ((TensorProduct.mk R (StatedSkein oX R r)
      (StatedSkein oY R r)).flip (StatedSkein.mk oY R r (T'.boundaryPart hY'))).toAddMonoidHom
      hfinX
  rw [h1, h2]
  exact finsum_mem_eq_of_bijOn _ hbij fun _ _ => rfl

/-- **The splitting homomorphism is injective if that of the touched part is, with
coefficients.**  Let `pr : S₀ → S` glue the boundary edges `a` and `b` of `S₀`, let `S₀` be the
disjoint union of the summands `X` and `Y` and `S` that of `X'` and `Y`, and let `pr` be
`prX : X → X'` on `X`, which glues the parts of `a` and `b` in `X`, and the identity on `Y`.
If the splitting homomorphism `θX` of `prX` stays injective after the tensor product with the
stated skein module of `Y`, then the splitting homomorphism `θ` of `pr` is injective. -/
theorem IsSplittingHom.injective_of_isSummand (hX : IsSummand oX o₀ jX rX)
    (hY : IsSummand oY o₀ jY rY) (hc : IsCompl (range jX) (range jY))
    (hX' : IsSummand oX' o jX' rX') (hY' : IsSummand oY o jY' rY')
    (hc' : IsCompl (range jX') (range jY')) (hprX : ∀ x, pr (jX x) = jX' (prX x))
    (hprY : ∀ y, pr (jY y) = jY' y) (hθ : IsSplittingHom a b pr θ)
    (hθX : IsSplittingHom (jX ⁻¹' a) (jX ⁻¹' b) prX θX)
    (hinj : Injective (θX.toLinearMap.rTensor (StatedSkein oY R r))) : Injective θ := by
  obtain ⟨e₀, he₀⟩ := StatedSkein.exists_linearEquiv_tmul_boundaryPart hX hY hc R r
  obtain ⟨e, he⟩ := StatedSkein.exists_linearEquiv_tmul_boundaryPart hX' hY' hc' R r
  have key := IsSplittingHom.comp_eq_rTensor_comp hX hY hc hX' hY' hc'.disjoint hprX hprY hθ hθX
    (e₀ := e₀.toLinearMap) he₀ (e := e.toLinearMap) he
  intro x y hxy
  have h1 : θX.toLinearMap.rTensor (StatedSkein oY R r) (e x) =
      θX.toLinearMap.rTensor (StatedSkein oY R r) (e y) := by
    have hx := LinearMap.congr_fun key x
    have hy := LinearMap.congr_fun key y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe] at hx hy
    rw [← hx, ← hy, hxy]
  exact e.injective (hinj h1)

end Skein
