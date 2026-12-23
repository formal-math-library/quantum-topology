import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Composition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Matrices
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.PlaceSurfaces

/-!
# Values of a homotopy inverse at canonical colourings

If the values of a homotopy equivalence pair the canonical colourings at each height one to one
along a relation, with units, then so do those of its inverse.

## Main results

* `LinkHomology.colourEntry_id_eq_zero`, `LinkHomology.isUnit_colourEntry_id`;
* `LinkHomology.colour_rel_of_inverse`, `LinkHomology.isUnit_colourEntry_inverse`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {r : ℤ}

/-- The identity has value zero between different colourings. -/
theorem colourEntry_id_eq_zero {B C : (ofLinkDiagram D).Layer r} {k l : PointColouring D}
    (hk : IsColoured D B.1 k) (hl : IsColoured D C.1 l) (hne : k ≠ l) :
    colourEntry k l (chainEntry ℤ hD hD (𝟙 _) r B C) = 0 := by
  rw [chainEntry_id]
  by_cases h : B.1 = C.1
  · obtain rfl := Subtype.ext h
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
    refine (congrArg (colourEntry k l) ?_).trans
      (colourEntry_pointSurface_eq_zero hk hl ∅ (p := p) (q := p) (R := Eq) rfl hp)
    exact (Mat_.id_apply_self _ _).trans (pointSurface_eq_id ℤ hD B.1).symm
  · exact (congrArg (colourEntry k l) (Mat_.id_apply_of_ne _ _ _ h)).trans (map_zero _)

/-- The identity has a unit as value at each colouring. -/
theorem isUnit_colourEntry_id {B : (ofLinkDiagram D).Layer r} {k : PointColouring D}
    (hk : IsColoured D B.1 k) : IsUnit (colourEntry k k (chainEntry ℤ hD hD (𝟙 _) r B B)) := by
  rw [chainEntry_id]
  refine ((congrArg (colourEntry k k) ?_).symm ▸
    isUnit_colourEntry_pointSurface (R := Eq) hk hk ∅ fun p q e => congrArg k e :)
  exact (Mat_.id_apply_self _ _).trans (pointSurface_eq_id ℤ hD B.1).symm

section Inverse

variable {φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}
  {ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D).bracket ℤ hD}
  (h₁ : Homotopy (φ ≫ ψ) (𝟙 _)) (h₂ : Homotopy (ψ ≫ φ) (𝟙 _))
  {A : PointColouring D → PointColouring D' → Prop}
  (hsupp : ∀ {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k k'},
    IsCanonicalColour D B.1 k → IsCanonicalColour D' B'.1 k' →
      colourEntry k k' (chainEntry ℤ hD hD' φ r B B') ≠ 0 → A k k')
  (hunit : ∀ {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k k'},
    IsCanonicalColour D B.1 k → IsCanonicalColour D' B'.1 k' →
      A k k' → IsUnit (colourEntry k k' (chainEntry ℤ hD hD' φ r B B')))
  (hright : ∀ {C C' : (ofLinkDiagram D').Layer r} {k k' l'},
    IsCanonicalColour D' C.1 k' → IsCanonicalColour D' C'.1 l' → A k k' → A k l' → k' = l')
  (hleft : ∀ {C C' : (ofLinkDiagram D).Layer r} {k l k'},
    IsCanonicalColour D C.1 k → IsCanonicalColour D C'.1 l → A k k' → A l k' → k = l)
  {B : (ofLinkDiagram D).Layer r} {B' : (ofLinkDiagram D').Layer r} {k : PointColouring D}
  {k' : PointColouring D'} (hk : IsCanonicalColour D B.1 k) (hk' : IsCanonicalColour D' B'.1 k')

include h₁ hsupp hright hk hk' in
/-- Related colourings give the inverse a unit as value. -/
theorem isUnit_colourEntry_inverse (hA : A k k') :
    IsUnit (colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B)) := by
  classical
  have h := isUnit_colourEntry_id (hD := hD) hk.toIsColoured
  rw [← IsCanonicalColour.colourEntry_eq_of_homotopy h₁ hk hk,
    colourEntry_comp_eq_sum_canonical φ ψ hk hk] at h
  rw [Finset.sum_eq_single_of_mem B' (Finset.mem_univ _) fun C _ hC => ?_,
    Finset.sum_eq_single_of_mem k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩)
      fun l hl hne => ?_] at h
  · exact isUnit_of_mul_isUnit_right h
  · by_contra h0
    exact hne (hright hk' (Finset.mem_filter.1 hl).2 hA
      (hsupp hk (Finset.mem_filter.1 hl).2 (left_ne_zero_of_mul h0))).symm
  · refine Finset.sum_eq_zero fun l hl => ?_
    by_contra h0
    have hl := (Finset.mem_filter.1 hl).2
    obtain rfl := hright hk' hl hA (hsupp hk hl (left_ne_zero_of_mul h0))
    exact hC (Subtype.ext (hk'.eq_of_isColoured hl.toIsColoured))

include h₁ h₂ hsupp hunit hleft hk hk' in
/-- A value of the inverse other than zero relates the colourings. -/
theorem colour_rel_of_inverse (hne : colourEntry k' k (chainEntry ℤ hD' hD ψ r B' B) ≠ 0) :
    A k k' := by
  classical
  have h := isUnit_colourEntry_id (hD := hD) hk.toIsColoured
  rw [← IsCanonicalColour.colourEntry_eq_of_homotopy h₁ hk hk,
    colourEntry_comp_eq_sum_canonical φ ψ hk hk] at h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne_zero
  obtain ⟨l, hl, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  have hl := (Finset.mem_filter.1 hl).2
  have hA := hsupp hk hl (left_ne_zero_of_mul hv)
  by_contra hk'A
  have hkl : k' ≠ l := fun e => hk'A (e ▸ hA)
  have h0 := colourEntry_id_eq_zero (hD := hD') hk'.toIsColoured hl.toIsColoured hkl
  rw [← IsCanonicalColour.colourEntry_eq_of_homotopy h₂ hk' hl,
    colourEntry_comp_eq_sum_canonical ψ φ hk' hl,
    Finset.sum_eq_single_of_mem B (Finset.mem_univ _) fun E _ hE => ?_,
    Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)
      fun m hm hmk => ?_] at h0
  · exact hne ((mul_eq_zero.1 h0).resolve_right (hunit hk hl hA).ne_zero)
  · by_contra h'
    exact hmk (hleft hk (Finset.mem_filter.1 hm).2 hA
      (hsupp (Finset.mem_filter.1 hm).2 hl (right_ne_zero_of_mul h'))).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    by_contra h'
    have hm := (Finset.mem_filter.1 hm).2
    obtain rfl := hleft hk hm hA (hsupp hm hl (right_ne_zero_of_mul h'))
    exact hE (Subtype.ext (hk.eq_of_isColoured hm.toIsColoured))

end Inverse

end Canon.LinkHomology
