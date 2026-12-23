/-
Banded surfaces glued onto one kept part agree under a swap of the other parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.ReplacedBands

/-!
# Banded replacements from a kept part

Let two surfaces differ by a swap of parts and let each have as part the union of its swapped
part and of one complex kept at the same places.  Then the two agree in the way the insertions of
all bands need, as soon as their rims are at the same places.  A rim on the swapped parts is at
the same place when it runs through the same points of the circles.

## Main results

* `TuraevViro.Excision.IsPartSwap.isBandedReplacement`: **the agreement.**
* `TuraevViro.CobordismTriangulation.source_eq_target_of_vertex`: the rims on the circles.
-/

open PreAbstractSimplicialComplex Function
open TuraevViro.Surfaces

noncomputable section

namespace TuraevViro.Excision.IsPartSwap

variable {nS nS' nR n₁ n₂ mW mM N : ℕ}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {KR : PreAbstractSimplicialComplex (Fin nR)}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {PS : Set (Fin 3 → Fin nS)} {PS' : Set (Fin 3 → Fin nS')} {P₁ : Set (Fin 3 → Fin n₁)}
  {P₂ : Set (Fin 3 → Fin n₂)} {e : Fin nS → Fin n₁} {e' : Fin nS' → Fin n₂}
  {src : Fin nS → Fin mW} {tgt : Fin nS' → Fin mW} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin mW → Fin mM} (h : IsPartSwap KS PS KS' PS' K₁ P₁ K₂ P₂ LW M e e' src tgt q q' g)
  {i : Fin nR → Fin n₁} {i' : Fin nR → Fin n₂} (hkept : ∀ x, q (i x) = q' (i' x))
include h hkept

/-- A simplex at the place of one of the part of the first surface is in that of the second. -/
theorem mem_imageUnion {s : Finset (Fin n₁)} (hs : s ∈ (imageUnion KS KR e i).faces)
    {s' : Finset (Fin n₂)} (hs' : s' ∈ K₂.faces) (he : s.image q = s'.image q') :
    s' ∈ (imageUnion KS' KR e' i').faces := by
  rcases hs with ⟨u, hu, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨u', hu', he'⟩ := h.right.common s' hs' _ (h.left.image_right_mem u hu) (by
      rw [← he, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => h.left.comp_eq x)
    exact Or.inl ⟨u', hu', he'⟩
  · refine Or.inr ⟨t, ht, Finset.image_injective h.right.strictMono_inl.injective ?_⟩
    rw [← he, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (hkept x).symm

/-- **Banded surfaces with parts glued onto one kept complex agree.** -/
theorem isBandedReplacement {gA gR : Fin N → Fin n₁} {gA' gR' : Fin N → Fin n₂}
    (hA : ∀ u, q (gA u) = q' (gA' u)) (hR : ∀ u, q (gR u) = q' (gR' u)) :
    IsBandedReplacement KS KS' e e' q q' K₁ P₁ (imageUnion KS KR e i) gA gR K₂ P₂
      (imageUnion KS' KR e' i') gA' gR' where
  image_left s hs := Or.inl ⟨s, hs, rfl⟩
  image_right s hs := Or.inl ⟨s, hs, rfl⟩
  rim_A := hA
  rim_R := hR
  part_iff _ hs _ hs' he :=
    ⟨fun h₀ => h.mem_imageUnion hkept h₀ hs' he,
      fun h₀ => h.symm.mem_imageUnion (fun x => (hkept x).symm) h₀ hs he.symm⟩
  orientation _ _ _ _ _ _ ha hb hc hf hf' := h.positive_iff ha hb hc hf hf'

end TuraevViro.Excision.IsPartSwap

namespace TuraevViro.CobordismTriangulation

open BordismB

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

/-- Vertices of the two ends at one point of the circles are one vertex of the cobordism. -/
theorem source_eq_target_of_vertex (K : CobordismTriangulation W T T')
    {a : Fin T.triangulation.numVertices} {b : Fin T'.triangulation.numVertices} {y : N.carrier}
    (ha : T.IsCirclePoint (stdSimplex.vertex a) y) (hb : T'.IsCirclePoint (stdSimplex.vertex b) y) :
    K.relative.source a = K.relative.target b :=
  stdSimplex.vertex_injective
    ((stdSimplex.map_vertex (S := ℝ) K.relative.source a).symm.trans
      ((K.map_eq_of_isCirclePoint ha hb).trans
        (stdSimplex.map_vertex (S := ℝ) K.relative.target b)))

end TuraevViro.CobordismTriangulation
