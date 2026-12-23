/-
Relative cohomology and maps which are homeomorphisms away from a closed set.
-/
import Canon.Lemmas.RelativeCohomology.Excision

/-!
# Relative homeomorphisms

Let `q : Y → Z` be a continuous map, `C` a closed subset of `Z` and `W` a subset of `Z` whose
interior contains `C`.  If `q` restricts to a homeomorphism from the complement of `q⁻¹(C)` onto
the complement of `C`, then `q` induces a bijection `H^n(Z, W; A) → H^n(Y, q⁻¹(W); A)`: by
excision both groups are the relative cohomology of the complements, which `q` identifies.
This applies to the quotient map which collapses a closed subset to a point.

## Main results

* `AlgebraicTopology.relativeCohomology.bijective_map_of_inverse`: a homeomorphism of pairs
  induces a bijection.
* `AlgebraicTopology.relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage`.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- A map of pairs with an inverse map of pairs induces a bijection of relative cohomology. -/
theorem relativeCohomology.bijective_map_of_inverse {S : Set Y} {T : Set Z} (n : ℕ)
    (f : C(Y, Z)) (g : C(Z, Y)) (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T S)
    (hgf : g.comp f = ContinuousMap.id Y) (hfg : f.comp g = ContinuousMap.id Z) :
    Function.Bijective (relativeCohomology.map R A n f hf) := by
  refine relativeCohomology.bijective_map_of_homotopyEquiv R A n f g hf hg ?_ ?_
  · rw [hgf]
    exact ContinuousMap.HomotopicWith.refl _ fun _ hx => hx
  · rw [hfg]
    exact ContinuousMap.HomotopicWith.refl _ fun _ hx => hx

/-- **Relative homeomorphisms induce isomorphisms.**  Let `q : Y → Z` be continuous, `C ⊆ Z`
closed and contained in the interior of `W ⊆ Z`.  If the restriction of `q` to the complement
of `q⁻¹(C)` is a homeomorphism onto the complement of `C`, then `q` induces a bijection
`H^n(Z, W; A) → H^n(Y, q⁻¹(W); A)`. -/
theorem relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage (q : C(Y, Z))
    {C W : Set Z} (hC : IsClosed C) (hCW : C ⊆ interior W)
    (hq : IsHomeomorph (Cᶜ.restrictPreimage q)) (n : ℕ) (hm : Set.MapsTo q (q ⁻¹' W) W) :
    Function.Bijective (relativeCohomology.map R A n q hm) := by
  -- the inclusions of the two complements
  let ιZ : C(↥Cᶜ, Z) := (ContinuousMap.id Z).restrict Cᶜ
  let ιY : C(↥(q ⁻¹' Cᶜ), Y) := (ContinuousMap.id Y).restrict (q ⁻¹' Cᶜ)
  have hιZ : Topology.IsEmbedding ιZ := Topology.IsEmbedding.subtypeVal
  have hιY : Topology.IsEmbedding ιY := Topology.IsEmbedding.subtypeVal
  have hrZ : Set.range ιZ = Cᶜ := Subtype.range_coe
  have hrY : Set.range ιY = q ⁻¹' Cᶜ := Subtype.range_coe
  have hUVZ : interior (Set.range ιZ) ∪ interior W = Set.univ := by
    rw [hrZ, hC.isOpen_compl.interior_eq, Set.eq_univ_iff_forall]
    intro z
    by_cases hz : z ∈ C
    · exact Or.inr (hCW hz)
    · exact Or.inl hz
  have hUVY : interior (Set.range ιY) ∪ interior (q ⁻¹' W) = Set.univ := by
    rw [hrY, (hC.isOpen_compl.preimage q.continuous).interior_eq, Set.eq_univ_iff_forall]
    intro y
    by_cases hy : q y ∈ C
    · exact Or.inr (preimage_interior_subset_interior_preimage q.continuous (hCW hy))
    · exact Or.inl hy
  have hmZ : Set.MapsTo ιZ (ιZ ⁻¹' W) W := fun _ hz => hz
  have hmY : Set.MapsTo ιY (ιY ⁻¹' (q ⁻¹' W)) (q ⁻¹' W) := fun _ hy => hy
  have hexcZ := relativeCohomology.bijective_map_excision R A ιZ hιZ W hUVZ n hmZ
  have hexcY := relativeCohomology.bijective_map_excision R A ιY hιY (q ⁻¹' W) hUVY n hmY
  -- the homeomorphism of the complements and its inverse
  let e : ↥(q ⁻¹' Cᶜ) ≃ₜ ↥Cᶜ := hq.homeomorph
  let q' : C(↥(q ⁻¹' Cᶜ), ↥Cᶜ) := ⟨Cᶜ.restrictPreimage q, hq.continuous⟩
  let r : C(↥Cᶜ, ↥(q ⁻¹' Cᶜ)) := ⟨e.symm, e.symm.continuous⟩
  have hrq : r.comp q' = ContinuousMap.id _ := ContinuousMap.ext fun y => e.symm_apply_apply y
  have hqr : q'.comp r = ContinuousMap.id _ := ContinuousMap.ext fun z => e.apply_symm_apply z
  have hmq' : Set.MapsTo q' (ιY ⁻¹' (q ⁻¹' W)) (ιZ ⁻¹' W) := fun _ hy => hy
  have hmr : Set.MapsTo r (ιZ ⁻¹' W) (ιY ⁻¹' (q ⁻¹' W)) := by
    intro z hz
    have h1 : q' (r z) = z := e.apply_symm_apply z
    change q (r z : Y) ∈ W
    have h2 : q (r z : Y) = (z : Z) := congrArg Subtype.val h1
    rw [h2]
    exact hz
  have hbq' := relativeCohomology.bijective_map_of_inverse R A n q' r hmq' hmr hrq hqr
  -- the square of the four maps commutes
  have hcomp : q.comp ιY = ιZ.comp q' := rfl
  have hm1 : Set.MapsTo (q.comp ιY) (ιY ⁻¹' (q ⁻¹' W)) W := hm.comp hmY
  have hm2 : Set.MapsTo (ιZ.comp q') (ιY ⁻¹' (q ⁻¹' W)) W := hmZ.comp hmq'
  have hsq : (relativeCohomology.map R A n ιY hmY).comp (relativeCohomology.map R A n q hm) =
      (relativeCohomology.map R A n q' hmq').comp (relativeCohomology.map R A n ιZ hmZ) := by
    rw [← relativeCohomology.map_comp R A n q ιY hm hmY hm1,
      ← relativeCohomology.map_comp R A n ιZ q' hmZ hmq' hm2]
    exact relativeCohomology.map_congr R A n hm1 hm2 hcomp
  have hbij : Function.Bijective
      (relativeCohomology.map R A n ιY hmY ∘ relativeCohomology.map R A n q hm) := by
    have h := hbq'.comp hexcZ
    have e2 : relativeCohomology.map R A n ιY hmY ∘ relativeCohomology.map R A n q hm =
        relativeCohomology.map R A n q' hmq' ∘ relativeCohomology.map R A n ιZ hmZ :=
      congrArg DFunLike.coe hsq
    rw [e2]
    exact h
  exact (Function.Bijective.of_comp_iff' hexcY _).1 hbij

/-- The same statement, with the preimage of `W` given as a subset `N` of `Y`. -/
theorem relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage_of_eq (q : C(Y, Z))
    {C W : Set Z} (hC : IsClosed C) (hCW : C ⊆ interior W)
    (hq : IsHomeomorph (Cᶜ.restrictPreimage q)) (n : ℕ) {N : Set Y} (hN : q ⁻¹' W = N)
    (hm : Set.MapsTo q N W) : Function.Bijective (relativeCohomology.map R A n q hm) := by
  subst hN
  exact relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage R A q hC hCW hq n hm

end AlgebraicTopology
