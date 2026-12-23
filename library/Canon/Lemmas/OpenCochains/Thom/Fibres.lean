/-
Classes determined by their restrictions to the fibres.
-/
import Canon.Lemmas.OpenCochains.Thom.OriginClass

/-!
# Classes determined by their restrictions to the fibres

When the product with a relative cocycle `η` of degree `l + 1` is an isomorphism, a class of degree
`l + 1` is a multiple of that of `η` by a locally constant function, so it is determined by its
restrictions to the fibres.

## Main results

* `OpenCochains.HasThomIso.eq_zero_of_fibres`.
* `OpenCochains.eq_zero_of_smul_originClass`: the class of the origin of `ℂ^(m + 1)` is not torsion.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B W F : Type} [TopologicalSpace B] [TopologicalSpace W]
  [TopologicalSpace F] {f : C(W, B)} {D : Set W} {D₀ : Set F} {l : ℕ}
  {η : relativeCocycles R W R D (l + 1)}

/-- The restriction of a product with a function to a fibre. -/
theorem singularCochainMap_cupApp_zero (j : C(F, W)) {b : B} (hj : ∀ y, f (j y) = b)
    (a : relativeCochains R B R (∅ : Set B) 0) :
    singularCochainMap R R (l + 1) j (cupApp f η 0 (l + 1) a).1 =
      a.1 (SingularSimplex.vertexAt b) • singularCochainMap R R (l + 1) j η.1 := by
  change singularCochainMap R R (l + 1) j (cochainCupAux (LinearMap.mul R R) 0 (l + 1) (l + 1)
    (singularCochainMap R R 0 f a.1) η.1) = _
  have hc : singularCochainMap R R 0 j (singularCochainMap R R 0 f a.1) =
      fun _ => a.1 (SingularSimplex.vertexAt b) := by
    rw [show a.1 = functionCochain R fun y => a.1 (SingularSimplex.vertexAt y) from
      funext fun v => by
        obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt v
        rw [functionCochain_vertexAt], singularCochainMap_functionCochain,
      singularCochainMap_functionCochain, functionCochain_vertexAt]
    funext v
    obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt v
    rw [functionCochain_vertexAt]
    exact congrArg (fun y => a.1 (SingularSimplex.vertexAt y)) (hj y)
  rw [singularCochainMap_cochainCupAux, hc]
  exact funext fun s => cochainCupAux_one_const _ _ s

/-- **A class that is zero on every fibre is zero.** -/
theorem HasThomIso.eq_zero_of_fibres (h : HasThomIso f η) {ι : Type} {j : ι → C(F, W)}
    (hj : ∀ i, MapsTo (j i) D₀ D) {b : ι → B} (hb : Function.Surjective b)
    (hfib : ∀ i y, f (j i y) = b i)
    (hreg : ∀ i (r : R), r • relativeCohomology.map R R (l + 1) (j i) (hj i)
      (Submodule.Quotient.mk η) = 0 → r = 0)
    (c : relativeCohomology R W R D (l + 1))
    (hc : ∀ i, relativeCohomology.map R R (l + 1) (j i) (hj i) c = 0) : c = 0 := by
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨a, e, -, he⟩ := h.exists_of_eq (zero_add l) ⟨χ.1, χ.2.1⟩ χ.2.2
  have ha : a.1 = 0 := by
    funext v
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt v
    obtain ⟨i, rfl⟩ := hb x
    refine hreg i _ ?_
    rw [← hc i, ← map_smul, ← Submodule.Quotient.mk_smul]
    refine (relativeCohomology.mk_eq_mk_iff _ _).2 (mem_relativeCoboundaries_succ_iff.2
      ⟨-singularCochainMap R R l (j i) e.1, neg_mem
        (singularCochainMap_mem_relativeCochains_of_mapsTo R R l _ (hj i) e.2), ?_⟩)
    change _ = singularCochainMap R R (l + 1) (j i)
        ((a.1 (SingularSimplex.vertexAt (b i)) : R) • η.1) -
      singularCochainMap R R (l + 1) (j i) χ.1
    rw [show χ.1 = _ from he, map_add, singularCochainMap_cupApp_zero (j i) (hfib i), map_smul,
      singularCochainMap_singularCoboundary, map_neg]
    abel
  rw [relativeCohomology.mk_eq_zero_iff]
  refine mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, ?_⟩
  have h0 : a = 0 := Subtype.ext ha
  rw [show χ.1 = _ from he, h0, map_zero]
  exact (zero_add _).symm

/-- A multiple of the class of the origin is zero only for the zero scalar. -/
theorem eq_zero_of_smul_originClass {m : ℕ} {r : R} (h : r • originClass R m = 0) : r = 0 := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _
    (relativeCohomology.map R R (2 * (m + 1)) (vectorPart Unit m) (mapsTo_vectorPart m)
      (originClass R m))
  have hu : r • (Submodule.Quotient.mk η :
      relativeCohomology R (Unit × (Fin (m + 1) → ℂ)) R (offZeroSection Unit m) (2 * (m + 1))) =
        0 := by
    rw [hη, ← map_smul, h, map_zero]
  rw [← Submodule.Quotient.mk_smul, relativeCohomology.mk_eq_zero_iff] at hu
  obtain ⟨b, hb, hbd⟩ := mem_relativeCoboundaries_succ_iff.1 hu
  have hm := (hasThomIso_trivial m η hη).mem_of_eq (zero_add (2 * m + 1))
    (φ := fun _ => r) (funext fun σ => by
      rw [singularCoboundary_zero_apply]
      exact sub_self r) ⟨b, hb⟩ ((funext fun s => cochainCupAux_one_const r _ s).trans hbd.symm)
  exact congrFun (mem_singularCoboundaries_zero_iff.1 hm) (SingularSimplex.vertexAt ())

end OpenCochains
