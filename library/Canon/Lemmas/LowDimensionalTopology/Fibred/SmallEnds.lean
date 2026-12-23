/-
The actions of the small vertices on the models of their ends.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Klein
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.EndModel

/-!
# Small vertices and the models of ends

The edge group of a small vertex is marked by an injective homomorphism from the model of a toral
or annular end.  An isomorphism of two Klein vertices is a diagonal matrix of signs there, one
of two mirrored cusps may be any invertible matrix, one of two Moebius vertices any annular map;
every one of these is realised.

A Moebius vertex is a group in which `g` squares to the central generator of an annular end of
index two and exchanges its pair of reflections: the mirrored solid torus whose free annulus
winds twice.

## Main results

* `LowDimensionalTopology.Fibred.IsKleinVertex.exists_torusMap`, `.exists_equiv_torusMap`.
* `LowDimensionalTopology.Fibred.IsMirroredCusp.exists_equiv_torusMap`.
* `LowDimensionalTopology.Fibred.IsMoebiusVertex.exists_equiv_annulusMap`.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.GraphSystems DihedralGroup Matrix

namespace LowDimensionalTopology.Fibred

variable {G G' : Type*} [Group G] [Group G']

/-- The first basis vector of the toral model. -/
abbrev firstVec : TorusEnd := Multiplicative.ofAdd (Pi.single 0 1)

/-- The second basis vector of the toral model. -/
abbrev secondVec : TorusEnd := Multiplicative.ofAdd (Pi.single 1 1)

/-- An element of the toral model in the basis. -/
theorem torusEnd_eq (x : TorusEnd) : x = firstVec ^ x.toAdd 0 * secondVec ^ x.toAdd 1 := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  fin_cases i <;> simp

/-- An injective marking of a toral end is a basis of its range. -/
theorem isLatticeBasis_range {ι : TorusEnd →* G} (hι : Function.Injective ι) :
    IsLatticeBasis ι.range (ι firstVec) (ι secondVec) where
  commute := (Commute.all firstVec secondVec).map ι
  mem_iff z := by
    refine ⟨fun ⟨x, hx⟩ => ⟨x.toAdd 0, x.toAdd 1, ?_⟩, fun ⟨m, n, hz⟩ =>
      ⟨firstVec ^ m * secondVec ^ n, by rw [hz, map_mul, map_zpow, map_zpow]⟩⟩
    rw [← hx, ← map_zpow ι, ← map_zpow ι, ← map_mul ι, ← torusEnd_eq]
  eq_zero m n h := by
    rw [← map_zpow ι, ← map_zpow ι, ← map_mul ι, ← map_one ι] at h
    have h' := congrArg Multiplicative.toAdd (hι h)
    exact ⟨by simpa using congrFun h' 0, by simpa using congrFun h' 1⟩

/-- Homomorphisms of the toral model agree when they agree on the basis. -/
theorem torusEnd_hom_ext {f f' : TorusEnd →* G} (h0 : f firstVec = f' firstVec)
    (h1 : f secondVec = f' secondVec) : f = f' := by
  refine MonoidHom.ext fun x => ?_
  rw [torusEnd_eq x, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h0, h1]

/-- The toral map with a diagonal matrix on the basis. -/
theorem torusMap_diagonal (s d : ℤ) :
    torusMap (diagonal ![s, d]) firstVec = firstVec ^ s ∧
      torusMap (diagonal ![s, d]) secondVec = secondVec ^ d := by
  refine ⟨?_, ?_⟩ <;> refine Multiplicative.toAdd.injective (funext fun i => ?_) <;>
    fin_cases i <;> simp [torusMap_apply]

namespace IsKleinVertex

variable {ι : TorusEnd →* G} {ι' : TorusEnd →* G'} {a t : G} {a' t' : G'}

/-- **An isomorphism of Klein vertices is a diagonal matrix of signs at the end.** -/
theorem exists_torusMap (h : IsKleinVertex ι.range a t) (ha : ι firstVec = a)
    (ht : ι secondVec = t * t) (h' : IsKleinVertex ι'.range a' t') (ha' : ι' firstVec = a')
    (ht' : ι' secondVec = t' * t') (φ : G ≃* G') (hφ : ∀ z, z ∈ ι.range ↔ φ z ∈ ι'.range) :
    ∃ s d : ℤˣ, φ.toMonoidHom.comp ι = ι'.comp (torusMap (diagonal ![(s : ℤ), (d : ℤ)])) := by
  obtain ⟨s, d, hs, hd⟩ := h.exists_signs h' φ hφ
  obtain ⟨h0, h1⟩ := torusMap_diagonal (s : ℤ) (d : ℤ)
  refine ⟨s, d, torusEnd_hom_ext ?_ ?_⟩
  · simp [h0, ha, ha', hs]
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ht, hd, MonoidHom.comp_apply, h1,
      map_zpow, ht']

/-- **Every diagonal matrix of signs is realised.** -/
theorem exists_equiv_torusMap (h : IsKleinVertex ι.range a t) (ha : ι firstVec = a)
    (ht : ι secondVec = t * t) (h' : IsKleinVertex ι'.range a' t') (ha' : ι' firstVec = a')
    (ht' : ι' secondVec = t' * t') (s d : ℤˣ) :
    ∃ φ : G ≃* G', (∀ z, z ∈ ι.range ↔ φ z ∈ ι'.range) ∧
      φ.toMonoidHom.comp ι = ι'.comp (torusMap (diagonal ![(s : ℤ), (d : ℤ)])) := by
  obtain ⟨φ, hφ, hs, hd⟩ := h.exists_equiv h' s d
  obtain ⟨h0, h1⟩ := torusMap_diagonal (s : ℤ) (d : ℤ)
  refine ⟨φ, hφ, torusEnd_hom_ext ?_ ?_⟩
  · simp [h0, ha, ha', hs]
  · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ht, hd, MonoidHom.comp_apply, h1,
      map_zpow, ht']

end IsKleinVertex

namespace IsMirroredCusp

variable {ι : TorusEnd →* G} {ι' : TorusEnd →* G'} {r : G} {r' : G'}

/-- **Every invertible matrix at the end of a mirrored cusp is realised.** -/
theorem exists_equiv_torusMap (h : IsMirroredCusp ι.range r) (hι : Function.Injective ι)
    (h' : IsMirroredCusp ι'.range r') (hι' : Function.Injective ι')
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsUnit M.det) :
    ∃ φ : G ≃* G', φ r = r' ∧ φ.toMonoidHom.comp ι = ι'.comp (torusMap M) := by
  let e := (MonoidHom.ofInjective hι).symm.trans
    ((MulEquiv.ofBijective _ ((bijective_torusMap_iff M).2 hM)).trans
      (MonoidHom.ofInjective hι'))
  obtain ⟨φ, hφ, hr⟩ := h.exists_equiv h' e
  refine ⟨φ, hr, MonoidHom.ext fun x => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      show ι x = MonoidHom.ofInjective hι x from rfl,
    hφ]
  simp [e]
  rfl

end IsMirroredCusp

/-- Annular maps applied one after the other. -/
theorem annulusMap_annulusMap (s d s' d' : ℤˣ) (y : AnnulusEnd) :
    annulusMap s d (annulusMap s' d' y) = annulusMap (s * s') (d * d') y := by
  rw [annulusMap_mul, MonoidHom.comp_apply]

/-- A Moebius vertex: an annular end of index two and an element that squares to its central
generator and exchanges its pair of reflections. -/
structure IsMoebiusVertex (ι : AnnulusEnd →* G) (g : G) : Prop where
  /-- The marking is injective. -/
  injective : Function.Injective ι
  /-- The end has index two. -/
  index_eq : ι.range.index = 2
  /-- The element lies outside. -/
  not_mem : g ∉ ι.range
  /-- Its square is the central generator. -/
  sq_eq : g * g = ι (Multiplicative.ofAdd 1, 1)
  /-- It exchanges the pair of reflections. -/
  conj : ∀ y, g * ι y * g⁻¹ = ι (annulusMap 1 (-1) y)

namespace IsMoebiusVertex

variable {ι : AnnulusEnd →* G} {ι' : AnnulusEnd →* G'} {g : G} {g' : G'}

/-- **Every annular map is realised**, carrying `g` to `g'` or its inverse. -/
theorem exists_equiv_annulusMap (h : IsMoebiusVertex ι g) (h' : IsMoebiusVertex ι' g')
    (s d : ℤˣ) : ∃ φ : G ≃* G', (∀ z, z ∈ ι.range ↔ φ z ∈ ι'.range) ∧
      φ.toMonoidHom.comp ι = ι'.comp (annulusMap s d) ∧ φ g = g' ^ (s : ℤ) := by
  let θ := MulEquiv.ofBijective _ (bijective_annulusMap s d)
  let e := (MonoidHom.ofInjective h.injective).symm.trans
    (θ.trans (MonoidHom.ofInjective h'.injective))
  have he : ∀ (y : AnnulusEnd) (z : ι.range), (z : G) = ι y →
      (e z : G') = ι' (annulusMap s d y) := fun y z hz => by
    rw [show z = MonoidHom.ofInjective h.injective y from Subtype.ext hz]
    simp [e, θ]
    rfl
  have hc : g' ^ (s : ℤ) ∉ ι'.range := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [h'.not_mem]
  have hflip : ∀ y, g'⁻¹ * ι' y * g'⁻¹⁻¹ = ι' (annulusMap 1 (-1) y) := fun y => by
    have e0 := h'.conj (annulusMap 1 (-1) y)
    rw [annulusMap_annulusMap, one_mul, Int.units_mul_self, annulusMap_one,
      MonoidHom.id_apply] at e0
    rw [← e0]
    group
  have hact : ∀ y, g' ^ (s : ℤ) * ι' y * (g' ^ (s : ℤ))⁻¹ = ι' (annulusMap 1 (-1) y) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using h'.conj
    · simpa using hflip
  obtain ⟨φ, hφ, hφg⟩ := exists_mulEquiv_of_index_two h.index_eq h.not_mem h'.index_eq hc e
    (fun x z hxz => by
      obtain ⟨y, hy⟩ := x.2
      rw [← hy, h.conj] at hxz
      rw [he y x hy.symm, he _ z hxz.symm, hact, annulusMap_annulusMap, annulusMap_annulusMap,
        mul_comm 1 s, mul_comm (-1) d])
    (fun x hx => by
      rw [he _ x (by rw [← hx, h.sq_eq]), ← (Commute.refl g').mul_zpow, h'.sq_eq, ← map_zpow]
      congr 1
      simp [annulusMap_apply])
  refine ⟨φ, fun z => ⟨fun hz => hφ ⟨z, hz⟩ ▸ (e ⟨z, hz⟩).2, fun hz => ?_⟩,
    MonoidHom.ext fun y => (hφ ⟨ι y, y, rfl⟩).trans (he y _ rfl), hφg⟩
  obtain ⟨w, hw⟩ := e.surjective ⟨φ z, hz⟩
  exact φ.injective ((hφ w).trans (congrArg Subtype.val hw)) ▸ w.2

end IsMoebiusVertex

end LowDimensionalTopology.Fibred
