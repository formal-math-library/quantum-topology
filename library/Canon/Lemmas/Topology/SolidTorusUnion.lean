/-
The two standard unions of two solid tori along their boundary tori.
-/
import Canon.Lemmas.Topology.CliffordSplitting
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.SphereDouble
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Complex
import Mathlib.Analysis.Complex.Circle

/-!
# Unions of two solid tori

Two solid tori `S¹ × D²` glued along their boundary tori give

* `S² × S¹`, when the meridian `{z} × ∂D²` of the second is glued to the meridian `{z} × ∂D²` of
  the first (the two discs `{z} × D²` are the hemispheres of a sphere), and
* the 3-sphere, when the meridian `{z} × ∂D²` of the second is glued to the longitude
  `S¹ × {z}` of the first (the Clifford splitting).

Both facts are stated for the disjoint union `S¹ × D² ⊕ Σ _ : Unit, S¹ × D²` of the two solid
tori: a quotient map onto the glued space is given, with its fibres.

## Main statements

* `Quot.nonempty_homeomorph_of_isQuotientMap`: the quotient of a space by a relation is the
  target of any quotient map whose fibres are the classes of the relation.
* `SolidTorusUnion.toSphereProd`, `SolidTorusUnion.isQuotientMap_toSphereProd`,
  `SolidTorusUnion.toSphereProd_eq_iff`.
* `SolidTorusUnion.toSphere`, `SolidTorusUnion.isQuotientMap_toSphere`,
  `SolidTorusUnion.toSphere_eq_iff`.
-/

open Metric Set Topology

/-- The quotient of a space by a relation is homeomorphic to the target of any quotient map
that identifies exactly the points that the relation relates, in either order. -/
theorem Quot.nonempty_homeomorph_of_isQuotientMap {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] {r : A → A → Prop} {g : A → Y} (hg : IsQuotientMap g)
    (h : ∀ x y, g x = g y ↔ x = y ∨ r x y ∨ r y x) : Nonempty (Quot r ≃ₜ Y) := by
  have hr : ∀ x y, r x y → g x = g y := fun x y hxy => (h x y).2 (Or.inr (Or.inl hxy))
  refine ⟨IsQuotientMap.homeomorphOfKerEq isQuotientMap_quot_mk hg
    fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · exact congrArg (Quot.lift g hr) hxy
  · rcases (h x y).1 hxy with rfl | hxy | hxy
    exacts [rfl, Quot.sound hxy, (Quot.sound hxy).symm]

namespace SolidTorusUnion

/-- A point of the unit circle, as a point of the boundary of the unit disc. -/
abbrev boundaryPoint (u : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨u, mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩

/-- A point of the unit disc of norm one is a point of the unit circle. -/
theorem exists_eq_boundaryPoint {w : closedBall (0 : ℂ) 1} (hw : ‖(w : ℂ)‖ = 1) :
    ∃ u : Circle, w = boundaryPoint u :=
  ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, rfl⟩

/-- The disjoint union of two solid tori `S¹ × D²`, the second indexed by `Unit`. -/
abbrev Pieces : Type :=
  (Circle × closedBall (0 : ℂ) 1) ⊕ Σ _ : Unit, Circle × closedBall (0 : ℂ) 1

/-- The two solid tori as the two halves of `S² × S¹` over the hemispheres of the sphere. -/
noncomputable def toSphereProd : Pieces → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  Sum.elim (fun p => Complex.hemisphereProd 1 (p.2, p.1))
    fun q => Complex.hemisphereProd (-1) (q.2.2, q.2.1)

/-- The two solid tori as the two halves `|a| ≤ |b|` and `|b| ≤ |a|` of the 3-sphere. -/
noncomputable def toSphere : Pieces → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Sum.elim (fun p => Complex.cliffordInner (p.2, p.1))
    fun q => Complex.cliffordOuter (q.2.2, q.2.1)

/-- The map `toSphereProd` from the disjoint union of the two solid tori to `S² × S¹` is continuous.
-/
theorem continuous_toSphereProd : Continuous toSphereProd :=
  (((Complex.isClosedEmbedding_hemisphereProd 1).continuous.comp
    (continuous_snd.prodMk continuous_fst)).sumElim
      (continuous_sigma fun _ => (Complex.isClosedEmbedding_hemisphereProd (-1)).continuous.comp
        (continuous_snd.prodMk continuous_fst)))

/-- The map `toSphere` from the disjoint union of the two solid tori to the 3-sphere is continuous.
-/
theorem continuous_toSphere : Continuous toSphere :=
  ((Complex.continuous_cliffordInner.comp (continuous_snd.prodMk continuous_fst)).sumElim
    (continuous_sigma fun _ => Complex.continuous_cliffordOuter.comp
      (continuous_snd.prodMk continuous_fst)))

/-- The map `toSphereProd` from the disjoint union of the two solid tori to `S² × S¹` is surjective.
-/
theorem surjective_toSphereProd : Function.Surjective toSphereProd := by
  intro y
  rcases (Complex.range_hemisphereProd_union ▸ mem_univ y :
    y ∈ range (Complex.hemisphereProd 1) ∪ range (Complex.hemisphereProd (-1))) with
    ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨.inl (x.2, x.1), rfl⟩
  · exact ⟨.inr ⟨(), x.2, x.1⟩, rfl⟩

/-- The map `toSphere` from the disjoint union of the two solid tori to the 3-sphere is surjective.
-/
theorem surjective_toSphere : Function.Surjective toSphere := by
  intro y
  rcases (Complex.range_cliffordInner_union ▸ mem_univ y :
    y ∈ range Complex.cliffordInner ∪ range Complex.cliffordOuter) with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨.inl (x.2, x.1), rfl⟩
  · exact ⟨.inr ⟨(), x.2, x.1⟩, rfl⟩

/-- The map onto `S² × S¹` is a quotient map. -/
theorem isQuotientMap_toSphereProd : IsQuotientMap toSphereProd :=
  IsQuotientMap.of_compact_t2 continuous_toSphereProd surjective_toSphereProd

/-- The map onto the 3-sphere is a quotient map. -/
theorem isQuotientMap_toSphere : IsQuotientMap toSphere :=
  IsQuotientMap.of_compact_t2 continuous_toSphere surjective_toSphere

/-- The map onto `S² × S¹` glues the boundary tori of the two solid tori by the identity,
meridian to meridian, and nothing else. -/
theorem toSphereProd_eq_iff (x y : Pieces) :
    toSphereProd x = toSphereProd y ↔ x = y ∨
      (∃ (i : Unit) (z u : Circle), x = .inr ⟨i, z, boundaryPoint u⟩ ∧
        y = .inl (z, boundaryPoint u)) ∨
      ∃ (i : Unit) (z u : Circle), y = .inr ⟨i, z, boundaryPoint u⟩ ∧
        x = .inl (z, boundaryPoint u) := by
  have key : ∀ (p q : Circle × closedBall (0 : ℂ) 1),
      Complex.hemisphereProd 1 (p.2, p.1) = Complex.hemisphereProd (-1) (q.2, q.1) ↔
        ∃ (i : Unit) (z u : Circle),
          (.inr ⟨(), q⟩ : Pieces) = .inr ⟨i, z, boundaryPoint u⟩ ∧
            (.inl p : Pieces) = .inl (z, boundaryPoint u) := by
    rintro ⟨z, w⟩ ⟨z', w'⟩
    rw [Complex.hemisphereProd_eq_iff]
    constructor
    · rintro ⟨h, h1 | h1⟩
      · exact absurd h1 (by decide)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        obtain ⟨u, rfl⟩ := exists_eq_boundaryPoint h1
        exact ⟨(), z, u, rfl, rfl⟩
    · rintro ⟨i, z₀, u, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h2)
      have h3 := Sum.inr.inj h1
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨rfl, Or.inr (Circle.norm_coe u)⟩
  rcases x with p | ⟨⟨⟩, p⟩ <;> rcases y with q | ⟨⟨⟩, q⟩
  · simp only [toSphereProd, Sum.elim_inl, Complex.hemisphereProd_eq_iff, Prod.mk.injEq,
      Sum.inl.injEq, reduceCtorEq, false_and, exists_false, or_false, true_or,
      and_true]
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩
  · simp only [toSphereProd, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, false_and, exists_false,
      false_or]
    exact key p q
  · simp only [toSphereProd, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, false_and, exists_false,
      false_or, or_false]
    rw [eq_comm]
    exact key q p
  · simp only [toSphereProd, Sum.elim_inr, Complex.hemisphereProd_eq_iff, Prod.mk.injEq,
      Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, reduceCtorEq, and_false, exists_false,
      or_false, true_or, and_true]
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩

/-- The map onto the 3-sphere glues the boundary tori of the two solid tori with the two circle
factors exchanged, meridian to longitude, and nothing else. -/
theorem toSphere_eq_iff (x y : Pieces) :
    toSphere x = toSphere y ↔ x = y ∨
      (∃ (i : Unit) (z u : Circle), x = .inr ⟨i, z, boundaryPoint u⟩ ∧
        y = .inl (u, boundaryPoint z)) ∨
      ∃ (i : Unit) (z u : Circle), y = .inr ⟨i, z, boundaryPoint u⟩ ∧
        x = .inl (u, boundaryPoint z) := by
  have key : ∀ (p q : Circle × closedBall (0 : ℂ) 1),
      Complex.cliffordInner (p.2, p.1) = Complex.cliffordOuter (q.2, q.1) ↔
        ∃ (i : Unit) (z u : Circle),
          (.inr ⟨(), q⟩ : Pieces) = .inr ⟨i, z, boundaryPoint u⟩ ∧
            (.inl p : Pieces) = .inl (u, boundaryPoint z) := by
    rintro ⟨z, w⟩ ⟨z', w'⟩
    rw [Complex.cliffordInner_eq_cliffordOuter_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨u, rfl⟩ := exists_eq_boundaryPoint h1
      obtain rfl : z' = u := Circle.ext h3
      obtain rfl : w' = boundaryPoint z := Subtype.ext h2
      exact ⟨(), z', z, rfl, rfl⟩
    · rintro ⟨i, z₀, u, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj h2)
      have h3 := Sum.inr.inj h1
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact ⟨Circle.norm_coe _, rfl, rfl⟩
  rcases x with p | ⟨⟨⟩, p⟩ <;> rcases y with q | ⟨⟨⟩, q⟩
  · simp only [toSphere, Sum.elim_inl, Sum.inl.injEq, reduceCtorEq, false_and, exists_false,
      or_false]
    exact ⟨fun h => Prod.ext (congrArg Prod.snd (Complex.cliffordInner_injective h))
      (congrArg Prod.fst (Complex.cliffordInner_injective h)), fun h => by rw [h]⟩
  · simp only [toSphere, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, false_and, exists_false,
      false_or]
    exact key p q
  · simp only [toSphere, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, false_and, exists_false,
      false_or, or_false]
    rw [eq_comm]
    exact key q p
  · simp only [toSphere, Sum.elim_inr, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
      reduceCtorEq, and_false, exists_false, or_false]
    exact ⟨fun h => Prod.ext (congrArg Prod.snd (Complex.cliffordOuter_injective h))
      (congrArg Prod.fst (Complex.cliffordOuter_injective h)), fun h => by rw [h]⟩

end SolidTorusUnion
