import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ClassCount
import Canon.Lemmas.Supplements.EtaleCohomology.MappingCones

/-!
# Finite cohomology

A complex of functors has finite cohomology at an object, if there are finitely many cohomology
classes in every degree and if the cohomology vanishes in large degrees.

## Main definitions

* `EtaleCohomology.HasFiniteClasses G E`: the cohomology of `G` at `E` is finite.

## Main results

* `EtaleCohomology.IsEquiv.hasFiniteClasses_iff`: equivalences do not change this property.
* `EtaleCohomology.HasFiniteClasses.cone`, `EtaleCohomology.HasFiniteClasses.of_cone`: two out of
  three.
-/

universe v₁ u₁ v₂ u₂ w

open CategoryTheory StatementNotions.EtaleCohomology StatementNotions.EtaleCohomology.FunctorComplex
open ComparisonTheorems.GeometricCanonicalBasis

namespace Supplements.EtaleCohomology

variable {C : Type u₁} [Category.{v₁} C] {G : FunctorComplex.{w} C} {E E' : C}

/-- Equivalences do not change the number of cohomology classes. -/
theorem IsEquiv.hasClassesLE_iff {f : E ⟶ E'} (hf : IsEquiv G f) {n : ℤ} {m : ℕ} :
    HasClassesLE G n m E ↔ HasClassesLE G n m E' := by
  have h := forall_isEquivAt_iff.1 hf
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨fun i ↦ G.map _ f (b i), fun y hy ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨x, hx, v, hv⟩ := (h n).2 y hy
    obtain ⟨i, z, hz⟩ := hb x hx
    exact ⟨i, v + G.map _ f z, by rw [map_add, hv, d_map, hz, map_sub, sub_add_sub_cancel]⟩
  · let P i x := ∃ y, G.d n E' y = G.map _ f x - b i ∧ G.d (n + 1) E x = 0
    refine ⟨fun i ↦ Classical.epsilon (P i), fun x hx ↦ ?_⟩
    obtain ⟨i, y, hy⟩ := hb (G.map _ f x) (by rw [d_map, hx, map_zero])
    obtain ⟨y', hy', hx'⟩ : P i (Classical.epsilon (P i)) := Classical.epsilon_spec ⟨x, y, hy, hx⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨i, (h (n + 1)).1 _ (by rw [map_sub, hx, hx', sub_zero]) ⟨y - y', by
      rw [map_sub, hy, hy', map_sub, sub_sub_sub_cancel_right]⟩⟩

/-- Bounds for the numbers of classes at `S E`, from those of the mapping cones of
`G(S E) → G(T E)`. -/
theorem hasClassesLE_of_cone {D : Type u₂} [Category.{v₂} D] {S T : D ⥤ C} {E : D} (α : S ⟶ T)
    {n : ℤ} {m m' : ℕ} (h : HasClassesLE (G.cone α) n m E)
    (h' : HasClassesLE G (n + 1) m' (T.obj E)) : HasClassesLE G (n + 1) (m' * m) (S.obj E) := by
  obtain ⟨b, hb⟩ := h'
  obtain ⟨c, hc⟩ := h
  let P i x := ∃ y, G.d _ _ y = G.map _ (α.app E) x - b i ∧ G.d _ _ x = 0
  let r i := Classical.epsilon (P i)
  let c' i : G.obj (n + 1 + 1) (S.obj E) := (c i).1
  refine hasClassesLE_of_family (ι := Fin m' × Fin m) (by simp) (fun i ↦ r i.1 + c' i.2)
    fun x hx ↦ ?_
  obtain ⟨i, y, hy⟩ := hb (G.map _ (α.app E) x) (by rw [d_map, hx, map_zero])
  obtain ⟨y', hy', hr⟩ : P i (r i) := Classical.epsilon_spec ⟨x, y, hy, hx⟩
  obtain ⟨j, z, hz⟩ := hc (x - r i, y - y') (Prod.ext (by
    change G.d _ _ (x - r i) = 0
    rw [map_sub, hx, hr, sub_zero]) (by
    change G.map _ _ (x - r i) - G.d _ _ (y - y') = 0
    rw [map_sub, map_sub, hy, hy', sub_sub_sub_cancel_right, sub_self]))
  exact ⟨(i, j), z.1, (congr_arg Prod.fst hz).trans (sub_sub x (r i) (c' j))⟩

variable (G E) in
/-- There are finitely many cohomology classes in every degree and none in large degrees. -/
structure HasFiniteClasses : Prop where
  exists_hasClassesLE (n : ℤ) : ∃ m, HasClassesLE G n m E
  exists_forall_ge : ∃ b : ℤ, ∀ n ≥ b, HasClassesLE G n 1 E

/-- Exact complexes have finite cohomology. -/
theorem IsExact.hasFiniteClasses (h : IsExact G E) : HasFiniteClasses G E where
  exists_hasClassesLE n := ⟨1, hasClassesLE_one_iff.2 (h n)⟩
  exists_forall_ge := ⟨0, fun n _ ↦ hasClassesLE_one_iff.2 (h n)⟩

/-- Equivalences do not change the finiteness of the cohomology. -/
theorem IsEquiv.hasFiniteClasses_iff {f : E ⟶ E'} (hf : IsEquiv G f) :
    HasFiniteClasses G E ↔ HasFiniteClasses G E' :=
  ⟨fun h ↦ ⟨fun n ↦ (h.1 n).imp fun _ ↦ hf.hasClassesLE_iff.1,
    h.2.imp fun _ h n hn ↦ hf.hasClassesLE_iff.1 (h n hn)⟩,
  fun h ↦ ⟨fun n ↦ (h.1 n).imp fun _ ↦ hf.hasClassesLE_iff.2,
    h.2.imp fun _ h n hn ↦ hf.hasClassesLE_iff.2 (h n hn)⟩⟩

namespace HasFiniteClasses

theorem of_iso (h : HasFiniteClasses G E) (e : E ≅ E') : HasFiniteClasses G E' :=
  (isEquiv_of_isIso e.hom).hasFiniteClasses_iff.1 h

variable {D : Type u₂} [Category.{v₂} D] {S T : D ⥤ C} (α : S ⟶ T) {X : D}

/-- If the cohomology at `S E` and at `T E` is finite, so is that of the mapping cones. -/
theorem cone (h : HasFiniteClasses G (S.obj X)) (h' : HasFiniteClasses G (T.obj X)) :
    HasFiniteClasses (G.cone α) X where
  exists_hasClassesLE n := by
    obtain ⟨m, hm⟩ := h.1 (n + 1)
    obtain ⟨m', hm'⟩ := h'.1 n
    exact ⟨_, hm.cone α hm'⟩
  exists_forall_ge := by
    obtain ⟨b, hb⟩ := h.2
    obtain ⟨b', hb'⟩ := h'.2
    exact ⟨max b b', fun n hn ↦ (hb (n + 1) (by omega)).cone α (hb' n (by omega))⟩

/-- If the cohomology of the mapping cones and that at `T E` is finite, so is that at `S E`. -/
theorem of_cone (h : HasFiniteClasses (G.cone α) X) (h' : HasFiniteClasses G (T.obj X)) :
    HasFiniteClasses G (S.obj X) where
  exists_hasClassesLE n := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, hm⟩ := h.1 n
    obtain ⟨m', hm'⟩ := h'.1 (n + 1)
    exact ⟨_, hasClassesLE_of_cone α hm hm'⟩
  exists_forall_ge := by
    obtain ⟨b, hb⟩ := h.2
    obtain ⟨b', hb'⟩ := h'.2
    refine ⟨max (b + 1) b', fun n hn ↦ ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact hasClassesLE_of_cone α (hb n (by omega)) (hb' (n + 1) (by omega))

end HasFiniteClasses

end Supplements.EtaleCohomology
