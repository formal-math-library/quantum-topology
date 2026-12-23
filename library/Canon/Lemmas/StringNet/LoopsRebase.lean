/-
The loops around the vertices and the relations of the closed surface do not depend on the
first sides of the faces.
-/
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.TurnDress

/-!
# Loops around the vertices and the first sides of the faces

The string-net space `StringNet.space` is written with a first side `base f` of every face `f`,
and `StringNet.rebase` identifies the spaces for two choices of first sides. This file shows
that the constructions that add loops around the vertices are compatible with this
identification, so that the relations that fill the vertices in again, and with them the
string-net space of the closed surface, do not depend on the first sides.

## Main results

* `StringNet.turnWalk_cornerDress`: the vertex with loops, turned around the vertex, is the
  turned vertex with loops.
* `StringNet.rebase_couponMk`: the graph with loops joined to its strands corresponds to the
  graph with the same loops and the turned vertices.
* `StringNet.rebase_loops`, `StringNet.rebase_plaquette`: the operators that add loops, and the
  operators `B_p`, commute with the identification.
* `StringNet.map_rebase_crossRelations`: the identification carries the relations that let a
  strand cross a vertex onto these relations.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Walk

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The walk around a face from its side `d'` returns to its side `d` after the steps that
remain when `d'` is reached from `d`. -/
theorem iterate_sub_walkIndex {d d' : D} (h : M.face d = M.face d') :
    (⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d -
      walkIndex M d d'] d' = d := by
  have h3 : (⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d -
      walkIndex M d d'] ((⇑(M.rot⁻¹ * M.flip))^[walkIndex M d d'] d) = d := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (walkIndex_lt h).le,
      Function.iterate_minimalPeriod]
  rwa [iterate_walkIndex h] at h3

/-- A side of a face that is on the walk of the face from its first side, for one choice of
first sides, is so for another. -/
theorem mem_walk_base_of_mem_walk_base {base base' : F → D}
    (h : ∀ f, M.face (base f) = M.face (base' f)) {d₀ : D}
    (hd₀ : d₀ ∈ walk M (base (M.face d₀))) : d₀ ∈ walk M (base' (M.face d₀)) :=
  (mem_walk_iff M _ _).2 (((mem_walk_iff M _ _).1 hd₀).trans (h (M.face d₀)))

end Walk

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- Turning the colour of a vertex around the vertex is natural in the legs. -/
theorem turnWalk_comp_listMap {A B : D → C} (g : ∀ d, A d ⟶ B d) {d d' : D}
    (h : M.face d = M.face d') (ψ : 𝟙_ C ⟶ listObj A (walk M d)) :
    turnWalk M B h (ψ ≫ listMap g (walk M d)) = turnWalk M A h ψ ≫ listMap g (walk M d') :=
  turnList_comp_listMap g _ _ _ _ ψ

/-- **The vertex with loops, turned around the vertex, is the turned vertex with loops.** For
two choices `base`, `base'` of the first side of the face `f`, turning the vertex in `f` with
the loops next to its legs from the side `base f` to the side `base' f` gives the turned vertex
with the loops next to its legs. -/
theorem turnWalk_cornerDress {base base' : F → D} (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (h : M.face (base f) = M.face (base' f))
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    turnWalk M (fun d => ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) h
        (cornerDress o base a κ X f ψ) =
      cornerDress o base' a κ X f (turnWalk M (leg M o X) h ψ) :=
  turnList_dressWord (A := leg M o X) (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d)))
    (fun d => a (M.vert d)) (⇑(M.rot⁻¹ * M.flip)) κ _ _ _ _ (base f) (base' f)
    (iterate_walkIndex h) (iterate_sub_walkIndex h) (walk_eq_append h) (walk_eq_append' h) _ _ ψ

end Turn

section Rebase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base base' : F → D} (h : ∀ f, M.face (base f) = M.face (base' f))

/-- **The graph with loops joined to its strands does not depend on the first sides of the
faces**: the identification of the string-net spaces for two choices of first sides sends the
class of the graph `(X, ψ)` with loops, corner morphisms `κ` and endomorphisms `Θ` of the legs
with the loops next to them, to the class of the graph with the turned vertices, the same loops
and the same morphisms. -/
theorem rebase_couponMk (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    rebase k o h (couponMk k o base a κ X ψ Θ) =
      couponMk k o base' a κ X (fun f => turnWalk M (leg M o X) (h f) (ψ f)) Θ := by
  dsimp only [couponMk]
  rw [rebase_mk]
  congr 1
  funext f
  rw [← listMap_comp, ← listMap_comp, turnWalk_comp_listMap, turnWalk_cornerDress]

/-- The operators that add loops with given corner morphisms commute with the identification
of the string-net spaces for two choices of first sides. -/
theorem rebase_cornerLoops (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (x : space k C M o base) :
    rebase k o h (cornerLoops k M o base a κ x) =
      cornerLoops k M o base' a κ (rebase k o h x) := by
  have key : (rebase k (C := C) o h).toLinearMap ∘ₗ cornerLoops k M o base a κ =
      cornerLoops k M o base' a κ ∘ₗ (rebase k (C := C) o h).toLinearMap :=
    hom_ext fun X ψ => by
      change rebase k o h (cornerLoops k M o base a κ (mk k M o base X ψ)) =
        cornerLoops k M o base' a κ (rebase k o h (mk k M o base X ψ))
      rw [← couponMk_id, rebase_couponMk, couponMk_id, rebase_mk]
  exact LinearMap.congr_fun key x

/-- **The operators that add loops around the vertices do not depend on the first sides of the
faces**: they commute with the identification of the string-net spaces for two choices of first
sides. -/
theorem rebase_loops (a : V → C) (x : space k C M o base) :
    rebase k o h (loops k M o base a x) = loops k M o base' a (rebase k o h x) :=
  rebase_cornerLoops k o h a _ x

/-- **The operators `B_p` do not depend on the first sides of the faces**: they commute with
the identification of the string-net spaces for two choices of first sides. -/
theorem rebase_plaquette (p : V) (x : space k C M o base) :
    rebase k o h (plaquette k M o base p x) = plaquette k M o base' p (rebase k o h x) := by
  have hconj : ∀ a : V → C,
      (rebase k (C := C) o h).conj (loops k M o base a) = loops k M o base' a := by
    intro a
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply_apply, rebase_loops, LinearEquiv.apply_symm_apply]
  have hp : (rebase k (C := C) o h).conj (plaquette k M o base p) =
      plaquette k M o base' p := by
    dsimp only [plaquette]
    rw [map_smul]
    congr 1
    refine (AddEquiv.map_finsum ((rebase k (C := C) o h).conj).toAddEquiv _).trans ?_
    congr 1
    funext i
    change (rebase k (C := C) o h).conj _ = _
    rw [map_smul, hconj]
  rw [← hp, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- **The relations that let a strand cross a vertex do not depend on the first sides of the
faces**: the identification of the string-net spaces for two choices of first sides carries
the submodule of these relations onto the submodule of these relations. -/
theorem map_rebase_crossRelations :
    (crossRelations k C M o base).map (rebase k (C := C) o h).toLinearMap =
      crossRelations k C M o base' := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨G, d₀, n, c, A, φ, hd₀, hsum, rfl⟩
    change rebase k o h _ ∈ crossRelations k C M o base'
    simp only [map_sum, map_smul, rebase_couponMk]
    exact Submodule.subset_span ⟨⟨G.1, fun f => turnWalk M (leg M o G.1) (h f) (G.2 f)⟩, d₀, n,
      c, A, φ, mem_walk_base_of_mem_walk_base h hd₀, hsum, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨G, d₀, n, c, A, φ, hd₀, hsum, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨⟨G.1,
      fun f => (turnWalk M (leg M o G.1) (h f)).symm (G.2 f)⟩, d₀, n, c, A, φ,
      mem_walk_base_of_mem_walk_base (fun f => (h f).symm) hd₀, hsum, rfl⟩, ?_⟩
    change rebase k o h _ = _
    simp only [map_sum, map_smul, rebase_couponMk, Equiv.apply_symm_apply]

end Rebase

end StringNet
