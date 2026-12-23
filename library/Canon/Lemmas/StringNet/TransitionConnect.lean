import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.StringNet.TransitionChoices

/-!
# Moves lead between any two decompositions of one surface

Two combinatorial maps with homeomorphic surfaces are joined by moves
(`CombinatorialMapB.joined_of_haveHomeomorphicSurfaces`); as every move applies to any orientations
and first sides, a sequence of moves leads from any choices for the first map to any choices for
the second.

## Main results

* `StringNet.exists_isTransition_of_joined`,
  `StringNet.exists_isTransition_of_haveHomeomorphicSurfaces`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

/-- Every map has an orientation and first sides. -/
theorem nonempty_orientation_and_firstSides {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) :
    Nonempty (Orientation M) ∧ Nonempty {b : F → D // ∀ f, M.face (b f) = f} := by
  classical
  choose rep hrep using M.edge_surjective
  choose b hb using M.face_surjective
  refine ⟨⟨fun x => decide (rep (M.edge x) = x), fun x => ?_⟩, ⟨b, hb⟩⟩
  beta_reduce
  rw [← (M.edge_eq_iff x (M.flip x)).2 (Or.inr rfl)]
  rcases (M.edge_eq_iff x (rep (M.edge x))).1 (hrep _).symm with h | h
  · simp [h, (M.flip_ne x).symm]
  · simp [h, M.flip_ne x]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- Between joined maps moves lead from any choices to any choices. -/
theorem exists_isTransition_of_joined (h : M.Joined M') (o : Orientation M) (o' : Orientation M')
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' o' base' f R :=
  h.rel (P := fun A B => ∀ (oA : Orientation A.map) (oB : Orientation B.map)
      (bA : {b : A.Face → A.Dart // ∀ f, A.map.face (b f) = f})
      (bB : {b : B.Face → B.Dart // ∀ f, B.map.face (b f) = f}),
      ∃ f R, IsTransition k (C := C) r Dg A.map oA bA B.map oB bB f R)
    (fun _ oA oB bA bB => exists_isTransition_of_choices k r Dg oA oB bA bB)
    (fun _ _ h oB oA bB bA => exists_isTransition_symm k r Dg (h oA oB bA bB))
    (fun _ B _ h h' oA oC bA bC => by
      obtain ⟨⟨oB⟩, ⟨bB⟩⟩ := nonempty_orientation_and_firstSides B.map
      exact exists_isTransition_trans k r Dg (h oA oB bA bB) (h' oB oC bB bC))
    (fun _ _ _ _ h oA oB bA bB =>
      exists_isTransition_eraseEdge_of_choices k r Dg h oA oB bA bB)
    (fun _ _ _ _ h oA oB bA bB =>
      exists_isTransition_eraseVertex_of_choices k r Dg h oA oB bA bB)
    o o' base base'

/-- **Moves lead between any two decompositions of one surface**, with any orientations and
first sides. -/
theorem exists_isTransition_of_haveHomeomorphicSurfaces (d : D)
    (h : M.HaveHomeomorphicSurfaces M') (o : Orientation M) (o' : Orientation M')
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' o' base' f R :=
  exists_isTransition_of_joined k r Dg
    (CombinatorialMapB.joined_of_haveHomeomorphicSurfaces d h) o o' base base'

end StringNet
