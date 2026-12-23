import Canon.Lemmas.StringNet.LoopRelations
import Canon.StringNet.Loop
import Canon.Lemmas.StringNet.PointedSkel

/-!
# Loops in string nets for the pointed category of a group

The scalars of the morphisms that add loops around the vertices of a cell decomposition to a
coloured graph, in the skeletal pointed category `TensorCat.PointedSkel k A` of a group with a
pivotal structure. All structure morphisms of the pointed category have scalar `1`, except the
pivotal isomorphisms; so the vertex colour of the graph with loops is the old vertex colour
times the scalars of the pivotal isomorphisms of the loop colours, one inverse for the first
corner of every face and one for every strand that leaves the face against its direction.

## Main results

* `StringNet.thread_val`, `StringNet.dressWord_val`: the scalars of the threading morphisms.
* `StringNet.graphWithLoops_snd_val`: the scalar of a vertex of the graph with loops.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB Autonomous

variable {k : Type w} [Field k] {A : Type u} [Group A]

section Thread

variable {ι : Type t}

/-- The scalar of the threading morphism is the product of the scalars of the corner
morphisms. -/
theorem thread_val {B P S : ι → PointedSkel k A} (s : ι → ι)
    (κ : ∀ i, 𝟙_ (PointedSkel k A) ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) :
    (thread (A := B) s κ n i).1 = ((List.iterate s i n).map fun j => (κ j).1).prod := by
  induction n generalizing i with
  | zero =>
    change ((ρ_ (P i)).hom ≫ (λ_ (P i)).inv).1 = _
    simp
  | succ n ih =>
    change (threadStep (κ i) (thread (A := B) s κ n (s i))).1 = _
    simp [threadStep, insertCorner, ih, List.iterate]

/-- The scalar of a dressed vertex is the product of the scalar of the vertex, the scalars of
the corner morphisms and the scalars of the two closing morphisms. -/
theorem dressWord_val {B P S : ι → PointedSkel k A} (s : ι → ι)
    (κ : ∀ i, 𝟙_ (PointedSkel k A) ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : PointedSkel k A}
    (cl : 𝟙_ (PointedSkel k A) ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ (PointedSkel k A))
    (ψ : 𝟙_ (PointedSkel k A) ⟶ listObj B (List.iterate s i n)) :
    (dressWord s κ n i cl ev ψ).1 =
      cl.1 * ψ.1 * ((List.iterate s i n).map fun j => (κ j).1).prod * ev.1 := by
  simp [dressWord, thread_val, mul_assoc]

end Thread

section Loop

variable [PivotalCategoryB (PointedSkel k A)]

/-- The scalar of the pivotal evaluation is the scalar of the pivotal isomorphism. -/
@[simp]
theorem pivotalEvaluation_val (H : PointedSkel k A) :
    (pivotalEvaluation H).1 = (pivotalIso H).hom.1 := by
  simp [pivotalEvaluation]

/-- The scalar of the pivotal coevaluation is the scalar of the inverse of the pivotal
isomorphism. -/
@[simp]
theorem pivotalCoevaluation_val (H : PointedSkel k A) :
    (pivotalCoevaluation H).1 = (pivotalIso H).inv.1 := by
  simp [pivotalCoevaluation]

/-- The scalar of the identification of a dual strand between loops with the dual of the
strand between the loops is the scalar of the pivotal isomorphism of the loop on its right. -/
@[simp]
theorem negConv_val (T Z H : PointedSkel k A) : (negConv T Z H).1 = (pivotalIso H).hom.1 := by
  simp [negConv, negPairing]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The label of the colour of a strand with loops: the label of the strand between the
inverse of the label of the loop at the start of its positive dart and the label of the loop
at its end. -/
theorem loopColour_as (a : V → PointedSkel k A) (X : E → PointedSkel k A) (e : E) :
    (loopColour o a X e).as = (a (M.vert (posDart M o e))).as⁻¹ * (X e).as *
      (a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)))).as :=
  rfl

/-- The scalar of the identification of a dressed leg with the leg of the graph with loops:
`1` on a positive dart, the scalar of the pivotal isomorphism of the loop at the end of the
dart on a negative one. -/
theorem loopConv_val (a : V → PointedSkel k A) (X : E → PointedSkel k A) (d : D) :
    (loopConv o a X d).1 =
      if o.1 d = true then 1 else (pivotalIso (a (M.vert ((M.rot⁻¹ * M.flip) d)))).hom.1 := by
  have key : ∀ (b : Bool) (h : o.1 d = b), (loopConvAux o a X d b h).1 =
      if b = true then 1 else (pivotalIso (a (M.vert ((M.rot⁻¹ * M.flip) d)))).hom.1 := by
    rintro (_ | _) h
    · erw [PointedSkel.comp_val, PointedSkel.eqToHom_val, negConv_val, mul_one]
      rfl
    · exact PointedSkel.eqToHom_val (k := k)
        (X := ((a (M.vert d))ᘁ ⊗ signed true (X (M.edge d))) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))
        (Y := signed true (loopColour o a X (M.edge d)))
        (by rw [loopColour, posDart_edge_of_pos M o h]; rfl)
  exact key _ rfl

/-- The scalar of a vertex with loops around it and arbitrary corner morphisms. -/
theorem cornerVertex_val (a : V → PointedSkel k A)
    (κ : ∀ d : D, 𝟙_ (PointedSkel k A) ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → PointedSkel k A) (f : F)
    (ψ : 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    (cornerVertex o base a κ X f ψ).1 =
      (pivotalIso (a (M.vert (base f)))).inv.1 * ψ.1 *
        ((walk M (base f)).map fun d => (κ d).1).prod *
        ((walk M (base f)).map fun d =>
          if o.1 d = true then 1
          else (pivotalIso (a (M.vert ((M.rot⁻¹ * M.flip) d)))).hom.1).prod := by
  erw [PointedSkel.comp_val, dressWord_val, listMap_val]
  simp [walk, loopConv_val]

/-- The scalar of a vertex of the graph with loops: the scalar of the vertex, times the scalar
of the inverse of the pivotal isomorphism of the loop through the first corner of the face,
times the scalars of the pivotal isomorphisms of the loops at the ends of the negative darts
of the face. -/
theorem graphWithLoops_snd_val (a : V → PointedSkel k A) (G : Graph (PointedSkel k A) M o base)
    (f : F) :
    ((graphWithLoops (PointedSkel k A) o base a G).2 f).1 =
      (pivotalIso (a (M.vert (base f)))).inv.1 * (G.2 f).1 *
        ((walk M (base f)).map fun d =>
          if o.1 d = true then 1
          else (pivotalIso (a (M.vert ((M.rot⁻¹ * M.flip) d)))).hom.1).prod := by
  have hκ : ((walk M (base f)).map fun d =>
      (η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ).1).prod =
        (1 : k) :=
    List.prod_eq_one fun x hx => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
      exact PointedSkel.coevaluation_val _
  rw [graphWithLoops, cornerVertex_val, hκ, mul_one]

end Loop

end StringNet
