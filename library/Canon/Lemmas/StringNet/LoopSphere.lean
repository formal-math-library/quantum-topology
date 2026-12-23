import Canon.Lemmas.StringNet.EdgeLoops
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.Walk
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# String nets on the sphere with one vertex removed

The loop on the sphere is the cell decomposition of the sphere with one vertex, one edge and
two faces. Its dual graph has one strand, across the edge, and one vertex in each of the two
faces. This file computes the operator that adds a loop around the vertex: the loop bounds a
disc on the sphere, and in the string-net space it is the dimension of its colour.

The two halves of the loop lie in the two faces. The vertex of the graph in the face whose side
is positive is moved through the strand by the slide relation, so that the strand gets the unit
object as its colour; the two halves of the loop then close up to the left trace of the
identity of the colour of the loop.

## Main results

* `StringNet.exists_mk_eq_smul_mkLoopSphere`: when the unit object has only the scalars as
  endomorphisms, the string-net space is spanned by the class of one graph.
* `StringNet.loops_loopSphere`: a loop around the vertex is the dimension of its colour.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Wrap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A morphism from the unit object inside a loop: the loop is cut at the strand of the
morphism, which leaves between the two ends of the loop. -/
def wrapMor (H : C) {A : C} (g : 𝟙_ C ⟶ A) : 𝟙_ C ⟶ ((Hᘁ : C) ⊗ A) ⊗ H :=
  pivotalCoevaluation H ⊗≫ (Hᘁ : C) ◁ g ▷ H ⊗≫ 𝟙 _

/-- A vertex with one leg dressed by one loop is the vertex inside the loop. -/
theorem dressWord_one {ι : Type t} {A : ι → C} (s : ι → ι) (i : ι) (H : C)
    (φ : 𝟙_ C ⟶ A i ⊗ 𝟙_ C) :
    dressWord (A := A) (P := fun _ => (Hᘁ : C)) (S := fun _ => H) s (fun _ => η_ H (Hᘁ : C)) 1 i
        (Q := H) (pivotalCoevaluation H) (ε_ H (Hᘁ : C)) φ =
      wrapMor H (φ ≫ (ρ_ (A i)).hom) ≫ (ρ_ (((Hᘁ : C) ⊗ A i) ⊗ H)).inv := by
  have h1 : thread (A := A) (P := fun _ => (Hᘁ : C)) (S := fun _ => H) s
      (fun _ => η_ H (Hᘁ : C)) 1 i =
        threadStep (η_ H (Hᘁ : C)) ((ρ_ (Hᘁ : C)).hom ≫ (λ_ (Hᘁ : C)).inv) := rfl
  dsimp only [dressWord]
  rw [h1]
  dsimp only [threadStep, insertCorner, wrapMor, List.iterate, listObj,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  calc
    _ = pivotalCoevaluation H ⊗≫ (Hᘁ : C) ◁ φ ▷ H ⊗≫
          ((Hᘁ : C) ⊗ A i) ◁ (η_ H (Hᘁ : C) ▷ H ⊗≫ H ◁ ε_ H (Hᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

omit [PivotalCategoryB C] in
/-- The dual of a morphism for the duals of the rigid structure, followed by the evaluation, is
the evaluation after the morphism. -/
theorem toSource_false_whiskerRight_comp_evaluation {X Y : C} (g : X ⟶ Y) :
    (show (Yᘁ : C) ⟶ (Xᘁ : C) from toSource false g) ▷ X ≫ ε_ X (Xᘁ : C) =
      (Yᘁ : C) ◁ g ≫ ε_ Y (Yᘁ : C) :=
  rightAdjointMate_comp_evaluation g

/-- The two halves of a loop around the vertex of the loop on the sphere close up to the
dimension of the colour of the loop. -/
theorem wrapMor_comp_negConv_comp_toSource (H : C) :
    wrapMor H (unitDualIso C).inv ≫ negConv H (𝟙_ C) H ≫
        (show ((((Hᘁ : C) ⊗ 𝟙_ C) ⊗ H)ᘁ : C) ⟶ unitDual C from
          toSource false (wrapMor H (𝟙 (𝟙_ C)))) =
      PivotalCategoryB.dim H ≫ (unitDualIso C).inv := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := 𝟙_ C) (B' := unitDual C)
  have hz : H ◁ pivotalCoevaluation H ≫ (α_ H (Hᘁ : C) H).inv ≫ pivotalEvaluation H ▷ H =
      (ρ_ H).hom ≫ (λ_ H).inv :=
    @ExactPairing.coevaluation_evaluation' C _ _ _ _ (PivotalCategoryB.leftDualPairing H)
  have hφ : (unitDualIso C).inv ▷ 𝟙_ C ≫ ε_ (𝟙_ C) (unitDual C) = (ρ_ (𝟙_ C)).hom := by
    rw [← unitDualIso_hom_whiskerRight_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  have hd : PivotalCategoryB.dim H = pivotalCoevaluation H ≫ ε_ H (Hᘁ : C) :=
    PivotalCategoryB.dim_eq H
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    toSource_false_whiskerRight_comp_evaluation, ← whisker_exchange_assoc,
    negConv_whiskerRight_comp_evaluation, negPairing_eq, comp_whiskerRight, Category.assoc, hφ,
    hd]
  dsimp only [wrapMor]
  calc
    _ = 𝟙 (𝟙_ C ⊗ 𝟙_ C) ⊗≫ pivotalCoevaluation H ⊗≫
          (Hᘁ : C) ◁ ((unitDualIso C).inv ▷ 𝟙_ C) ▷ H ⊗≫
          ((Hᘁ : C) ⊗ unitDual C) ◁ (H ◁ pivotalCoevaluation H ≫ (α_ H (Hᘁ : C) H).inv ≫
            pivotalEvaluation H ▷ H) ⊗≫
          (Hᘁ : C) ◁ ε_ (𝟙_ C) (unitDual C) ▷ H ⊗≫ ε_ H (Hᘁ : C) := by
      monoidal
    _ = 𝟙 (𝟙_ C ⊗ 𝟙_ C) ⊗≫ pivotalCoevaluation H ⊗≫ (Hᘁ : C) ◁ ((unitDualIso C).inv ▷ 𝟙_ C ≫
          ε_ (𝟙_ C) (unitDual C)) ▷ H ⊗≫ ε_ H (Hᘁ : C) := by
      rw [hz]
      monoidal
    _ = _ := by
      rw [hφ]
      monoidal


/-- A vertex with one leg inside a loop, as a vertex colour of a face with one side. -/
def wrapLeg (H : C) {A : C} (φ : 𝟙_ C ⟶ A ⊗ 𝟙_ C) : 𝟙_ C ⟶ (((Hᘁ : C) ⊗ A) ⊗ H) ⊗ 𝟙_ C :=
  wrapMor H (φ ≫ (ρ_ A).hom) ≫ (ρ_ (((Hᘁ : C) ⊗ A) ⊗ H)).inv

/-- The identification of a leg of sign `b` and colour `Z` between the two ends of a loop
coloured `H` with the leg of the colour of the strand between the ends of the loop. -/
def loopLeg (H Z : C) : ∀ b : Bool,
    ((Hᘁ : C) ⊗ signed b Z) ⊗ H ⟶ signed b (((Hᘁ : C) ⊗ Z) ⊗ H)
  | true => 𝟙 _
  | false => negConv H Z H

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- For loops of one colour `H` around all vertices and strands of one colour `Z`, the
identification of a dressed leg with the leg of the graph with loops. -/
theorem loopConvAux_const (H Z : C) (d : D) :
    ∀ (b : Bool) (h : o.1 d = b),
      loopConvAux o (fun _ : V => H) (fun _ : E => Z) d b h = loopLeg H Z b
  | true, h => by
    dsimp only [loopConvAux, loopLeg]
    rfl
  | false, h => by
    change negConv H Z H ≫ 𝟙 _ = negConv H Z H
    exact Category.comp_id _

end Wrap

section Sphere

open CombinatorialMapB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The vertex colours of the face `f` of the loop on the sphere, for strands of one colour
`Z`: morphisms from the unit object to the leg of the only side of the face. -/
theorem boundaryWord_loopSphere (Z : C) (f : Fin 2) :
    boundaryWord loopSphere loopSphereOrientation id (fun _ => Z) f =
      signed (loopSphereOrientation.1 f) Z ⊗ 𝟙_ C :=
  congrArg (listObj (leg loopSphere loopSphereOrientation fun _ => Z)) (walk_loopSphere f)

/-- The class of the coloured graph on the loop on the sphere with the colour `Z` on its only
strand and the vertex colour `φ b` in the face whose side has the sign `b`. -/
noncomputable def mkLoopSphere (Z : C) (φ : ∀ b : Bool, 𝟙_ C ⟶ signed b Z ⊗ 𝟙_ C) :
    space k C loopSphere loopSphereOrientation id :=
  mk k loopSphere loopSphereOrientation id (fun _ => Z) fun f =>
    φ (loopSphereOrientation.1 f) ≫ eqToHom (boundaryWord_loopSphere Z f).symm

/-- Every class of a coloured graph on the loop on the sphere is of the form
`StringNet.mkLoopSphere`. -/
theorem exists_mk_eq_mkLoopSphere (X : Fin 1 → C)
    (ψ : ∀ f : Fin 2, 𝟙_ C ⟶ boundaryWord loopSphere loopSphereOrientation id X f) :
    ∃ (Z : C) (φ : ∀ b : Bool, 𝟙_ C ⟶ signed b Z ⊗ 𝟙_ C),
      mk k loopSphere loopSphereOrientation id X ψ = mkLoopSphere k Z φ := by
  obtain ⟨Z, rfl⟩ : ∃ Z, X = fun _ => Z :=
    ⟨X 0, funext fun e => congrArg X (Subsingleton.elim e 0)⟩
  refine ⟨Z, fun b => Bool.rec (motive := fun b => 𝟙_ C ⟶ signed b Z ⊗ 𝟙_ C)
    (ψ 1 ≫ eqToHom (boundaryWord_loopSphere Z 1))
    (ψ 0 ≫ eqToHom (boundaryWord_loopSphere Z 0)) b, ?_⟩
  refine congrArg (mk k loopSphere loopSphereOrientation id fun _ => Z) (funext fun f => ?_)
  fin_cases f
  · change ψ 0 = (ψ 0 ≫ eqToHom (boundaryWord_loopSphere Z 0)) ≫
      eqToHom (boundaryWord_loopSphere Z 0).symm
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · change ψ 1 = (ψ 1 ≫ eqToHom (boundaryWord_loopSphere Z 1)) ≫
      eqToHom (boundaryWord_loopSphere Z 1).symm
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The slide relation on the loop on the sphere: a morphism `g : Z ⟶ Z'` on the strand may
be absorbed in the vertex at either end. -/
theorem mkLoopSphere_slide {Z Z' : C} (g : Z ⟶ Z')
    (ψ : ∀ b : Bool, 𝟙_ C ⟶ mixed b Z Z' ⊗ 𝟙_ C) :
    mkLoopSphere k Z (fun b => ψ b ≫ (toSource b g ⊗ₘ 𝟙 (𝟙_ C))) =
      mkLoopSphere k Z' (fun b => ψ b ≫ (toTarget b g ⊗ₘ 𝟙 (𝟙_ C))) := by
  have hm : ∀ f : Fin 2,
      listObj (fun d => mixed (loopSphereOrientation.1 d) Z Z') (walk loopSphere (id f)) =
        mixed (loopSphereOrientation.1 f) Z Z' ⊗ 𝟙_ C := fun f =>
    congrArg (listObj fun d => mixed (loopSphereOrientation.1 d) Z Z') (walk_loopSphere f)
  have key : ∀ {P Q : Fin 2 → C} (G : ∀ d, P d ⟶ Q d) (f : Fin 2) (L : List (Fin 2))
      (h : L = [f]),
      eqToHom (congrArg (listObj P) h.symm) ≫ listMap G L =
        (G f ⊗ₘ 𝟙 (𝟙_ C)) ≫ eqToHom (congrArg (listObj Q) h.symm) := by
    intro P Q G f L h
    subst h
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h := mk_slide (k := k) (M := loopSphere) (o := loopSphereOrientation) (base := id)
    (X := fun _ => Z) (Y := fun _ => Z') (fun _ => g)
    (fun f => ψ (loopSphereOrientation.1 f) ≫ eqToHom (hm f).symm)
  refine (congrArg (mk k loopSphere loopSphereOrientation id fun _ => Z)
    (funext fun f => ?_)).trans (h.trans (congrArg
      (mk k loopSphere loopSphereOrientation id fun _ => Z') (funext fun f => ?_)))
  · rw [Category.assoc, Category.assoc]
    exact congrArg (fun m => ψ (loopSphereOrientation.1 f) ≫ m)
      (key (fun d => toSource (loopSphereOrientation.1 d) g) f _ (walk_loopSphere f)).symm
  · rw [Category.assoc, Category.assoc]
    exact congrArg (fun m => ψ (loopSphereOrientation.1 f) ≫ m)
      (key (fun d => toTarget (loopSphereOrientation.1 d) g) f _ (walk_loopSphere f))

/-- Every face of the loop on the sphere has one side. -/
theorem minimalPeriod_loopSphere (d : Fin 2) :
    Function.minimalPeriod (⇑(loopSphere.rot⁻¹ * loopSphere.flip)) d = 1 :=
  Function.minimalPeriod_eq_one_iff_isFixedPt.2 (by revert d; decide)

/-- A loop coloured `H` around the vertex of the loop on the sphere: the strand gets the colour
`(Hᘁ ⊗ Z) ⊗ H`, and each of the two vertices lies inside one half of the loop. -/
theorem loops_mkLoopSphere (H Z : C) (φ : ∀ b : Bool, 𝟙_ C ⟶ signed b Z ⊗ 𝟙_ C) :
    loops k loopSphere loopSphereOrientation id (fun _ => H) (mkLoopSphere k Z φ) =
      mkLoopSphere k (((Hᘁ : C) ⊗ Z) ⊗ H)
        (fun b => wrapLeg H (φ b) ≫ (loopLeg H Z b ⊗ₘ 𝟙 (𝟙_ C))) := by
  dsimp only [loops, cornerLoops, mkLoopSphere]
  rw [lift_mk]
  refine congrArg (mk k loopSphere loopSphereOrientation id fun _ => ((Hᘁ : C) ⊗ Z) ⊗ H)
    (funext fun f => ?_)
  rw [cornerVertex_eq (fun _ : Fin 1 => H) _ (fun _ : Fin 1 => Z) f _ (b := f) rfl
    (minimalPeriod_loopSphere f) (boundaryWord_loopSphere Z f) rfl
    (boundaryWord_loopSphere (((Hᘁ : C) ⊗ Z) ⊗ H) f).symm]
  refine congrArg (fun m => m ≫ eqToHom (boundaryWord_loopSphere (((Hᘁ : C) ⊗ Z) ⊗ H) f).symm) ?_
  dsimp only [List.iterate, listObj, listMap, leg, loopConv]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [dressWord_one, loopConvAux_const]
  rfl

/-- The vertex colours of a graph on the loop on the sphere from a morphism `g` for the face
whose side is positive and a morphism `u` for the face whose side is negative. -/
def pairVertex {Z : C} (g : 𝟙_ C ⟶ Z) (u : 𝟙_ C ⟶ (Zᘁ : C)) :
    ∀ b : Bool, 𝟙_ C ⟶ signed b Z ⊗ 𝟙_ C
  | true => g ≫ (ρ_ Z).inv
  | false => u ≫ (ρ_ (Zᘁ : C)).inv

/-- Every class of a coloured graph on the loop on the sphere is given by a colour of the
strand and two morphisms from the unit object. -/
theorem exists_mk_eq_mkLoopSphere_pairVertex (X : Fin 1 → C)
    (ψ : ∀ f : Fin 2, 𝟙_ C ⟶ boundaryWord loopSphere loopSphereOrientation id X f) :
    ∃ (Z : C) (g : 𝟙_ C ⟶ Z) (u : 𝟙_ C ⟶ (Zᘁ : C)),
      mk k loopSphere loopSphereOrientation id X ψ = mkLoopSphere k Z (pairVertex g u) := by
  obtain ⟨Z, φ, h⟩ := exists_mk_eq_mkLoopSphere k X ψ
  refine ⟨Z, φ true ≫ (ρ_ Z).hom, φ false ≫ (ρ_ (Zᘁ : C)).hom, h.trans ?_⟩
  refine congrArg (mkLoopSphere k Z) (funext fun b => ?_)
  cases b
  · exact ((Category.assoc (φ false) (ρ_ (Zᘁ : C)).hom (ρ_ (Zᘁ : C)).inv).trans
      ((congrArg (fun m => φ false ≫ m) (ρ_ (Zᘁ : C)).hom_inv_id).trans
        (Category.comp_id (φ false)))).symm
  · exact ((Category.assoc (φ true) (ρ_ Z).hom (ρ_ Z).inv).trans
      ((congrArg (fun m => φ true ≫ m) (ρ_ Z).hom_inv_id).trans
        (Category.comp_id (φ true)))).symm

/-- The class of a coloured graph on the loop on the sphere is homogeneous in the colour of
the vertex in the face whose side is negative. -/
theorem mkLoopSphere_pairVertex_smul {Z : C} (g : 𝟙_ C ⟶ Z) (u : 𝟙_ C ⟶ (Zᘁ : C)) (c : k) :
    mkLoopSphere k Z (pairVertex g (c • u)) = c • mkLoopSphere k Z (pairVertex g u) := by
  refine mk_smul (1 : Fin 2) c (fun f' hf' => ?_) ?_
  · have h0 : f' = 0 := by
      revert hf'
      revert f'
      decide
    subst h0
    rfl
  · change ((c • u) ≫ (ρ_ (Zᘁ : C)).inv) ≫ eqToHom (boundaryWord_loopSphere Z 1).symm =
      c • ((u ≫ (ρ_ (Zᘁ : C)).inv) ≫ eqToHom (boundaryWord_loopSphere Z 1).symm)
    rw [Linear.smul_comp, Linear.smul_comp]

/-- On the loop on the sphere, the vertex in the face whose side is positive may be moved
through the strand: every class is the class of a graph with the unit object on its strand. -/
theorem mkLoopSphere_pairVertex_eq_unit {Z : C} (g : 𝟙_ C ⟶ Z) (u : 𝟙_ C ⟶ (Zᘁ : C)) :
    mkLoopSphere k Z (pairVertex g u) =
      mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C))
        (u ≫ (show (Zᘁ : C) ⟶ unitDual C from toSource false g))) := by
  have h := mkLoopSphere_slide k g
    (fun b => Bool.rec (motive := fun b => 𝟙_ C ⟶ mixed b (𝟙_ C) Z ⊗ 𝟙_ C)
      (u ≫ (ρ_ (Zᘁ : C)).inv) (ρ_ (𝟙_ C)).inv b)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine congrArg (mkLoopSphere k Z) (funext fun b => ?_)
    cases b
    · change u ≫ (ρ_ (Zᘁ : C)).inv = (u ≫ (ρ_ (Zᘁ : C)).inv) ≫ (𝟙 _ ⊗ₘ 𝟙 (𝟙_ C))
      rw [id_tensorHom_id, Category.comp_id]
    · change g ≫ (ρ_ Z).inv = (ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ 𝟙 (𝟙_ C))
      rw [tensorHom_id, rightUnitor_inv_naturality]
  · refine congrArg (mkLoopSphere k (𝟙_ C)) (funext fun b => ?_)
    cases b
    · change (u ≫ (ρ_ (Zᘁ : C)).inv) ≫
          ((show (Zᘁ : C) ⟶ unitDual C from toSource false g) ⊗ₘ 𝟙 (𝟙_ C)) =
        (u ≫ (show (Zᘁ : C) ⟶ unitDual C from toSource false g)) ≫ (ρ_ (unitDual C)).inv
      rw [tensorHom_id, Category.assoc, Category.assoc, rightUnitor_inv_naturality]
    · change (ρ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv
      rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

/-- A loop coloured `H` around the vertex of the loop on the sphere, in terms of the two
morphisms from the unit object: each of them lies inside one half of the loop. -/
theorem loops_mkLoopSphere_pairVertex (H : C) {Z : C} (g : 𝟙_ C ⟶ Z) (u : 𝟙_ C ⟶ (Zᘁ : C)) :
    loops k loopSphere loopSphereOrientation id (fun _ => H) (mkLoopSphere k Z (pairVertex g u)) =
      mkLoopSphere k (((Hᘁ : C) ⊗ Z) ⊗ H)
        (pairVertex (wrapMor H g) (wrapMor H u ≫ negConv H Z H)) := by
  rw [loops_mkLoopSphere]
  refine congrArg (mkLoopSphere k (((Hᘁ : C) ⊗ Z) ⊗ H)) (funext fun b => ?_)
  cases b
  · change (wrapMor H ((u ≫ (ρ_ (Zᘁ : C)).inv) ≫ (ρ_ (Zᘁ : C)).hom) ≫ (ρ_ _).inv) ≫
        (negConv H Z H ⊗ₘ 𝟙 (𝟙_ C)) = (wrapMor H u ≫ negConv H Z H) ≫ (ρ_ _).inv
    rw [Category.assoc u, Iso.inv_hom_id, Category.comp_id, tensorHom_id, Category.assoc,
      Category.assoc, rightUnitor_inv_naturality]
  · change (wrapMor H ((g ≫ (ρ_ Z).inv) ≫ (ρ_ Z).hom) ≫ (ρ_ _).inv) ≫ (𝟙 _ ⊗ₘ 𝟙 (𝟙_ C)) =
      wrapMor H g ≫ (ρ_ _).inv
    rw [Category.assoc g, Iso.inv_hom_id, Category.comp_id, id_tensorHom_id, Category.comp_id]

variable (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
include hunit in
/-- When the endomorphisms of the unit object are the scalars, every morphism from the unit
object to its dual is a multiple of the canonical one. -/
theorem exists_eq_smul_unitDualIso_inv (v : 𝟙_ C ⟶ unitDual C) :
    ∃ c : k, v = c • (unitDualIso C).inv := by
  obtain ⟨c, hc⟩ := exists_smul_id_eq hunit (v ≫ (unitDualIso C).hom)
  refine ⟨c, ?_⟩
  rw [← Category.comp_id v, ← (unitDualIso C).hom_inv_id, ← Category.assoc, ← hc,
    Linear.smul_comp, Category.id_comp]

include hunit in
/-- When the endomorphisms of the unit object are the scalars, the string-net space of the
sphere without the vertex of the loop is spanned by the class of the graph with the unit object
on its strand. -/
theorem exists_mk_eq_smul_mkLoopSphere (X : Fin 1 → C)
    (ψ : ∀ f : Fin 2, 𝟙_ C ⟶ boundaryWord loopSphere loopSphereOrientation id X f) :
    ∃ c : k, mk k loopSphere loopSphereOrientation id X ψ =
      c • mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C)) (unitDualIso C).inv) := by
  obtain ⟨Z, g, u, h⟩ := exists_mk_eq_mkLoopSphere_pairVertex k X ψ
  obtain ⟨c, hc⟩ := exists_eq_smul_unitDualIso_inv k hunit
    (u ≫ (show (Zᘁ : C) ⟶ unitDual C from toSource false g))
  exact ⟨c, by rw [h, mkLoopSphere_pairVertex_eq_unit, hc, mkLoopSphere_pairVertex_smul]⟩

include hunit in
/-- **A loop around the vertex of the loop on the sphere is the dimension of its colour.** In
a pivotal category whose unit object has only the scalars as endomorphisms, adding a loop
coloured `a 0` around the only vertex of the loop on the sphere multiplies every class in the
string-net space by the dimension of `a 0`: the loop bounds a disc on the sphere. -/
theorem loops_loopSphere (a : Fin 1 → C) :
    loops k loopSphere loopSphereOrientation id a =
      PivotalCategoryB.scalarDim k (a 0) • LinearMap.id := by
  obtain ⟨H, rfl⟩ : ∃ H, a = fun _ => H :=
    ⟨a 0, funext fun v => congrArg a (Subsingleton.elim v 0)⟩
  have hd : PivotalCategoryB.scalarDim k H • 𝟙 (𝟙_ C) = PivotalCategoryB.dim H :=
    endScalar_smul_id_eq hunit (PivotalCategoryB.dim H)
  have h0 : loops k loopSphere loopSphereOrientation id (fun _ => H)
      (mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C)) (unitDualIso C).inv)) =
      PivotalCategoryB.scalarDim k H •
        mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C)) (unitDualIso C).inv) := by
    rw [loops_mkLoopSphere_pairVertex, mkLoopSphere_pairVertex_eq_unit, Category.assoc,
      wrapMor_comp_negConv_comp_toSource, ← hd, Linear.smul_comp, Category.id_comp,
      mkLoopSphere_pairVertex_smul]
  refine hom_ext fun X ψ => ?_
  obtain ⟨c, hc⟩ := exists_mk_eq_smul_mkLoopSphere k hunit X ψ
  rw [hc, map_smul, h0, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]

end Sphere

end StringNet
