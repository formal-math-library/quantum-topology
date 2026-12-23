import Canon.Lemmas.Tangle.Coloured.Labels
import Canon.Lemmas.Tangle.Coloured.Classes
import Canon.Lemmas.CategoryTheory.MatMonoidal.Valuation
import Canon.Lemmas.Tangle.Ribbon.Eval
import Canon.Lemmas.Tangle.Ribbon.Word
import Canon.Lemmas.Tangle.Ribbon.Twist

/-!
# The matrices of the generators of the presented ribbon category

Let `U` be a finite family of objects of a ribbon category `C`, an object of the additive
envelope `Mat_ C`. The evaluation of the presented ribbon category at `U` sends a word of slabs to
a matrix of morphisms of `C` (`TangleB.RibbonCat.wordMat`), the composite of the matrices of its
slabs (`slabMat`), each of which is the matrix of a generator (`genMat`) between passive strands;
`evalMat` is the matrix of an arbitrary morphism.

* `TangleB.RibbonCat.genAdmits_of_genMat_apply_ne_zero`: a nonzero entry of the matrix of a
  generator joins two choices of members of `U` that the generator admits as colours: a crossing
  exchanges two members, a cup and a cap have the same member at their two ends.
* `TangleB.RibbonCat.genMat_apply_heq`: such an entry is the corresponding morphism of `C` (the
  braiding or its inverse, a coevaluation or an evaluation of the duality or of the twisted
  duality), so it depends only on the objects of the chosen members.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  (U : Mat_ C)

/-- The matrix of a generator: its value in the additive envelope under the valuation at the
family `U`, as a morphism between the list tensor products of `U` and `Uᘁ`. -/
noncomputable def genMat (g : Gen sig) :
    listObj (valuationObj U) g.dom ⟶ listObj (valuationObj U) g.cod :=
  (valuation (Mat_.twist θ) U).gen g

/-- The matrix of a slab: the matrix of its generator between passive strands. -/
noncomputable def slabMat (s : Slab sig) :
    listObj (valuationObj U) s.src ⟶ listObj (valuationObj U) s.tgt :=
  slabMap (valuationObj U) s.left (genMat θ U s.gen) s.right

/-- The matrix of a word of slabs: the composite of the matrices of its slabs. -/
noncomputable def wordMat (W : List (Slab sig)) {v w : List Bool} (hW : IsPath v W w) :
    listObj (valuationObj U) v ⟶ listObj (valuationObj U) w :=
  (valuation (Mat_.twist θ) U).path W hW

/-- The matrix of the empty word is the identity. -/
theorem wordMat_nil (v : List Bool) (h : IsPath (S := sig) v [] v) :
    wordMat θ U [] h = 𝟙 (listObj (valuationObj U) v) := rfl

/-- The matrix of a word with a first slab is the matrix of the slab followed by the matrix of
the rest. -/
theorem wordMat_cons (s : Slab sig) (W : List (Slab sig)) {w : List Bool}
    (hW : IsPath s.src (s :: W) w) :
    wordMat θ U (s :: W) hW = slabMat θ U s ≫ wordMat θ U W hW.2 := by
  change (castIso (valuationObj U) rfl).hom ≫ slabMat θ U s ≫ wordMat θ U W hW.2 = _
  simp

/-- The matrix of a morphism of the presented ribbon category: its value under the evaluation
functor in the additive envelope at the family `U`, as a morphism between the list tensor
products of `U` and `Uᘁ`. -/
noncomputable def evalMat {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (U : Mat_ C)
    {v w : List Bool} (m : ofList v ⟶ ofList w) :
    listObj (valuationObj U) v ⟶ listObj (valuationObj U) w :=
  (eval (Mat_.isRibbon_twist hθ) U).map m

section EvalMat

variable {θ} (hθ : TensorCat.IsRibbon θ)

/-- The matrix of an identity is the identity. -/
theorem evalMat_id (v : List Bool) :
    evalMat hθ U (𝟙 (ofList v)) = 𝟙 (listObj (valuationObj U) v) :=
  (eval (Mat_.isRibbon_twist hθ) U).map_id _

/-- The matrix of a composite is the composite of the matrices. -/
theorem evalMat_comp {u v w : List Bool} (m₁ : ofList u ⟶ ofList v) (m₂ : ofList v ⟶ ofList w) :
    evalMat hθ U (m₁ ≫ m₂) = evalMat hθ U m₁ ≫ evalMat hθ U m₂ :=
  (eval (Mat_.isRibbon_twist hθ) U).map_comp _ _

/-- The matrix of a tensor product is the tensor product of the matrices, between the comparison
isomorphisms of the list tensor products. -/
theorem evalMat_tensorHom {u v u' v' : List Bool} (m₁ : ofList u ⟶ ofList v)
    (m₂ : ofList u' ⟶ ofList v') :
    evalMat hθ U (m₁ ⊗ₘ m₂ : ofList (u ++ u') ⟶ ofList (v ++ v')) =
      (appIso (valuationObj U) u u').hom ≫ (evalMat hθ U m₁ ⊗ₘ evalMat hθ U m₂) ≫
        (appIso (valuationObj U) v v').inv :=
  Functor.Monoidal.map_tensor (eval (Mat_.isRibbon_twist hθ) U) m₁ m₂

/-- The matrix of the morphism of a generator is the matrix of the generator. -/
theorem evalMat_genHom (g : Gen sig) :
    evalMat hθ U (proj.map (genHom g) : ofList g.dom ⟶ ofList g.cod) = genMat θ U g :=
  (valuation (Mat_.twist θ) U).functor_map_genHom g

/-- The matrix of the twist of a strand is the twist of its image in the additive envelope. -/
theorem evalMat_twistPt (s : Bool) :
    evalMat hθ U ((twistPt s).hom : ofList [s] ⟶ ofList [s]) =
      (Mat_.twist θ).hom.app (listObj (valuationObj U) [s]) :=
  eval_map_curlR (Mat_.isRibbon_twist hθ) U s

end EvalMat

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] in
/-- The crossing morphisms of equal objects are heterogeneously equal. -/
theorem crossing_hom_heq {A A' B B' : C} (hA : A = A') (hB : B = B') :
    HEq (A ◁ (ρ_ B).hom ≫ (β_ A B).hom ≫ B ◁ (ρ_ A).inv)
      (A' ◁ (ρ_ B').hom ≫ (β_ A' B').hom ≫ B' ◁ (ρ_ A').inv) := by
  subst hA hB
  rfl

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] in
/-- The inverse crossing morphisms of equal objects are heterogeneously equal. -/
theorem crossing_inv_heq {A A' B B' : C} (hA : A = A') (hB : B = B') :
    HEq (A ◁ (ρ_ B).hom ≫ (β_ B A).inv ≫ B ◁ (ρ_ A).inv)
      (A' ◁ (ρ_ B').hom ≫ (β_ B' A').inv ≫ B' ◁ (ρ_ A').inv) := by
  subst hA hB
  rfl

/-- A nonzero entry of the matrix of a generator joins members whose colours the generator
admits. -/
theorem genAdmits_of_genMat_apply_ne_zero (g : Gen sig)
    {i : (listObj (valuationObj U) g.dom).ι} {k : (listObj (valuationObj U) g.cod).ι}
    (h : genMat θ U g i k ≠ 0) :
    GenAdmits g (memberColours U g.dom i) (memberColours U g.cod k) := by
  cases g with
  | box g =>
    obtain ⟨p, s, t⟩ := g
    obtain ⟨x, y, ⟨⟩⟩ := i
    obtain ⟨y', x', ⟨⟩⟩ := k
    have hxy : x = x' ∧ y = y' := by
      by_contra hne
      have hne' : x ≠ x' ∨ y ≠ y' := by
        by_cases hx : x = x'
        · exact Or.inr fun hy => hne ⟨hx, hy⟩
        · exact Or.inl hx
      cases p
      · exact h (Mat_.crossing_inv_apply_of_ne (valuationObj U s) (valuationObj U t) hne')
      · exact h (Mat_.crossing_hom_apply_of_ne (valuationObj U s) (valuationObj U t) hne')
    obtain ⟨rfl, rfl⟩ := hxy
    exact ⟨_, _, rfl, rfl⟩
  | cup s =>
    cases s
    · obtain ⟨x, y, ⟨⟩⟩ := k
      have hxy : x = y := by
        by_contra hne
        exact h (Mat_.gen_cup_false_apply_of_ne θ U hne)
      subst hxy
      exact ⟨x, rfl, rfl⟩
    · obtain ⟨x, y, ⟨⟩⟩ := k
      have hxy : x = y := by
        by_contra hne
        exact h (Mat_.gen_cup_true_apply_of_ne θ U hne)
      subst hxy
      exact ⟨x, rfl, rfl⟩
  | cap s =>
    cases s
    · obtain ⟨x, y, ⟨⟩⟩ := i
      have hxy : x = y := by
        by_contra hne
        exact h (Mat_.gen_cap_false_apply_of_ne θ U hne)
      subst hxy
      exact ⟨x, rfl, rfl⟩
    · obtain ⟨x, y, ⟨⟩⟩ := i
      have hxy : x = y := by
        by_contra hne
        exact h (Mat_.gen_cap_true_apply_of_ne θ U hne)
      subst hxy
      exact ⟨x, rfl, rfl⟩

variable {U}

/-- The entry of the matrix of a generator at members whose colours the generator admits depends
only on the objects of the colours. -/
theorem genMat_apply_heq {U' : Mat_ C} (g : Gen sig)
    {i : (listObj (valuationObj U) g.dom).ι} {k : (listObj (valuationObj U) g.cod).ι}
    {i' : (listObj (valuationObj U') g.dom).ι} {k' : (listObj (valuationObj U') g.cod).ι}
    (h : GenAdmits g (memberColours U g.dom i) (memberColours U g.cod k))
    (h' : GenAdmits g (memberColours U' g.dom i') (memberColours U' g.cod k'))
    (ei : (memberColours U g.dom i).map U.X = (memberColours U' g.dom i').map U'.X)
    (ek : (memberColours U g.cod k).map U.X = (memberColours U' g.cod k').map U'.X) :
    HEq (genMat θ U g i k) (genMat θ U' g i' k') := by
  cases g with
  | box g =>
    obtain ⟨p, s, t⟩ := g
    obtain ⟨x, y, ⟨⟩⟩ := i
    obtain ⟨y₂, x₂, ⟨⟩⟩ := k
    obtain ⟨x', y', ⟨⟩⟩ := i'
    obtain ⟨y₂', x₂', ⟨⟩⟩ := k'
    obtain ⟨a, b, h₁, h₂⟩ := h
    obtain ⟨a', b', h₁', h₂'⟩ := h'
    have hx : x = x₂ := letterColour_injective U s
      ((List.cons.inj h₁).1.trans (List.cons.inj (List.cons.inj h₂).2).1.symm)
    have hy : y = y₂ := letterColour_injective U t
      ((List.cons.inj (List.cons.inj h₁).2).1.trans (List.cons.inj h₂).1.symm)
    have hx' : x' = x₂' := letterColour_injective U' s
      ((List.cons.inj h₁').1.trans (List.cons.inj (List.cons.inj h₂').2).1.symm)
    have hy' : y' = y₂' := letterColour_injective U' t
      ((List.cons.inj (List.cons.inj h₁').2).1.trans (List.cons.inj h₂').1.symm)
    subst hx hy hx' hy'
    have e := map_letterObj_lab_eq_of_map_X_eq ei
    have eA : (valuationObj U s).X x = (valuationObj U' s).X x' := (List.cons.inj e).1
    have eB : (valuationObj U t).X y = (valuationObj U' t).X y' :=
      (List.cons.inj (List.cons.inj e).2).1
    cases p
    · exact ((heq_of_eq (Mat_.crossing_inv_apply_self (valuationObj U s) (valuationObj U t)
        x y)).trans (crossing_inv_heq eA eB)).trans (heq_of_eq
          (Mat_.crossing_inv_apply_self (valuationObj U' s) (valuationObj U' t) x' y')).symm
    · exact ((heq_of_eq (Mat_.crossing_hom_apply_self (valuationObj U s) (valuationObj U t)
        x y)).trans (crossing_hom_heq eA eB)).trans (heq_of_eq
          (Mat_.crossing_hom_apply_self (valuationObj U' s) (valuationObj U' t) x' y')).symm
  | cup s =>
    cases s
    · obtain ⟨x, y, ⟨⟩⟩ := k
      obtain ⟨x', y', ⟨⟩⟩ := k'
      obtain ⟨a, -, h₂⟩ := h
      obtain ⟨a', -, h₂'⟩ := h'
      have hxy : x = y := (List.cons.inj h₂).1.trans (List.cons.inj (List.cons.inj h₂).2).1.symm
      have hxy' : x' = y' :=
        (List.cons.inj h₂').1.trans (List.cons.inj (List.cons.inj h₂').2).1.symm
      subst hxy hxy'
      have e : U.X x = U'.X x' := (List.cons.inj ek).1
      exact ((heq_of_eq (Mat_.gen_cup_false_apply_self θ U x)).trans
        (congr_arg_heq (fun A : C => (valuation θ A).gen (.cup false)) e)).trans
        (heq_of_eq (Mat_.gen_cup_false_apply_self θ U' x')).symm
    · obtain ⟨x, y, ⟨⟩⟩ := k
      obtain ⟨x', y', ⟨⟩⟩ := k'
      obtain ⟨a, -, h₂⟩ := h
      obtain ⟨a', -, h₂'⟩ := h'
      have hxy : x = y := (List.cons.inj h₂).1.trans (List.cons.inj (List.cons.inj h₂).2).1.symm
      have hxy' : x' = y' :=
        (List.cons.inj h₂').1.trans (List.cons.inj (List.cons.inj h₂').2).1.symm
      subst hxy hxy'
      have e : U.X x = U'.X x' := (List.cons.inj ek).1
      exact ((heq_of_eq (Mat_.gen_cup_true_apply_self θ U x)).trans
        (congr_arg_heq (fun A : C => (valuation θ A).gen (.cup true)) e)).trans
        (heq_of_eq (Mat_.gen_cup_true_apply_self θ U' x')).symm
  | cap s =>
    cases s
    · obtain ⟨x, y, ⟨⟩⟩ := i
      obtain ⟨x', y', ⟨⟩⟩ := i'
      obtain ⟨a, h₁, -⟩ := h
      obtain ⟨a', h₁', -⟩ := h'
      have hxy : x = y := (List.cons.inj h₁).1.trans (List.cons.inj (List.cons.inj h₁).2).1.symm
      have hxy' : x' = y' :=
        (List.cons.inj h₁').1.trans (List.cons.inj (List.cons.inj h₁').2).1.symm
      subst hxy hxy'
      have e : U.X x = U'.X x' := (List.cons.inj ei).1
      exact ((heq_of_eq (Mat_.gen_cap_false_apply_self θ U x)).trans
        (congr_arg_heq (fun A : C => (valuation θ A).gen (.cap false)) e)).trans
        (heq_of_eq (Mat_.gen_cap_false_apply_self θ U' x')).symm
    · obtain ⟨x, y, ⟨⟩⟩ := i
      obtain ⟨x', y', ⟨⟩⟩ := i'
      obtain ⟨a, h₁, -⟩ := h
      obtain ⟨a', h₁', -⟩ := h'
      have hxy : x = y := (List.cons.inj h₁).1.trans (List.cons.inj (List.cons.inj h₁).2).1.symm
      have hxy' : x' = y' :=
        (List.cons.inj h₁').1.trans (List.cons.inj (List.cons.inj h₁').2).1.symm
      subst hxy hxy'
      have e : U.X x = U'.X x' := (List.cons.inj ei).1
      exact ((heq_of_eq (Mat_.gen_cap_true_apply_self θ U x)).trans
        (congr_arg_heq (fun A : C => (valuation θ A).gen (.cap true)) e)).trans
        (heq_of_eq (Mat_.gen_cap_true_apply_self θ U' x')).symm

end TangleB.RibbonCat
