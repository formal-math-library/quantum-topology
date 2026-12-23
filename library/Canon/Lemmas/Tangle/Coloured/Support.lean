import Canon.Lemmas.Tangle.Coloured.Generators

/-!
# The support of the evaluation of a ribbon word in the additive envelope

Let `U` be a finite family of objects of a ribbon category `C`, an object of the additive
envelope `Mat_ C`, and evaluate the presented ribbon category in `Mat_ C` at `U`. The value of a
morphism is a matrix of morphisms of `C` whose rows and columns are the choices of members of `U`
for the letters of the source and of the target. A nonzero entry of this matrix joins two
choices which the class of framed tangles of the morphism admits as colours
(`TangleB.RibbonCat.evalMat_apply_ne_zero`): the entry can only be nonzero when the strings of
the tangle can be coloured by members of `U` with the chosen members at the end points.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Every morphism of the presented ribbon category is the morphism of a word of slabs. -/
theorem exists_eq_ofWord {v w : List Bool} (f : ofList v ⟶ ofList w) :
    ∃ (W : List (Slab sig)) (h : IsPath (S := sig) v W w), f = ofWord W h := by
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  induction f using Autonomous.WordCat.hom_induction with | _ a =>
  exact ⟨a.slabs, a.isPath, rfl⟩

variable (θ) (G : FramedHom.Stacking) (U : Mat_ C) [Nonempty U.ι]

/-- A nonzero entry of the matrix of a slab joins two choices of members that the class of the
slab admits as colours. -/
theorem slabMat_apply_ne_zero (s : Slab sig) {i : (listObj (valuationObj U) s.src).ι}
    {k : (listObj (valuationObj U) s.tgt).ι} (h : slabMat θ U s i k ≠ 0) :
    (G.slabClass s).Admits (memberColours U s.src i) (memberColours U s.tgt k) := by
  have h' : slabMap (valuationObj U) s.left (genMat θ U s.gen) s.right i k ≠ 0 := h
  obtain ⟨iL, i₁, k₁, iR, rfl, rfl, hg⟩ := Mat_.slabMap_apply_ne_zero (valuationObj U) s.left
    (genMat θ U s.gen) s.right h'
  rw [admits_slabClass_iff]
  exact ⟨memberColours U s.left iL, memberColours U _ i₁, memberColours U _ k₁,
    memberColours U s.right iR,
    (memberColours_join U s.left (s.gen.dom ++ s.right) (iL, _)).trans
      (congrArg (memberColours U s.left iL ++ ·) (memberColours_join U s.gen.dom s.right (i₁, iR))),
    (memberColours_join U s.left (s.gen.cod ++ s.right) (iL, _)).trans
      (congrArg (memberColours U s.left iL ++ ·) (memberColours_join U s.gen.cod s.right (k₁, iR))),
    length_memberColours U _ _, length_memberColours U _ _,
    genAdmits_of_genMat_apply_ne_zero θ U s.gen hg⟩

/-- A nonzero entry of the matrix of a word of slabs joins two choices of members that the class
of the word admits as colours. -/
theorem wordMat_apply_ne_zero (W : List (Slab sig)) {v w : List Bool} (hW : IsPath v W w)
    {i : (listObj (valuationObj U) v).ι} {k : (listObj (valuationObj U) w).ι}
    (h : wordMat θ U W hW i k ≠ 0) :
    (G.wordClass W hW).Admits (memberColours U v i) (memberColours U w k) := by
  induction W generalizing v with
  | nil =>
    have hv : v = w := hW
    subst hv
    rw [wordMat_nil] at h
    have hik : i = k := by
      by_contra hne
      exact h (Mat_.id_apply_of_ne _ i k hne)
    subst hik
    exact (FramedHom.admits_strands_iff v).2 ⟨rfl, length_memberColours U v i⟩
  | cons s W ih =>
    have hv : v = s.src := hW.1
    subst hv
    rw [wordMat_cons, Mat_.comp_apply] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ : slabMat θ U s i j ≠ 0 := fun e' => hj (by rw [e', Limits.zero_comp])
    have h₂ : wordMat θ U W hW.2 j k ≠ 0 := fun e' => hj (by rw [e', Limits.comp_zero])
    exact (G.admits_comp_iff _ _).2 ⟨_, slabMat_apply_ne_zero θ G U s h₁, ih hW.2 h₂⟩

variable {θ} (hθ : TensorCat.IsRibbon θ)

/-- A nonzero entry of the matrix of a morphism of the presented ribbon category joins two
choices of members that the class of framed tangles of the morphism admits as colours. -/
theorem evalMat_apply_ne_zero {v w : List Bool} (m : ofList v ⟶ ofList w)
    {i : (listObj (valuationObj U) v).ι} {k : (listObj (valuationObj U) w).ι}
    (h : evalMat hθ U m i k ≠ 0) :
    (G.real m).Admits (memberColours U v i) (memberColours U w k) := by
  obtain ⟨W, hW, rfl⟩ := exists_eq_ofWord m
  rw [G.real_ofWord]
  exact wordMat_apply_ne_zero θ G U W hW h

end TangleB.RibbonCat
