import Canon.Lemmas.Tangle.Coloured.Support

/-!
# The entries of the evaluation of a ribbon word in the additive envelope

Let `U` and `U'` be two finite families of objects of a ribbon category `C`, and evaluate the
presented ribbon category in the additive envelope `Mat_ C` at `U` and at `U'`. For a morphism
whose class of framed tangles has no closed components, the entry of its matrix at two choices
of members that the class admits as colours depends only on the objects of `C` of the chosen
members, and not on the families (`TangleB.RibbonCat.evalMat_apply_heq`): along a composite only
one intermediate choice contributes, since the colours of the strings on the middle line are
determined by those at the ends.
-/

universe v u w

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {L : Type w} (o : L → Mat_ C)

/-- A member of the tensor product of a concatenation of three words is joined from a member for
each of the three words. -/
theorem exists_eq_join_join (l a r : List L) (i : (listObj o (l ++ (a ++ r))).ι) :
    ∃ iL i₁ iR, i = join o l (a ++ r) (iL, join o a r (i₁, iR)) := by
  have h₁ := join_split o l (a ++ r) i
  have h₂ := join_split o a r (split o l (a ++ r) i).2
  refine ⟨(split o l (a ++ r) i).1, (split o a r (split o l (a ++ r) i).2).1,
    (split o a r (split o l (a ++ r) i).2).2, ?_⟩
  rw [Prod.mk.eta, h₂, Prod.mk.eta, h₁]

end CategoryTheory.Mat_

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  (G : FramedHom.Stacking)

section

variable (U : Mat_ C) [Nonempty U.ι]

omit [BraidedCategory C] in
/-- The class of a slab admits the colours of two joined choices of members exactly when the
passive members agree and the generator admits the colours in the middle. -/
theorem admits_slabClass_join_iff (s : Slab sig) {iL kL : (listObj (valuationObj U) s.left).ι}
    {i₁ : (listObj (valuationObj U) s.gen.dom).ι} {k₁ : (listObj (valuationObj U) s.gen.cod).ι}
    {iR kR : (listObj (valuationObj U) s.right).ι} :
    (G.slabClass s).Admits
        (memberColours U (s.left ++ (s.gen.dom ++ s.right))
          (Mat_.join (valuationObj U) s.left (s.gen.dom ++ s.right)
            (iL, Mat_.join (valuationObj U) s.gen.dom s.right (i₁, iR))))
        (memberColours U (s.left ++ (s.gen.cod ++ s.right))
          (Mat_.join (valuationObj U) s.left (s.gen.cod ++ s.right)
            (kL, Mat_.join (valuationObj U) s.gen.cod s.right (k₁, kR)))) ↔
      iL = kL ∧ iR = kR ∧
        GenAdmits s.gen (memberColours U s.gen.dom i₁) (memberColours U s.gen.cod k₁) := by
  rw [memberColours_join, memberColours_join, memberColours_join, memberColours_join,
    admits_slabClass_iff]
  constructor
  · rintro ⟨l, m, m', r, h₁, h₂, hl, hr, hg⟩
    obtain ⟨a₁, a₂⟩ := List.append_inj h₁ (by rw [length_memberColours, hl])
    obtain ⟨a₃, a₄⟩ := List.append_inj' a₂ (by rw [length_memberColours, hr])
    obtain ⟨b₁, b₂⟩ := List.append_inj h₂ (by rw [length_memberColours, hl])
    obtain ⟨b₃, b₄⟩ := List.append_inj' b₂ (by rw [length_memberColours, hr])
    refine ⟨memberColours_injective U _ (a₁.trans b₁.symm),
      memberColours_injective U _ (a₄.trans b₄.symm), ?_⟩
    rw [a₃, b₃]
    exact hg
  · rintro ⟨rfl, rfl, hg⟩
    exact ⟨_, _, _, _, rfl, rfl, length_memberColours U _ _, length_memberColours U _ _, hg⟩

end

variable {U U' : Mat_ C}

omit [BraidedCategory C] in
/-- Two joined choices of members, for two families, choose the same objects exactly when
their two parts do. -/
theorem map_memberColours_join_eq_iff (a r : List Bool)
    {p : (listObj (valuationObj U) a).ι × (listObj (valuationObj U) r).ι}
    {p' : (listObj (valuationObj U') a).ι × (listObj (valuationObj U') r).ι} :
    (memberColours U (a ++ r) (Mat_.join (valuationObj U) a r p)).map U.X =
        (memberColours U' (a ++ r) (Mat_.join (valuationObj U') a r p')).map U'.X ↔
      (memberColours U a p.1).map U.X = (memberColours U' a p'.1).map U'.X ∧
        (memberColours U r p.2).map U.X = (memberColours U' r p'.2).map U'.X := by
  rw [memberColours_join, memberColours_join, List.map_append, List.map_append]
  constructor
  · intro h
    exact List.append_inj h (by simp [length_memberColours])
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

variable [Nonempty U.ι] [Nonempty U'.ι]

/-- The entry of the matrix of a slab at two choices of members that the class of the slab
admits as colours depends only on the objects of the chosen members. -/
theorem slabMat_apply_heq (s : Slab sig) {i : (listObj (valuationObj U) s.src).ι}
    {k : (listObj (valuationObj U) s.tgt).ι} {i' : (listObj (valuationObj U') s.src).ι}
    {k' : (listObj (valuationObj U') s.tgt).ι}
    (h : (G.slabClass s).Admits (memberColours U s.src i) (memberColours U s.tgt k))
    (h' : (G.slabClass s).Admits (memberColours U' s.src i') (memberColours U' s.tgt k'))
    (ei : (memberColours U s.src i).map U.X = (memberColours U' s.src i').map U'.X)
    (ek : (memberColours U s.tgt k).map U.X = (memberColours U' s.tgt k').map U'.X) :
    HEq (slabMat θ U s i k) (slabMat θ U' s i' k') := by
  obtain ⟨iL, i₁, iR, rfl⟩ :=
    Mat_.exists_eq_join_join (valuationObj U) s.left s.gen.dom s.right i
  obtain ⟨kL, k₁, kR, rfl⟩ :=
    Mat_.exists_eq_join_join (valuationObj U) s.left s.gen.cod s.right k
  obtain ⟨iL', i₁', iR', rfl⟩ :=
    Mat_.exists_eq_join_join (valuationObj U') s.left s.gen.dom s.right i'
  obtain ⟨kL', k₁', kR', rfl⟩ :=
    Mat_.exists_eq_join_join (valuationObj U') s.left s.gen.cod s.right k'
  obtain ⟨rfl, rfl, hg⟩ := (admits_slabClass_join_iff G U s).1 h
  obtain ⟨rfl, rfl, hg'⟩ := (admits_slabClass_join_iff G U' s).1 h'
  obtain ⟨eL, ei₂⟩ := (map_memberColours_join_eq_iff s.left (s.gen.dom ++ s.right)).1 ei
  obtain ⟨e₁, eR⟩ := (map_memberColours_join_eq_iff s.gen.dom s.right).1 ei₂
  obtain ⟨-, ek₂⟩ := (map_memberColours_join_eq_iff s.left (s.gen.cod ++ s.right)).1 ek
  obtain ⟨e₁k, -⟩ := (map_memberColours_join_eq_iff s.gen.cod s.right).1 ek₂
  exact Mat_.slabMap_heq s.left (genMat θ U s.gen) (genMat θ U' s.gen) s.right
    (map_letterObj_lab_eq_of_map_X_eq eL) (map_letterObj_lab_eq_of_map_X_eq e₁)
    (map_letterObj_lab_eq_of_map_X_eq e₁k) (map_letterObj_lab_eq_of_map_X_eq eR)
    (genMat_apply_heq θ s.gen hg hg' e₁ e₁k)

/-- The matrix of a word with a first slab has one contributing intermediate choice at two
choices of members that the classes of the slab and of the rest of the word join, when the class
of the word has no closed components. -/
theorem wordMat_cons_apply (U : Mat_ C) [Nonempty U.ι] (s : Slab sig) (W : List (Slab sig))
    {w : List Bool} (hW : IsPath s.src (s :: W) w)
    (hc : (G.comp (G.slabClass s) (G.wordClass W hW.2)).NoCircles)
    {i : (listObj (valuationObj U) s.src).ι} {k : (listObj (valuationObj U) w).ι}
    {j : (listObj (valuationObj U) s.tgt).ι}
    (h₁ : (G.slabClass s).Admits (memberColours U s.src i) (memberColours U s.tgt j))
    (h₂ : (G.wordClass W hW.2).Admits (memberColours U s.tgt j) (memberColours U w k)) :
    wordMat θ U (s :: W) hW i k = slabMat θ U s i j ≫ wordMat θ U W hW.2 j k := by
  rw [wordMat_cons]
  refine Mat_.comp_apply_eq_of_forall_ne _ _ _ _ j fun j₂ hj₂ => ?_
  by_contra hne
  have n₁ : slabMat θ U s i j₂ ≠ 0 := fun e => hne (by rw [e, Limits.zero_comp])
  have n₂ : wordMat θ U W hW.2 j₂ k ≠ 0 := fun e => hne (by rw [e, Limits.comp_zero])
  exact hj₂ (memberColours_injective U s.tgt (G.admits_comp_mid_unique hc
    (slabMat_apply_ne_zero θ G U s n₁) (wordMat_apply_ne_zero θ G U W hW.2 n₂) h₁ h₂))

/-- The entry of the matrix of a word at two choices of members that the class of the word
admits as colours depends only on the objects of the chosen members, when the class of the word
has no closed components. -/
theorem wordMat_apply_heq (W : List (Slab sig)) {v w : List Bool} (hW : IsPath v W w)
    (hc : (G.wordClass W hW).NoCircles) {i : (listObj (valuationObj U) v).ι}
    {k : (listObj (valuationObj U) w).ι} {i' : (listObj (valuationObj U') v).ι}
    {k' : (listObj (valuationObj U') w).ι}
    (h : (G.wordClass W hW).Admits (memberColours U v i) (memberColours U w k))
    (h' : (G.wordClass W hW).Admits (memberColours U' v i') (memberColours U' w k'))
    (ei : (memberColours U v i).map U.X = (memberColours U' v i').map U'.X)
    (ek : (memberColours U w k).map U.X = (memberColours U' w k').map U'.X) :
    HEq (wordMat θ U W hW i k) (wordMat θ U' W hW i' k') := by
  induction W generalizing v with
  | nil =>
    have hv : v = w := hW
    subst hv
    rw [wordMat_nil, wordMat_nil]
    have hik : i = k := memberColours_injective U v ((FramedHom.admits_strands_iff v).1 h).1
    have hik' : i' = k' :=
      memberColours_injective U' v ((FramedHom.admits_strands_iff v).1 h').1
    subst hik hik'
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    exact congr_arg_heq (fun A : C => 𝟙 A) (listObj_X_eq_of_map_X_eq ei)
  | cons s W ih =>
    have hv : v = s.src := hW.1
    subst hv
    have hc' : (G.comp (G.slabClass s) (G.wordClass W hW.2)).NoCircles := hc
    obtain ⟨hc₁, hc₂⟩ := G.noCircles_comp hc'
    obtain ⟨β, hβ₁, hβ₂⟩ := (G.admits_comp_iff (G.slabClass s) (G.wordClass W hW.2)).1 h
    obtain ⟨β', hβ₁', hβ₂'⟩ := (G.admits_comp_iff (G.slabClass s) (G.wordClass W hW.2)).1 h'
    obtain ⟨j, rfl⟩ := exists_memberColours_eq U (w := s.tgt) hβ₁.length_eq.2
    obtain ⟨j', rfl⟩ := exists_memberColours_eq U' (w := s.tgt) hβ₁'.length_eq.2
    have ej : (memberColours U s.tgt j).map U.X = (memberColours U' s.tgt j').map U'.X := by
      have a₁ := hβ₁.map U.X
      have a₂ := hβ₂.map U.X
      have a₁' := hβ₁'.map U'.X
      have a₂' := hβ₂'.map U'.X
      rw [← ei] at a₁'
      rw [← ek] at a₂'
      exact G.admits_comp_mid_unique hc' a₁ a₂ a₁' a₂'
    rw [wordMat_cons_apply θ G U s W hW hc' hβ₁ hβ₂,
      wordMat_cons_apply θ G U' s W hW hc' hβ₁' hβ₂']
    exact heq_comp (listObj_X_eq_of_map_X_eq ei) (listObj_X_eq_of_map_X_eq ej)
      (listObj_X_eq_of_map_X_eq ek) (slabMat_apply_heq θ G s hβ₁ hβ₁' ei ej)
      (ih hW.2 hc₂ hβ₂ hβ₂' ej)

variable {θ} (hθ : TensorCat.IsRibbon θ)

/-- The entry of the matrix of a morphism of the presented ribbon category, at two choices of
members that the class of framed tangles of the morphism admits as colours, depends only on the
objects of the chosen members and not on the family, when the class has no closed components. -/
theorem evalMat_apply_heq {v w : List Bool} (m : ofList v ⟶ ofList w)
    (hc : (G.real m).NoCircles) {i : (listObj (valuationObj U) v).ι}
    {k : (listObj (valuationObj U) w).ι} {i' : (listObj (valuationObj U') v).ι}
    {k' : (listObj (valuationObj U') w).ι}
    (h : (G.real m).Admits (memberColours U v i) (memberColours U w k))
    (h' : (G.real m).Admits (memberColours U' v i') (memberColours U' w k'))
    (ei : (memberColours U v i).map U.X = (memberColours U' v i').map U'.X)
    (ek : (memberColours U w k).map U.X = (memberColours U' w k').map U'.X) :
    HEq (evalMat hθ U m i k) (evalMat hθ U' m i' k') := by
  obtain ⟨W, hW, rfl⟩ := exists_eq_ofWord m
  rw [G.real_ofWord] at hc h h'
  exact wordMat_apply_heq θ G W hW hc h h' ei ek

/-- The matrix of a composite has one contributing intermediate choice at two choices of members
that the classes of the two factors join, when the composite class has no closed components. -/
theorem evalMat_comp_apply (U : Mat_ C) [Nonempty U.ι] {u v w : List Bool}
    (m₁ : ofList u ⟶ ofList v) (m₂ : ofList v ⟶ ofList w)
    (hc : (G.comp (G.real m₁) (G.real m₂)).NoCircles) {i : (listObj (valuationObj U) u).ι}
    {j : (listObj (valuationObj U) v).ι} {k : (listObj (valuationObj U) w).ι}
    (h₁ : (G.real m₁).Admits (memberColours U u i) (memberColours U v j))
    (h₂ : (G.real m₂).Admits (memberColours U v j) (memberColours U w k)) :
    evalMat hθ U (m₁ ≫ m₂) i k = evalMat hθ U m₁ i j ≫ evalMat hθ U m₂ j k := by
  rw [evalMat_comp]
  refine Mat_.comp_apply_eq_of_forall_ne _ _ _ _ j fun j₂ hj₂ => ?_
  by_contra hne
  have n₁ : evalMat hθ U m₁ i j₂ ≠ 0 := fun e => hne (by rw [e, Limits.zero_comp])
  have n₂ : evalMat hθ U m₂ j₂ k ≠ 0 := fun e => hne (by rw [e, Limits.comp_zero])
  exact hj₂ (memberColours_injective U v (G.admits_comp_mid_unique hc
    (evalMat_apply_ne_zero G U hθ m₁ n₁) (evalMat_apply_ne_zero G U hθ m₂ n₂) h₁ h₂))

end TangleB.RibbonCat
