import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorAssociator
import Canon.Lemmas.Links5.Proofs.SegalAssociator.Bracketings
import Canon.Lemmas.Links5.Proofs.SegalAssociator.LabelDiagram
import Canon.Lemmas.Published5.SegalCoherence

/-!
# The associativity isomorphism of 1-morphisms between labels

The tensor product of the 1-morphisms between the labels of a symmetric monoidal complete 2-fold
Segal space is that of its Segal bicategory, and so is its associativity isomorphism.  Only the
bracketing of the triples of 1-morphisms differs.

## Main results

* `Published5.tensor_splitObj`: the tensor products agree.
* `Published5.segalAssociator_eq`: the associativity isomorphisms agree.
-/

universe u

open CategoryTheory HigherCat HigherCat.SegalDiagram CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace Published5

section TensorIso

variable {m : SegalGamma} {H : Under m ⥤ Cat.{u, u}} (hH : GammaUnder.IsSegal H)
  {α β γ : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit α β γ)

/-- The functor of `a` on the value at the identity of `⟨m⟩`. -/
abbrev image (H : Under m ⥤ Cat.{u, u}) {k : ℕ} (a : @Quiver.Hom SegalGamma _ m k) :
    H.obj (.mk (𝟙 m)) ⥤ H.obj (.mk a) :=
  GammaUnder.map H (k := m) a (Category.id_comp a)

/-- The tensor product of two images of an object over `⟨m⟩` is its image under the sum. -/
abbrev imageIso : (image H α).prod' (image H β) ⋙ GammaUnder.tensor hH s ≅ image H γ :=
  GammaUnder.tensorIso hH (k := m) s s (Category.id_comp α) (Category.id_comp β)

/-- An isomorphism with the components of the one that compares the tensor product of two images
with the image of the sum. -/
def IsTensorIso {X : Type u} [Category.{u} X] (M : X ⥤ H.obj (.mk (𝟙 m))) {a : X ⥤ H.obj (.mk α)}
    {b : X ⥤ H.obj (.mk β)} {c : X ⥤ H.obj (.mk γ)}
    {S : ↥(H.obj (.mk α)) × ↥(H.obj (.mk β)) ⥤ H.obj (.mk γ)} (i : a.prod' b ⋙ S ≅ c) : Prop :=
  ∀ x, i.hom.app x ≍ (imageIso hH s).hom.app (M.obj x)

/-- The components of the comparison of a tensor product of images. -/
theorem tensorIso_heq {I : H.obj (.mk (𝟙 m)) ⥤ H.obj (.mk s.map)}
    (hI : I = image H s.map)
    {P : H.obj (.mk s.map) ⥤ ↥(H.obj (.mk α)) × ↥(H.obj (.mk β))} (hP : P = GammaUnder.pair H s)
    {f : H.obj (.mk s.map) ⥤ H.obj (.mk γ)} (hf : f = GammaUnder.map H gammaFold s.fold_eq)
    (i : P.IsEquivalence) (F : H.obj (.mk (𝟙 m))) :
    f.map (P.asEquivalence.unitIso.inv.app (I.obj F)) ≍ (imageIso hH s).hom.app F := by
  subst hI hP hf
  exact (GammaUnder.tensorIso_heq hH s s _ _ (Category.id_comp s.map) F).symm

/-- The associativity isomorphism from other names of its parts. -/
theorem associator_eq {H : @Under SegalGamma _ (3 : ℕ) ⥤ Cat.{u, u}} (hH : GammaUnder.IsSegal H)
    {X : Type u} [Category.{u} X] (M : X ⥤ H.obj (.mk (𝟙 _)))
    {a : X ⥤ H.obj (.mk (SegalGamma.segalMorphism 3 0))} (ha : M ⋙ image H _ = a)
    {b : X ⥤ H.obj (.mk (SegalGamma.segalMorphism 3 1))} (hb : M ⋙ image H _ = b)
    {c : X ⥤ H.obj (.mk (SegalGamma.segalMorphism 3 2))} (hc : M ⋙ image H _ = c)
    {ab : X ⥤ H.obj (.mk (SegalGamma.ofFun ![1, 1, 0]))} (hab : M ⋙ image H _ = ab)
    {bc : X ⥤ H.obj (.mk (SegalGamma.ofFun ![0, 1, 1]))} (hbc : M ⋙ image H _ = bc)
    {abc : X ⥤ H.obj (.mk (SegalGamma.ofFun ![1, 1, 1]))} (habc : M ⋙ image H _ = abc)
    {S U V W} (hS : S = GammaUnder.tensor hH split₁₂) (hU : U = GammaUnder.tensor hH split₁₂₃)
    (hV : V = GammaUnder.tensor hH split₂₃) (hW : W = GammaUnder.tensor hH split₁₂₃')
    {i : a.prod' b ⋙ S ≅ ab} (hi : IsTensorIso hH split₁₂ M i)
    {j : ab.prod' c ⋙ U ≅ abc} (hj : IsTensorIso hH split₁₂₃ M j)
    {k : b.prod' c ⋙ V ≅ bc} (hk : IsTensorIso hH split₂₃ M k)
    {l : a.prod' bc ⋙ W ≅ abc} (hl : IsTensorIso hH split₁₂₃' M l)
    (t : (a.prod' (b.prod' c)).IsEquivalence) :
    GammaUnder.associator hH split₁₂ split₁₂₃ split₂₃ split₁₂₃' =
      eqToIso (leftBracketing_eq hS hU) ≪≫ Functor.isoWhiskerLeft (prod.associator _ _ _)
        (((Functor.whiskeringLeft _ _ _).obj (a.prod' (b.prod' c))).preimageIso
          (X := ((𝟭 _).prod (CategoryTheory.Prod.fst _ _) ⋙ S).prod'
            (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙ U)
          (Y := (CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _ ⋙ V) ⋙ W)
          (Functor.isoWhiskerRight (NatIso.prodPair i (Iso.refl c)) U ≪≫ j ≪≫ l.symm ≪≫
            Functor.isoWhiskerRight (NatIso.prodPair (Iso.refl a) k.symm) W)) ≪≫
        eqToIso (rightBracketing_eq hV hW).symm :=
  (GammaUnder.associator_eq hH _ _ _ _ (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _)).trans
    (associator_bracketings M ha hb hc hab hbc habc hS hU hV hW hi hj hk hl
      (GammaUnder.isEquivalence_triple (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) hH) t)

end TensorIso

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The functor of a map of labels on 1-morphisms between objects with given images. -/
theorem labelHom_eq_homFunctor {k k' : SegalGamma} (g : k ⟶ k') {x y : LabelBicat hC k}
    {a b : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b) :
    labelHom hC g hx hy = homFunctor (labelMap hC g) hx hy := by
  subst hx hy
  rfl

variable {m : ℕ}

section Pairs

variable {α β γ : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit α β γ)

/-- The image over two labels is a pair of the two images over one label. -/
def splitObj (T : LabelBicat hC m) :
    TensorObj hC ((labelMap hC α).obj T) ((labelMap hC β).obj T) ((labelMap hC γ).obj T) where
  pair := (labelMap hC s.map).obj T
  fst_eq := (labelMap_obj_comp hC s.fst_eq T).symm
  snd_eq := (labelMap_obj_comp hC s.snd_eq T).symm
  fold_eq := (labelMap_obj_comp hC s.fold_eq T).symm

variable (T T' : LabelBicat hC m)

/-- The 1-morphisms between the images of two objects over `m` labels. -/
abbrev homs : @Under SegalGamma _ m ⥤ Cat.{u, u} :=
  homDiagram (P := labelDiagram hC) T T'

/-- The functors to the pairs of 1-morphisms agree. -/
theorem pairFun_splitObj :
    TensorObj.pairFun (splitObj hC s T) (splitObj hC s T') = GammaUnder.pair (homs hC T T') s :=
  congrArg₂ Functor.prod' (labelHom_eq_homFunctor hC _ _ _) (labelHom_eq_homFunctor hC _ _ _)

variable {T T'} (hH : GammaUnder.IsSegal (homs hC T T'))

/-- The tensor products of 1-morphisms agree. -/
theorem tensor_splitObj :
    TensorObj.tensor (splitObj hC s T) (splitObj hC s T') = GammaUnder.tensor hH s :=
  congrArg₂ (· ⋙ ·) (@inv_eq_inverse _ _ _ _ _ _ (TensorObj.isEquivalence_pairFun _ _)
    (GammaUnder.isEquivalence_pair hH s) (pairFun_splitObj hC s T T'))
    (labelHom_eq_homFunctor hC _ _ _)

/-- The functor of the identity followed by that of a map. -/
theorem mapFunctor_comp_labelHom {k : ℕ} (a : @Quiver.Hom SegalGamma _ m k) {y y' : LabelBicat hC k}
    (hx : (labelMap hC a).obj T = y) (hy : (labelMap hC a).obj T' = y') (hx' hy') :
    (labelMap hC (𝟙 _)).mapFunctor T T' ⋙ labelHom hC a hx' hy' = labelHom hC a hx hy := by
  have h : labelMap hC a = (labelMap hC (𝟙 _)).comp (labelMap hC a) :=
    (congrArg (labelMap hC) (Category.id_comp a).symm).trans (labelMap_comp hC (𝟙 _) a)
  rw [labelHom_eq_homFunctor, labelHom_eq_homFunctor]
  exact (homFunctor_comp _ _ h rfl rfl _ _ hx hy).symm

/-- The 1-morphisms as those between the images under the identity. -/
def idHom (T T' : LabelBicat hC m) : (T ⟶ T') ⥤ (homs hC T T').obj (.mk (𝟙 _)) :=
  (labelMap hC (𝟙 _)).mapFunctor T T'

/-- The images of the 1-morphisms under a map. -/
theorem idHom_comp_image {k : ℕ} {a a' : @Quiver.Hom SegalGamma _ m k} (h : a' = a)
    (hx : (labelMap hC a').obj T = (labelMap hC a).obj T)
    (hy : (labelMap hC a').obj T' = (labelMap hC a).obj T') :
    idHom hC T T' ⋙ image (homs hC T T') a = labelHom hC a' hx hy := by
  subst h
  have h (T : LabelBicat hC m) : (labelMap hC a').obj ((labelMap hC (𝟙 _)).obj T) =
    (labelMap hC a').obj T := (labelMap_obj_comp hC (Category.id_comp a') T).symm
  exact (congrArg (idHom hC T T' ⋙ ·) (labelHom_eq_homFunctor hC a' (h T) (h T')).symm).trans
    (mapFunctor_comp_labelHom hC a' hx hy (h T) (h T'))

/-- The unit at the image of a 1-morphism is a component of the comparison of tensor products. -/
theorem unit_labelHom_heq (hx hy) (F : (labelMap hC (𝟙 _)).obj T ⟶ (labelMap hC (𝟙 _)).obj T') :
    (labelHom hC gammaFold (splitObj hC s T).fold_eq (splitObj hC s T').fold_eq).map
        ((TensorObj.pairFun (splitObj hC s T) (splitObj hC s T')).asEquivalence.unitIso.inv.app
          ((labelHom hC s.map hx hy).obj F)) ≍ (imageIso hH s).hom.app F :=
  tensorIso_heq hH s (I := labelHom hC s.map hx hy) (labelHom_eq_homFunctor hC _ hx hy)
    (P := TensorObj.pairFun (splitObj hC s T) (splitObj hC s T')) (pairFun_splitObj hC s T T')
    (f := labelHom hC gammaFold (splitObj hC s T).fold_eq (splitObj hC s T').fold_eq)
    (labelHom_eq_homFunctor hC _ _ _) (TensorObj.isEquivalence_pairFun _ _) F

/-- The comparisons of the tensor product of images with the image of the sum agree. -/
theorem isTensorIso_labelIso {g : @Quiver.Hom SegalGamma _ m (2 : ℕ)} (hg : g = s.map)
    {g₀ g₁ h : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (h₀ : g₀ = α) (h₁ : g₁ = β) (h₂ : h = γ)
    (e₀ : g ≫ fstLabel = g₀) (e₁ : g ≫ sndLabel = g₁) (e : g ≫ gammaFold = h)
    (hx hy hx₀ hy₀ hx₁ hy₁ hxh hyh) :
    IsTensorIso hH s (idHom hC T T') (TensorObj.labelIso (splitObj hC s T) (splitObj hC s T')
      e₀ e₁ e hx hy hx₀ hy₀ hx₁ hy₁ hxh hyh) := by
  subst hg h₀ h₁ h₂
  have h (T : LabelBicat hC m) : (labelMap hC s.map).obj ((labelMap hC (𝟙 _)).obj T) =
    (splitObj hC s T).pair := (labelMap_obj_comp hC (Category.id_comp s.map) T).symm
  intro F
  refine HEq.trans (pairComparison_heq _ _ _ _ _ _) ?_
  refine HEq.trans ?_ (unit_labelHom_heq hC s hH (h T) (h T') ((idHom hC T T').obj F))
  rw [← mapFunctor_comp_labelHom hC s.map hx hy (h T) (h T')]
  rfl

end Pairs

section Triples

variable (T T' : LabelBicat hC threeLabel)

/-- An object over three labels with its components. -/
def tripleObj : TripleObj hC ((labelMap hC (SegalGamma.segalMorphism 3 0)).obj T)
    ((labelMap hC (SegalGamma.segalMorphism 3 1)).obj T)
    ((labelMap hC (SegalGamma.segalMorphism 3 2)).obj T) where
  triple := T
  head_eq := congrArg (fun g => (labelMap hC g).obj T) (SegalGamma.hom_ext (by decide +revert))
  mid_eq := congrArg (fun g => (labelMap hC g).obj T) (SegalGamma.hom_ext (by decide +revert))
  last_eq := congrArg (fun g => (labelMap hC g).obj T) (SegalGamma.hom_ext (by decide +revert))

/-- The images of an object over three labels are the pairs of its two bracketings. -/
theorem bracketing_tripleObj : (tripleObj hC T).Bracketing (splitObj hC split₁₂ T)
    (splitObj hC split₁₂₃ T) (splitObj hC split₂₃ T) (splitObj hC split₁₂₃' T) where
  left := congrArg (fun g => (labelMap hC g).obj T) (SegalGamma.hom_ext (by decide +revert))
  outerLeft := congrArg (fun g => (labelMap hC g).obj T) (SegalGamma.hom_ext (by decide +revert))
  right := congrArg (fun g => (labelMap hC g).obj T) (SegalGamma.hom_ext (by decide +revert))
  outerRight := congrArg (fun g => (labelMap hC g).obj T) (SegalGamma.hom_ext (by decide +revert))

variable {T T'} (hH : GammaUnder.IsSegal (homs hC T T'))

/-- The left-bracketed tensor products agree. -/
theorem leftTensor_eq : GammaUnder.leftTensor hH split₁₂ split₁₂₃ = prod.associator _ _ _ ⋙
    TripleObj.leftTensor (splitObj hC split₁₂ T) (splitObj hC split₁₂₃ T)
      (splitObj hC split₁₂ T') (splitObj hC split₁₂₃ T') :=
  leftBracketing_eq (tensor_splitObj hC _ hH) (tensor_splitObj hC _ hH)

/-- The right-bracketed tensor products agree. -/
theorem rightTensor_eq : GammaUnder.rightTensor hH split₂₃ split₁₂₃' = prod.associator _ _ _ ⋙
    TripleObj.rightTensor (splitObj hC split₂₃ T) (splitObj hC split₁₂₃' T)
      (splitObj hC split₂₃ T') (splitObj hC split₁₂₃' T') :=
  rightBracketing_eq (tensor_splitObj hC _ hH) (tensor_splitObj hC _ hH)

/-- The associativity isomorphisms of the 1-morphisms agree. -/
theorem associator_labelDiagram :
    GammaUnder.associator hH split₁₂ split₁₂₃ split₂₃ split₁₂₃' =
      eqToIso (leftTensor_eq hC hH) ≪≫ Functor.isoWhiskerLeft (prod.associator _ _ _)
        (TripleObj.assocIso (bracketing_tripleObj hC T) (bracketing_tripleObj hC T')) ≪≫
          eqToIso (rightTensor_eq hC hH).symm := by
  unfold TripleObj.assocIso
  refine associator_eq hH (idHom hC T T') ?_ ?_ ?_ ?_ ?_ ?_
    (tensor_splitObj hC _ hH) (tensor_splitObj hC _ hH) (tensor_splitObj hC _ hH)
    (tensor_splitObj hC _ hH) ?_ ?_ ?_ ?_ ?_
  · exact idHom_comp_image hC (SegalGamma.hom_ext (by decide +revert)) _ _
  · exact idHom_comp_image hC (SegalGamma.hom_ext (by decide +revert)) _ _
  · exact idHom_comp_image hC (SegalGamma.hom_ext (by decide +revert)) _ _
  · exact idHom_comp_image hC rfl _ _
  · exact idHom_comp_image hC rfl _ _
  · exact idHom_comp_image hC rfl _ _
  · exact isTensorIso_labelIso hC split₁₂ hH (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert)) rfl
      _ _ _ _ _ _ _ _ _ _ _
  · exact isTensorIso_labelIso hC split₁₂₃ hH (SegalGamma.hom_ext (by decide +revert))
      rfl (SegalGamma.hom_ext (by decide +revert)) rfl _ _ _ _ _ _ _ _ _ _ _
  · exact isTensorIso_labelIso hC split₂₃ hH (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert)) rfl
      _ _ _ _ _ _ _ _ _ _ _
  · exact isTensorIso_labelIso hC split₁₂₃' hH (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) rfl rfl _ _ _ _ _ _ _ _ _ _ _
  · exact (inferInstance :
      (TripleObj.tripleFun (tripleObj hC T) (tripleObj hC T')).IsEquivalence)

variable (T T')

/-- **Agreement.** The associativity isomorphism of the Segal bicategory is that of the tensor
product of 1-morphisms between labels, after rebracketing the triples. -/
theorem segalAssociator_eq :
    let hH := isSegal_homDiagram (isProduct_labelDiagram hC) (m := threeLabel) T T'
    segalAssociator (isProduct_labelDiagram hC) T T' split₁₂ split₁₂₃ split₂₃ split₁₂₃' =
      eqToIso (leftTensor_eq hC hH) ≪≫ Functor.isoWhiskerLeft (prod.associator _ _ _)
        (TripleObj.assocIso (bracketing_tripleObj hC T) (bracketing_tripleObj hC T')) ≪≫
          eqToIso (rightTensor_eq hC hH).symm :=
  associator_labelDiagram hC _

end Triples

end Published5
