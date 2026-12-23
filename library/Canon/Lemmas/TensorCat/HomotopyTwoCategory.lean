/-
The 2-category of finite tensor categories, finite bimodule categories and isomorphism classes of
bimodule functors.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.StatementNotions.HomotopyOneCategory

/-!
# The 2-category of finite tensor categories

The finite tensor categories over a field, the finite bimodule categories between them and the
isomorphism classes of the bimodule functors form a bicategory.  Composites are relative tensor
products.

## Main definitions

* `TensorCat.HomotopyTwoCategory k`: this bicategory.
* `TensorCat.HomotopyTwoCategory.induced c c' φ ψ`: the class that two classes induce on composites.

## Main results

* `TensorCat.HomotopyTwoCategory.nonempty_composite_iff`: the composites of two bimodule categories
  are those of the bicategory.
* `TensorCat.HomotopyTwoCategory.nonempty_adjunction_iff`: so are their adjunctions.
-/

noncomputable section

universe u

open CategoryTheory

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

namespace TensorCat

/-- The finite tensor categories over `k` as the objects of a 2-category, whose morphisms are the
finite bimodule categories and whose 2-morphisms are the isomorphism classes of bimodule functors.

See more: dsps-dualizable-tensor-categories p.21 -/
structure HomotopyTwoCategory (k : Type u) [Field k] where
  /-- The finite tensor category. -/
  as : FinTensorCat.{u, u, u + 1} k

namespace HomotopyTwoCategory

open FinBimodCat

variable {k : Type u} [Field k] {A B C D : FinTensorCat.{u, u, u + 1} k}

section Induced

variable {M M' M'' : FinBimodCat k A B} {N N' N'' : FinBimodCat k B C}
  {P P' P'' : FinBimodCat k A C}

/-- Every class is the class of a bimodule functor. -/
theorem exists_homMk (φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩) :
    ∃ F : M ⟶ M', homMk F = φ :=
  Quotient.exists_rep φ

/-- Two bimodule functors induce one between composites. -/
theorem exists_isInduced (c : Composite M N P) (c' : Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') : ∃ H : P ⟶ P', c.IsInduced c' F G H :=
  c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
    c.isBimoduleBalanced c'.isBimoduleBalanced (fun a => P.leftAction_bilinear.1 a)
    (fun γ => P.rightAction_bilinear.1 γ) (fun a => P'.leftAction_bilinear.1 a)
    (fun γ => P'.rightAction_bilinear.1 γ) F G

/-- The class that two classes of bimodule functors induce on composites. -/
def induced (c : Composite M N P) (c' : Composite M' N' P')
    (φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N'⟩) :
    (⟨P⟩ : HomotopyOneCategory (FinBimodCat k A C)) ⟶ ⟨P'⟩ :=
  Quotient.map₂ (sa := isIsomorphicSetoid (M ⟶ M')) (sb := isIsomorphicSetoid (N ⟶ N'))
    (sc := isIsomorphicSetoid (P ⟶ P')) (fun F G => (exists_isInduced c c' F G).choose)
    (fun F F' ⟨α⟩ G G' ⟨β⟩ => (exists_isInduced c c' F G).choose_spec.iso_of_iso
      (exists_isInduced c c' F' G').choose_spec α β) φ ψ

/-- The class of an induced functor is induced. -/
theorem induced_homMk {c : Composite M N P} {c' : Composite M' N' P'} {F : M ⟶ M'} {G : N ⟶ N'}
    {H : P ⟶ P'} (h : c.IsInduced c' F G H) : induced c c' (homMk F) (homMk G) = homMk H :=
  homMk_eq_iff.2 ((exists_isInduced c c' F G).choose_spec.iso_of_iso h (Iso.refl F) (Iso.refl G))

/-- The identities induce the identity. -/
theorem induced_id (c : Composite M N P) : induced c c (𝟙 _) (𝟙 _) = 𝟙 _ :=
  induced_homMk (isInducedFunctor_id c.functor)

/-- Induced classes compose. -/
@[reassoc]
theorem induced_comp (c : Composite M N P) (c' : Composite M' N' P') (c'' : Composite M'' N'' P'')
    (φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N'⟩)
    (φ' : (⟨M'⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M''⟩)
    (ψ' : (⟨N'⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N''⟩) :
    induced c c' φ ψ ≫ induced c' c'' φ' ψ' = induced c c'' (φ ≫ φ') (ψ ≫ ψ') := by
  obtain ⟨F, rfl⟩ := exists_homMk φ
  obtain ⟨G, rfl⟩ := exists_homMk ψ
  obtain ⟨F', rfl⟩ := exists_homMk φ'
  obtain ⟨G', rfl⟩ := exists_homMk ψ'
  obtain ⟨H, hH⟩ := exists_isInduced c c' F G
  obtain ⟨K, hK⟩ := exists_isInduced c' c'' F' G'
  rw [induced_homMk hH, induced_homMk hK]
  exact (induced_homMk (IsInducedFunctor.comp hH hK)).symm

/-- A composite of induced classes, in other words. -/
theorem induced_comp_eq {c : Composite M N P} {c' : Composite M' N' P'}
    {c'' : Composite M'' N'' P''}
    {φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩}
    {ψ : (⟨N⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N'⟩}
    {φ' : (⟨M'⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M''⟩}
    {ψ' : (⟨N'⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N''⟩}
    {χ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M''⟩}
    {ω : (⟨N⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N''⟩} (h : φ ≫ φ' = χ)
    (h' : ψ ≫ ψ' = ω) : induced c c' φ ψ ≫ induced c' c'' φ' ψ' = induced c c'' χ ω := by
  rw [induced_comp, h, h']

/-- Two composites of the same pair are isomorphic. -/
@[simps]
def comparison (c : Composite M N P) (c' : Composite M N P') :
    (⟨P⟩ : HomotopyOneCategory (FinBimodCat k A C)) ≅ ⟨P'⟩ where
  hom := induced c c' (𝟙 _) (𝟙 _)
  inv := induced c' c (𝟙 _) (𝟙 _)
  hom_inv_id := by rw [induced_comp, Category.comp_id, Category.comp_id, induced_id]
  inv_hom_id := by rw [induced_comp, Category.comp_id, Category.comp_id, induced_id]

variable {K K' : FinBimodCat k C D} {Q Q' : FinBimodCat k B D} {X X' Y Y' : FinBimodCat k A D}

/-- The associativity equivalence is natural, on classes of bimodule functors. -/
theorem induced_comp_associator {cP : Composite M N P} {cX : Composite P K X}
    {cQ : Composite N K Q} {cY : Composite M Q Y} {cP' : Composite M' N' P'}
    {cX' : Composite P' K' X'} {cQ' : Composite N' K' Q'} {cY' : Composite M' Q' Y'}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} (ha : Composite.IsAssociator cP cX cQ cY a)
    (ha' : Composite.IsAssociator cP' cX' cQ' cY' a')
    (φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N'⟩)
    (χ : (⟨K⟩ : HomotopyOneCategory (FinBimodCat k C D)) ⟶ ⟨K'⟩) :
    induced cX cX' (induced cP cP' φ ψ) χ ≫ homMk a' =
      homMk a ≫ induced cY cY' φ (induced cQ cQ' ψ χ) := by
  obtain ⟨F, rfl⟩ := exists_homMk φ
  obtain ⟨G, rfl⟩ := exists_homMk ψ
  obtain ⟨H, rfl⟩ := exists_homMk χ
  obtain ⟨FG, hFG⟩ := exists_isInduced cP cP' F G
  obtain ⟨h, hh⟩ := exists_isInduced cX cX' FG H
  obtain ⟨GH, hGH⟩ := exists_isInduced cQ cQ' G H
  obtain ⟨v, hv⟩ := exists_isInduced cY cY' F GH
  rw [induced_homMk hFG, induced_homMk hh, induced_homMk hGH, induced_homMk hv]
  exact homMk_eq_iff.2 (ha.nonempty_iso_comp ha' hFG hh hGH hv)

/-- The left unit law is natural. -/
theorem induced_leftUnit (φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩) :
    induced (Composite.leftUnit M) (Composite.leftUnit M') (𝟙 _) φ = φ := by
  obtain ⟨F, rfl⟩ := exists_homMk φ
  exact induced_homMk (isInducedFunctor_ofLeftAction M.leftAction_bilinear M'.leftAction_bilinear F)

/-- The right unit law is natural. -/
theorem induced_rightUnit (φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩) :
    induced (Composite.rightUnit M) (Composite.rightUnit M') φ (𝟙 _) = φ := by
  obtain ⟨F, rfl⟩ := exists_homMk φ
  exact induced_homMk (isInducedFunctor_ofRightAction M.rightAction_bilinear
    M'.rightAction_bilinear F)

end Induced

/-! ### The bicategory -/

/-- The chosen composite of two bimodule categories. -/
def prodCat (M : FinBimodCat k A B) (N : FinBimodCat k B C) : FinBimodCat k A C :=
  (exists_composite M N).choose

/-- The chosen presentation of the composite. -/
def prod (M : FinBimodCat k A B) (N : FinBimodCat k B C) : Composite M N (prodCat M N) :=
  (exists_composite M N).choose_spec.some

/-- The associativity equivalence of the chosen composites is an isomorphism. -/
theorem exists_associator (M : FinBimodCat k A B) (N : FinBimodCat k B C) (P : FinBimodCat k C D) :
    ∃ (i : (⟨prodCat (prodCat M N) P⟩ : HomotopyOneCategory (FinBimodCat k A D)) ≅
        ⟨prodCat M (prodCat N P)⟩) (a : prodCat (prodCat M N) P ⟶ prodCat M (prodCat N P)),
      Composite.IsAssociator (prod M N) (prod (prodCat M N) P) (prod N P) (prod M (prodCat N P)) a ∧
        i.hom = homMk a := by
  obtain ⟨a, a', ha, h, h'⟩ := Composite.exists_isAssociator (prod M N) (prod (prodCat M N) P)
    (prod N P) (prod M (prodCat N P))
  exact ⟨⟨homMk a, homMk a', homMk_eq_iff.2 h, homMk_eq_iff.2 h'⟩, a, ha, rfl⟩

/-- The associativity equivalence of the chosen composites. -/
def associator (M : FinBimodCat k A B) (N : FinBimodCat k B C) (P : FinBimodCat k C D) :
    (⟨prodCat (prodCat M N) P⟩ : HomotopyOneCategory (FinBimodCat k A D)) ≅
      ⟨prodCat M (prodCat N P)⟩ :=
  (exists_associator M N P).choose

/-- The associator is the class of the associativity equivalence. -/
theorem exists_associator_hom (M : FinBimodCat k A B) (N : FinBimodCat k B C)
    (P : FinBimodCat k C D) : ∃ a : prodCat (prodCat M N) P ⟶ prodCat M (prodCat N P),
      Composite.IsAssociator (prod M N) (prod (prodCat M N) P) (prod N P) (prod M (prodCat N P)) a ∧
        (associator M N P).hom = homMk a :=
  (exists_associator M N P).choose_spec

/-- The associativity equivalence is natural. -/
theorem associator_naturality {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C}
    {P P' : FinBimodCat k C D} (φ : (⟨M⟩ : HomotopyOneCategory (FinBimodCat k A B)) ⟶ ⟨M'⟩)
    (ψ : (⟨N⟩ : HomotopyOneCategory (FinBimodCat k B C)) ⟶ ⟨N'⟩)
    (χ : (⟨P⟩ : HomotopyOneCategory (FinBimodCat k C D)) ⟶ ⟨P'⟩) :
    induced (prod (prodCat M N) P) (prod (prodCat M' N') P')
        (induced (prod M N) (prod M' N') φ ψ) χ ≫ (associator M' N' P').hom =
      (associator M N P).hom ≫ induced (prod M (prodCat N P)) (prod M' (prodCat N' P')) φ
        (induced (prod N P) (prod N' P') ψ χ) := by
  obtain ⟨a, ha, h⟩ := exists_associator_hom M N P
  obtain ⟨a', ha', h'⟩ := exists_associator_hom M' N' P'
  rw [h, h']
  exact induced_comp_associator ha ha' φ ψ χ

/-- The morphisms are the finite bimodule categories, with a chosen composite. -/
instance : CategoryStruct (HomotopyTwoCategory k) where
  Hom A B := HomotopyOneCategory (FinBimodCat k A.as B.as)
  id A := ⟨regular A.as⟩
  comp M N := ⟨prodCat M.as N.as⟩

/-- The 2-morphisms are the isomorphism classes of bimodule functors. -/
instance (A B : HomotopyTwoCategory k) : Category (A ⟶ B) :=
  inferInstanceAs (Category (HomotopyOneCategory (FinBimodCat k A.as B.as)))

/-- **The 2-category of finite tensor categories**, finite bimodule categories and isomorphism
classes of bimodule functors. -/
instance : Bicategory (HomotopyTwoCategory k) where
  whiskerLeft M _ _ ψ := induced (prod _ _) (prod _ _) (𝟙 M) ψ
  whiskerRight φ N := induced (prod _ _) (prod _ _) φ (𝟙 N)
  associator M N P := associator M.as N.as P.as
  leftUnitor M := comparison (prod (regular _) M.as) (Composite.leftUnit M.as)
  rightUnitor M := comparison (prod M.as (regular _)) (Composite.rightUnit M.as)
  whiskerLeft_id _ _ := induced_id _
  whiskerLeft_comp _ _ _ _ _ _ := (induced_comp_eq (Category.comp_id _) rfl).symm
  id_whiskerLeft {_ _ M M'} ψ := by
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (induced_leftUnit ψ) rfl))
    exact ((congrArg₂ (· ≫ ·) rfl (induced_comp_eq (Category.comp_id _)
      (Category.comp_id _))).trans (induced_comp_eq (Category.comp_id _) (Category.id_comp _))).symm
  comp_whiskerLeft M N P P' ψ := by
    refine ((Iso.eq_comp_inv (associator M.as N.as P'.as)).2 ?_).trans (Category.assoc _ _ _)
    exact (congrArg (· ≫ _) (congrArg (induced _ _ · ψ) (induced_id _))).symm.trans
      (associator_naturality (𝟙 M) (𝟙 N) ψ)
  id_whiskerRight _ _ := induced_id _
  comp_whiskerRight _ _ _ := (induced_comp_eq rfl (Category.comp_id _)).symm
  whiskerRight_id φ := by
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (induced_rightUnit φ) rfl))
    exact ((congrArg₂ (· ≫ ·) rfl (induced_comp_eq (Category.comp_id _)
      (Category.comp_id _))).trans (induced_comp_eq (Category.id_comp _) (Category.comp_id _))).symm
  whiskerRight_comp {_ _ _ _ M M'} φ N P := by
    refine (Iso.eq_inv_comp (associator M.as N.as P.as)).2 ?_
    exact (congrArg (_ ≫ ·) (congrArg (induced _ _ φ) (induced_id _))).symm.trans
      (associator_naturality φ (𝟙 N) (𝟙 P)).symm
  whisker_assoc M N N' ψ P :=
    ((Iso.eq_comp_inv (associator M.as N'.as P.as)).2
      (associator_naturality (𝟙 M) ψ (𝟙 P))).trans (Category.assoc _ _ _)
  whisker_exchange _ _ := (induced_comp_eq (Category.id_comp _) (Category.comp_id _)).trans
    (induced_comp_eq (Category.comp_id _) (Category.id_comp _)).symm
  pentagon W X Y Z := by
    obtain ⟨a₁, ha₁, h₁⟩ := exists_associator_hom W.as X.as Y.as
    obtain ⟨a₂, ha₂, h₂⟩ := exists_associator_hom W.as (prodCat X.as Y.as) Z.as
    obtain ⟨a₃, ha₃, h₃⟩ := exists_associator_hom X.as Y.as Z.as
    obtain ⟨a₄, ha₄, h₄⟩ := exists_associator_hom (prodCat W.as X.as) Y.as Z.as
    obtain ⟨a₅, ha₅, h₅⟩ := exists_associator_hom W.as X.as (prodCat Y.as Z.as)
    obtain ⟨l₁, hl₁⟩ := exists_isInduced (prod (prodCat (prodCat W.as X.as) Y.as) Z.as)
      (prod (prodCat W.as (prodCat X.as Y.as)) Z.as) a₁ (𝟙 Z.as)
    obtain ⟨l₃, hl₃⟩ := exists_isInduced (prod W.as (prodCat (prodCat X.as Y.as) Z.as))
      (prod W.as (prodCat X.as (prodCat Y.as Z.as))) (𝟙 W.as) a₃
    refine (congrArg₂ (· ≫ ·) ((congrArg (induced _ _ · _) h₁).trans (induced_homMk hl₁))
      (congrArg₂ (· ≫ ·) h₂ ((congrArg (induced _ _ _) h₃).trans (induced_homMk hl₃)))).trans
        (Eq.trans ?_ (congrArg₂ (· ≫ ·) h₄ h₅).symm)
    exact homMk_eq_iff.2 (Composite.IsAssociator.pentagon ha₄ ha₅ ha₁ hl₁ ha₂ ha₃ hl₃)
  triangle X Y := by
    obtain ⟨a, ha, hα⟩ := exists_associator_hom X.as (regular _) Y.as
    obtain ⟨l, hl⟩ := exists_isInduced (prod (regular _) Y.as) (Composite.leftUnit Y.as)
      (𝟙 (regular _)) (𝟙 Y.as)
    obtain ⟨r, hr⟩ := exists_isInduced (prod X.as (regular _)) (Composite.rightUnit X.as)
      (𝟙 X.as) (𝟙 (regular _))
    obtain ⟨h, hh⟩ := exists_isInduced (prod (prodCat X.as (regular _)) Y.as) (prod X.as Y.as) r
      (𝟙 Y.as)
    obtain ⟨h', hh'⟩ := exists_isInduced (prod X.as (prodCat (regular _) Y.as)) (prod X.as Y.as)
      (𝟙 X.as) l
    refine (congrArg₂ (· ≫ ·) hα ((congrArg (induced _ _ _) (induced_homMk hl)).trans
      (induced_homMk hh'))).trans (Eq.trans ?_
        ((congrArg (induced _ _ · _) (induced_homMk hr)).trans (induced_homMk hh)).symm)
    exact homMk_eq_iff.2 (Composite.IsAssociator.triangle ha hr hl hh hh')

/-- A bimodule category as a morphism of the 2-category. -/
def hom (M : FinBimodCat k A B) : (⟨A⟩ : HomotopyTwoCategory k) ⟶ ⟨B⟩ :=
  ⟨M⟩

/-- An isomorphism is the class of an equivalence of bimodule categories. -/
theorem exists_isEquivalence {M N : FinBimodCat k A B} (i : hom M ≅ hom N) :
    ∃ F : M ⟶ N, F.toFunctor.IsEquivalence := by
  obtain ⟨F, hF⟩ := exists_homMk i.hom
  obtain ⟨G, hG⟩ := exists_homMk i.inv
  obtain ⟨η⟩ := homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hF hG).trans i.hom_inv_id)
  obtain ⟨ε⟩ := homMk_eq_iff.1 ((congrArg₂ (· ≫ ·) hG hF).trans i.inv_hom_id)
  exact ⟨F, Functor.IsEquivalence.mk' G.toFunctor (toFunctorIso η).symm (toFunctorIso ε)⟩

/-- **Composites of bimodule categories** are the bimodule categories isomorphic to the composite in
the 2-category. -/
theorem nonempty_composite_iff {M : FinBimodCat k A B} {N : FinBimodCat k B C}
    {P : FinBimodCat k A C} : Nonempty (Composite M N P) ↔ Nonempty (hom M ≫ hom N ≅ hom P) :=
  ⟨fun ⟨c⟩ => ⟨comparison (prod M N) c⟩, fun ⟨i⟩ =>
    let ⟨F, hF⟩ := exists_isEquivalence i
    ⟨(prod M N).postcomp F hF⟩⟩

end HomotopyTwoCategory

end TensorCat

end
