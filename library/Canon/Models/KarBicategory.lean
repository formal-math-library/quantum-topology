import Canon.Models.CondensationAssoc
import Canon.Models.CondensationUnitors

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory CondBimod

variable {B : Type u} [Bicategory.{w, v} B] [HomSplitting B]

/-- The associator's underlying 2-morphism is `assocHom`, the formula of the triangle. -/
theorem compAssoc_hom_hom_eq_assocHom {P Q R S : KarObj B} (M : CondBimod P Q)
    (N : CondBimod Q R) (L : CondBimod R S) :
    (compAssoc M N L).hom.hom = assocHom M N L := by
  change assocLι M N L ≫ (compι M N ▷ L.X ≫ (α_ M.X N.X L.X).hom ≫ M.X ◁ compπ N L) ≫
    assocRπ M N L = _
  simp only [Category.assoc]
  rfl

/-- `Kar(𝓑)` is a bicategory: objects `KarObj 𝓑`, 1-cells condensation bimodules, 2-cells
bimodule maps, composition the chosen image of the relative idempotent. -/
noncomputable instance karBicategory : Bicategory (KarObj B) where
  Hom P Q := CondBimod P Q
  id P := regular P
  comp M N := CondBimod.comp M N
  homCategory _ _ := CondBimod.category
  whiskerLeft M _ _ g := compWhiskerLeft M g
  whiskerRight f N := compWhiskerRight f N
  associator M N L := compAssoc M N L
  leftUnitor M := compLeftUnitor M
  rightUnitor M := compRightUnitor M
  whiskerLeft_id M N := compWhiskerLeft_id M N
  whiskerLeft_comp M _ _ _ g g' := compWhiskerLeft_comp M g g'
  id_whiskerLeft f := CondBimod.id_whiskerLeft f
  comp_whiskerLeft M N _ _ h := compWhiskerLeft_comp_eq M N h
  id_whiskerRight M N := compWhiskerRight_id M N
  comp_whiskerRight f f' N := compWhiskerRight_comp f f' N
  whiskerRight_id f := CondBimod.whiskerRight_id f
  whiskerRight_comp f N L := compWhiskerRight_comp_eq f N L
  whisker_assoc M _ _ g L := compWhisker_assoc M g L
  whisker_exchange f g := compWhisker_exchange f g
  pentagon M N L T := compAssoc_pentagon M N L T
  triangle M N := triangle_of_hom_eq M N _ (compAssoc_hom_hom_eq_assocHom M (regular _) N)

section Unfold

variable {P Q R S : KarObj B}

/-- A 1-cell `P ⟶ Q` of `Kar(𝓑)` is a condensation bimodule `CondBimod P Q`. -/
@[simp]
theorem kar_hom (P Q : KarObj B) : (P ⟶ Q) = CondBimod P Q :=
  rfl

/-- The identity 1-cell of `P` in `Kar(𝓑)` is the regular bimodule `regular P`. -/
@[simp]
theorem kar_id (P : KarObj B) : 𝟙 P = regular P :=
  rfl

/-- The composite of 1-cells in `Kar(𝓑)` is `CondBimod.comp`. -/
@[simp]
theorem kar_comp (M : P ⟶ Q) (N : Q ⟶ R) : M ≫ N = CondBimod.comp M N :=
  rfl

/-- The vertical composite of 2-cells of `Kar(𝓑)` has the composite underlying 2-morphism. -/
@[simp]
theorem kar_comp_hom {M N K : P ⟶ Q} (f : M ⟶ N) (g : N ⟶ K) :
    Hom.hom (f ≫ g) = Hom.hom f ≫ Hom.hom g :=
  rfl

/-- The identity 2-cell of `Kar(𝓑)` has the identity underlying 2-morphism. -/
@[simp]
theorem kar_id_hom (M : P ⟶ Q) : Hom.hom (𝟙 M) = 𝟙 M.X :=
  rfl

/-- Left whiskering in `Kar(𝓑)` is `compWhiskerLeft`. -/
@[simp]
theorem kar_whiskerLeft (M : P ⟶ Q) {N N' : Q ⟶ R} (g : N ⟶ N') :
    M ◁ g = compWhiskerLeft M g :=
  rfl

/-- Right whiskering in `Kar(𝓑)` is `compWhiskerRight`. -/
@[simp]
theorem kar_whiskerRight {M M' : P ⟶ Q} (f : M ⟶ M') (N : Q ⟶ R) :
    f ▷ N = compWhiskerRight f N :=
  rfl

/-- The associator of `Kar(𝓑)` is `compAssoc`. -/
@[simp]
theorem kar_associator (M : P ⟶ Q) (N : Q ⟶ R) (L : R ⟶ S) : α_ M N L = compAssoc M N L :=
  rfl

/-- The left unitor of `Kar(𝓑)` is `compLeftUnitor`. -/
@[simp]
theorem kar_leftUnitor (M : P ⟶ Q) : λ_ M = compLeftUnitor M :=
  rfl

/-- The right unitor of `Kar(𝓑)` is `compRightUnitor`. -/
@[simp]
theorem kar_rightUnitor (M : P ⟶ Q) : ρ_ M = compRightUnitor M :=
  rfl

end Unfold

end KarCondensation
