import Canon.Lemmas.SatakeTheory.Convolution.UniversalOfComposites
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositeClassHoms
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSquare

/-!
# Universal pairings from the squares of universal families

The product of an object with the class of a family is the class of the image of the family along
a square.  So for lifted windows the bijections that give universal classes can be stated for
composites with such images, and their targets by families along the composites of two
multiplications.

## Main definitions

* `SatakeTheory.familyHoms`
* `SatakeTheory.productHomLeft`, `SatakeTheory.productHomRight`, `SatakeTheory.assocHom`
* `SatakeTheory.productHomFlip`

## Main results

* `SatakeTheory.nonempty_universal_of_squares`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake
  SatakePackage.LanglandsSatake LanglandsSatake.PullbackSystem
  LanglandsSatake.PullbackSystem.Classes

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M}

/-- The maps of graded classes of the even families in a set. -/
def familyHoms [∀ P, EnoughInjectives (M P)] {X Y : V} (f : Y ⟶ X) {W : M X} {A : M Y}
    (s : Set (∀ n, Ext ((Φ.pull f).obj W) A n)) : Set ((⟨X, W⟩ : Φ.Classes) ⟶ ⟨Y, A⟩) :=
  {p | ∃ x, ∃ hx : IsEven x, x ∈ s ∧ p = classHom f x hx}

variable [∀ P, EnoughInjectives (M P)] {E : ExternalSystem Φ} (N : AssociatorSystem E)

section Products

variable {P Q R U : V} (μ : P ⟶ U) {Z : M U} {K : M P} (ψ : ∀ n, Ext ((Φ.pull μ).obj Z) K n)
  (hψ : IsEven ψ)

variable (E) in
/-- The map of the product of an object on the left with a family. -/
def productHomLeft (A : M Q) :
    (⟨_, ((E.ext Q U).obj A).obj Z⟩ : Φ.Classes) ⟶ ⟨_, ((E.ext Q P).obj A).obj K⟩ :=
  classHom (E.tmap (𝟙 Q) μ)
    (gradedPre ((E.thetaRight μ A).app Z) (gradedMap ((E.ext Q P).obj A) ψ))
    (isEven_thetaRight_gradedMap E μ hψ A)

variable (E) in
/-- The map of the product of a family with an object on the right. -/
def productHomRight (C : M Q) :
    (⟨_, ((E.ext U Q).obj Z).obj C⟩ : Φ.Classes) ⟶ ⟨_, ((E.ext P Q).obj K).obj C⟩ :=
  classHom (E.tmap μ (𝟙 Q))
    (gradedPre ((E.thetaLeft μ C).app Z) (gradedMap ((E.ext P Q).flip.obj C) ψ))
    (isEven_thetaLeft_gradedMap E μ hψ C)

variable (E) in
/-- The map of the product of a family with an object on the right, spelled by the flipped
product. -/
def productHomFlip (C : M Q) :
    (⟨_, ((E.ext U Q).flip.obj C).obj Z⟩ : Φ.Classes) ⟶ ⟨_, ((E.ext P Q).flip.obj C).obj K⟩ :=
  productHomRight E μ ψ hψ C

omit [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] in
/-- A property of a product passes to the flipped spelling. -/
theorem prop_flip {C : M Q} {p : M ((E.tensor.obj P).obj Q) → Prop}
    (h : p (((E.ext P Q).obj K).obj C)) : p (((E.ext P Q).flip.obj C).obj K) :=
  h

/-- The two spellings of the product with an object on the right follow each other. -/
theorem bijOn_comp_productHomRight_of_flip {μ ψ hψ} {D : V} {C : M Q}
    (cod : ∀ {Y X : V} (f : Y ⟶ X) (_ : ℕ) (W : M X) (A : M Y),
      Set (∀ n, Ext ((Φ.pull f).obj W) A n))
    {f : (E.tensor.obj U).obj Q ⟶ D} {h : (E.tensor.obj P).obj Q ⟶ D} {δ δ' : ℕ} {W : M D}
    (hb : Set.BijOn (fun p => p ≫ productHomFlip E μ ψ hψ C)
      (familyHoms f (cod f δ W (((E.ext U Q).flip.obj C).obj Z)))
      (familyHoms h (cod h δ' W (((E.ext P Q).flip.obj C).obj K)))) :
    Set.BijOn (fun p => p ≫ productHomRight E μ ψ hψ C)
      (familyHoms f (cod f δ W (((E.ext U Q).obj Z).obj C)))
      (familyHoms h (cod h δ' W (((E.ext P Q).obj K).obj C))) :=
  hb

/-- The map of the associativity of a product of three objects. -/
def assocHom (A : M Q) (B : M P) (C : M R) :
    (⟨_, ((E.ext Q _).obj A).obj (((E.ext P R).obj B).obj C)⟩ : Φ.Classes) ⟶
      ⟨_, ((E.ext _ R).obj (((E.ext Q P).obj A).obj B)).obj C⟩ :=
  classHom (N.assocV Q P R) (gradedOf (N.assocM A B C)) (isEven_gradedOf _)

end Products

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → V}
  {L : ∀ a b, S a b ⥤ M (O a b)}
  {μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c}
  {K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n)}
  {hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T}
  {hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y}
  {hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y'}

include hpent hpre hpost in
/-- **Universal classes from the squares of universal families**, with families `K₃` along the
composites of two multiplications as targets. The given kinds `K` are also spelled `K'`. -/
theorem nonempty_universal_of_squares [∀ a b, HasZeroObject (S a b)]
    [∀ a b, HasZeroMorphisms (S a b)] [∀ a b, (L a b).PreservesZeroMorphisms]
    {K' : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
      Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
        (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n)}
    (hK : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), K Z X Y = K' Z X Y)
    (hS : ∀ a b, ¬a ≤ b → ∀ X : S a b, IsZero ((L a b).obj X))
    (hne : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), ∃ x, x ∈ K' Z X Y)
    (heven : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (Z : S a c) (X : S b c) (Y : S a b),
      ∀ x ∈ K' Z X Y, IsEven x)
    (huniv : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (X : S b c) (Y : S a b),
      ∃ T ψ, IsUniversalFamily L μ K X Y T ψ)
    (hμ : ∀ a b c d, N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    (K₃ : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
      Set (∀ n, Ext ((Φ.pull (E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)).obj ((L a d).obj Z))
        (((E.ext _ _).obj (((E.ext _ _).obj ((L c d).obj A)).obj ((L b c).obj B))).obj
          ((L a b).obj C)) n))
    (hwr : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
      (T : S b d) (ψ) (hψ : IsEven ψ), IsUniversalFamily L μ K A B T ψ → ∀ Z : S a d,
        Set.BijOn (fun q => q ≫ productHomRight E (μ b c d) ψ hψ ((L a b).obj C))
          (familyHoms (μ a b d) (K' Z T C)) (familyHoms _ (K₃ Z A B C)))
    (hwl : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
      (T : S a c) (ψ) (hψ : IsEven ψ), IsUniversalFamily L μ K B C T ψ → ∀ Z : S a d,
        Set.BijOn (fun q => q ≫ productHomLeft E (μ a b c) ψ hψ ((L c d).obj A) ≫
            assocHom N ((L c d).obj A) ((L b c).obj B) ((L a b).obj C))
          (familyHoms (μ a c d) (K' Z A T)) (familyHoms _ (K₃ Z A B C)))
    (hthree : ∀ {a b c d e : ℕ}, a ≤ b → b ≤ c → c ≤ d → d ≤ e → ∀ (A : S d e) (B : S c d)
      (C : S b c) (D : S a b) (T : S a c) (ψ) (hψ : IsEven ψ),
      IsUniversalFamily L μ K C D T ψ → ∀ Z : S a e,
        Set.InjOn (fun q => q ≫ productHomLeft E (μ a b c) ψ hψ
            (((E.ext _ _).obj ((L d e).obj A)).obj ((L c d).obj B)) ≫
          assocHom N (((E.ext _ _).obj ((L d e).obj A)).obj ((L c d).obj B)) ((L b c).obj C)
            ((L a b).obj D)) (familyHoms _ (K₃ Z A B T))) :
    Nonempty (N.classCategory O L μ K hpent hpre hpost).pairing.Universal := by
  obtain rfl : @K = @K' := by
    funext a b c Z X Y
    exact hK Z X Y
  refine nonempty_universal_of_composites (N := N) hS hne heven huniv hμ
    (fun Z A B C => familyHoms _ (K₃ Z A B C)) ?_ ?_ ?_ ?_
  · rintro a b c d Z A B C _ ⟨x, hx, -, rfl⟩
    rfl
  · intro a b c d hab hbc hcd A B C T ψ hψ hu Z
    exact (hwr hab hbc hcd A B C T ψ hψ hu Z).congr fun q _ =>
      congrArg (q ≫ ·) (prodHom_classHom_id E (μ b c d) hψ ((L a b).obj C)).symm
  · intro a b c d hab hbc hcd A B C T ψ hψ hu Z
    exact (hwl hab hbc hcd A B C T ψ hψ hu Z).congr fun q _ =>
      congrArg (fun r => q ≫ r ≫ N.assoc ⟨O c d, (L c d).obj A⟩ ⟨O b c, (L b c).obj B⟩
        ⟨O a b, (L a b).obj C⟩) (prodHom_id_classHom E (μ a b c) hψ ((L c d).obj A)).symm
  · intro a b c d e hab hbc hcd hde A B C D T ψ hψ hu Z
    exact (hthree hab hbc hcd hde A B C D T ψ hψ hu Z).congr fun q _ =>
      congrArg (fun r => q ≫ r ≫ N.assoc (E.prodObj ⟨O d e, (L d e).obj A⟩ ⟨O c d, (L c d).obj B⟩)
        ⟨O b c, (L b c).obj C⟩ ⟨O a b, (L a b).obj D⟩) (prodHom_id_classHom E (μ a b c) hψ
          (((E.ext _ _).obj ((L d e).obj A)).obj ((L c d).obj B))).symm

end SatakePackage.SatakeTheory

end
