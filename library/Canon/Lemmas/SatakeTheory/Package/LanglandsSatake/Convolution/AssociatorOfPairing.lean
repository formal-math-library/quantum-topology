import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothAssociatorLaws
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem

/-!
# Associativities of external systems with pairings of sections

An external system over the inverse images along smooth maps with pairings of sections that
generate, natural and carried by the comparisons to products of inverse images of sections, has an
associativity as soon as maps take `m ⊠ (n ⊠ l)` to `(m ⊠ n) ⊠ l`.

## Main definitions

* `LanglandsSatake.AssociatorSystem.ofPairing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false

section CompExt

variable {k : Type u} [Field k] [CharZero k] {X Y Y' Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} {h : X ⟶ Z}

/-- Two composites of carried maps agree when they carry a generating family to the same sections. -/
theorem Carries.comp_ext {e : f ≫ g = h} {e' : f' ≫ g' = h}
    {G : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {E₁ : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {E₂ : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {E' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {γ : (modulePullback h).obj G ⟶ (modulePullback f).obj ((modulePullback g).obj G)}
    {γ' : (modulePullback h).obj G ⟶ (modulePullback f').obj ((modulePullback g').obj G)}
    (hγ : IsPullbackComposition e G γ) (hγ' : IsPullbackComposition e' G γ')
    {β : (modulePullback g).obj G ⟶ E₁} {α : (modulePullback f).obj E₁ ⟶ E'}
    {β' : (modulePullback g').obj G ⟶ E₂} {α' : (modulePullback f').obj E₂ ⟶ E'}
    {S : Set (Σ V : Z.left.Opens, DSections G V)} (hS : IsGeneratedBy G S)
    (hc : ∀ t ∈ S, ∃ (V₁ : Y.left.Opens) (s₁ : DSections E₁ V₁) (V₂ : Y'.left.Opens)
      (s₂ : DSections E₂ V₂) (V' : X.left.Opens) (s' : DSections E' V'),
      Carries g β t.2 s₁ ∧ Carries f α s₁ s' ∧ Carries g' β' t.2 s₂ ∧ Carries f' α' s₂ s') :
    γ ≫ (modulePullback f).map β ≫ α = γ' ≫ (modulePullback f').map β' ≫ α' :=
  Carries.hom_ext hS fun t ht =>
    have ⟨_, _, _, _, _, _, h₁, h₂, h₃, h₄⟩ := hc t ht
    ⟨_, _, Carries.comp hγ h₁ h₂, Carries.comp hγ' h₃ h₄⟩

omit [CharZero k] [Smooth Z.hom] in
/-- The comparison of pairings carries `m ⊠ n` to `(1 ⊗ m) ⊠ (1 ⊗ n)`. -/
theorem IsPairingPullback.carries {A B A' B' : Over (Spec (CommRingCat.of k))} {p : Y ⟶ A}
    {q : Y ⟶ B} {p' : X ⟶ A'} {q' : X ⟶ B'} {a : A' ⟶ A} {b : B' ⟶ B}
    {M : SheafOfModules.{u} (differentialOperatorSheaf A)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf B)}
    {G : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {G' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {φ : DModulePairing p q M N G}
    {φ' : DModulePairing p' q' ((modulePullback a).obj M) ((modulePullback b).obj N) G'}
    {θ : (modulePullback f).obj G ⟶ G'}
    (hθ : IsPairingPullback f φ φ' (fun _ => transferUnitOn a M le_rfl)
      (fun _ => transferUnitOn b N le_rfl) θ)
    (hp : p' ≫ a = f ≫ p) (hq : q' ≫ b = f ≫ q) {U : A.left.Opens} (m : DSections M U)
    {W : B.left.Opens} (n : DSections N W) :
    Carries f θ (φ.app U W m n)
      (φ'.app (a.left ⁻¹ᵁ U) (b.left ⁻¹ᵁ W) (transferUnitOn a M le_rfl m)
        (transferUnitOn b N le_rfl n)) :=
  have h : f.left ⁻¹ᵁ (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ W) ≤
      p'.left ⁻¹ᵁ (a.left ⁻¹ᵁ U) ⊓ q'.left ⁻¹ᵁ (b.left ⁻¹ᵁ W) := fun x hx =>
    ⟨(congrArg (fun g : X ⟶ A => g.left x ∈ U) hp).mpr hx.1,
      (congrArg (fun g : X ⟶ B => g.left x ∈ W) hq).mpr hx.2⟩
  ⟨h, hθ _ U W m n le_rfl h⟩

end CompExt

variable {k : Type u} [Field k] [CharZero k] {E : ExternalSystem (smoothPullbackSystem k)}
  {fstV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ P.toOver}
  {sndV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ Q.toOver}
  (hfst : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    fstV P Q ≫ f.map = (E.tmap f g).map ≫ fstV U W)
  (hsnd : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    sndV P Q ≫ g.map = (E.tmap f g).map ≫ sndV U W)
  (pair : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules),
    DModulePairing (fstV P Q) (sndV P Q) A B (((E.ext P Q).obj A).obj B))
  (hnat : ∀ {P Q : SmoothSpace k} {A A' : P.Modules} {B B' : Q.Modules} (a : A ⟶ A') (b : B ⟶ B')
    (U : P.toOver.left.Opens) (W : Q.toOver.left.Opens) (x : DSections A U) (y : DSections B W),
    (E.emap a b).val.app (op _) ((pair P Q A B).app U W x y) =
      (pair P Q A' B').app U W (a.val.app (op U) x) (b.val.app (op W) y))
  (hgen : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules),
    IsGeneratedBy (((E.ext P Q).obj A).obj B) (pairingSections (pair P Q A B) Set.univ Set.univ))
  (hθ : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules),
    IsPairingPullback (E.tmap f g).map (pair U W A B)
      (pair P Q ((modulePullback f.map).obj A) ((modulePullback g.map).obj B))
      (fun _ => transferUnitOn f.map A le_rfl) (fun _ => transferUnitOn g.map B le_rfl)
      (E.theta f g A B))
  {assocV : ∀ P Q R : SmoothSpace k,
    (E.tensor.obj ((E.tensor.obj P).obj Q)).obj R ⟶ (E.tensor.obj P).obj ((E.tensor.obj Q).obj R)}
  (hV₁ : ∀ P Q R, fstV ((E.tensor.obj P).obj Q) R ≫ fstV P Q =
    (assocV P Q R).map ≫ fstV P ((E.tensor.obj Q).obj R))
  (hV₂ : ∀ P Q R, fstV ((E.tensor.obj P).obj Q) R ≫ sndV P Q =
    (assocV P Q R).map ≫ sndV P ((E.tensor.obj Q).obj R) ≫ fstV Q R)
  (hV₃ : ∀ P Q R, sndV ((E.tensor.obj P).obj Q) R =
    (assocV P Q R).map ≫ sndV P ((E.tensor.obj Q).obj R) ≫ sndV Q R)
  {assocM : ∀ {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules),
    ((smoothPullbackSystem k).pull (assocV P Q R)).obj
        (((E.ext P _).obj A).obj (((E.ext Q R).obj B).obj C)) ⟶
      ((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C}
  (hM : ∀ {P Q R : SmoothSpace k} (A : P.Modules) (B : Q.Modules) (C : R.Modules),
    IsPairingAssociator (assocV P Q R).map (pair P Q A B) (pair _ R _ C) (pair Q R B C)
      (pair P _ A _) (assocM A B C))

include hV₁ hV₂ hV₃ hnat hgen hM in
/-- The associators are natural. -/
theorem assocM_naturality_ofPairing {P Q R : SmoothSpace k} {A A' : P.Modules} {B B' : Q.Modules}
    {C C' : R.Modules} (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') :
    ((smoothPullbackSystem k).pull (assocV P Q R)).map (E.emap a (E.emap b c)) ≫
        assocM A' B' C' =
      assocM A B C ≫ E.emap (E.emap a b) c :=
  IsPairingAssociator.square (hV₁ P Q R) (hV₂ P Q R) (hV₃ P Q R) (hgen Q R B C) (hgen P _ A _)
    (hM A B C) (hM A' B' C') a b c (hnat b c) (hnat a _) (hnat a b) (hnat _ c)

variable (hassocV : ∀ {P' P Q' Q R' R : SmoothSpace k} (f : P' ⟶ P) (g : Q' ⟶ Q) (h : R' ⟶ R),
    E.tmap (E.tmap f g) h ≫ assocV P Q R = assocV P' Q' R' ≫ E.tmap f (E.tmap g h))

include hV₁ hV₂ hV₃ hfst hsnd hnat hgen hθ hM in
/-- **The associativity of an external system from pairings of sections.** -/
def AssociatorSystem.ofPairing : AssociatorSystem E where
  assocV := assocV
  assocV_naturality f g h := hassocV f g h
  assocM := assocM
  assocM_naturality a b c :=
    assocM_naturality_ofPairing pair hnat hgen hV₁ hV₂ hV₃ hM a b c
  assocM_theta {P' P Q' Q R' R} f g h A B C T e₁ e₂ := by
    refine Carries.comp_ext (isPullbackComposition_compMap k _ _ e₁ _)
      (isPullbackComposition_compMap k _ _ e₂ _)
      (IsGeneratedBy.pairing _ (isGeneratedBy_univ A) (hgen Q R B C) (hgen P _ A _)) ?_
    rintro _ ⟨⟨U, m⟩, -, _, ⟨⟨V, n⟩, -, ⟨W, l⟩, -, rfl⟩, rfl⟩
    exact ⟨_, _, _, _, _, _,
      Carries.associator (hM A B C) (hV₁ P Q R) (hV₂ P Q R) (hV₃ P Q R) m n l,
      Carries.pairing (hθ (E.tmap f g) h _ C) (hfst _ h) (hsnd _ h)
        (fun U' W' x y => hnat (E.theta f g A B) (𝟙 _) U' W' x y)
        ((hθ f g A B).carries (hfst f g) (hsnd f g) m n) (carries_id h.map C l),
      Carries.pairing (hθ f (E.tmap g h) A _) (hfst f _) (hsnd f _)
        (fun U' W' x y => hnat (𝟙 _) (E.theta g h B C) U' W' x y)
        (carries_id f.map A m) ((hθ g h B C).carries (hfst g h) (hsnd g h) n l),
      Carries.associator (hM _ _ _) (hV₁ P' Q' R') (hV₂ P' Q' R') (hV₃ P' Q' R')
        (transferUnitOn f.map A le_rfl m) (transferUnitOn g.map B le_rfl n)
        (transferUnitOn h.map C le_rfl l)⟩

end SatakePackage.LanglandsSatake

end
