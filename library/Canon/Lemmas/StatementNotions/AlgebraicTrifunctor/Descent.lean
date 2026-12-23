/-
Comparisons of composites and of identities from strings of arrows.
-/
import Canon.Lemmas.Bicategory.DescendTransformation
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Composite
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Comparisons

/-!
# Comparisons of composites and of identities from strings of arrows

Let `F` be pseudofunctors between the bicategories of arrows of two tricategories. Let the arrows of
strings, with their composites and identities, be compared with those of strings in the target. If
every pair of arrows is that of a string, up to equivalence, then `F` preserves composites.

* `StatementNotions.AlgebraicTrifunctor.exists_composites`,
  `StatementNotions.AlgebraicTrifunctor.exists_identities`: the comparisons of composites and of
  identities, with the cells that relate them to those of the strings.
* `StatementNotions.AlgebraicTrifunctor.exists_pullComposite`,
  `StatementNotions.AlgebraicTrifunctor.exists_pullIdentity`: these cells on other strings.
-/

universe w v u x w' v' u' x' w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor

open SegalTricategory (pairing comp_assoc)
open Trifunctor (diag tensor identity comp_tensor comp_identity)
open HomomorphismStrings (app_naturality_heq)

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)} {A : Type u₁}
  [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B] {a b c : S.Obj}

/-- The composite of two transformations of pseudofunctors to a tricategory. -/
def tensorMap {a b c : T.Obj} {P P' : A ⥤ᵖ T.Hom a b} {Q Q' : A ⥤ᵖ T.Hom b c} (p : P ⟶ P')
    (q : Q ⟶ Q') : tensor P Q ⟶ tensor P' Q' :=
  ((p.prod q).postWhisker (T.comp a b c)).preWhisker (diag A).toPseudofunctor

section Composites

variable {P : A ⥤ᵖ S.Hom a b} {Q : A ⥤ᵖ S.Hom b c} {R : A ⥤ᵖ S.Hom a c}
  {P' : A ⥤ᵖ T.Hom (obj a) (obj b)} {Q' : A ⥤ᵖ T.Hom (obj b) (obj c)}
  {R' : A ⥤ᵖ T.Hom (obj a) (obj c)}
  {χ : (prodMap (F a b) (F b c)).comp (T.comp (obj a) (obj b) (obj c)) ⟶
    (S.comp a b c).comp (F a c)}

/-- The cells that compare `χ` with the comparisons of composites over strings. -/
abbrev CompositeCell
    (χ : (prodMap (F a b) (F b c)).comp (T.comp (obj a) (obj b) (obj c)) ⟶
      (S.comp a b c).comp (F a c)) (m : tensor P Q ⟶ R) (m' : tensor P' Q' ⟶ R')
    (p : P.comp (F a b) ⟶ P') (q : Q.comp (F b c) ⟶ Q') (r : R.comp (F a c) ⟶ R') (τ : A) :=
  χ.app (P.obj τ, Q.obj τ) ≫ (F a c).map (m.app τ) ≫ r.app τ ≅
    compHom T.comp (p.app τ) (q.app τ) ≫ m'.app τ

/-- Naturality of these cells. -/
def CompositeNatural {m : tensor P Q ⟶ R} {m' : tensor P' Q' ⟶ R'} {p : P.comp (F a b) ⟶ P'}
    {q : Q.comp (F b c) ⟶ Q'} {r : R.comp (F a c) ⟶ R'}
    (ξ : ∀ τ, CompositeCell χ m m' p q r τ) : Prop :=
  ∀ {τ τ' : A} (g : τ ⟶ τ'),
    compHom T.comp ((F a b).map (P.map g)) ((F b c).map (Q.map g)) ◁ (ξ τ').hom ≫
        (pasteNat (compNat T.comp (p.naturality g) (q.naturality g)) (m'.naturality g)).hom =
      (pasteNat (χ.naturality (P.map g ×ₘ Q.map g))
          (pasteNat ((F a c).mapSquare (m.naturality g)) (r.naturality g))).hom ≫
        (ξ τ).hom ▷ R'.map g

/-- The comparison of composites that comes from comparisons over strings. -/
theorem exists_composites (h : (pairing P Q).IsBiequivalence) (m : tensor P Q ⟶ R)
    (m' : tensor P' Q' ⟶ R') (p : P.comp (F a b) ⟶ P') (q : Q.comp (F b c) ⟶ Q')
    (r : R.comp (F a c) ⟶ R') (hm : ∀ τ, Bicategory.IsEquivalence (m.app τ))
    (hm' : ∀ τ, Bicategory.IsEquivalence (m'.app τ)) (hp : ∀ τ, Bicategory.IsEquivalence (p.app τ))
    (hq : ∀ τ, Bicategory.IsEquivalence (q.app τ)) (hr : ∀ τ, Bicategory.IsEquivalence (r.app τ)) :
    ∃ (χ : Bicategory.Equivalence ((prodMap (F a b) (F b c)).comp
        (T.comp (obj a) (obj b) (obj c))) ((S.comp a b c).comp (F a c)))
      (ξ : ∀ τ, CompositeCell χ.hom m m' p q r τ), CompositeNatural ξ := by
  let L : (pairing P Q).comp ((prodMap (F a b) (F b c)).comp (T.comp (obj a) (obj b) (obj c))) ⟶
      R' := .ofEq (comp_tensor_comp P Q) (tensorMap p q ≫ m')
    (fun τ => compHom T.comp (p.app τ) (q.app τ) ≫ m'.app τ)
    (fun g => pasteNat (compNat T.comp (p.naturality g) (q.naturality g)) (m'.naturality g))
    .rfl .rfl
  have h₁ : (pairing P Q).comp ((S.comp a b c).comp (F a c)) = (tensor P Q).comp (F a c) :=
    (comp_assoc _ _ _).trans (congrArg (Pseudofunctor.comp · (F a c)) (comp_assoc _ _ _).symm)
  let N : (pairing P Q).comp ((S.comp a b c).comp (F a c)) ⟶ R' :=
    .ofEq h₁ (m.postWhisker (F a c) ≫ r) (fun τ => (F a c).map (m.app τ) ≫ r.app τ)
      (fun g => pasteNat ((F a c).mapSquare (m.naturality g)) (r.naturality g)) .rfl .rfl
  obtain ⟨χ, ξ, hξ⟩ := Pseudofunctor.exists_equivalence_of_comp _ h L N
    (fun τ => (SegalTricategory.isEquivalence_compHom T.comp (hp τ) (hq τ)).comp (hm' τ))
    fun τ => (SymBicatGeneral.isEquivalence_pseudofunctor_map (F a c) (hm τ)).comp (hr τ)
  exact ⟨χ, ξ, hξ⟩

/-- The restriction of the comparison cells. -/
theorem exists_pullComposite {K : B ⥤ᵖ A} {P₁ : B ⥤ᵖ S.Hom a b} {Q₁ : B ⥤ᵖ S.Hom b c}
    {R₁ : B ⥤ᵖ S.Hom a c} {P₁' : B ⥤ᵖ T.Hom (obj a) (obj b)} {Q₁' : B ⥤ᵖ T.Hom (obj b) (obj c)}
    {R₁' : B ⥤ᵖ T.Hom (obj a) (obj c)} (hP : K.comp P = P₁) (hQ : K.comp Q = Q₁)
    (hR : K.comp R = R₁) (hP' : K.comp P' = P₁') (hQ' : K.comp Q' = Q₁') (hR' : K.comp R' = R₁')
    {m : tensor P Q ⟶ R} {m₁ : tensor P₁ Q₁ ⟶ R₁} (hm : m.preWhisker K ≍ m₁)
    {m' : tensor P' Q' ⟶ R'} {m₁' : tensor P₁' Q₁' ⟶ R₁'} (hm' : m'.preWhisker K ≍ m₁')
    {p : P.comp (F a b) ⟶ P'} {p₁ : P₁.comp (F a b) ⟶ P₁'} (hp : p.preWhisker K ≍ p₁)
    {q : Q.comp (F b c) ⟶ Q'} {q₁ : Q₁.comp (F b c) ⟶ Q₁'} (hq : q.preWhisker K ≍ q₁)
    {r : R.comp (F a c) ⟶ R'} {r₁ : R₁.comp (F a c) ⟶ R₁'} (hr : r.preWhisker K ≍ r₁)
    {ξ : ∀ τ, CompositeCell χ m m' p q r τ} (hξ : CompositeNatural ξ) :
    ∃ ξ₁ : ∀ τ, CompositeCell χ m₁ m₁' p₁ q₁ r₁ τ, CompositeNatural ξ₁ ∧
      ∀ τ, ξ (K.obj τ) ≍ ξ₁ τ := by
  subst hP hQ hR hP' hQ' hR'
  obtain ⟨am, nm⟩ := app_naturality_heq (comp_tensor K P Q) rfl hm
  obtain ⟨am', nm'⟩ := app_naturality_heq (comp_tensor K P' Q') rfl hm'
  obtain ⟨ap, np⟩ := app_naturality_heq (comp_assoc _ _ _) rfl hp
  obtain ⟨aq, nq⟩ := app_naturality_heq (comp_assoc _ _ _) rfl hq
  obtain ⟨ar, nr⟩ := app_naturality_heq (comp_assoc _ _ _) rfl hr
  obtain ⟨m₁a, m₁n, _, _, _⟩ := m₁
  obtain ⟨m₁a', m₁n', _, _, _⟩ := m₁'
  obtain ⟨p₁a, p₁n, _, _, _⟩ := p₁
  obtain ⟨q₁a, q₁n, _, _, _⟩ := q₁
  obtain ⟨r₁a, r₁n, _, _, _⟩ := r₁
  obtain rfl := eq_of_heq am
  obtain rfl := eq_of_heq am'
  obtain rfl := eq_of_heq ap
  obtain rfl := eq_of_heq aq
  obtain rfl := eq_of_heq ar
  obtain rfl := eq_of_heq nm
  obtain rfl := eq_of_heq nm'
  obtain rfl := eq_of_heq np
  obtain rfl := eq_of_heq nq
  obtain rfl := eq_of_heq nr
  exact ⟨fun τ => ξ (K.obj τ), fun g => hξ (K.map g), fun _ => .rfl⟩

end Composites

section Identities

variable {I : A ⥤ᵖ S.Hom a a} {I' : A ⥤ᵖ T.Hom (obj a) (obj a)}
  {ι : T.id (obj a) ⟶ (S.id a).comp (F a a)}

/-- The cells that compare `ι` with the comparisons of identities over strings. -/
abbrev IdentityCell (ι : T.id (obj a) ⟶ (S.id a).comp (F a a)) (e : identity A a ⟶ I)
    (e' : identity A (obj a) ⟶ I') (r : I.comp (F a a) ⟶ I') (τ : A) :=
  ι.app pt ≫ (F a a).map (e.app τ) ≫ r.app τ ≅ e'.app τ

/-- Naturality of these cells. -/
def IdentityNatural {e : identity A a ⟶ I} {e' : identity A (obj a) ⟶ I'}
    {r : I.comp (F a a) ⟶ I'} (κ : ∀ τ, IdentityCell ι e e' r τ) : Prop :=
  ∀ {τ τ' : A} (g : τ ⟶ τ'),
    idHom T.id (obj a) ◁ (κ τ').hom ≫ (e'.naturality g).hom =
      (pasteNat (ι.naturality (𝟙 pt))
          (pasteNat ((F a a).mapSquare (e.naturality g)) (r.naturality g))).hom ≫
        (κ τ).hom ▷ I'.map g

/-- The comparison of identities that comes from comparisons over strings. -/
theorem exists_identities
    (h : ((Bicategory.Prod.sectL A pt).toPseudofunctor.comp
      (Bicategory.Prod.snd A _).toPseudofunctor).IsBiequivalence) (e : identity A a ⟶ I)
    (e' : identity A (obj a) ⟶ I') (r : I.comp (F a a) ⟶ I')
    (he : ∀ τ, Bicategory.IsEquivalence (e.app τ)) (he' : ∀ τ, Bicategory.IsEquivalence (e'.app τ))
    (hr : ∀ τ, Bicategory.IsEquivalence (r.app τ)) :
    ∃ (ι : Bicategory.Equivalence (T.id (obj a)) ((S.id a).comp (F a a)))
      (κ : ∀ τ, IdentityCell ι.hom e e' r τ), IdentityNatural κ := by
  let N : ((Bicategory.Prod.sectL A pt).toPseudofunctor.comp
      (Bicategory.Prod.snd A _).toPseudofunctor).comp ((S.id a).comp (F a a)) ⟶ I' :=
    .ofEq (comp_assoc _ _ _) (e.postWhisker (F a a) ≫ r)
      (fun τ => (F a a).map (e.app τ) ≫ r.app τ)
      (fun g => pasteNat ((F a a).mapSquare (e.naturality g)) (r.naturality g)) .rfl .rfl
  obtain ⟨ι, κ, hκ⟩ := Pseudofunctor.exists_equivalence_of_comp _ h e' N he'
    fun τ => (SymBicatGeneral.isEquivalence_pseudofunctor_map (F a a) (he τ)).comp (hr τ)
  exact ⟨ι, κ, hκ⟩

/-- The restriction of the comparison cells of identities. -/
theorem exists_pullIdentity {K : B ⥤ᵖ A} {I₁ : B ⥤ᵖ S.Hom a a} {I₁' : B ⥤ᵖ T.Hom (obj a) (obj a)}
    (hI : K.comp I = I₁) (hI' : K.comp I' = I₁') {e : identity A a ⟶ I} {e₁ : identity B a ⟶ I₁}
    (he : e.preWhisker K ≍ e₁) {e' : identity A (obj a) ⟶ I'} {e₁' : identity B (obj a) ⟶ I₁'}
    (he' : e'.preWhisker K ≍ e₁') {r : I.comp (F a a) ⟶ I'} {r₁ : I₁.comp (F a a) ⟶ I₁'}
    (hr : r.preWhisker K ≍ r₁) {κ : ∀ τ, IdentityCell ι e e' r τ} (hκ : IdentityNatural κ) :
    ∃ κ₁ : ∀ τ, IdentityCell ι e₁ e₁' r₁ τ, IdentityNatural κ₁ ∧ ∀ τ, κ (K.obj τ) ≍ κ₁ τ := by
  subst hI hI'
  obtain ⟨ae, ne⟩ := app_naturality_heq (comp_identity K a) rfl he
  obtain ⟨ae', ne'⟩ := app_naturality_heq (comp_identity K (obj a)) rfl he'
  obtain ⟨ar, nr⟩ := app_naturality_heq (comp_assoc _ _ _) rfl hr
  obtain ⟨e₁a, e₁n, _, _, _⟩ := e₁
  obtain ⟨e₁a', e₁n', _, _, _⟩ := e₁'
  obtain ⟨r₁a, r₁n, _, _, _⟩ := r₁
  obtain rfl := eq_of_heq ae
  obtain rfl := eq_of_heq ae'
  obtain rfl := eq_of_heq ar
  obtain rfl := eq_of_heq ne
  obtain rfl := eq_of_heq ne'
  obtain rfl := eq_of_heq nr
  exact ⟨fun τ => κ (K.obj τ), fun g => hκ (K.map g), fun _ => .rfl⟩

end Identities

end StatementNotions.AlgebraicTrifunctor
