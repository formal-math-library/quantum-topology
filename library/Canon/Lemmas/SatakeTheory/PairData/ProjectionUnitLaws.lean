/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PointProductsInstance

/-!
# Laws of the projections of an external product

Let `F` be an external product of D-modules over maps `a : Z ⟶ J` and `b : Z ⟶ A`, with a pairing of
sections.  The inverse image along `b` is compared with the external product with the functions on
`J` by a map that takes `n` to `1 ⊠ n`, and similarly for `a`.  In a system of external products
these comparisons are the products of the units on the functions of the point, and they commute with
products of maps and with the associativity, as both sides take a section to the same one.

## Main definitions

* `LanglandsSatake.pointFunctions`
* `LanglandsSatake.IsSndSectionUnit`, `LanglandsSatake.HasSndSectionUnit`
* `LanglandsSatake.IsFstSectionUnit`, `LanglandsSatake.HasFstSectionUnit`

## Main results

* `LanglandsSatake.Internal.sndUnit_comp_eq_iota`, `LanglandsSatake.Internal.fstUnit_comp_eq_iota`
* `LanglandsSatake.Internal.sndUnit_comp_tmap`, `LanglandsSatake.Internal.sndUnit_comp_assoc`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

open SmoothSpace

attribute [local instance] sectionsAlgebra

-- this linter walks through the large proof terms below for minutes
set_option linter.unusedSectionVars false

/-- The inverse image of the functions of the point. -/
abbrev pointFunctions {k : Type u} [Field k] [CharZero k] (X : SmoothSpace k) : X.Modules :=
  ((smoothPullbackSystem k).pull (toPoint X)).obj (pointModule k)

section Units

variable {k : Type u} [Field k] [CharZero k] {J A Z : SmoothSpace k} {a : Z.toOver ⟶ J.toOver}
  {b : Z.toOver ⟶ A.toOver} {F : J.Modules ⥤ A.Modules ⥤ Z.Modules}
  (φ : ∀ (M : J.Modules) (N : A.Modules), DModulePairing a b M N ((F.obj M).obj N))

/-- A comparison along a map to the second factor takes `n` to `1 ⊠ n`. -/
def IsSndSectionUnit (p : Z ⟶ A)
    (lam : (smoothPullbackSystem k).pull p ⟶ F.obj (pointFunctions J)) : Prop :=
  ∀ (N : A.Modules) (V : A.toOver.left.Opens) (n : DSections N V),
    Carries p.map (lam.app N) n ((φ _ N).app _ V (smoothUnitSection J) n)

/-- A comparison along a map to the first factor takes `m` to `m ⊠ 1`. -/
def IsFstSectionUnit (p : Z ⟶ J)
    (kap : (smoothPullbackSystem k).pull p ⟶ F.flip.obj (pointFunctions A)) : Prop :=
  ∀ (M : J.Modules) (U : J.toOver.left.Opens) (m : DSections M U),
    Carries p.map (kap.app M) m ((φ M _).app U _ m (smoothUnitSection A))

/-- There is an invertible comparison along a map to the second factor that takes `n` to `1 ⊠ n`. -/
def HasSndSectionUnit (p : Z ⟶ A) : Prop :=
  ∃ lam : (smoothPullbackSystem k).pull p ≅ F.obj (pointFunctions J), IsSndSectionUnit φ p lam.hom

/-- There is a comparison along a map to the first factor that takes `m` to `m ⊠ 1`. -/
def HasFstSectionUnit (p : Z ⟶ J) : Prop :=
  ∃ kap : (smoothPullbackSystem k).pull p ⟶ F.flip.obj (pointFunctions A), IsFstSectionUnit φ p kap

end Units

namespace Internal

section Compose

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y} {g : Y ⟶ Z}
  {h : X ⟶ Z} {e : f ≫ g = h} {G : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {γ : (modulePullback h).obj G ⟶ (modulePullback f).obj ((modulePullback g).obj G)}
  (hγ : IsPullbackComposition e G γ) {E' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {T : Z.left.Opens} {t : DSections G T} {V' : X.left.Opens} {s' : DSections E' V'}

include hγ

/-- A comparison of inverse images followed by a map carries `t` to what the map carries `1 ⊗ t`
to. -/
theorem carries_compMap {α : (modulePullback f).obj ((modulePullback g).obj G) ⟶ E'}
    (hα : Carries f α (transferUnitOn g G le_rfl t) s') : Carries h (γ ≫ α) t s' := by
  have h' := Carries.comp hγ (carries_id g G t) hα
  rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h'

/-- A map carries `1 ⊗ t` to what its composite with the comparison carries `t` to. -/
theorem carries_of_compMap {α : (modulePullback f).obj ((modulePullback g).obj G) ⟶ E'}
    {ι : (modulePullback h).obj G ⟶ E'} (hι : γ ≫ α = ι) (h' : Carries h ι t s') :
    Carries f α (transferUnitOn g G le_rfl t) s' := by
  subst hι e
  obtain ⟨hV, e'⟩ := h'
  exact ⟨hV, (congrArg (α.val.app (op _)) (hγ _ T t le_rfl le_rfl)).symm.trans e'⟩

/-- Carried sections compose, for a composite written in another way. -/
theorem carries_comp_of_eq {E : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {β : (modulePullback g).obj G ⟶ E} {V : Y.left.Opens} {s : DSections E V}
    (hβ : Carries g β t s) {α : (modulePullback f).obj E ⟶ E'} (hα : Carries f α s s')
    {α' : (modulePullback f).obj ((modulePullback g).obj G) ⟶ E'}
    (hα' : (modulePullback f).map β ≫ α = α') : Carries h (γ ≫ α') t s' := by
  subst hα'
  exact Carries.comp hγ hβ hα

end Compose

variable {k : Type u} [Field k] [CharZero k]

variable {E : ExternalSystem (smoothPullbackSystem k)}
  {fstV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ P.toOver}
  {sndV : ∀ P Q : SmoothSpace k, ((E.tensor.obj P).obj Q).toOver ⟶ Q.toOver}
  {pair : ∀ (P Q : SmoothSpace k) (A : P.Modules) (B : Q.Modules),
    DModulePairing (fstV P Q) (sndV P Q) A B (((E.ext P Q).obj A).obj B)}
  {iota : ∀ P Q : SmoothSpace k,
    pointFunctions ((E.tensor.obj P).obj Q) ⟶
      ((E.ext P Q).obj (pointFunctions P)).obj (pointFunctions Q)}
  (hnat : ∀ {P Q : SmoothSpace k} {A A' : P.Modules} {B B' : Q.Modules} (a : A ⟶ A') (b : B ⟶ B')
    (U : P.toOver.left.Opens) (W : Q.toOver.left.Opens) (x : DSections A U) (y : DSections B W),
    (E.emap a b).val.app (op _) ((pair P Q A B).app U W x y) =
      (pair P Q A' B').app U W (a.val.app (op U) x) (b.val.app (op W) y))
  (hiota : ∀ P Q : SmoothSpace k,
    Carries (toPoint ((E.tensor.obj P).obj Q)).map (iota P Q) (oneSection (point k).toOver ⊤)
      ((pair P Q _ _).app _ _ (smoothUnitSection P) (smoothUnitSection Q)))
  (hfst : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    fstV P Q ≫ f.map = (E.tmap f g).map ≫ fstV U W)
  (hsnd : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
    sndV P Q ≫ g.map = (E.tmap f g).map ≫ sndV U W)
  (hθ : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules),
    IsPairingPullback (E.tmap f g).map (pair U W A B)
      (pair P Q ((modulePullback f.map).obj A) ((modulePullback g.map).obj B))
      (fun _ => transferUnitOn f.map A le_rfl) (fun _ => transferUnitOn g.map B le_rfl)
      (E.theta f g A B))

include hnat hfst hsnd hθ in
/-- The comparison of products of maps followed by a product of maps of modules multiplies carried
sections. -/
theorem carries_theta_comp_emap {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) {A : U.Modules}
    {B : W.Modules} {A' : P.Modules} {B' : Q.Modules}
    {a : ((smoothPullbackSystem k).pull f).obj A ⟶ A'}
    {b : ((smoothPullbackSystem k).pull g).obj B ⟶ B'}
    {S : U.toOver.left.Opens} {m : DSections A S} {S' : P.toOver.left.Opens} {m' : DSections A' S'}
    (hm : Carries f.map a m m') {T : W.toOver.left.Opens} {n : DSections B T}
    {T' : Q.toOver.left.Opens} {n' : DSections B' T'} (hn : Carries g.map b n n') :
    Carries (E.tmap f g).map (E.theta f g A B ≫ E.emap a b) ((pair U W A B).app S T m n)
      ((pair P Q A' B').app S' T' m' n') :=
  Carries.pairing (hθ f g A B) (hfst f g) (hsnd f g) (fun U W x y => hnat a b U W x y) hm hn

variable {J A : SmoothSpace k} {p : (E.tensor.obj J).obj A ⟶ A} {q : (E.tensor.obj J).obj A ⟶ J}
  {lam : (smoothPullbackSystem k).pull p ⟶ (E.ext J A).obj (pointFunctions J)}
  (hlam : IsSndSectionUnit (pair J A) p lam)
  {kap : (smoothPullbackSystem k).pull q ⟶ (E.ext J A).flip.obj (pointFunctions A)}
  (hkap : IsFstSectionUnit (pair J A) q kap)
  {pr₃ : (E.tensor.obj J).obj ((E.tensor.obj J).obj A) ⟶ (E.tensor.obj J).obj A}
  {lam₃ : (smoothPullbackSystem k).pull pr₃ ⟶
    (E.ext J ((E.tensor.obj J).obj A)).obj (pointFunctions J)}
  (hlam₃ : IsSndSectionUnit (pair J _) pr₃ lam₃)

include hiota hlam in
/-- On the functions of the point the comparison along the second factor is the product of the
units. -/
theorem sndUnit_comp_eq_iota (e : p ≫ toPoint A = toPoint ((E.tensor.obj J).obj A)) :
    ((smoothPullbackSystem k).compMap p (toPoint A) (toPoint ((E.tensor.obj J).obj A)) e).app
      (pointModule k) ≫ lam.app (pointFunctions A) = iota J A := by
  refine Carries.hom_ext (isGeneratedBy_one (point k).toOver) ?_
  rintro _ rfl
  exact ⟨_, _, carries_compMap (isPullbackComposition_compMap k p (toPoint A) e (pointModule k))
    (hlam (pointFunctions A) _ (smoothUnitSection A)), hiota J A⟩

include hiota hkap in
/-- On the functions of the point the comparison along the first factor is the product of the
units. -/
theorem fstUnit_comp_eq_iota (e : q ≫ toPoint J = toPoint ((E.tensor.obj J).obj A)) :
    ((smoothPullbackSystem k).compMap q (toPoint J) (toPoint ((E.tensor.obj J).obj A)) e).app
      (pointModule k) ≫ kap.app (pointFunctions J) = iota J A := by
  refine Carries.hom_ext (isGeneratedBy_one (point k).toOver) ?_
  rintro _ rfl
  exact ⟨_, _, carries_compMap (isPullbackComposition_compMap k q (toPoint J) e (pointModule k))
    (hkap (pointFunctions J) _ (smoothUnitSection J)), hiota J A⟩

include hnat hfst hsnd hθ hlam hlam₃ in
/-- The comparisons commute with a product of the identity and a map. -/
theorem sndUnit_comp_tmap {act : (E.tensor.obj J).obj A ⟶ A}
    (hp : E.tmap (𝟙 J) act ≫ p = pr₃ ≫ act) (B : A.Modules) :
    ((smoothPullbackSystem k).compMap (E.tmap (𝟙 J) act) p (pr₃ ≫ act) hp).app B ≫
        ((smoothPullbackSystem k).pull (E.tmap (𝟙 J) act)).map (lam.app B) ≫
          E.theta (𝟙 J) act (pointFunctions J) B ≫
            E.emap (((smoothPullbackSystem k).idMap J).app (pointFunctions J)) (𝟙 _) =
      ((smoothPullbackSystem k).compMap pr₃ act (pr₃ ≫ act) rfl).app B ≫
        lam₃.app (((smoothPullbackSystem k).pull act).obj B) := by
  refine Carries.hom_ext (isGeneratedBy_univ B) ?_
  rintro ⟨V, n⟩ -
  have h₁ := carries_theta_comp_emap hnat hfst hsnd hθ (𝟙 J) act
    (carries_idMap J (pointFunctions J) (smoothUnitSection J)) (carries_id act.map B n)
  exact ⟨_, _, Carries.comp
    (isPullbackComposition_compMap k (E.tmap (𝟙 J) act) p hp B) (hlam B V n) h₁,
    carries_compMap (isPullbackComposition_compMap k pr₃ act rfl B)
      (hlam₃ _ _ (transferUnitOn act.map B le_rfl n))⟩

variable {N : AssociatorSystem E} (hN : N.CarriesPairing pair)

include hnat hfst hsnd hθ hN hiota hlam hlam₃ in
/-- The comparisons commute with the associativity. -/
theorem sndUnit_comp_assoc {μ : (E.tensor.obj J).obj J ⟶ J}
    (hq : N.assocV J J A ≫ pr₃ ≫ p = E.tmap μ (𝟙 A) ≫ p)
    (e : μ ≫ toPoint J = toPoint ((E.tensor.obj J).obj J))
    {γ : ((smoothPullbackSystem k).pull μ).obj (pointFunctions J) ⟶
      ((E.ext J J).obj (pointFunctions J)).obj (pointFunctions J)}
    (hγ : ((smoothPullbackSystem k).compMap μ (toPoint J) (toPoint ((E.tensor.obj J).obj J))
      e).app (pointModule k) ≫ γ = iota J J) (B : A.Modules) :
    ((smoothPullbackSystem k).compMap (N.assocV J J A) (pr₃ ≫ p) (E.tmap μ (𝟙 A) ≫ p) hq).app B ≫
        ((smoothPullbackSystem k).pull (N.assocV J J A)).map
          (((smoothPullbackSystem k).compMap pr₃ p (pr₃ ≫ p) rfl).app B ≫
            lam₃.app (((smoothPullbackSystem k).pull p).obj B) ≫
              ((E.ext J ((E.tensor.obj J).obj A)).obj (pointFunctions J)).map (lam.app B)) ≫
          N.assocM (pointFunctions J) (pointFunctions J) B =
      ((smoothPullbackSystem k).compMap (E.tmap μ (𝟙 A)) p _ rfl).app B ≫
        ((smoothPullbackSystem k).pull (E.tmap μ (𝟙 A))).map (lam.app B) ≫
          E.theta μ (𝟙 A) (pointFunctions J) B ≫
            E.emap γ (((smoothPullbackSystem k).idMap A).app B) := by
  refine Carries.hom_ext (isGeneratedBy_univ B) ?_
  rintro ⟨V, n⟩ -
  have hμ : Carries μ.map γ (smoothUnitSection J)
      ((pair J J _ _).app _ _ (smoothUnitSection J) (smoothUnitSection J)) :=
    carries_of_compMap (isPullbackComposition_compMap k μ (toPoint J) e (pointModule k)) hγ
      (hiota J J)
  have h₁ := carries_theta_comp_emap hnat hfst hsnd hθ μ (𝟙 A) hμ (carries_idMap A B n)
  have h₂ := carries_comp_of_eq (isPullbackComposition_compMap k pr₃ p rfl B) (hlam B V n)
    (hlam₃ _ _ ((pair J A _ B).app _ V (smoothUnitSection J) n)) (lam₃.naturality (lam.app B))
  exact ⟨_, _, Carries.comp
    (isPullbackComposition_compMap k (N.assocV J J A) (pr₃ ≫ p) hq B) h₂
    (hN _ _ _ (smoothUnitSection J) (smoothUnitSection J) n),
    Carries.comp (isPullbackComposition_compMap k (E.tmap μ (𝟙 A)) p rfl B) (hlam B V n) h₁⟩

end Internal

end LanglandsSatake

end
