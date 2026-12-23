import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetHomCocycle
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.InvariantProducts
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.ProjectionUnitLaws

/-!
# Invariance on the classes for external products with pairings

The comparisons of the inverse images along projections with external products with the functions
satisfy the laws of `LanglandsSatake.PointProducts.invariantClassesAlong_ofMaps` in every system of
external products of D-modules with pairings of sections.

## Main results

* `LanglandsSatake.Internal.invariantClassesAlong_ofPairing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake.Internal

open _root_.LanglandsSatake

open SatakePackage

open SmoothSpace

attribute [local instance] sectionsAlgebra

set_option linter.unusedSectionVars false

variable {k : Type u} [Field k] [CharZero k] {E : ExternalSystem (smoothPullbackSystem k)}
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
  {J A : SmoothSpace k} {N : AssociatorSystem E} (hN : N.CarriesPairing pair)

/-- The products of a system with pairings, written with the maps to the point. -/
theorem exists_ofPairing_eq : ∃ (htheta : ∀ {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W),
      IotaTheta (pointIsTerminal k) (pointModule k) (@toPoint k _) iota f g)
    (hassoc : ∀ P Q R : SmoothSpace k,
      IotaAssoc (pointIsTerminal k) (pointModule k) (@toPoint k _) iota N P Q R),
    PointProducts.ofPairing hnat hiota hfst hsnd hθ hN =
      PointProducts.ofMaps (pointIsTerminal k) (pointModule k) (@toPoint k _) iota N htheta
        hassoc := by
  unfold PointProducts.ofPairing
  generalize_proofs
  exact ⟨by assumption, by assumption, rfl⟩

variable [∀ {P Q : SmoothSpace k} (A : P.Modules), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules), Functor.Linear k ((E.ext P Q).flip.obj B)]

/-- **Invariance on the classes** for the products of a system with pairings. -/
theorem invariantClassesAlong_ofPairing (hi : ∀ P Q, IsIso (iota P Q))
    {μ : (E.tensor.obj J).obj J ⟶ J} {act prA : (E.tensor.obj J).obj A ⟶ A}
    {prJ : (E.tensor.obj J).obj A ⟶ J}
    {pr₃ : (E.tensor.obj J).obj ((E.tensor.obj J).obj A) ⟶ (E.tensor.obj J).obj A}
    (hp : E.tmap (𝟙 J) act ≫ prA = pr₃ ≫ act)
    (hprA : HasSndSectionUnit (pair J A) prA) (hpr₃ : HasSndSectionUnit (pair J _) pr₃)
    (hprJ : HasFstSectionUnit (pair J A) prJ)
    (hsh : ∃ sh r : (E.tensor.obj J).obj A ⟶ (E.tensor.obj J).obj A,
      sh ≫ r = 𝟙 _ ∧ sh ≫ prJ = prJ ∧ sh ≫ prA = act ∧ r ≫ act = prA)
    (h0 : ∀ a : ∀ n, Ext.{u} (pointFunctions J) (pointFunctions J) n,
      ∃ c : k, classPart k _ _ (· = 0) a = c • gradedOf (𝟙 _))
    {good : ∀ P : SmoothSpace k, ObjectProperty P.Modules}
    (hext : ∀ {P Q : SmoothSpace k} {C : P.Modules} {B : Q.Modules}, good P C → good Q B →
      good ((E.tensor.obj P).obj Q) (((E.ext P Q).obj C).obj B))
    (hK : KunnethBijective k E (pointModule k) good)
    (hbound : ∀ {P : SmoothSpace k} {C : P.Modules}, good P C →
      ∃ d, ∀ n, d ≤ n → Subsingleton (Ext.{u} (pointFunctions P) C n))
    (hJ : good J (pointFunctions J)) {B : A.Modules}
    (hcoc : (smoothPullbackSystem k).HasCocycle act prA (E.tmap μ (𝟙 A))
      (N.assocV J J A ≫ E.tmap (𝟙 J) act) (N.assocV J J A ≫ pr₃) B)
    {ι : Type*} (s : Finset ι) {B' : ι → A.Modules} (R : ∀ a, Retract (B' a) B)
    (hsum : ∑ a ∈ s, (R a).r ≫ (R a).i = 𝟙 B) (hB' : ∀ a, good A (B' a))
    (hpar : ∀ a, ∃ par : ℕ, ∀ j, ¬ Even (j + par) →
      ∀ x : Ext.{u} (pointFunctions A) (B' a) j, x = 0) :
    SatakeTheory.InvariantClassesAlong (PointProducts.ofPairing hnat hiota hfst hsnd hθ hN) act prA
      B := by
  obtain ⟨lam, hlam⟩ := hprA
  obtain ⟨lam₃, hlam₃⟩ := hpr₃
  obtain ⟨kap, hkap⟩ := hprJ
  obtain ⟨sh, r, hsr, hshJ, hshA, hr⟩ := hsh
  have h₁ := sndUnit_comp_eq_iota hiota hlam ((pointIsTerminal k).hom_ext _ _)
  have h₂ := fstUnit_comp_eq_iota hiota hkap ((pointIsTerminal k).hom_ext _ _)
  have h₃ := sndUnit_comp_tmap hnat hfst hsnd hθ hlam hlam₃ hp
  have h₄ := fun hq γ hγ => sndUnit_comp_assoc (μ := μ) (γ := γ) hnat hiota hfst hsnd hθ hlam hlam₃
    hN hq ((pointIsTerminal k).hom_ext _ _) hγ
  obtain ⟨htheta, hassoc, e⟩ := exists_ofPairing_eq hnat hiota hfst hsnd hθ hN
  rw [e]
  refine PointProducts.invariantClassesAlong_ofMaps (T := pointIsTerminal k) (O := pointModule k)
    (π := @toPoint k _) (iota := iota) (N := N) (K := k) (μ := μ) htheta hassoc hp hsr hshJ hshA hr
    lam ?_ kap ?_ lam₃.hom ?_ ?_ h0 good ?_ ?_ ?_ ?_ ?_ s R ?_ ?_ ?_
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact hext
  · exact hK
  · exact hbound
  · exact hJ
  · exact hcoc
  · exact hsum
  · exact hB'
  · exact hpar

end SatakePackage.LanglandsSatake.Internal

end
