import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowKunnethSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.ChartClasses

/-!
# Invariance on the classes out of the point

Let `a, p : J ⊗ A ⟶ A` be an action and a projection.  An isomorphism of the inverse images of a
module along the two maps that is natural and has the cocycle of the action carries the classes
moved along `a` to those moved along `p`, as soon as the module is a sum of retracts with classes of
one parity each.  Here the products out of the point are written with named maps to it.

## Main definitions

* `LanglandsSatake.PullbackSystem.HasCocycle`

## Main results

* `LanglandsSatake.PointProducts.invariantClassesAlong_ofMaps`
-/

noncomputable section

universe t w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Cocycle

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)]

/-- One isomorphism of the inverse images of a module along two maps is natural in its endomorphisms
and has the cocycle of three maps. -/
def PullbackSystem.HasCocycle (Φ : PullbackSystem M)
    [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
      IsIso ((Φ.compMap g f h e).app K)] {S T A : V} (act pr : S ⟶ A) (m n q : T ⟶ S)
    (B : M A) : Prop :=
  ∃ (i : (Φ.pull act).obj B ≅ (Φ.pull pr).obj B) (a b p : T ⟶ A) (hma : m ≫ act = a)
    (hmp : m ≫ pr = p) (hna : n ≫ act = a) (hnp : n ≫ pr = b) (hqa : q ≫ act = b)
    (hqp : q ≫ pr = p),
    Φ.pulledHom m hma hmp i.hom = Φ.pulledHom n hna hnp i.hom ≫ Φ.pulledHom q hqa hqp i.hom ∧
    ∀ f : B ⟶ B, (Φ.pull act).map f ≫ i.hom = i.hom ≫ (Φ.pull pr).map f

end Cocycle

namespace PointProducts

open _root_.LanglandsSatake.PointProducts

open PullbackSystem ExternalSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M}
  [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {E : ExternalSystem Φ} {N : AssociatorSystem E}
  {K : Type t} [Field K] [∀ P, Linear K (M P)]
  [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)]
  {pt : V} {T : IsTerminal pt} {O : M pt} {π : ∀ P, P ⟶ pt}
  {iota : ∀ P Q, (Φ.pull (π ((E.tensor.obj P).obj Q))).obj O ⟶
    ((E.ext P Q).obj ((Φ.pull (π P)).obj O)).obj ((Φ.pull (π Q)).obj O)}
  (htheta : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W), IotaTheta T O π iota f g)
  (hassoc : ∀ P Q R : V, IotaAssoc T O π iota N P Q R)
  [hiota : ∀ P Q, IsIso (iota P Q)] {J A : V}
  {μ : (E.tensor.obj J).obj J ⟶ J} {act prA : (E.tensor.obj J).obj A ⟶ A}
  {prJ : (E.tensor.obj J).obj A ⟶ J}
  {pr₃ : (E.tensor.obj J).obj ((E.tensor.obj J).obj A) ⟶ (E.tensor.obj J).obj A}
  (hp : E.tmap (𝟙 J) act ≫ prA = pr₃ ≫ act)
  {sh r : (E.tensor.obj J).obj A ⟶ (E.tensor.obj J).obj A}
  (hsr : sh ≫ r = 𝟙 _) (hshJ : sh ≫ prJ = prJ) (hshA : sh ≫ prA = act) (hr : r ≫ act = prA)
  (lam : Φ.pull prA ≅ (E.ext J A).obj ((Φ.pull (π J)).obj O))
  (hlam : (Φ.compMap prA (π A) (π ((E.tensor.obj J).obj A)) (T.hom_ext _ _)).app O ≫
    lam.hom.app _ = iota J A)
  (kap : Φ.pull prJ ⟶ (E.ext J A).flip.obj ((Φ.pull (π A)).obj O))
  (hkap : (Φ.compMap prJ (π J) (π ((E.tensor.obj J).obj A)) (T.hom_ext _ _)).app O ≫
    kap.app _ = iota J A)
  (lam₃ : Φ.pull pr₃ ⟶ (E.ext J ((E.tensor.obj J).obj A)).obj ((Φ.pull (π J)).obj O))
  (h₂ : ∀ B : M A, (Φ.compMap (E.tmap (𝟙 J) act) prA (pr₃ ≫ act) hp).app B ≫
      (Φ.pull (E.tmap (𝟙 J) act)).map (lam.hom.app B) ≫ E.theta (𝟙 J) act _ B ≫
        E.emap ((Φ.idMap J).app _) (𝟙 _) =
    (Φ.compMap pr₃ act (pr₃ ≫ act) rfl).app B ≫ lam₃.app ((Φ.pull act).obj B))
  (h₃ : ∀ (hq : N.assocV J J A ≫ pr₃ ≫ prA = E.tmap μ (𝟙 A) ≫ prA)
      (γ : (Φ.pull μ).obj ((Φ.pull (π J)).obj O) ⟶
        ((E.ext J J).obj ((Φ.pull (π J)).obj O)).obj ((Φ.pull (π J)).obj O))
      (_ : (Φ.compMap μ (π J) (π ((E.tensor.obj J).obj J)) (T.hom_ext _ _)).app O ≫ γ =
        iota J J) (B : M A),
    (Φ.compMap (N.assocV J J A) (pr₃ ≫ prA) (E.tmap μ (𝟙 A) ≫ prA) hq).app B ≫
      (Φ.pull (N.assocV J J A)).map ((Φ.compMap pr₃ prA (pr₃ ≫ prA) rfl).app B ≫
        lam₃.app ((Φ.pull prA).obj B) ≫
          ((E.ext J ((E.tensor.obj J).obj A)).obj ((Φ.pull (π J)).obj O)).map (lam.hom.app B)) ≫
        N.assocM _ _ _ =
    (Φ.compMap (E.tmap μ (𝟙 A)) prA _ rfl).app B ≫
      (Φ.pull (E.tmap μ (𝟙 A))).map (lam.hom.app B) ≫ E.theta μ (𝟙 A) _ B ≫
        E.emap γ ((Φ.idMap A).app B))
  (h0 : ∀ a : ∀ n, Ext.{w} ((Φ.pull (π J)).obj O) ((Φ.pull (π J)).obj O) n,
    ∃ c : K, classPart K _ _ (· = 0) a = c • gradedOf (𝟙 _))
  (good : ∀ P : V, ObjectProperty (M P))
  (hext : ∀ {P Q : V} {C : M P} {B : M Q}, good P C → good Q B →
    good ((E.tensor.obj P).obj Q) (((E.ext P Q).obj C).obj B))
  (hK : KunnethBijective K E O good)
  (hbound : ∀ {P : V} {C : M P}, good P C →
    ∃ d, ∀ n, d ≤ n → Subsingleton (Ext.{w} ((Φ.pull (π P)).obj O) C n))
  (hJ : good J ((Φ.pull (π J)).obj O))

include hiota hsr hshJ hshA hr hlam hkap h₂ h₃ h0 hext hK hbound hJ in
/-- **Invariance on the classes of a sum of retracts with classes of one parity each**, for products
written with named maps to the point. -/
theorem invariantClassesAlong_ofMaps [CharZero K] {B : M A}
    (hcoc : Φ.HasCocycle act prA (E.tmap μ (𝟙 A)) (N.assocV J J A ≫ E.tmap (𝟙 J) act)
      (N.assocV J J A ≫ pr₃) B)
    {ι : Type*} (s : Finset ι) {B' : ι → M A} (R : ∀ a, Retract (B' a) B)
    (hsum : ∑ a ∈ s, (R a).r ≫ (R a).i = 𝟙 B) (hB' : ∀ a, good A (B' a))
    (hpar : ∀ a, ∃ par : ℕ, ∀ j, ¬ Even (j + par) →
      ∀ x : Ext.{w} ((Φ.pull (π A)).obj O) (B' a) j, x = 0) :
    SatakeTheory.InvariantClassesAlong (ofMaps T O π iota N htheta hassoc) act prA B := by
  obtain rfl : π = fun P => T.from P := funext fun P => T.hom_ext _ _
  obtain ⟨i, a, b, p, hma, hmp, hna, hnp, hqa, hqp, hcoc, hnat⟩ := hcoc
  obtain rfl := hma
  obtain rfl : b = N.assocV J J A ≫ pr₃ ≫ act := hqa.symm.trans (Category.assoc _ _ _)
  obtain rfl := hmp
  exact ⟨i, fun y => actClasses_eq_of_parity_parts ⟨pt, T, O, iota, htheta, hassoc⟩ rfl hqp hp
    ((Category.assoc _ _ _).symm.trans hna) hsr hshJ hshA hr lam hlam kap hkap lam₃ h₂
    (h₃ _ _ (IsIso.hom_inv_id_assoc _ _)) h0 good
    hext (fun hC hB n => hK _ _ hC hB n) hbound hJ i hcoc hnat s R hsum hB' hpar y⟩

end PointProducts

end SatakePackage.LanglandsSatake

end
