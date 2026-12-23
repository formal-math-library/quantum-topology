import Canon.Lemmas.LanglandsSatake.Convolution.StepLeftNormalised
import Canon.Lemmas.LanglandsSatake.Window.Monoidal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowsLeftNormalised

/-!
# The normalisation of the left unit for families of universal classes

Let the objects of the Satake category be lifted to windows whose products are given by universal
classes, and let the families of a pairing be, from some gap between the levels on, the families
of the products. If one class of the step moves the bottom classes, through the families of the
changes of the left window, to the products with one nonzero class, then the Künneth formula gives
the normalisation of the left unit.

The system is abstract: at the windows of graphs the equations of objects hold by definition.

## Main results

* `LanglandsSatake.PairingWindows.isLeftNormalisedFamily_of_closure`
-/

noncomputable section

universe w v v' v'' u u₁ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake.PairingWindows

open _root_.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)] [∀ Q, Linear k (M Q)]
  [∀ {Q R : V} (f : Q ⟶ R), Functor.Linear k (Φ.pull f)]
  [∀ {Q R : V} (A : M Q), Functor.Linear k ((E.ext Q R).obj A)]
  [∀ {Q R : V} (B : M R), Functor.Linear k ((E.ext Q R).flip.obj B)]
  {N : AssociatorSystem E} {pts : PointProducts N}
  [∀ Q R, IsIso (pts.iota Q R)] [∀ {Q R S : V} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S)
    (e : g ≫ f = h) (K : M S), IsIso ((Φ.compMap g f h e).app K)]
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b)) (μ : MultFamily E O)
  (K : ∀ {a b c : ℕ} (Z : S a c) (Y : S b c) (Y' : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj Y)).obj ((L a b).obj Y')) n))
  (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
  (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {Y : S b c} {Y' : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z Y Y' → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' Y Y')
  (hpost : ∀ {a b c : ℕ} {Z : S a c} {Y Y₁ : S b c} {Y' Y₁' : S a b} (f : Y ⟶ Y₁) (g : Y' ⟶ Y₁')
      {x}, x ∈ K Z Y Y' → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z Y₁ Y₁')
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}
  {R : Window.Realisation U.product (ρ.SatakeCategory P)}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h) (T : R.Closure)
  (hμ : IsAssociativeMult N μ) (obj : ρ.SatakeCategory P → ∀ a b, M (O a b))
  (hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
  (hobjL : ∀ {a b : ℕ} (h : a ≤ b) (A : ρ.SatakeCategory P) (hA : R.lev A ≤ b - a),
    (L a b).obj ((L' h).obj ⟨A, hA⟩) = obj A a b)
  (hhom : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b)
    (hA : R.lev A ≤ b - a) (hB : R.lev B ≤ b - a), n ≤ b →
      (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍ hom f a b)
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b))]
  [∀ a b c e, IsIso (N.assocV (O c e) (O b c) (O a b))]

include hG hγ hobjL hhom in
/-- **The normalisation of the left unit** of the monoidal structure of a closure: the classes `ψ`
are eventually the families of the products, and the step moves, through the
families of the changes of the left window, the bottom classes to the products with one nonzero class. -/
theorem isLeftNormalisedFamily_of_closure :
    letI := T.monoidalCategory
    ∀ {psi : PsiFamily μ obj} (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi)
      (ha : IsAssociativeFamily hom hμ psi)
      (_ : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c (hB : a + R.gap B ≤ b)
        (hA : b + R.gap A ≤ c), a + n ≤ b → b + n ≤ c →
          psi A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA)
      (bottom : FamilyBottom P ρ γ pts obj)
      (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
      (good : ∀ Q : V, ObjectProperty (M Q))
      (_ : ∀ {Q Q' : V} {A : M Q} {B : M Q'}, good Q A → good Q' B →
        good ((E.tensor.obj Q).obj Q') (((E.ext Q Q').obj A).obj B))
      (_ : ∀ {Q Q' : V} {A : M Q} {B : M Q'}, good Q A → good Q' B → ∀ n,
        Function.Bijective (ExtExternal.product (k := k) (E.ext Q Q') A
          ((Φ.pull (pts.terminal.from Q')).obj pts.O) B
          ((Φ.pull (pts.terminal.from Q)).obj pts.O) n))
      (_ : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (O a b) (obj A a b))
      (_ : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
        gradedPostLinear k _ (hom f 0 b) (bottom A b x) =
          bottom B b (((ρ.cohomology P γ).map f).hom x))
      (_ : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Injective (bottom A b))
      (_ : Function.Bijective fun r : k => r • unit)
      (_ : HasFamilyTransports P ρ γ hμ he hn ha bottom)
      (D : ∀ c, M (O c (c + 1))) (_ : ∃ n, ∀ c, n ≤ c → good (O c (c + 1)) (D c))
      (_ : ∀ c {Q Q' : V} (B : M Q) (B' : M Q'), IsIso (N.assocM (D c) B B'))
      (w : ∀ c n, Ext.{w} ((Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O) (D c) n)
      (_ : ∃ n, ∀ c, n ≤ c → w c ≠ 0)
      (_ : ∀ left : ∀ (A : ρ.SatakeCategory P) (b c n : ℕ),
          Ext.{w} ((Φ.pull (μ 0 b c)).obj (obj A 0 c))
            (((E.ext _ _).obj (obj R.one b c)).obj (obj A 0 b)) n,
        (∀ A b c (hb : 0 < b) (hc : b < c) (hA : R.lev A ≤ b - 0),
          left A b c ≍ N.leftFamily O L μ K hpent hpre hpost η hb hc hA) →
        ∃ κ : ∀ c n, Ext.{w} (obj R.one c (c + 1)) (D c) n, (∀ c, IsEven (κ c)) ∧
          ∀ A, ∃ n, ∀ c, n ≤ c → ∀ x,
            gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
                (left A c (c + 1)) (bottom A (c + 1) x)) (E.extClasses (κ c) (gradedOf (𝟙 _))) =
              E.pointBox (pts.iota _ _) (w c) (bottom A c x)),
      IsLeftNormalisedFamily P ρ γ hμ he hn ha bottom unit := by
  let := T.monoidalCategory
  intro psi he hn ha hψ bottom unit good hext hKb hobj bottom_natural bottom_injective
    unit_bijective transport D hD hM w hw hstep
  obtain ⟨left, q, hleft, heven, hq, hfamily, hassoc⟩ := N.exists_left_classes O L μ K hpent hpre
    hpost η T hμ obj hom hobjL hhom psi hψ
  obtain ⟨κ, hκ, h⟩ := hstep left hfamily
  have : ∀ (A B D : ρ.SatakeCategory P) (a b c e : ℕ),
      IsIso (N.assocM ((ofFamilies pts μ hom hμ psi he hn ha).obj A c e)
        ((ofFamilies pts μ hom hμ psi he hn ha).obj B b c)
        ((ofFamilies pts μ hom hμ psi he hn ha).obj D a b)) :=
    fun A B D a b c e => inferInstanceAs (IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b)))
  have : ∀ a b c e : ℕ, IsIso (N.assocV ((ofFamilies pts μ hom hμ psi he hn ha).space c e)
      ((ofFamilies pts μ hom hμ psi he hn ha).space b c)
      ((ofFamilies pts μ hom hμ psi he hn ha).space a b)) :=
    fun a b c e => inferInstanceAs (IsIso (N.assocV (O c e) (O b c) (O a b)))
  exact isLeftNormalised_of_kunneth hG P ρ γ hγ (ofFamilies pts μ hom hμ psi he hn ha) bottom
    unit good hext hKb hobj bottom_natural bottom_injective unit_bijective transport left hleft
    heven q hq hassoc D hD hM κ hκ w hw h

end SatakePackage.LanglandsSatake.PairingWindows

end
