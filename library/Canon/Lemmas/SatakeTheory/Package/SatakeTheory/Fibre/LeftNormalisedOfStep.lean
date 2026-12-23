import Canon.Lemmas.LanglandsSatake.Convolution.WindowStep
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamiliesLeftNormalised

/-!
# The normalisation of the left unit from the step of the transition

Let the step of the transition of a realisation make the bottom classes of cohomology one level up,
moved by the classes of the products with the distinguished object and followed by one even class,
the products of one nonzero class with the bottom classes.  Then the left unit of the monoidal
structure of a closure is normalised.

## Main results

* `SatakeTheory.isLeftNormalisedFamily_of_step`
* `SatakeTheory.isLeftNormalisedFamily_of_step_of_eq`: for families written on equal spaces.
-/

noncomputable section

universe w v v' v'' u u₁ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

namespace SatakePackage.SatakeTheory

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
  (D : ∀ c, M (O c (c + 1)))
  (κ : ∀ c n, Ext.{w} ((L c (c + 1)).obj (R.unit c (c + 1))) (D c) n) (hκ : ∀ c, IsEven (κ c))
  (w : ∀ c n, Ext.{w} ((Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O) (D c) n)
  (hw : ∀ c, w c ≠ 0)
  (s : ∀ c, L' c.zero_le ⋙ (U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1)) ≅
    ObjectProperty.ιOfLE (fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙
      L' (c + 1).zero_le)
  (hs : ∀ c (hc : 0 < c) (A : ρ.SatakeCategory P) (hA : R.lev A ≤ c - 0), (R.step c hc A hA).inv =
    ((η (c + 1).zero_le).hom.app ⟨A, Window.Realisation.lev_le_of_lt c.lt_succ_self hA⟩ ≫
        (s c).inv.app ⟨A, hA⟩) ≫
      ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
        ((η c.zero_le).inv.app ⟨A, hA⟩))

section

variable (hμ : IsAssociativeMult N μ) (obj : ρ.SatakeCategory P → ∀ a b, M (O a b))
  (hom : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
  (hobjL : ∀ {a b : ℕ} (h : a ≤ b) (A : ρ.SatakeCategory P) (hA : R.lev A ≤ b - a),
    (L a b).obj ((L' h).obj ⟨A, hA⟩) = obj A a b)
  (hhom : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b)
    (hA : R.lev A ≤ b - a) (hB : R.lev B ≤ b - a), n ≤ b →
      (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍ hom f a b)
  [∀ (A B D : ρ.SatakeCategory P) a b c e,
    IsIso (N.assocM (obj A c e) (obj B b c) (obj D a b))]
  [∀ a b c e, IsIso (N.assocV (O c e) (O b c) (O a b))]

include hG hγ hκ hw hs hobjL hhom in
/-- **The normalisation of the left unit** of the monoidal structure of a closure from the step of
the transition, read on the bottom classes. -/
theorem isLeftNormalisedFamily_of_step :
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
      (_ : ∃ n, ∀ c, n ≤ c → good (O c (c + 1)) (D c))
      (_ : ∀ c {Q Q' : V} (B : M Q) (B' : M Q'), IsIso (N.assocM (D c) B B'))
      (_ : ∀ A, ∃ n, ∀ c, n ≤ c → ∀ (hA : R.lev A ≤ c - 0) (x : (ρ.cohomology P γ).obj A),
        ∃ (y₀ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 c))).obj pts.O)
            ((L 0 c).obj ((L' c.zero_le).obj ⟨A, hA⟩)) m)
          (y₁ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 (c + 1)))).obj pts.O)
            ((L 0 (c + 1)).obj ((L' (c + 1).zero_le).obj
              ⟨A, Window.Realisation.lev_le_of_lt c.lt_succ_self hA⟩)) m),
          bottom A c x ≍ y₀ ∧ bottom A (c + 1) x ≍ y₁ ∧
          gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
              (gradedPre ((Φ.pull (μ 0 c (c + 1))).map
                  ((L 0 (c + 1)).map ((s c).inv.app ⟨A, hA⟩)))
                (N.classFamily O L μ K hpent hpre hpost
                  (U.class' (R.unit c (c + 1)) ((L' c.zero_le).obj ⟨A, hA⟩)))) y₁)
            (E.extClasses (κ c) (gradedOf (𝟙 _))) =
          E.pointBox (pts.iota _ _) (w c) y₀),
      IsLeftNormalisedFamily P ρ γ hμ he hn ha bottom unit := by
  let := T.monoidalCategory
  intro psi he hn ha hψ bottom unit good hext hKb hobj bottom_natural bottom_injective
    unit_bijective transport hD hM hbot
  exact isLeftNormalisedFamily_of_closure hG P ρ γ hγ O L μ @K hpent @hpre @hpost @η T hμ obj @hom
    @hobjL hhom he hn ha hψ bottom unit good hext hKb hobj bottom_natural bottom_injective
    unit_bijective transport D hD hM w ⟨0, fun c _ => hw c⟩ fun left hleft =>
      N.exists_windowStep_left O L μ @K hpent @hpre @hpost pts D @η obj @hobjL left hleft
        (X := fun A => (ρ.cohomology P γ).obj A) (fun A b x => bottom A b x) κ hκ w s hs hbot

end

include hG hγ hκ hw hs in
/-- The same for families written on spaces equal to those of the closure. -/
theorem isLeftNormalisedFamily_of_step_of_eq {space : ℕ → ℕ → V} (hspace : space = O)
    {mult : MultFamily E space} (hmult : mult ≍ μ) (hass : IsAssociativeMult N mult)
    (obj' : ρ.SatakeCategory P → ∀ a b, M (space a b))
    (hom' : ∀ {A B : ρ.SatakeCategory P}, (A ⟶ B) → ∀ a b, obj' A a b ⟶ obj' B a b)
    (hobj' : ∀ {a b : ℕ} (h : a ≤ b) (A : ρ.SatakeCategory P) (hA : R.lev A ≤ b - a),
      (L a b).obj ((L' h).obj ⟨A, hA⟩) ≍ obj' A a b)
    (hhom' : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b)
      (hA : R.lev A ≤ b - a) (hB : R.lev B ≤ b - a), n ≤ b →
        (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍
          hom' f a b)
    [∀ (A B D : ρ.SatakeCategory P) a b c e,
      IsIso (N.assocM (obj' A c e) (obj' B b c) (obj' D a b))]
    [∀ a b c e, IsIso (N.assocV (space c e) (space b c) (space a b))] :
    letI := T.monoidalCategory
    ∀ {psi : PsiFamily mult obj'} (he : IsEvenFamily psi) (hn : IsNaturalFamily hom' psi)
      (ha : IsAssociativeFamily hom' hass psi)
      (_ : ∀ A B : ρ.SatakeCategory P, ∃ n, ∀ a b c (hB : a + R.gap B ≤ b)
        (hA : b + R.gap A ≤ c), a + n ≤ b → b + n ≤ c →
          psi A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA)
      (bottom : FamilyBottom P ρ γ pts obj')
      (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
      (good : ∀ Q : V, ObjectProperty (M Q))
      (_ : ∀ {Q Q' : V} {A : M Q} {B : M Q'}, good Q A → good Q' B →
        good ((E.tensor.obj Q).obj Q') (((E.ext Q Q').obj A).obj B))
      (_ : ∀ {Q Q' : V} {A : M Q} {B : M Q'}, good Q A → good Q' B → ∀ n,
        Function.Bijective (ExtExternal.product (k := k) (E.ext Q Q') A
          ((Φ.pull (pts.terminal.from Q')).obj pts.O) B
          ((Φ.pull (pts.terminal.from Q)).obj pts.O) n))
      (_ : ∀ A : ρ.SatakeCategory P, ∃ n, ∀ a b, a + n ≤ b → good (space a b) (obj' A a b))
      (_ : ∀ {A B : ρ.SatakeCategory P} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
        gradedPostLinear k _ (hom' f 0 b) (bottom A b x) =
          bottom B b (((ρ.cohomology P γ).map f).hom x))
      (_ : ∀ A, ∃ n, ∀ b, n ≤ b → Function.Injective (bottom A b))
      (_ : Function.Bijective fun r : k => r • unit)
      (_ : HasFamilyTransports P ρ γ hass he hn ha bottom)
      (_ : ∃ n, ∀ c, n ≤ c → good (O c (c + 1)) (D c))
      (_ : ∀ c {Q Q' : V} (B : M Q) (B' : M Q'), IsIso (N.assocM (D c) B B'))
      (_ : ∀ A, ∃ n, ∀ c, n ≤ c → ∀ (hA : R.lev A ≤ c - 0) (x : (ρ.cohomology P γ).obj A),
        ∃ (y₀ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 c))).obj pts.O)
            ((L 0 c).obj ((L' c.zero_le).obj ⟨A, hA⟩)) m)
          (y₁ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 (c + 1)))).obj pts.O)
            ((L 0 (c + 1)).obj ((L' (c + 1).zero_le).obj
              ⟨A, Window.Realisation.lev_le_of_lt c.lt_succ_self hA⟩)) m),
          bottom A c x ≍ y₀ ∧ bottom A (c + 1) x ≍ y₁ ∧
          gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
              (gradedPre ((Φ.pull (μ 0 c (c + 1))).map
                  ((L 0 (c + 1)).map ((s c).inv.app ⟨A, hA⟩)))
                (N.classFamily O L μ K hpent hpre hpost
                  (U.class' (R.unit c (c + 1)) ((L' c.zero_le).obj ⟨A, hA⟩)))) y₁)
            (E.extClasses (κ c) (gradedOf (𝟙 _))) =
          E.pointBox (pts.iota _ _) (w c) y₀),
      IsLeftNormalisedFamily P ρ γ hass he hn ha bottom unit := by
  subst hspace
  cases hmult
  exact isLeftNormalisedFamily_of_step hG P ρ γ hγ _ L _ @K hpent @hpre @hpost @η T D κ hκ w hw s
    hs hass obj' @hom' (fun h A hA => eq_of_heq (hobj' h A hA)) @hhom'

end SatakePackage.SatakeTheory

end
