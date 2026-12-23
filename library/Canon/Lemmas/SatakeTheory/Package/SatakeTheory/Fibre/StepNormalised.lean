import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryFamilies
import Canon.Lemmas.LanglandsSatake.Window.LeftClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphClassCategory
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MultFamily

/-!
# Steps of a realisation that are normalised

A realisation moves its objects from one level to the next by products with a unit. On classes out
of the point such a step is normalised when it is, up to one even class, the product with one class
that is not zero. The pairing of the windows is a variable here, for proofs that write it in
different ways.

## Main definitions

* `SatakeTheory.HasNormalisedStep`
-/

noncomputable section

universe w v v' v'' v₁ u u₁ u₂ u₃ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake LanglandsSatake.PairingWindows
  SatakePackage.LanglandsSatake.PairingWindows

namespace SatakePackage.SatakeTheory

open SatakePackage

section

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u₁ + 1)} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)]
  (N : AssociatorSystem E) (pts : PointProducts N)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b)) (μ : MultFamily E O)
  (K : ∀ {a b c : ℕ} (Z : S a c) (Y : S b c) (Y' : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj Y)).obj ((L a b).obj Y')) n))
  {W : Window.ClassCategory S Φ.Classes} {U : W.pairing.Universal}
  {C : Type u₂} [Category.{v₁} C] {R : Window.Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)

/-- The pairing `W` is that of the kinds `K`, and the step of the realisation is **normalised** on
the classes `bottom` out of the point: it is given by isomorphisms of functors which, followed by
one even class, make the classes one level up the products of one nonzero class with those at the
level. -/
def HasNormalisedStep (D : ∀ c, M (O c (c + 1))) {space : ℕ → ℕ → V}
    {obj : C → ∀ a b, M (space a b)} {F : C → Type u₃}
    (bottom : ∀ (A : C) (b : ℕ), F A →
      ∀ n, Ext.{w} ((Φ.pull (pts.terminal.from (space 0 b))).obj pts.O) (obj A 0 b) n) : Prop :=
  ∃ (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
    (hpost : AssociatorSystem.IsPostStable E O L μ K)
    (hW : N.classCategory O L μ K hpent hpre hpost = W), by
  subst hW
  exact ∃ (s : ∀ c, L' c.zero_le ⋙ (U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1)) ≅
      ObjectProperty.ιOfLE (fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙
        L' (c + 1).zero_le)
    (κ : ∀ c n, Ext.{w} ((L c (c + 1)).obj (R.unit c (c + 1))) (D c) n)
    (w : ∀ c n, Ext.{w} ((Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O) (D c) n),
    (∀ c (hc : 0 < c) (A : C) (hA : R.lev A ≤ c - 0), (R.step c hc A hA).inv =
      ((η (c + 1).zero_le).hom.app ⟨A, Window.Realisation.lev_le_of_lt c.lt_succ_self hA⟩ ≫
          (s c).inv.app ⟨A, hA⟩) ≫
        ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
          ((η c.zero_le).inv.app ⟨A, hA⟩)) ∧
    (∀ c, IsEven (κ c)) ∧ (∀ c, w c ≠ 0) ∧
    ∀ A, ∃ n, ∀ c, n ≤ c → ∀ (hA : R.lev A ≤ c - 0) (x : F A),
      ∃ (y₀ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 c))).obj pts.O)
          ((L 0 c).obj ((L' c.zero_le).obj ⟨A, hA⟩)) m)
        (y₁ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 (c + 1)))).obj pts.O)
          ((L 0 (c + 1)).obj ((L' (c + 1).zero_le).obj
            ⟨A, Window.Realisation.lev_le_of_lt c.lt_succ_self hA⟩)) m),
        bottom A c x ≍ y₀ ∧ bottom A (c + 1) x ≍ y₁ ∧
        gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
            (gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map ((s c).inv.app ⟨A, hA⟩)))
              (N.classFamily O L μ K hpent hpre hpost
                (U.class' (R.unit c (c + 1)) ((L' c.zero_le).obj ⟨A, hA⟩)))) y₁)
          (E.extClasses (κ c) (gradedOf (𝟙 _))) =
        E.pointBox (pts.iota _ _) (w c) y₀

end

end SatakePackage.SatakeTheory

end
