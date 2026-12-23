import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.ProductClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.RestrictedFamilies

/-!
# Classes of products on parts of the windows

Let a natural associative family of classes on the windows of stable systems be given, such that the
restrictions to parts of the windows are universal in one degree.  Then the restrictions are classes
of the products of the systems on these parts.

## Main definitions

* `SatakeTheory.ProductClasses.ofRestrictFamily`
-/

noncomputable section

universe t w v v' u u'

open CategoryTheory Limits Abelian MonoidalCategory LanglandsSatake LanglandsSatake.PairingWindows
  StableSystem

namespace SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {k : Type t} [Field k] [∀ P, EnoughInjectives (M P)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  {N : AssociatorSystem E} {C : ℕ → Type*} [∀ n, Category (C n)] [∀ n, Preadditive (C n)]
  [∀ n, Linear k (C n)] {T : ∀ n, C n ⥤ C (n + 1)} [∀ n, (T n).Additive] [∀ n, (T n).Linear k]
  {O : ObjectProperty (StableSystemCat k T)} [MonoidalCategory O.FullSubcategory]
  {space Y : ℕ → ℕ → V} {mult : MultFamily E space} {L : ∀ a b, C b ⥤ M (space a b)}
  {hom : ∀ {A B : O.FullSubcategory}, (A ⟶ B) → ∀ a b, (L a b).obj (StableSystem.obj A.obj b) ⟶
    (L a b).obj (StableSystem.obj B.obj b)}
  {ι : ∀ a b, Y a b ⟶ space a b} [∀ a b, Mono (ι a b)]
  {μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  {psi : PsiFamily mult fun (A : O.FullSubcategory) a b => (L a b).obj (StableSystem.obj A.obj b)}
  {d : ℕ → ℕ → ℕ → ℕ} {p : ℕ → ℕ → ∀ c, C c → Prop}

/-- **The classes of products on parts of the windows**: restrictions of a natural associative
family, if they are universal in one degree. -/
def ProductClasses.ofRestrictFamily
    (hrep : ∀ {A B : O.FullSubcategory} (f : A ⟶ B), ∃ fs : compatibleFamilies k A.obj B.obj,
      Hom.mk fs = f.hom ∧ ∀ a b, hom f a b = (L a b).map (fs.1 b))
    (hι : ∀ {a b c} (hab : a ≤ b) (hbc : b ≤ c),
      μ hab hbc ≫ ι a c = E.tmap (ι b c) (ι a b) ≫ mult a b c)
    (hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
      N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
        E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce))
    (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi) {hm : IsAssociativeMult N mult}
    (ha : IsAssociativeFamily hom hm psi) (hu : ∀ A B : O.FullSubcategory, ∃ n, ∀ a b c
      (hab : a + n ≤ b) (hbc : b + n ≤ c), IsUniversalInDegree
        ((L a c ⋙ Φ.pull (ι a c)) ⋙ Φ.pull (μ (by omega) (by omega)))
          (restrictFamily hι psi A B (by omega : a ≤ b) (by omega : b ≤ c)) (d a b c) (p a b c))
    (hp : ∀ A : O.FullSubcategory, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      p a b c (StableSystem.obj A.obj c)) :
    ProductClasses N hμ d O fun a b => L a b ⋙ Φ.pull (ι a b) where
  toExt A B a b c hab hbc := restrictFamily hι psi A B hab hbc (d a b c)
  natural f g fs gs hs hf hg hfg :=
    exists_restrictFamily_natural_of_families hrep hι hn _ _ _ _ f g fs gs hs hf hg hfg d
  assoc := exists_restrictFamily_associated_of_families hrep hι he ha
    (fun A B => (hu A B).imp fun n h a b c hab hbc => (h a b c hab hbc).eq_zero) hμ
  injective A B S := by
    obtain ⟨n, h⟩ := hu A B
    obtain ⟨m, hm⟩ := hp S
    exact ⟨n + m, fun a b c hab hbc => ((h a b c (by omega) (by omega)).bijective _
      (hm a b c (by omega) (by omega))).1⟩

end SatakeTheory
