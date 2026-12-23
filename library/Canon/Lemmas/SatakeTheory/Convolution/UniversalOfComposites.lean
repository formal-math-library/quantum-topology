/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryNonempty

/-!
# Universal pairings from composites with universal families

For lifted windows with classes of given kinds let following the product of a universal family
with an object, and that followed by the associativity, be bijections onto sets of threefold
classes, and the latter be injective on these sets.  Then the pairing has universal classes.

## Main results

* `SatakeTheory.exists_family_of_universal`
* `SatakeTheory.nonempty_universal_of_composites`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake
  LanglandsSatake.PullbackSystem LanglandsSatake.PullbackSystem.Classes

namespace SatakeTheory

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} {N : AssociatorSystem E}
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → V}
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

variable (L μ K) in
/-- A family universal among those of its kind on the windows. -/
def IsUniversalFamily {a b c : ℕ} (A : S b c) (B : S a b) (T : S a c)
    (ψ : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj T))
      (((E.ext _ _).obj ((L b c).obj A)).obj ((L a b).obj B)) n) : Prop :=
  ψ ∈ K T A B ∧ ∀ Z : S a c, Set.BijOn
    (fun f : Z ⟶ T => gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) ψ) Set.univ (K Z A B)

variable (L μ K) in
/-- The maps of graded classes of the families of the given kind. -/
def kindHoms {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b) :
    Set ((⟨O a c, (L a c).obj Z⟩ : Φ.Classes) ⟶
      E.prodObj ⟨O b c, (L b c).obj X⟩ ⟨O a b, (L a b).obj Y⟩) :=
  {p | ∃ x, ∃ hx : IsEven x, x ∈ K Z X Y ∧ p = classHom (μ a b c) x hx}

/-- **A universal class is the map of a universal family.** -/
theorem exists_family_of_universal {a b c : ℕ} {A : S b c} {B : S a b} {T : S a c}
    (heven : ∀ Z : S a c, ∀ x ∈ K Z A B, IsEven x)
    (p : {p // p ∈ (N.classCategory O L μ K hpent hpre hpost).classes T A B})
    (hp : ∀ Z, Function.Bijective fun f : Z ⟶ T =>
      (N.classCategory O L μ K hpent hpre hpost).pairing.pre f p) :
    ∃ (ψ : _) (hψ : IsEven ψ), IsUniversalFamily L μ K A B T ψ ∧
      p.1 = classHom (μ a b c) ψ hψ := by
  obtain ⟨_, ψ, hψ, hψK, rfl⟩ := p
  exact ⟨ψ, hψ, ⟨hψK, fun Z =>
    (N.bijective_pre_iff_bijOn O L μ K hpent hpre hpost hψ hψK Z (heven Z)).1 (hp Z)⟩, rfl⟩

include hpent hpre hpost in
/-- **Universal classes from the composites with universal families.** -/
theorem nonempty_universal_of_composites [∀ a b, HasZeroObject (S a b)]
    [∀ a b, HasZeroMorphisms (S a b)] [∀ a b, (L a b).PreservesZeroMorphisms]
    (hS : ∀ a b, ¬a ≤ b → ∀ X : S a b, IsZero ((L a b).obj X))
    (hne : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), ∃ x, x ∈ K Z X Y)
    (heven : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (Z : S a c) (X : S b c) (Y : S a b),
      ∀ x ∈ K Z X Y, IsEven x)
    (huniv : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (X : S b c) (Y : S a b),
      ∃ T ψ, IsUniversalFamily L μ K X Y T ψ)
    (hμ : ∀ a b c d, N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    (image : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
      Set ((⟨O a d, (L a d).obj Z⟩ : Φ.Classes) ⟶
        E.prodObj (E.prodObj ⟨O c d, (L c d).obj A⟩ ⟨O b c, (L b c).obj B⟩)
          ⟨O a b, (L a b).obj C⟩))
    (himage : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
      ∀ q ∈ image Z A B C, Hom.base q = E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    (hwr : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
      (T : S b d) (ψ) (hψ : IsEven ψ), IsUniversalFamily L μ K A B T ψ → ∀ Z : S a d,
        Set.BijOn (fun q => q ≫ E.prodHom (classHom (μ b c d) ψ hψ)
          (𝟙 (⟨O a b, (L a b).obj C⟩ : Φ.Classes))) (kindHoms L μ K Z T C) (image Z A B C))
    (hwl : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
      (T : S a c) (ψ) (hψ : IsEven ψ), IsUniversalFamily L μ K B C T ψ → ∀ Z : S a d,
        Set.BijOn (fun q => q ≫ E.prodHom (𝟙 (⟨O c d, (L c d).obj A⟩ : Φ.Classes))
          (classHom (μ a b c) ψ hψ) ≫ N.assoc (⟨O c d, (L c d).obj A⟩ : Φ.Classes)
            ⟨O b c, (L b c).obj B⟩ ⟨O a b, (L a b).obj C⟩) (kindHoms L μ K Z A T) (image Z A B C))
    (hthree : ∀ {a b c d e : ℕ}, a ≤ b → b ≤ c → c ≤ d → d ≤ e → ∀ (A : S d e) (B : S c d)
      (C : S b c) (D : S a b) (T : S a c) (ψ) (hψ : IsEven ψ),
      IsUniversalFamily L μ K C D T ψ → ∀ Z : S a e,
        Set.InjOn (fun q => q ≫ E.prodHom
          (𝟙 (E.prodObj ⟨O d e, (L d e).obj A⟩ ⟨O c d, (L c d).obj B⟩ : Φ.Classes))
          (classHom (μ a b c) ψ hψ) ≫ N.assoc
            (E.prodObj ⟨O d e, (L d e).obj A⟩ ⟨O c d, (L c d).obj B⟩ : Φ.Classes)
            ⟨O b c, (L b c).obj C⟩ ⟨O a b, (L a b).obj D⟩) (image Z A B T)) :
    Nonempty (N.classCategory O L μ K hpent hpre hpost).pairing.Universal := by
  refine N.nonempty_universal_classCategory_of_nonempty O L μ K hpent hpre hpost hS hne heven
    (fun hab hbc X Y => ?_) hμ image himage ?_ ?_ ?_
  · obtain ⟨T, ψ, hψ, h⟩ := huniv hab hbc X Y
    exact ⟨T, ψ, hψ, h⟩
  · intro a b c d hab hbc hcd A B C T p hp Z
    obtain ⟨ψ, hψ, hu, e⟩ := exists_family_of_universal (fun Z => heven hbc hcd Z A B) p hp
    rw [e]
    exact hwr hab hbc hcd A B C T ψ hψ hu Z
  · intro a b c d hab hbc hcd A B C T p hp Z
    obtain ⟨ψ, hψ, hu, e⟩ := exists_family_of_universal (fun Z => heven hab hbc Z B C) p hp
    rw [e]
    exact hwl hab hbc hcd A B C T ψ hψ hu Z
  · intro a b c d e hab hbc hcd hde A B C D T p hp Z
    obtain ⟨ψ, hψ, hu, hp'⟩ := exists_family_of_universal (fun Z => heven hab hbc Z C D) p hp
    rw [hp']
    exact hthree hab hbc hcd hde A B C D T ψ hψ hu Z

end SatakeTheory

end
