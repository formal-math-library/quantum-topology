/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GraphClassCategory
import Canon.Lemmas.LanglandsSatake.Convolution.WindowStep
import Canon.Lemmas.LanglandsSatake.Fibre.PairingFamilies

/-!
# Normalised steps of the transition

Isomorphisms of functors between the windows of consecutive levels are normalised when, out of the
point, they move the classes raised by one class, followed by one even class on the first factor, to
the products of one nonzero class with the classes.  They exist when every level has a normalised
comparison and comparisons give transitions of the members.

Naming these properties keeps the equations of classes over variables, where types are cheap to
compare; the pairing of the windows is a variable, so that they hold for every spelling of it.

## Main definitions

* `SatakeTheory.HasStepAt`, `SatakeTheory.HasTransitionAt`: the conditions at one level.
* `SatakeTheory.IsNormalisedStep`, `SatakeTheory.HasNormalisedIso`

## Main results

* `SatakeTheory.HasStepAt.of_heq`: a normalised comparison at a level, in another spelling.
* `SatakeTheory.hasNormalisedIso`
-/

noncomputable section

universe w v v' v'' v₀ v₁ u u' u'' u₀ u₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake
  LanglandsSatake.PairingWindows

namespace SatakeTheory

section Level

universe v₂ v₃ u₃

variable {S₀ : Type u₀} [Category.{v₀} S₀] {S₁ : Type u₁} [Category.{v₁} S₁]
  {A₀ : Type u₂} [Category.{v₂} A₀] [Abelian A₀] [HasExt.{w} A₀]
  {A₁ : Type u₃} [Category.{v₃} A₁] [Abelian A₁] [HasExt.{w} A₁]
  {M₁ : Type u} [Category.{v} M₁] [Abelian M₁] [HasExt.{w} M₁]
  {M₀ : Type u} [Category.{v} M₀] [Abelian M₀] [HasExt.{w} M₀]
  {W : Type u} [Category.{v} W] [Abelian W] [HasExt.{w} W]
  {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
  (LY : M₁) (L₀ : S₀ ⥤ M₀) (L₁ : S₁ ⥤ W)
  (G : W ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (B : M₁ ⥤ M₀ ⥤ D) [∀ M, (B.obj M).Additive] [∀ M, PreservesFiniteLimits (B.obj M)]
  [∀ M, PreservesFiniteColimits (B.obj M)] [∀ N, (B.flip.obj N).Additive]
  [∀ N, PreservesFiniteLimits (B.flip.obj N)] [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  (K : ∀ (Z : S₁) (A : S₀), Set (∀ n, Ext.{w} (G.obj (L₁.obj Z)) ((B.obj LY).obj (L₀.obj A)) n))
  (H : A₀ ⥤ A₁) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (p₁ : A₁ ⥤ W) [p₁.Additive] [PreservesFiniteLimits p₁] [PreservesFiniteColimits p₁]
  (p₀ : A₀ ⥤ M₀) [p₀.Additive] [PreservesFiniteLimits p₀] [PreservesFiniteColimits p₀]
  (inc : S₀ ⥤ A₀) (l : L₀ ≅ inc ⋙ p₀) {O₀ : A₀} {O₁ : A₁} {e : ℕ}
  (γ : Ext.{w} O₁ (H.obj O₀) e) (OP D₁ : M₁) (δ ω : ℕ)

/-- One level has a normalised step when its families are even and a comparison normalises the
universal families of every natural product with `LY`: followed by one class into `D₁` they move the
classes raised by `γ` to the products of one nonzero class with the classes. -/
def HasStepAt : Prop :=
  (∀ Z A, ∀ x ∈ K Z A, IsEven x) ∧ ∀ (T : S₀ ⥤ S₁)
    (ψ : ∀ A n, Ext.{w} (G.obj (L₁.obj (T.obj A))) ((B.obj LY).obj (L₀.obj A)) n),
    (∀ A Z, Set.BijOn (fun f : Z ⟶ T.obj A => gradedPre (G.map (L₁.map f)) (ψ A)) Set.univ
      (K Z A)) →
    (∀ {A A' : S₀} (g : A ⟶ A'), gradedPre (G.map (L₁.map (T.map g))) (ψ A') =
      gradedPost (ψ A) ((B.obj LY).map (L₀.map g))) →
    ∀ u : G.obj (p₁.obj O₁) ≅ (B.obj OP).obj (p₀.obj O₀),
    ∃ (n : ℕ) (hn : n + δ = ω) (ε : T ⋙ L₁ ≅ inc ⋙ H ⋙ p₁) (κ : Ext.{w} LY D₁ δ)
      (w : Ext.{w} OP D₁ (ω + e)),
      w ≠ 0 ∧ (∀ A m, m ≠ n → ψ A m = 0) ∧
      ∀ (A : S₀) {j r q : ℕ} (z : Ext.{w} O₀ (inc.obj A) j) (hr : e + j = r) (hq : r + ω = q),
        (((γ.comp (z.mapExactFunctor H) hr).mapExactFunctor p₁).mapExactFunctor G).comp
          ((Ext.mk₀ (G.map (ε.inv.app A))).comp ((ψ A n).comp
            ((κ.mapExactFunctor (B.flip.obj (L₀.obj A))).comp
              (Ext.mk₀ ((B.obj D₁).map (l.hom.app A))) (add_zero _)) hn) (zero_add _)) hq =
          (Ext.mk₀ u.hom).comp ((w.mapExactFunctor (B.flip.obj (p₀.obj O₀))).comp
            ((z.mapExactFunctor p₀).mapExactFunctor (B.obj D₁)) rfl)
            (show 0 + (ω + e + j) = q by omega)

end Level

section Transition

variable {S₀ : Type u₀} [Category.{v₀} S₀] {S₁ : Type u₁} [Category.{v₁} S₁]
  {A₀ A₁ W B₀ B₁ : Type*} [Category* A₀] [Category* A₁] [Category* W] [Category* B₀] [Category* B₁]
  (L₁ : S₁ ⥤ W) (H : A₀ ⥤ A₁) (p₁ : A₁ ⥤ W) (inc₀ : S₀ ⥤ A₀) (inc₁ : S₁ ⥤ A₁)
  (l₁ : L₁ ≅ inc₁ ⋙ p₁) (mem₀ : B₀ ⥤ S₀) (mem₁ : B₁ ⥤ S₁) (levInc : B₀ ⥤ B₁)
  (i : ∀ X, H.obj (inc₀.obj (mem₀.obj X)) ⟶ inc₁.obj (mem₁.obj (levInc.obj X)))

/-- The members of two levels have transitions when every functor whose lifts are the inclusion of
levels takes members to members, with lifts given by `i`. -/
def HasTransitionAt : Prop :=
  ∀ (T : S₀ ⥤ S₁) (ε : T ⋙ L₁ ≅ inc₀ ⋙ H ⋙ p₁),
    ∃ s : mem₀ ⋙ T ≅ levInc ⋙ mem₁, ∀ X, L₁.map (s.hom.app X) =
      ε.hom.app (mem₀.obj X) ≫ p₁.map (i X) ≫ l₁.inv.app (mem₁.obj (levInc.obj X))

end Transition

section Spellings

universe v₂ v₃ u₃

variable {S₀ : Type u₀} [Category.{v₀} S₀] {S₁ : Type u₁} [Category.{v₁} S₁]
  {A₀ : Type u₂} [Category.{v₂} A₀] [Abelian A₀] [HasExt.{w} A₀]
  {A₁ : Type u₃} [Category.{v₃} A₁] [Abelian A₁] [HasExt.{w} A₁]
  {H : A₀ ⥤ A₁} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {inc : S₀ ⥤ A₀} {O₀ : A₀} {O₁ : A₁} {e : ℕ} {γ : Ext.{w} O₁ (H.obj O₀) e} {δ ω : ℕ}

/-- A normalised step of a level does not depend on the spelling of the categories of modules. -/
theorem HasStepAt.of_heq
    {M₁ M₁' M₀ M₀' W W' D D' : Type u} {iM₁ : Category.{v} M₁} {iM₁' : Category.{v} M₁'}
    {iM₀ : Category.{v} M₀} {iM₀' : Category.{v} M₀'} {iW : Category.{v} W}
    {iW' : Category.{v} W'} {iD : Category.{v} D} {iD' : Category.{v} D'}
    {aM₁ : Abelian M₁} {aM₁' : Abelian M₁'} {aM₀ : Abelian M₀} {aM₀' : Abelian M₀'}
    {aW : Abelian W} {aW' : Abelian W'} {aD : Abelian D} {aD' : Abelian D'}
    {_ : HasExt.{w} M₁} {_ : HasExt.{w} M₁'} {_ : HasExt.{w} M₀} {_ : HasExt.{w} M₀'}
    {_ : HasExt.{w} W} {_ : HasExt.{w} W'} {_ : HasExt.{w} D} {_ : HasExt.{w} D'}
    {LY : M₁} {LY' : M₁'} {L₀ : S₀ ⥤ M₀} {L₀' : S₀ ⥤ M₀'} {L₁ : S₁ ⥤ W} {L₁' : S₁ ⥤ W'}
    {G : W ⥤ D} {_ : G.Additive} {_ : PreservesFiniteLimits G} {_ : PreservesFiniteColimits G}
    {G' : W' ⥤ D'} {_ : G'.Additive} {_ : PreservesFiniteLimits G'}
    {_ : PreservesFiniteColimits G'}
    {B : M₁ ⥤ M₀ ⥤ D} {_ : ∀ M, (B.obj M).Additive} {_ : ∀ M, PreservesFiniteLimits (B.obj M)}
    {_ : ∀ M, PreservesFiniteColimits (B.obj M)} {_ : ∀ N, (B.flip.obj N).Additive}
    {_ : ∀ N, PreservesFiniteLimits (B.flip.obj N)}
    {_ : ∀ N, PreservesFiniteColimits (B.flip.obj N)}
    {B' : M₁' ⥤ M₀' ⥤ D'} {_ : ∀ M, (B'.obj M).Additive}
    {_ : ∀ M, PreservesFiniteLimits (B'.obj M)} {_ : ∀ M, PreservesFiniteColimits (B'.obj M)}
    {_ : ∀ N, (B'.flip.obj N).Additive} {_ : ∀ N, PreservesFiniteLimits (B'.flip.obj N)}
    {_ : ∀ N, PreservesFiniteColimits (B'.flip.obj N)}
    {K : ∀ (Z : S₁) (A : S₀), Set (∀ n, Ext.{w} (G.obj (L₁.obj Z)) ((B.obj LY).obj (L₀.obj A)) n)}
    {K' : ∀ (Z : S₁) (A : S₀),
      Set (∀ n, Ext.{w} (G'.obj (L₁'.obj Z)) ((B'.obj LY').obj (L₀'.obj A)) n)}
    {p₁ : A₁ ⥤ W} {_ : p₁.Additive} {_ : PreservesFiniteLimits p₁} {_ : PreservesFiniteColimits p₁}
    {p₁' : A₁ ⥤ W'} {_ : p₁'.Additive} {_ : PreservesFiniteLimits p₁'}
    {_ : PreservesFiniteColimits p₁'}
    {p₀ : A₀ ⥤ M₀} {_ : p₀.Additive} {_ : PreservesFiniteLimits p₀} {_ : PreservesFiniteColimits p₀}
    {p₀' : A₀ ⥤ M₀'} {_ : p₀'.Additive} {_ : PreservesFiniteLimits p₀'}
    {_ : PreservesFiniteColimits p₀'}
    {l : L₀ ≅ inc ⋙ p₀} {l' : L₀' ≅ inc ⋙ p₀'} {OP D₁ : M₁} {OP' D₁' : M₁'}
    (h : HasStepAt LY L₀ L₁ G B K H p₁ p₀ inc l γ OP D₁ δ ω)
    (eM₁ : M₁ = M₁') (eM₀ : M₀ = M₀') (eW : W = W') (eD : D = D')
    (hiM₁ : HEq iM₁ iM₁') (hiM₀ : HEq iM₀ iM₀') (hiW : HEq iW iW') (hiD : HEq iD iD')
    (haM₁ : HEq aM₁ aM₁') (haM₀ : HEq aM₀ aM₀') (haW : HEq aW aW') (haD : HEq aD aD')
    (hLY : HEq LY LY') (hL₀ : HEq L₀ L₀') (hL₁ : HEq L₁ L₁') (hG : HEq G G') (hB : HEq B B')
    (hK : HEq K K') (hp₁ : HEq p₁ p₁') (hp₀ : HEq p₀ p₀') (hl : HEq l l') (hOP : HEq OP OP')
    (hD₁ : HEq D₁ D₁') :
    HasStepAt LY' L₀' L₁' G' B' K' H p₁' p₀' inc l' γ OP' D₁' δ ω := by
  subst eM₁ eM₀ eW eD hiM₁ hiM₀ hiW hiD haM₁ haM₀ haW haD hLY hL₀ hL₁ hG hB hK hp₁ hp₀ hl hOP hD₁
  exact h

end Spellings

section Step

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u₁ + 1)} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ Q, HasExt.{w} (M Q)] [∀ Q, EnoughInjectives (M Q)]
  (N : AssociatorSystem E) (pts : PointProducts N)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b)) (μ : MultFamily E O)
  (K : ∀ {a b c : ℕ} (Z : S a c) (Y : S b c) (Y' : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj Y)).obj ((L a b).obj Y')) n))
  {A₀ : ℕ → Type u₀} [∀ c, Category.{v₀} (A₀ c)] [∀ c, Abelian (A₀ c)]
  [∀ c, HasExt.{w} (A₀ c)] (F : ∀ c, A₀ c ⥤ A₀ (c + 1)) [∀ c, (F c).Additive]
  [∀ c, PreservesFiniteLimits (F c)] [∀ c, PreservesFiniteColimits (F c)]
  (p : ∀ c, A₀ c ⥤ M (O 0 c)) [∀ c, (p c).Additive] [∀ c, PreservesFiniteLimits (p c)]
  [∀ c, PreservesFiniteColimits (p c)] (inc : ∀ c, S 0 c ⥤ A₀ c)
  (l : ∀ c, L 0 c ≅ inc c ⋙ p c) {O₀ : ∀ c, A₀ c} {e : ℕ → ℕ}
  (g : ∀ c, Ext.{w} (O₀ (c + 1)) ((F c).obj (O₀ c)) (e c))
  (κ₀ : ∀ c, (Φ.pull (pts.terminal.from (O 0 c))).obj pts.O ≅ (p c).obj (O₀ c))
  (D : ∀ c, M (O c (c + 1)))
  {C : Type u₂} [Category.{v₁} C] {lev : C → ℕ}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below lev (b - a) ⥤ S a b)}
  (i : ∀ c (X : Window.Below lev (c - 0)),
    (F c).obj ((inc c).obj ((L' c.zero_le).obj X)) ⟶
      (inc (c + 1)).obj ((L' (c + 1).zero_le).obj
        ⟨X.obj, Nat.le_trans X.property (Nat.sub_le_sub_right (Nat.le_succ c) 0)⟩))

variable {W : Window.ClassCategory S Φ.Classes} {U : W.pairing.Universal} {Y : ∀ c, S c (c + 1)}
  (s : ∀ c, L' c.zero_le ⋙ (U.product.tensor 0 c (c + 1)).obj (Y c) ≅
    ObjectProperty.ιOfLE (fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙
      L' (c + 1).zero_le)

/-- The pairing `W` is that of the kinds `K`, and the isomorphisms `s` are **normalised** on raised
classes out of the point: followed by one even class, they make the raised classes the products of
one nonzero class with the classes. -/
def IsNormalisedStep : Prop :=
  ∃ (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
    (hpost : AssociatorSystem.IsPostStable E O L μ K)
    (hW : N.classCategory O L μ K hpent hpre hpost = W), by
  subst hW
  exact ∃ (κ : ∀ c n, Ext.{w} ((L c (c + 1)).obj (Y c)) (D c) n)
    (w : ∀ c n, Ext.{w} ((Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O) (D c) n),
    (∀ c, IsEven (κ c)) ∧ (∀ c, w c ≠ 0) ∧
    ∀ c X (Z : ∀ j, Ext.{w} (O₀ c) ((inc c).obj ((L' c.zero_le).obj X)) j),
      gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
          (gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map ((s c).inv.app X)))
            (N.classFamily O L μ K hpent hpre hpost (U.class' (Y c) ((L' c.zero_le).obj X))))
          (gradedPre (κ₀ (c + 1)).hom (gradedPost (gradedMap (p (c + 1))
            (gradedPost (gradedComp (gradedSingle (g c)) (gradedMap (F c) Z)) (i c X)))
            ((l (c + 1)).inv.app _))))
        (E.extClasses (κ c) (gradedOf (𝟙 _))) =
      E.pointBox (pts.iota _ _) (w c)
        (gradedPre (κ₀ c).hom (gradedPost (gradedMap (p c) Z) ((l c).inv.app _)))

omit s in
variable (U Y) in
/-- There are normalised isomorphisms of the products with `Y` and the functors one level up. -/
def HasNormalisedIso : Prop :=
  ∃ s, IsNormalisedStep N pts O L μ K F p inc l g κ₀ D i (U := U) (Y := Y) s

omit s in
/-- **Normalised isomorphisms exist** when every level has a normalised comparison and comparisons
give transitions of the members. -/
theorem hasNormalisedIso [∀ P Q, IsIso (pts.iota P Q)]
    [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
      IsIso ((Φ.compMap g f h e).app K)] {OP : ∀ c, M (O c (c + 1))}
    (κ₁ : ∀ c, (Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O ≅ OP c)
    (Y : ∀ c, S c (c + 1)) {δ ω : ℕ → ℕ} (hδ : ∀ c, Even (δ c))
    (hat : ∀ c, HasStepAt ((L c (c + 1)).obj (Y c)) (L 0 c) (L 0 (c + 1)) (Φ.pull (μ 0 c (c + 1)))
      (E.ext _ _) (fun Z A => K Z (Y c) A) (F c) (p (c + 1)) (p c) (inc c) (l c) (g c) (OP c) (D c)
      (δ c) (ω c))
    (htrans : ∀ c, HasTransitionAt (L 0 (c + 1)) (F c) (p (c + 1)) (inc c) (inc (c + 1)) (l (c + 1))
      (L' c.zero_le) (L' (c + 1).zero_le)
      (ObjectProperty.ιOfLE fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0))
      (i c))
    (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
    (hpost : AssociatorSystem.IsPostStable E O L μ K)
    (hW : N.classCategory O L μ K hpent hpre hpost = W) (U : W.pairing.Universal) :
    HasNormalisedIso N pts O L μ K F p inc l g κ₀ D i U Y := by
  subst hW
  obtain ⟨s, κ, w, h⟩ := N.exists_windowStep O L μ K hpent hpre hpost (U := U) pts F p inc l g κ₀ D
    (fun c => L' c.zero_le)
    (fun c => ObjectProperty.ιOfLE fun _ h =>
      Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0)) i κ₁ Y hδ
    (fun Z A => (hat _).1 Z A) (fun c => (hat c).2) htrans
  exact ⟨s, hpent, hpre, hpost, rfl, κ, w, h⟩

end Step

end SatakeTheory

end
