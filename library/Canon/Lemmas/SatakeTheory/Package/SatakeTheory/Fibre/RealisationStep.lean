import Canon.Lemmas.LanglandsSatake.Window.RealisationOfUnit
import Canon.Lemmas.SatakeTheory.Convolution.FunctorStep
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.NormalisedStep
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.StepNormalised

/-!
# The step of a realisation from an isomorphism of functors

Let isomorphisms of functors between the windows of consecutive levels be normalised on raised
classes out of the point, and let the bottom classes of the objects come from one family at each
level, those one level up from the raised family.  Then the realisation whose step these
isomorphisms give has a normalised step.

## Main definitions

* `SatakeTheory.IsRaisedBottom`

## Main results

* `SatakeTheory.hasNormalisedStep_ofUnit`, `SatakeTheory.exists_hasNormalisedStep_ofUnit`
-/

noncomputable section

universe w v v' v'' v₀ v₁ u₀ u₁ u₂ u₃ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows

namespace SatakePackage.SatakeTheory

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

/-- The bottom classes of the objects come, from some level on, from one family at the level, and
those one level up from the raised family. -/
def IsRaisedBottom {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)} {B : C → Type u₃}
    (bottom : ∀ (A : C) (b : ℕ), B A →
      ∀ n, Ext.{w} ((Φ.pull (pts.terminal.from (space 0 b))).obj pts.O) (obj A 0 b) n) : Prop :=
  ∀ A, ∃ n, ∀ c, n ≤ c → ∀ (hA : lev A ≤ c - 0) (x : B A),
    ∃ Z : ∀ j, Ext.{w} (O₀ c) ((inc c).obj ((L' c.zero_le).obj ⟨A, hA⟩)) j,
      bottom A c x ≍ gradedPre (κ₀ c).hom (gradedPost (gradedMap (p c) Z)
        ((l c).inv.app ((L' c.zero_le).obj ⟨A, hA⟩))) ∧
      bottom A (c + 1) x ≍ gradedPre (κ₀ (c + 1)).hom (gradedPost (gradedMap (p (c + 1))
        (gradedPost (gradedComp (gradedSingle (g c)) (gradedMap (F c) Z)) (i c ⟨A, hA⟩)))
        ((l (c + 1)).inv.app ((L' (c + 1).zero_le).obj
          ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)⟩)))

variable {W : Window.ClassCategory S Φ.Classes} {U : W.pairing.Universal}

section Realisation

variable {one : C} {hone : lev one = 0} {Lr : ∀ a b, Window.Below lev (b - a) ⥤ S a b}
  {hL : ∀ c, 0 < c → ∀ A B : Window.Below lev (c - 0),
    Function.Bijective fun f : A ⟶ B => (Lr 0 c).map f}
  {J : ∀ {a b : ℕ}, a < b → (S a b ⥤ S 0 b)}
  {hJ : ∀ {a b : ℕ} (h : a < b) (X Y : S a b), Function.Bijective fun f : X ⟶ Y => (J h).map f}
  {ι : ∀ {a b : ℕ} (h : a < b), Lr a b ⋙ J h ≅
    ObjectProperty.ιOfLE (show (fun A => lev A ≤ b - a : ObjectProperty C) ≤
      (fun A => lev A ≤ b - 0 : ObjectProperty C) from
        fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_left (Nat.zero_le a) b)) ⋙ Lr 0 b}
  {β : ∀ {a b : ℕ} (_ : 0 < a) (h : a < b),
    (U.product.tensor 0 a b).flip.obj ((Lr 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅ J h}
  (η : ∀ {a b : ℕ} (h : a ≤ b), Lr a b ≅ L' h)
  (s : ∀ c, L' c.zero_le ⋙
      (U.product.tensor 0 c (c + 1)).obj ((Lr c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
    ObjectProperty.ιOfLE (fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙
      L' (c + 1).zero_le)

/-- **The realisation with the step of normalised isomorphisms** has a normalised step on raised
bottom classes. -/
theorem hasNormalisedStep_ofUnit
    (hs : IsNormalisedStep N pts O L μ K F p inc l g κ₀ D i s)
    {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)} {B : C → Type u₃}
    {bottom : ∀ (A : C) (b : ℕ), B A →
      ∀ n, Ext.{w} ((Φ.pull (pts.terminal.from (space 0 b))).obj pts.O) (obj A 0 b) n}
    (hbot : IsRaisedBottom N pts O L F p inc l g κ₀ i bottom) :
    HasNormalisedStep N pts O L μ K
      (R := Window.Realisation.ofUnit U.product lev one hone Lr hL J hJ ι β
        (fun b _ A hA => U.product.functorStep η s b A hA)
        fun b _ A B f => U.product.functorStep_naturality η s b A B f) η D bottom := by
  obtain ⟨hpent, hpre, hpost, hW, hs⟩ := hs
  subst hW
  obtain ⟨κ, w, hκ, hw, hs⟩ := hs
  refine ⟨hpent, hpre, hpost, rfl, s, κ, w, fun c hc A hA => rfl, hκ, hw, fun A => ?_⟩
  obtain ⟨n, hn⟩ := hbot A
  refine ⟨n, fun c hc hA x => ?_⟩
  obtain ⟨Z, h₀, h₁⟩ := hn c hc hA x
  exact ⟨_, _, h₀, h₁, hs c ⟨A, hA⟩ Z⟩

/-- **A realisation has a normalised step** for some step when normalised isomorphisms exist. -/
theorem exists_hasNormalisedStep_ofUnit
    (hs : HasNormalisedIso N pts O L μ K F p inc l g κ₀ D i U
      fun c => (Lr c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
    {space : ℕ → ℕ → V} {obj : C → ∀ a b, M (space a b)} {B : C → Type u₃}
    {bottom : ∀ (A : C) (b : ℕ), B A →
      ∀ n, Ext.{w} ((Φ.pull (pts.terminal.from (space 0 b))).obj pts.O) (obj A 0 b) n}
    (hbot : IsRaisedBottom N pts O L F p inc l g κ₀ i bottom) :
    ∃ (step : ∀ (b : ℕ) (_ : 0 < b) (A : C) (hA : lev A ≤ b - 0),
        U.product.prod ((Lr b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
            ((Lr 0 b).obj ⟨A, hA⟩) ≅
          (Lr 0 (b + 1)).obj ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
      (step_naturality : ∀ (b : ℕ) (hb : 0 < b) (A B : Window.Below lev (b - 0)) (f : A ⟶ B),
        U.product.wl _ ((Lr 0 b).map f) ≫ (step b hb B.1 B.2).hom =
          (step b hb A.1 A.2).hom ≫ (Lr 0 (b + 1)).map (ObjectProperty.homMk f.hom)),
      HasNormalisedStep N pts O L μ K
        (R := Window.Realisation.ofUnit U.product lev one hone Lr hL J hJ ι β step step_naturality)
        η D bottom := by
  obtain ⟨s, hs⟩ := hs
  exact ⟨_, _, hasNormalisedStep_ofUnit N pts O L μ K F p inc l g κ₀ D i η s hs hbot⟩

end Realisation

end SatakePackage.SatakeTheory

end
