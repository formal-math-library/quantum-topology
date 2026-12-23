/-
Natural transformations between functors of two and of three variables, each in a relative
Deligne–Kelly tensor product, are prescribed and detected on the objects `m ⊠ n`.
-/
import Canon.Lemmas.PrTensor.BalancedExtension

/-!
# Transformations of functors of several variables

Let `B`, `B'`, `B''` exhibit `Q`, `Q'`, `Q''` as relative Deligne–Kelly tensor products and
let `F₁`, `F₂` be functors on `Q × Q'`, respectively `Q × Q' × Q''`, cocontinuous and linear
in each variable, with locally presentable target.

* `PrTensor.hom_ext_app₂`, `hom_ext_app₃`: natural transformations agree everywhere once
  they agree at the objects `m ⊠ n`.
* `PrTensor.exists_iso₂`, `exists_iso₃`: isomorphisms at the objects `m ⊠ n`, natural and
  compatible with the balancing in each pair, are the components of a natural isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace PrTensor

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {A' : Type (u + 1)} [Category.{u} A'] [MonoidalCategory A']
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalRightAction A' M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction A' N']
variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']
variable {A'' : Type (u + 1)} [Category.{u} A''] [MonoidalCategory A'']
variable {M'' : Type (u + 1)} [Category.{u} M''] [Preadditive M''] [Linear k M'']
  [MonoidalRightAction A'' M'']
variable {N'' : Type (u + 1)} [Category.{u} N''] [Preadditive N''] [Linear k N'']
  [MonoidalLeftAction A'' N'']
variable {Q'' : Type (u + 1)} [Category.{u} Q''] [Preadditive Q''] [Linear k Q'']
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]
variable {B : TensorCat.BalancedFunctor k A M N Q}
  {B' : TensorCat.BalancedFunctor k A' M' N' Q'}
  {B'' : TensorCat.BalancedFunctor k A'' M'' N'' Q''}

section Two

variable (hB : IsRelativeDeligneKellyProduct k B) (hB' : IsRelativeDeligneKellyProduct k B')
variable {F₁ F₂ : Q ⥤ Q' ⥤ L} (h₁ : IsCocontinuousBilinear k F₁)
  (h₂ : IsCocontinuousBilinear k F₂)

include hB hB' h₁ h₂

/-- Two transformations of functors of two variables that agree at the pairs
`(m ⊠ n, m' ⊠ n')` are equal. -/
theorem hom_ext_app₂ {α β : F₁ ⟶ F₂}
    (h : ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (α.app ((B.functor.obj m).obj n)).app ((B'.functor.obj m').obj n') =
        (β.app ((B.functor.obj m).obj n)).app ((B'.functor.obj m').obj n'))
    (x : Q) (y : Q') : (α.app x).app y = (β.app x).app y := by
  have h' : ∀ (m : M) (n : N), α.app ((B.functor.obj m).obj n) = β.app ((B.functor.obj m).obj n) :=
    fun m n => hB'.natTrans_ext (h₁.1 _) (h₂.1 _) _ _ (h m n)
  exact hB.hom_ext_app (h₁.2 y) (h₂.2 y) (θ := ((flipFunctor Q Q' L).map α).app y)
    (θ' := ((flipFunctor Q Q' L).map β).app y)
    (fun m n => congrArg (fun t => t.app y) (h' m n)) x

/-- Isomorphisms at the pairs `(m ⊠ n, m' ⊠ n')` that are natural and compatible with the
balancing in each pair are the components of a natural isomorphism of functors of two
variables. -/
theorem exists_iso₂
    (θ : ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (F₁.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n') ≅
        (F₂.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n'))
    (hf : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂) (n : N) (m' : M') (n' : N'),
      (F₁.map ((B.functor.map f).app n)).app ((B'.functor.obj m').obj n') ≫ (θ m₂ n m' n').hom =
        (θ m₁ n m' n').hom ≫
          (F₂.map ((B.functor.map f).app n)).app ((B'.functor.obj m').obj n'))
    (hg : ∀ (m : M) {n₁ n₂ : N} (g : n₁ ⟶ n₂) (m' : M') (n' : N'),
      (F₁.map ((B.functor.obj m).map g)).app ((B'.functor.obj m').obj n') ≫ (θ m n₂ m' n').hom =
        (θ m n₁ m' n').hom ≫
          (F₂.map ((B.functor.obj m).map g)).app ((B'.functor.obj m').obj n'))
    (hbal : ∀ (m : M) (a : A) (n : N) (m' : M') (n' : N'),
      (F₁.map (B.balancing m a n).hom).app ((B'.functor.obj m').obj n') ≫
          (θ m (a ⊙ₗ n) m' n').hom =
        (θ (m ⊙ᵣ a) n m' n').hom ≫
          (F₂.map (B.balancing m a n).hom).app ((B'.functor.obj m').obj n'))
    (hf' : ∀ (m : M) (n : N) {m₁ m₂ : M'} (f : m₁ ⟶ m₂) (n' : N'),
      (F₁.obj ((B.functor.obj m).obj n)).map ((B'.functor.map f).app n') ≫ (θ m n m₂ n').hom =
        (θ m n m₁ n').hom ≫
          (F₂.obj ((B.functor.obj m).obj n)).map ((B'.functor.map f).app n'))
    (hg' : ∀ (m : M) (n : N) (m' : M') {n₁ n₂ : N'} (g : n₁ ⟶ n₂),
      (F₁.obj ((B.functor.obj m).obj n)).map ((B'.functor.obj m').map g) ≫ (θ m n m' n₂).hom =
        (θ m n m' n₁).hom ≫
          (F₂.obj ((B.functor.obj m).obj n)).map ((B'.functor.obj m').map g))
    (hbal' : ∀ (m : M) (n : N) (m' : M') (a : A') (n' : N'),
      (F₁.obj ((B.functor.obj m).obj n)).map (B'.balancing m' a n').hom ≫
          (θ m n m' (a ⊙ₗ n')).hom =
        (θ m n (m' ⊙ᵣ a) n').hom ≫
          (F₂.obj ((B.functor.obj m).obj n)).map (B'.balancing m' a n').hom) :
    ∃ φ : F₁ ≅ F₂, ∀ (m : M) (n : N) (m' : M') (n' : N'),
      (φ.hom.app ((B.functor.obj m).obj n)).app ((B'.functor.obj m').obj n') =
        (θ m n m' n').hom := by
  have hα : ∀ (m : M) (n : N), ∃ α : F₁.obj ((B.functor.obj m).obj n) ≅
      F₂.obj ((B.functor.obj m).obj n), ∀ m' n',
        α.hom.app ((B'.functor.obj m').obj n') = (θ m n m' n').hom :=
    fun m n =>
      PrTensorLemmas.exists_natIso_balanced hB' (h₁.1 _) (h₂.1 _) (θ m n) (hg' m n) (hf' m n)
        (hbal' m n)
  choose α hα using hα
  have hαf : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂) (n : N),
      F₁.map ((B.functor.map f).app n) ≫ (α m₂ n).hom =
        (α m₁ n).hom ≫ F₂.map ((B.functor.map f).app n) := fun f n =>
    hB'.natTrans_ext (h₁.1 _) (h₂.1 _) _ _ fun m' n' => by simp [hα, hf f n m' n']
  have hαg : ∀ (m : M) {n₁ n₂ : N} (g : n₁ ⟶ n₂),
      F₁.map ((B.functor.obj m).map g) ≫ (α m n₂).hom =
        (α m n₁).hom ≫ F₂.map ((B.functor.obj m).map g) := fun m _ _ g =>
    hB'.natTrans_ext (h₁.1 _) (h₂.1 _) _ _ fun m' n' => by simp [hα, hg m g m' n']
  have hαbal : ∀ (m : M) (a : A) (n : N),
      F₁.map (B.balancing m a n).hom ≫ (α m (a ⊙ₗ n)).hom =
        (α (m ⊙ᵣ a) n).hom ≫ F₂.map (B.balancing m a n).hom := fun m a n =>
    hB'.natTrans_ext (h₁.1 _) (h₂.1 _) _ _ fun m' n' => by simp [hα, hbal m a n m' n']
  have hγ : ∀ y : Q', ∃ γ : F₁.flip.obj y ≅ F₂.flip.obj y,
      ∀ m n, γ.hom.app ((B.functor.obj m).obj n) = (α m n).hom.app y := fun y =>
    PrTensorLemmas.exists_natIso_balanced hB (h₁.2 y) (h₂.2 y) (fun m n => (α m n).app y)
      (fun m _ _ g => congrArg (fun t => NatTrans.app t y) (hαg m g))
      (fun f n => congrArg (fun t => NatTrans.app t y) (hαf f n))
      (fun m a n => congrArg (fun t => NatTrans.app t y) (hαbal m a n))
  choose γ hγ using hγ
  have hγnat : ∀ {y₁ y₂ : Q'} (g : y₁ ⟶ y₂),
      F₁.flip.map g ≫ (γ y₂).hom = (γ y₁).hom ≫ F₂.flip.map g := fun {y₁ y₂} g =>
    hB.natTrans_ext (h₁.2 y₁) (h₂.2 y₂) _ _ fun m n => by
      rw [NatTrans.comp_app, NatTrans.comp_app, hγ, hγ]
      exact (α m n).hom.naturality g
  refine ⟨NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => (γ y).app x)
    fun g => congrArg (fun t => NatTrans.app t x) (hγnat g)) (fun f => by
      ext y
      exact (γ y).hom.naturality f), fun m n m' n' => ?_⟩
  exact (hγ _ m n).trans (hα m n m' n')

end Two

section Three

variable (hB : IsRelativeDeligneKellyProduct k B) (hB' : IsRelativeDeligneKellyProduct k B')
  (hB'' : IsRelativeDeligneKellyProduct k B'')
variable {F₁ F₂ : Q ⥤ Q' ⥤ Q'' ⥤ L}
  (h₁ : ∀ z : Q'', IsCocontinuousBilinear k
    (F₁ ⋙ (Functor.whiskeringRight Q' (Q'' ⥤ L) L).obj ((evaluation Q'' L).obj z)))
  (h₁' : ∀ (x : Q) (y : Q'), IsCocontinuousLinear k ((F₁.obj x).obj y))
  (h₂ : ∀ z : Q'', IsCocontinuousBilinear k
    (F₂ ⋙ (Functor.whiskeringRight Q' (Q'' ⥤ L) L).obj ((evaluation Q'' L).obj z)))
  (h₂' : ∀ (x : Q) (y : Q'), IsCocontinuousLinear k ((F₂.obj x).obj y))

include hB hB' hB'' h₁ h₁' h₂ h₂'

/-- Two transformations of functors of three variables that agree at the triples of objects
`m ⊠ n` are equal. -/
theorem hom_ext_app₃ {α β : F₁ ⟶ F₂}
    (h : ∀ (m : M) (n : N) (m' : M') (n' : N') (m'' : M'') (n'' : N''),
      ((α.app ((B.functor.obj m).obj n)).app ((B'.functor.obj m').obj n')).app
          ((B''.functor.obj m'').obj n'') =
        ((β.app ((B.functor.obj m).obj n)).app ((B'.functor.obj m').obj n')).app
          ((B''.functor.obj m'').obj n''))
    (x : Q) (y : Q') (z : Q'') : ((α.app x).app y).app z = ((β.app x).app y).app z :=
  hom_ext_app₂ hB hB' (h₁ z) (h₂ z)
    (α := Functor.whiskerRight α _) (β := Functor.whiskerRight β _)
    (fun m n m' n' => hB''.hom_ext_app (h₁' _ _) (h₂' _ _) (h m n m' n') z) x y

/-- Isomorphisms at the triples of objects `m ⊠ n` that are natural and compatible with the
balancing in each pair are the components of a natural isomorphism of functors of three
variables. -/
theorem exists_iso₃
    (θ : ∀ (m : M) (n : N) (m' : M') (n' : N') (m'' : M'') (n'' : N''),
      ((F₁.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).obj
          ((B''.functor.obj m'').obj n'') ≅
        ((F₂.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).obj
          ((B''.functor.obj m'').obj n''))
    (hf : ∀ {m₁ m₂ : M} (f : m₁ ⟶ m₂) (n : N) (m' : M') (n' : N') (m'' : M'') (n'' : N''),
      ((F₁.map ((B.functor.map f).app n)).app ((B'.functor.obj m').obj n')).app
            ((B''.functor.obj m'').obj n'') ≫ (θ m₂ n m' n' m'' n'').hom =
        (θ m₁ n m' n' m'' n'').hom ≫
          ((F₂.map ((B.functor.map f).app n)).app ((B'.functor.obj m').obj n')).app
            ((B''.functor.obj m'').obj n''))
    (hg : ∀ (m : M) {n₁ n₂ : N} (g : n₁ ⟶ n₂) (m' : M') (n' : N') (m'' : M'') (n'' : N''),
      ((F₁.map ((B.functor.obj m).map g)).app ((B'.functor.obj m').obj n')).app
            ((B''.functor.obj m'').obj n'') ≫ (θ m n₂ m' n' m'' n'').hom =
        (θ m n₁ m' n' m'' n'').hom ≫
          ((F₂.map ((B.functor.obj m).map g)).app ((B'.functor.obj m').obj n')).app
            ((B''.functor.obj m'').obj n''))
    (hbal : ∀ (m : M) (a : A) (n : N) (m' : M') (n' : N') (m'' : M'') (n'' : N''),
      ((F₁.map (B.balancing m a n).hom).app ((B'.functor.obj m').obj n')).app
            ((B''.functor.obj m'').obj n'') ≫ (θ m (a ⊙ₗ n) m' n' m'' n'').hom =
        (θ (m ⊙ᵣ a) n m' n' m'' n'').hom ≫
          ((F₂.map (B.balancing m a n).hom).app ((B'.functor.obj m').obj n')).app
            ((B''.functor.obj m'').obj n''))
    (hf' : ∀ (m : M) (n : N) {m₁ m₂ : M'} (f : m₁ ⟶ m₂) (n' : N') (m'' : M'') (n'' : N''),
      ((F₁.obj ((B.functor.obj m).obj n)).map ((B'.functor.map f).app n')).app
            ((B''.functor.obj m'').obj n'') ≫ (θ m n m₂ n' m'' n'').hom =
        (θ m n m₁ n' m'' n'').hom ≫
          ((F₂.obj ((B.functor.obj m).obj n)).map ((B'.functor.map f).app n')).app
            ((B''.functor.obj m'').obj n''))
    (hg' : ∀ (m : M) (n : N) (m' : M') {n₁ n₂ : N'} (g : n₁ ⟶ n₂) (m'' : M'') (n'' : N''),
      ((F₁.obj ((B.functor.obj m).obj n)).map ((B'.functor.obj m').map g)).app
            ((B''.functor.obj m'').obj n'') ≫ (θ m n m' n₂ m'' n'').hom =
        (θ m n m' n₁ m'' n'').hom ≫
          ((F₂.obj ((B.functor.obj m).obj n)).map ((B'.functor.obj m').map g)).app
            ((B''.functor.obj m'').obj n''))
    (hbal' : ∀ (m : M) (n : N) (m' : M') (a : A') (n' : N') (m'' : M'') (n'' : N''),
      ((F₁.obj ((B.functor.obj m).obj n)).map (B'.balancing m' a n').hom).app
            ((B''.functor.obj m'').obj n'') ≫ (θ m n m' (a ⊙ₗ n') m'' n'').hom =
        (θ m n (m' ⊙ᵣ a) n' m'' n'').hom ≫
          ((F₂.obj ((B.functor.obj m).obj n)).map (B'.balancing m' a n').hom).app
            ((B''.functor.obj m'').obj n''))
    (hf'' : ∀ (m : M) (n : N) (m' : M') (n' : N') {m₁ m₂ : M''} (f : m₁ ⟶ m₂) (n'' : N''),
      ((F₁.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).map
            ((B''.functor.map f).app n'') ≫ (θ m n m' n' m₂ n'').hom =
        (θ m n m' n' m₁ n'').hom ≫
          ((F₂.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).map
            ((B''.functor.map f).app n''))
    (hg'' : ∀ (m : M) (n : N) (m' : M') (n' : N') (m'' : M'') {n₁ n₂ : N''} (g : n₁ ⟶ n₂),
      ((F₁.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).map
            ((B''.functor.obj m'').map g) ≫ (θ m n m' n' m'' n₂).hom =
        (θ m n m' n' m'' n₁).hom ≫
          ((F₂.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).map
            ((B''.functor.obj m'').map g))
    (hbal'' : ∀ (m : M) (n : N) (m' : M') (n' : N') (m'' : M'') (a : A'') (n'' : N''),
      ((F₁.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).map
            (B''.balancing m'' a n'').hom ≫ (θ m n m' n' m'' (a ⊙ₗ n'')).hom =
        (θ m n m' n' (m'' ⊙ᵣ a) n'').hom ≫
          ((F₂.obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n')).map
            (B''.balancing m'' a n'').hom) :
    ∃ φ : F₁ ≅ F₂, ∀ (m : M) (n : N) (m' : M') (n' : N') (m'' : M'') (n'' : N''),
      ((φ.hom.app ((B.functor.obj m).obj n)).app ((B'.functor.obj m').obj n')).app
          ((B''.functor.obj m'').obj n'') = (θ m n m' n' m'' n'').hom := by
  -- at each object `m'' ⊠ n''` of the third variable
  have hα : ∀ (m'' : M'') (n'' : N''),
      ∃ α : F₁ ⋙ (Functor.whiskeringRight Q' (Q'' ⥤ L) L).obj
            ((evaluation Q'' L).obj ((B''.functor.obj m'').obj n'')) ≅
          F₂ ⋙ (Functor.whiskeringRight Q' (Q'' ⥤ L) L).obj
            ((evaluation Q'' L).obj ((B''.functor.obj m'').obj n'')),
        ∀ m n m' n', (α.hom.app ((B.functor.obj m).obj n)).app ((B'.functor.obj m').obj n') =
          (θ m n m' n' m'' n'').hom := fun m'' n'' =>
    exists_iso₂ hB hB' (h₁ _) (h₂ _) (fun m n m' n' => θ m n m' n' m'' n'')
      (fun f n m' n' => hf f n m' n' m'' n'') (fun m _ _ g m' n' => hg m g m' n' m'' n'')
      (fun m a n m' n' => hbal m a n m' n' m'' n'') (fun m n _ _ f n' => hf' m n f n' m'' n'')
      (fun m n m' _ _ g => hg' m n m' g m'' n'')
      (fun m n m' a n' => hbal' m n m' a n' m'' n'')
  choose α hα using hα
  -- at each pair of objects of the first two variables
  have hβ : ∀ (x : Q) (y : Q'), ∃ β : (F₁.obj x).obj y ≅ (F₂.obj x).obj y,
      ∀ m'' n'', β.hom.app ((B''.functor.obj m'').obj n'') =
        ((α m'' n'').hom.app x).app y := fun x y =>
    PrTensorLemmas.exists_natIso_balanced hB'' (h₁' x y) (h₂' x y)
      (fun m'' n'' => ((α m'' n'').app x).app y)
      (fun m'' {n₁ n₂} g => hom_ext_app₂ hB hB' (h₁ _) (h₂ _)
        (α := Functor.whiskerLeft F₁ ((Functor.whiskeringRight Q' (Q'' ⥤ L) L).map
          ((evaluation Q'' L).map ((B''.functor.obj m'').map g))) ≫ (α m'' n₂).hom)
        (β := (α m'' n₁).hom ≫ Functor.whiskerLeft F₂ ((Functor.whiskeringRight Q' (Q'' ⥤ L) L).map
          ((evaluation Q'' L).map ((B''.functor.obj m'').map g))))
        (fun m n m' n' => by simp [hα, hg'' m n m' n' m'' g]) x y)
      (fun {m₁ m₂} f n'' => hom_ext_app₂ hB hB' (h₁ _) (h₂ _)
        (α := Functor.whiskerLeft F₁ ((Functor.whiskeringRight Q' (Q'' ⥤ L) L).map
          ((evaluation Q'' L).map ((B''.functor.map f).app n''))) ≫ (α m₂ n'').hom)
        (β := (α m₁ n'').hom ≫ Functor.whiskerLeft F₂ ((Functor.whiskeringRight Q' (Q'' ⥤ L) L).map
          ((evaluation Q'' L).map ((B''.functor.map f).app n''))))
        (fun m n m' n' => by simp [hα, hf'' m n m' n' f n'']) x y)
      (fun m'' a n'' => hom_ext_app₂ hB hB' (h₁ _) (h₂ _)
        (α := Functor.whiskerLeft F₁ ((Functor.whiskeringRight Q' (Q'' ⥤ L) L).map
          ((evaluation Q'' L).map (B''.balancing m'' a n'').hom)) ≫ (α m'' (a ⊙ₗ n'')).hom)
        (β := (α (m'' ⊙ᵣ a) n'').hom ≫ Functor.whiskerLeft F₂
          ((Functor.whiskeringRight Q' (Q'' ⥤ L) L).map
            ((evaluation Q'' L).map (B''.balancing m'' a n'').hom)))
        (fun m n m' n' => by simp [hα, hbal'' m n m' n' m'' a n'']) x y)
  choose β hβ using hβ
  refine ⟨NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => β x y) ?_) ?_,
    fun m n m' n' m'' n'' => (hβ _ _ m'' n'').trans (hα m'' n'' m n m' n')⟩
  · intro y y' g
    refine hB''.natTrans_ext (h₁' x y) (h₂' x y') _ _ fun m'' n'' => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hβ, hβ]
    exact ((α m'' n'').hom.app x).naturality g
  · intro x x' f
    refine NatTrans.ext (funext fun y => hB''.natTrans_ext (h₁' x y) (h₂' x' y) _ _
      fun m'' n'' => ?_)
    simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, hβ]
    exact congrArg (fun t => NatTrans.app t y) ((α m'' n'').hom.naturality f)

end Three

end PrTensor
