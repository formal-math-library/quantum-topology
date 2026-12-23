/-
Functors of two variables out of two relative Deligne–Kelly tensor products from functors of
four variables that are balanced in both pairs.
-/
import Canon.Lemmas.PrTensor.BalancedExtension
import Canon.Lemmas.PrTensor.DeligneKellyGenerators

/-!
# Bifunctors out of relative Deligne–Kelly tensor products

Let `B : M × N → Q` and `B' : M' × N' → Q'` be relative Deligne–Kelly tensor products over
`A` and over `A'`. A functor of four variables that is balanced and cocontinuous in
`(m', n')` and balanced and cocontinuous in `(m, n)`, the two balancings commuting, is a
balanced functor from `M × N` to the category of cocontinuous balanced functors
`M' × N' → L` (`PrTensor.DoublyBalanced`). It extends to a functor of two variables
`Q × Q' → L`, cocontinuous and linear in each (`PrTensor.DoublyBalanced.extend₂`), with the
given values at the pairs `(m ⊠ n, m' ⊠ n')` (`PrTensor.DoublyBalanced.extend₂Iso`).
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace PrTensor

variable (k : Type u) [Field k]
variable (A : Type (u + 1)) [Category.{u} A] [MonoidalCategory A]
variable (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M]
variable (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N]
variable (A' : Type (u + 1)) [Category.{u} A'] [MonoidalCategory A']
variable (M' : Type (u + 1)) [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalRightAction A' M']
variable (N' : Type (u + 1)) [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction A' N']
variable (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]

/-- The value at `(m, n)` of a cocontinuous balanced functor, as a functor of the balanced
functor. -/
def cocontinuousBalancedEval (m : M) (n : N) :
    (cocontinuousBalanced k A M N L).FullSubcategory ⥤ L where
  obj F := (F.obj.functor.obj m).obj n
  map η := (η.hom.natTrans.app m).app n

/-- A functor of four variables `(m, n, m', n')` that is balanced and cocontinuous in
`(m', n')` and balanced and cocontinuous in `(m, n)`, the two balancings commuting: a functor
from `M × N` to cocontinuous balanced functors `M' × N' → L` with a balancing in that
category subject to naturality, the pentagon and the triangle, cocontinuous and linear in
`m` and in `n` at each `(m', n')`. -/
structure DoublyBalanced where
  /-- The functor `(m, n) ↦ R (m, n, -, -)`. -/
  functor : M ⥤ N ⥤ (cocontinuousBalanced k A' M' N' L).FullSubcategory
  /-- The balancing `R (m ⊙ᵣ a, n) ≅ R (m, a ⊙ₗ n)`. -/
  balancing (m : M) (a : A) (n : N) :
    (functor.obj (m ⊙ᵣ a)).obj n ≅ (functor.obj m).obj (a ⊙ₗ n)
  /-- The balancing is natural. -/
  balancing_naturality {m m' : M} {a a' : A} {n n' : N} (f : m ⟶ m') (g : a ⟶ a')
      (h : n ⟶ n') :
    (functor.map (f ⊙ᵣₘ g)).app n ≫ (functor.obj (m' ⊙ᵣ a')).map h ≫
        (balancing m' a' n').hom =
      (balancing m a n).hom ≫ (functor.map f).app (a ⊙ₗ n) ≫
        (functor.obj m').map (g ⊙ₗₘ h)
  /-- The pentagon. -/
  pentagon (m : M) (a a' : A) (n : N) :
    (functor.map (αᵣ m a a').hom).app n ≫ (balancing (m ⊙ᵣ a) a' n).hom ≫
        (balancing m a (a' ⊙ₗ n)).hom =
      (balancing m (a ⊗ a') n).hom ≫ (functor.obj m).map (αₗ a a' n).hom
  /-- The triangle. -/
  triangle (m : M) (n : N) :
    (balancing m (𝟙_ A) n).hom ≫ (functor.obj m).map (λₗ n).hom =
      (functor.map (ρᵣ m).hom).app n
  /-- At each `(m', n')` the functor is cocontinuous and linear in `m` and in `n`. -/
  isCocontinuousBilinear (m' : M') (n' : N') :
    IsCocontinuousBilinear k
      (functor ⋙ (Functor.whiskeringRight N _ L).obj
        (cocontinuousBalancedEval k A' M' N' L m' n'))

/-- Two commutative squares side by side. -/
private theorem comp_comp_eq_comp_comp {C : Type*} [Category C] {X Y Z X' Y' Z' : C}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {x : X ⟶ Y} {y : X' ⟶ Y'} {z : Y ⟶ Z}
    {w : Y' ⟶ Z'} (h₁ : a ≫ y = x ≫ b) (h₂ : b ≫ w = z ≫ c) :
    a ≫ y ≫ w = (x ≫ z) ≫ c := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

variable {k A M N A' M' N' L}
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']
variable [IsLocallyPresentable.{u} L]
variable {B : TensorCat.BalancedFunctor k A M N Q}
  {B' : TensorCat.BalancedFunctor k A' M' N' Q'}

namespace DoublyBalanced

variable (R : DoublyBalanced k A M N A' M' N' L) (hB : IsRelativeDeligneKellyProduct k B)
  (hB' : IsRelativeDeligneKellyProduct k B')

/-- The functor `(m, n) ↦ R (m, n, -)`, extended to `Q'` in the second pair. -/
noncomputable def extendSnd : M ⥤ N ⥤ Q' ⥤ L :=
  R.functor ⋙ (Functor.whiskeringRight N _ (Q' ⥤ L)).obj hB'.extend

/-- The extension in the second pair is cocontinuous and linear in `n`. -/
theorem isCocontinuousLinear_extendSnd_obj (m : M) (y : Q') :
    IsCocontinuousLinear k (((R.extendSnd hB').obj m).flip.obj y) :=
  hB'.isCocontinuousLinear_flip_obj ((R.extendSnd hB').obj m)
    (fun _ => hB'.isCocontinuousLinear_extend _)
    (fun m' n' => ((R.isCocontinuousBilinear m' n').1 m).of_iso
      (NatIso.ofComponents (fun n => hB'.extendIso ((R.functor.obj m).obj n) m' n') fun g =>
        hB'.extendIso_naturality ((R.functor.obj m).map g) m' n').symm) y

/-- The extension in the second pair is cocontinuous and linear in `m`. -/
theorem isCocontinuousLinear_extendSnd_flip_obj (n : N) (y : Q') :
    IsCocontinuousLinear k (((R.extendSnd hB').flip.obj n).flip.obj y) :=
  hB'.isCocontinuousLinear_flip_obj ((R.extendSnd hB').flip.obj n)
    (fun _ => hB'.isCocontinuousLinear_extend _)
    (fun m' n' => ((R.isCocontinuousBilinear m' n').2 n).of_iso
      (NatIso.ofComponents (fun m => hB'.extendIso ((R.functor.obj m).obj n) m' n') fun f =>
        hB'.extendIso_naturality ((R.functor.map f).app n) m' n').symm) y

/-- The value at `y` of the extension in the second pair, as a balanced functor of
`(m, n)`. -/
noncomputable def extendSndBalanced (y : Q') : TensorCat.BalancedFunctor k A M N L where
  functor := R.extendSnd hB' ⋙ (Functor.whiskeringRight N _ L).obj ((evaluation Q' L).obj y)
  isRightExactBilinear :=
    ⟨fun m => (R.isCocontinuousLinear_extendSnd_obj hB' m y).isRightExactLinear,
      fun n => (R.isCocontinuousLinear_extendSnd_flip_obj hB' n y).isRightExactLinear⟩
  balancing m a n := (hB'.extend ⋙ (evaluation Q' L).obj y).mapIso (R.balancing m a n)
  balancing_naturality f g h := by
    have := congrArg (hB'.extend ⋙ (evaluation Q' L).obj y).map (R.balancing_naturality f g h)
    simpa [extendSnd] using this
  pentagon m a a' n := by
    have := congrArg (hB'.extend ⋙ (evaluation Q' L).obj y).map (R.pentagon m a a' n)
    simpa [extendSnd] using this
  triangle m n := by
    have := congrArg (hB'.extend ⋙ (evaluation Q' L).obj y).map (R.triangle m n)
    simpa [extendSnd] using this

/-- The extension in the second pair, as a functor from `Q'` to cocontinuous balanced
functors of `(m, n)`. -/
noncomputable def extendSndFunctor :
    Q' ⥤ (cocontinuousBalanced k A M N L).FullSubcategory where
  obj y := ⟨R.extendSndBalanced hB' y,
    fun m => R.isCocontinuousLinear_extendSnd_obj hB' m y,
    fun n => R.isCocontinuousLinear_extendSnd_flip_obj hB' n y⟩
  map {y y'} g := ObjectProperty.homMk
    { natTrans := Functor.whiskerLeft (R.extendSnd hB')
        ((Functor.whiskeringRight N _ L).map ((evaluation Q' L).map g))
      comm := fun m a n => ((hB'.extend.map (R.balancing m a n).hom).naturality g).symm }
  map_id y := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    exact (((R.extendSnd hB').obj m).obj n).map_id y
  map_comp g g' := by
    apply ObjectProperty.hom_ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    exact (((R.extendSnd hB').obj m).obj n).map_comp g g'

/-- The functor of two variables `Q × Q' → L` that extends `R`. -/
noncomputable def extend₂ : Q ⥤ Q' ⥤ L :=
  (R.extendSndFunctor hB' ⋙ hB.extend).flip

/-- The extension is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_extend₂ : IsCocontinuousBilinear k (R.extend₂ hB hB') :=
  ⟨fun x => hB.isCocontinuousLinear_flip_obj (R.extendSndFunctor hB' ⋙ hB.extend)
      (fun _ => hB.isCocontinuousLinear_extend _)
      (fun m n => (hB'.isCocontinuousLinear_extend ((R.functor.obj m).obj n)).of_iso
        (NatIso.ofComponents (fun y => hB.extendIso ((R.extendSndFunctor hB').obj y) m n)
          fun g => hB.extendIso_naturality ((R.extendSndFunctor hB').map g) m n).symm) x,
    fun y => hB.isCocontinuousLinear_extend ((R.extendSndFunctor hB').obj y)⟩

/-- The values of the extension at the pairs of objects `m ⊠ n`, `m' ⊠ n'`. -/
noncomputable def extend₂Iso (m : M) (n : N) (m' : M') (n' : N') :
    ((R.extend₂ hB hB').obj ((B.functor.obj m).obj n)).obj ((B'.functor.obj m').obj n') ≅
      (((R.functor.obj m).obj n).obj.functor.obj m').obj n' :=
  hB.extendIso ((R.extendSndFunctor hB').obj ((B'.functor.obj m').obj n')) m n ≪≫
    hB'.extendIso ((R.functor.obj m).obj n) m' n'

/-- The values are natural in the first variable of the first pair. -/
@[reassoc]
theorem extend₂Iso_naturality_fst {m₁ m₂ : M} (f : m₁ ⟶ m₂) (n : N) (m' : M') (n' : N') :
    ((R.extend₂ hB hB').map ((B.functor.map f).app n)).app ((B'.functor.obj m').obj n') ≫
        (R.extend₂Iso hB hB' m₂ n m' n').hom =
      (R.extend₂Iso hB hB' m₁ n m' n').hom ≫
        (((R.functor.map f).app n).hom.natTrans.app m').app n' := by
  have h₁ := hB.extendIso_naturality_left
    ((R.extendSndFunctor hB').obj ((B'.functor.obj m').obj n')) f n
  have h₂ := hB'.extendIso_naturality ((R.functor.map f).app n) m' n'
  exact comp_comp_eq_comp_comp h₁ h₂

/-- The values are natural in the second variable of the first pair. -/
@[reassoc]
theorem extend₂Iso_naturality_snd (m : M) {n₁ n₂ : N} (g : n₁ ⟶ n₂) (m' : M') (n' : N') :
    ((R.extend₂ hB hB').map ((B.functor.obj m).map g)).app ((B'.functor.obj m').obj n') ≫
        (R.extend₂Iso hB hB' m n₂ m' n').hom =
      (R.extend₂Iso hB hB' m n₁ m' n').hom ≫
        (((R.functor.obj m).map g).hom.natTrans.app m').app n' := by
  have h₁ := hB.extendIso_naturality_right
    ((R.extendSndFunctor hB').obj ((B'.functor.obj m').obj n')) m g
  have h₂ := hB'.extendIso_naturality ((R.functor.obj m).map g) m' n'
  exact comp_comp_eq_comp_comp h₁ h₂

/-- The values are compatible with the balancing of the first pair. -/
@[reassoc]
theorem extend₂Iso_balancing (m : M) (a : A) (n : N) (m' : M') (n' : N') :
    ((R.extend₂ hB hB').map (B.balancing m a n).hom).app ((B'.functor.obj m').obj n') ≫
        (R.extend₂Iso hB hB' m (a ⊙ₗ n) m' n').hom =
      (R.extend₂Iso hB hB' (m ⊙ᵣ a) n m' n').hom ≫
        ((R.balancing m a n).hom.hom.natTrans.app m').app n' := by
  have h₁ := hB.extendIso_balancing
    ((R.extendSndFunctor hB').obj ((B'.functor.obj m').obj n')) m a n
  have h₂ := hB'.extendIso_naturality (R.balancing m a n).hom m' n'
  exact comp_comp_eq_comp_comp h₁ h₂

/-- The values are natural in the first variable of the second pair. -/
@[reassoc]
theorem extend₂Iso_naturality_fst' (m : M) (n : N) {m₁ m₂ : M'} (f : m₁ ⟶ m₂) (n' : N') :
    ((R.extend₂ hB hB').obj ((B.functor.obj m).obj n)).map ((B'.functor.map f).app n') ≫
        (R.extend₂Iso hB hB' m n m₂ n').hom =
      (R.extend₂Iso hB hB' m n m₁ n').hom ≫
        (((R.functor.obj m).obj n).obj.functor.map f).app n' := by
  have h₁ := hB.extendIso_naturality
    ((R.extendSndFunctor hB').map ((B'.functor.map f).app n')) m n
  have h₂ := hB'.extendIso_naturality_left ((R.functor.obj m).obj n) f n'
  exact comp_comp_eq_comp_comp h₁ h₂

/-- The values are natural in the second variable of the second pair. -/
@[reassoc]
theorem extend₂Iso_naturality_snd' (m : M) (n : N) (m' : M') {n₁ n₂ : N'} (g : n₁ ⟶ n₂) :
    ((R.extend₂ hB hB').obj ((B.functor.obj m).obj n)).map ((B'.functor.obj m').map g) ≫
        (R.extend₂Iso hB hB' m n m' n₂).hom =
      (R.extend₂Iso hB hB' m n m' n₁).hom ≫
        (((R.functor.obj m).obj n).obj.functor.obj m').map g := by
  have h₁ := hB.extendIso_naturality
    ((R.extendSndFunctor hB').map ((B'.functor.obj m').map g)) m n
  have h₂ := hB'.extendIso_naturality_right ((R.functor.obj m).obj n) m' g
  exact comp_comp_eq_comp_comp h₁ h₂

/-- The values are compatible with the balancing of the second pair. -/
@[reassoc]
theorem extend₂Iso_balancing' (m : M) (n : N) (m' : M') (a : A') (n' : N') :
    ((R.extend₂ hB hB').obj ((B.functor.obj m).obj n)).map (B'.balancing m' a n').hom ≫
        (R.extend₂Iso hB hB' m n m' (a ⊙ₗ n')).hom =
      (R.extend₂Iso hB hB' m n (m' ⊙ᵣ a) n').hom ≫
        (((R.functor.obj m).obj n).obj.balancing m' a n').hom := by
  have h₁ := hB.extendIso_naturality
    ((R.extendSndFunctor hB').map (B'.balancing m' a n').hom) m n
  have h₂ := hB'.extendIso_balancing ((R.functor.obj m).obj n) m' a n'
  exact comp_comp_eq_comp_comp h₁ h₂

end DoublyBalanced

end PrTensor
