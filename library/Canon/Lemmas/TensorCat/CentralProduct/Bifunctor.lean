/-
Functors of two variables on a relative Deligne tensor product.
-/
import Canon.Lemmas.PrTensor.TensorTransport
import Canon.Lemmas.TensorCat.CentralProduct.Extension
import Canon.Lemmas.TensorCat.Dual.RelativeGeneration

/-!
# Functors of two variables on a relative Deligne tensor product

Let `T : M × N → P`, written `(m, n) ↦ m ⊠ n`, exhibit `P` as the relative Deligne tensor product of
`M` and `N` over `B`. A functor of four variables `(m, n, m', n')` that is balanced and right exact
in `(m, n)` and in `(m', n')`, the two balancings commuting, is a balanced functor from `M × N` to
the category of balanced functors from `M × N` (`TensorCat.DoublyBalanced`). It extends to a functor
of two variables on `P`, right exact in each (`TensorCat.DoublyBalanced.bifunctor`), with the given
values at the pairs `(m ⊠ n, m' ⊠ n')` (`TensorCat.DoublyBalanced.bifunctorIso`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Definition

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [MonoidalCategory B]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The value at `(m, n)` of a balanced functor, as a functor of the balanced functor. -/
@[simps]
def BalancedFunctor.evaluation (m : M) (n : N) : BalancedFunctor k B M N L ⥤ L where
  obj F := (F.functor.obj m).obj n
  map η := (η.natTrans.app m).app n

/-- A functor of four variables `(m, n, m', n')` that is balanced and right exact in `(m', n')` and
in `(m, n)`, the two balancings commuting: a functor from `M × N` to balanced functors on `M × N`
with a balancing in the category of these, subject to naturality, the pentagon and the triangle,
that is right exact and linear in `m` and in `n` at each `(m', n')`. -/
structure DoublyBalanced where
  /-- The functor `(m, n) ↦ S (m, n, -, -)`. -/
  functor : M ⥤ N ⥤ BalancedFunctor k B M N L
  /-- The balancing `S (m ⊙ᵣ b, n) ≅ S (m, b ⊙ₗ n)`. -/
  balancing (m : M) (b : B) (n : N) :
    (functor.obj (m ⊙ᵣ b)).obj n ≅ (functor.obj m).obj (b ⊙ₗ n)
  /-- The balancing is natural. -/
  balancing_naturality {m m' : M} {b b' : B} {n n' : N} (f : m ⟶ m') (g : b ⟶ b') (h : n ⟶ n') :
    (functor.map (f ⊙ᵣₘ g)).app n ≫ (functor.obj (m' ⊙ᵣ b')).map h ≫ (balancing m' b' n').hom =
      (balancing m b n).hom ≫ (functor.map f).app (b ⊙ₗ n) ≫ (functor.obj m').map (g ⊙ₗₘ h)
  /-- The pentagon. -/
  pentagon (m : M) (b b' : B) (n : N) :
    (functor.map (αᵣ m b b').hom).app n ≫ (balancing (m ⊙ᵣ b) b' n).hom ≫
        (balancing m b (b' ⊙ₗ n)).hom =
      (balancing m (b ⊗ b') n).hom ≫ (functor.obj m).map (αₗ b b' n).hom
  /-- The triangle. -/
  triangle (m : M) (n : N) :
    (balancing m (𝟙_ B) n).hom ≫ (functor.obj m).map (λₗ n).hom =
      (functor.map (ρᵣ m).hom).app n
  /-- At each `(m', n')` the functor is right exact and linear in `m` and in `n`. -/
  isRightExactBilinear (m' : M) (n' : N) :
    IsRightExactBilinear k
      (functor ⋙ (Functor.whiskeringRight N _ L).obj
        (BalancedFunctor.evaluation k B M N L m' n'))

end Definition

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
  {T : BalancedFunctor k B M N P}

namespace DoublyBalanced

variable (S : DoublyBalanced k B M N L) (hT : IsRelativeDeligneProduct k T)
  (hgen : ∀ p : P, ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π)
  (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
  (hN : ∃ a : Abelian N, a.toPreadditive = ‹Preadditive N›)

/-- The functor `(m, n) ↦ S (m, n, -, -)`, extended in the last two variables. -/
noncomputable def extendSnd : M ⥤ N ⥤ P ⥤ L :=
  S.functor ⋙ (Functor.whiskeringRight N _ (P ⥤ L)).obj hT.extend

include hgen

include hN in
/-- The extension in the last two variables is right exact and linear in `n`. -/
theorem isRightExactLinear_extendSnd_obj (m : M) (p : P) :
    IsRightExactLinear k (((S.extendSnd hT).obj m).flip.obj p) :=
  hT.isRightExactLinear_flip_obj hgen hN ⟨inferInstance, rfl⟩ ((S.extendSnd hT).obj m)
    (fun _ => hT.isRightExactLinear_extend _)
    (fun m' n' => ((S.isRightExactBilinear m' n').1 m).of_iso
      (NatIso.ofComponents (fun n => hT.extendIso ((S.functor.obj m).obj n) m' n') fun g =>
        hT.extendIso_naturality ((S.functor.obj m).map g) m' n').symm) p

include hM in
/-- The extension in the last two variables is right exact and linear in `m`. -/
theorem isRightExactLinear_extendSnd_flip_obj (n : N) (p : P) :
    IsRightExactLinear k (((S.extendSnd hT).flip.obj n).flip.obj p) :=
  hT.isRightExactLinear_flip_obj hgen hM ⟨inferInstance, rfl⟩ ((S.extendSnd hT).flip.obj n)
    (fun _ => hT.isRightExactLinear_extend _)
    (fun m' n' => ((S.isRightExactBilinear m' n').2 n).of_iso
      (NatIso.ofComponents (fun m => hT.extendIso ((S.functor.obj m).obj n) m' n') fun f =>
        hT.extendIso_naturality ((S.functor.map f).app n) m' n').symm) p

/-- The value at `p` of the extension in the last two variables, as a balanced functor. -/
noncomputable def extendSndBalanced (p : P) : BalancedFunctor k B M N L where
  functor := S.extendSnd hT ⋙ (Functor.whiskeringRight N _ L).obj ((evaluation P L).obj p)
  isRightExactBilinear :=
    ⟨fun m => S.isRightExactLinear_extendSnd_obj hT hgen hN m p,
      fun n => S.isRightExactLinear_extendSnd_flip_obj hT hgen hM n p⟩
  balancing m b n := (hT.extend ⋙ (evaluation P L).obj p).mapIso (S.balancing m b n)
  balancing_naturality f g h := by
    have := congrArg (hT.extend ⋙ (evaluation P L).obj p).map (S.balancing_naturality f g h)
    simpa [extendSnd] using this
  pentagon m b b' n := by
    have := congrArg (hT.extend ⋙ (evaluation P L).obj p).map (S.pentagon m b b' n)
    simpa [extendSnd] using this
  triangle m n := by
    have := congrArg (hT.extend ⋙ (evaluation P L).obj p).map (S.triangle m n)
    simpa [extendSnd] using this

/-- The extension in the last two variables, as a functor to balanced functors. -/
noncomputable def extendSndFunctor : P ⥤ BalancedFunctor k B M N L where
  obj p := S.extendSndBalanced hT hgen hM hN p
  map {p p'} g :=
    { natTrans := Functor.whiskerLeft (S.extendSnd hT)
        ((Functor.whiskeringRight N _ L).map ((evaluation P L).map g))
      comm := fun m b n => ((hT.extend.map (S.balancing m b n).hom).naturality g).symm }
  map_id p := by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact (((S.extendSnd hT).obj m).obj n).map_id p
  map_comp g g' := by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact (((S.extendSnd hT).obj m).obj n).map_comp g g'

/-- The functor of two variables that extends `S`. -/
noncomputable def bifunctor : P ⥤ P ⥤ L :=
  (S.extendSndFunctor hT hgen hM hN ⋙ hT.extend).flip

/-- The functor of two variables is right exact and linear in each variable. -/
theorem isRightExactBilinear_bifunctor :
    IsRightExactBilinear k (S.bifunctor hT hgen hM hN) := by
  have hP := hT.abelian
  refine ⟨fun p => hT.isRightExactLinear_flip_obj hgen hP ⟨inferInstance, rfl⟩
    (S.extendSndFunctor hT hgen hM hN ⋙ hT.extend) (fun _ => hT.isRightExactLinear_extend _)
    (fun m n => (hT.isRightExactLinear_extend ((S.functor.obj m).obj n)).of_iso
      (NatIso.ofComponents (fun p' => hT.extendIso
        ((S.extendSndFunctor hT hgen hM hN).obj p') m n)
          fun g => hT.extendIso_naturality
            ((S.extendSndFunctor hT hgen hM hN).map g) m n).symm) p,
    fun p => hT.isRightExactLinear_extend ((S.extendSndFunctor hT hgen hM hN).obj p)⟩

/-- The values of the functor of two variables at the pairs `(m ⊠ n, m' ⊠ n')`. -/
noncomputable def bifunctorIso (m : M) (n : N) (m' : M) (n' : N) :
    ((S.bifunctor hT hgen hM hN).obj ((T.functor.obj m).obj n)).obj ((T.functor.obj m').obj n') ≅
      (((S.functor.obj m).obj n).functor.obj m').obj n' :=
  hT.extendIso ((S.extendSndFunctor hT hgen hM hN).obj ((T.functor.obj m').obj n')) m n ≪≫
    hT.extendIso ((S.functor.obj m).obj n) m' n'

/-- The values are natural in the first variable of the first pair. -/
theorem bifunctorIso_naturality_fst {m₁ m₂ : M} (f : m₁ ⟶ m₂) (n : N) (m' : M) (n' : N) :
    ((S.bifunctor hT hgen hM hN).map ((T.functor.map f).app n)).app ((T.functor.obj m').obj n') ≫
        (S.bifunctorIso hT hgen hM hN m₂ n m' n').hom =
      (S.bifunctorIso hT hgen hM hN m₁ n m' n').hom ≫
        (((S.functor.map f).app n).natTrans.app m').app n' :=
  Transport.square₂
    (hT.extendIso_naturality_left
      ((S.extendSndFunctor hT hgen hM hN).obj ((T.functor.obj m').obj n')) f n)
    (hT.extendIso_naturality ((S.functor.map f).app n) m' n')

/-- The values are natural in the second variable of the first pair. -/
theorem bifunctorIso_naturality_snd (m : M) {n₁ n₂ : N} (g : n₁ ⟶ n₂) (m' : M) (n' : N) :
    ((S.bifunctor hT hgen hM hN).map ((T.functor.obj m).map g)).app ((T.functor.obj m').obj n') ≫
        (S.bifunctorIso hT hgen hM hN m n₂ m' n').hom =
      (S.bifunctorIso hT hgen hM hN m n₁ m' n').hom ≫
        (((S.functor.obj m).map g).natTrans.app m').app n' :=
  Transport.square₂
    (hT.extendIso_naturality_right
      ((S.extendSndFunctor hT hgen hM hN).obj ((T.functor.obj m').obj n')) m g)
    (hT.extendIso_naturality ((S.functor.obj m).map g) m' n')

/-- The values are compatible with the balancing of the first pair. -/
theorem bifunctorIso_balancing (m : M) (b : B) (n : N) (m' : M) (n' : N) :
    ((S.bifunctor hT hgen hM hN).map (T.balancing m b n).hom).app ((T.functor.obj m').obj n') ≫
        (S.bifunctorIso hT hgen hM hN m (b ⊙ₗ n) m' n').hom =
      (S.bifunctorIso hT hgen hM hN (m ⊙ᵣ b) n m' n').hom ≫
        ((S.balancing m b n).hom.natTrans.app m').app n' :=
  Transport.square₂
    (hT.extendIso_balancing
      ((S.extendSndFunctor hT hgen hM hN).obj ((T.functor.obj m').obj n')) m b n)
    (hT.extendIso_naturality (S.balancing m b n).hom m' n')

/-- The values are natural in the first variable of the second pair. -/
theorem bifunctorIso_naturality_fst' (m : M) (n : N) {m₁ m₂ : M} (f : m₁ ⟶ m₂) (n' : N) :
    ((S.bifunctor hT hgen hM hN).obj ((T.functor.obj m).obj n)).map ((T.functor.map f).app n') ≫
        (S.bifunctorIso hT hgen hM hN m n m₂ n').hom =
      (S.bifunctorIso hT hgen hM hN m n m₁ n').hom ≫
        (((S.functor.obj m).obj n).functor.map f).app n' :=
  Transport.square₂
    (hT.extendIso_naturality
      ((S.extendSndFunctor hT hgen hM hN).map ((T.functor.map f).app n')) m n)
    (hT.extendIso_naturality_left ((S.functor.obj m).obj n) f n')

/-- The values are natural in the second variable of the second pair. -/
theorem bifunctorIso_naturality_snd' (m : M) (n : N) (m' : M) {n₁ n₂ : N} (g : n₁ ⟶ n₂) :
    ((S.bifunctor hT hgen hM hN).obj ((T.functor.obj m).obj n)).map ((T.functor.obj m').map g) ≫
        (S.bifunctorIso hT hgen hM hN m n m' n₂).hom =
      (S.bifunctorIso hT hgen hM hN m n m' n₁).hom ≫
        (((S.functor.obj m).obj n).functor.obj m').map g :=
  Transport.square₂
    (hT.extendIso_naturality
      ((S.extendSndFunctor hT hgen hM hN).map ((T.functor.obj m').map g)) m n)
    (hT.extendIso_naturality_right ((S.functor.obj m).obj n) m' g)

/-- The values are compatible with the balancing of the second pair. -/
theorem bifunctorIso_balancing' (m : M) (n : N) (m' : M) (b : B) (n' : N) :
    ((S.bifunctor hT hgen hM hN).obj ((T.functor.obj m).obj n)).map (T.balancing m' b n').hom ≫
        (S.bifunctorIso hT hgen hM hN m n m' (b ⊙ₗ n')).hom =
      (S.bifunctorIso hT hgen hM hN m n (m' ⊙ᵣ b) n').hom ≫
        (((S.functor.obj m).obj n).balancing m' b n').hom :=
  Transport.square₂
    (hT.extendIso_naturality
      ((S.extendSndFunctor hT hgen hM hN).map (T.balancing m' b n').hom) m n)
    (hT.extendIso_balancing ((S.functor.obj m).obj n) m' b n')

end DoublyBalanced

end TensorCat
