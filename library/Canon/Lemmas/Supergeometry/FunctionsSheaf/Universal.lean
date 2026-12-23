/-
Pullback and multiplication of functions as maps of families over a supermanifold.
-/
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Basic
import Canon.Lemmas.Supergeometry.FunctionsTopology.Pullback

/-!
# The universal properties of the family of functions

Pullback of functions exhibits the functions on the source as the pullback of those on the
target, and multiplication exhibits the functions as their own tensor square.

## Main definitions and results

* `Supermanifold.ModuleSheaf.smulOperator`: the operator `a ↦ a • v` out of the functions, for an
  even section `v`, and `Supermanifold.ModuleSheaf.Operator.eq_smulOperator`: every operator out of
  the functions has this form.
* `Supermanifold.isPullback_pullbackMap`: pullback of functions is a pullback of families.
* `Supermanifold.isTensor_mulBilinear`: multiplication is a tensor product of families.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {S T : Supermanifold.{u}}

theorem parity_evenPart {A : SuperCommAlgebra.{u}} (a : A) :
    A.parity (evenPart a) = evenPart a := by
  simp only [evenPart, map_smul, map_add, A.parity_parity, add_comm]

theorem parity_oddComponent {A : SuperCommAlgebra.{u}} (a : A) :
    A.parity (oddComponent a) = -oddComponent a := by
  simp only [oddComponent, map_smul, map_sub, A.parity_parity, ← smul_neg, neg_sub]

theorem evenPart_add_oddComponent {A : SuperCommAlgebra.{u}} (a : A) :
    evenPart a + oddComponent a = a := by
  simp only [evenPart, oddComponent]
  module

/-- The sign rule for moving a factor to the front. -/
theorem mul_eq_evenPart_mul_add {A : SuperCommAlgebra.{u}} (x a : A) :
    x * a = evenPart a * x + oddComponent a * A.parity x := by
  rw [A.odd_comm _ (A.parity x) (parity_oddComponent a), A.parity_parity,
    A.even_comm _ x (parity_evenPart a), ← mul_add, evenPart_add_oddComponent]

/-- Pullback of functions, as a map of families. -/
def pullbackMap (f : Supermanifold.Hom T S) :
    Cohomomorphism f (functionsSheaf S) (functionsSheaf T) where
  app U := (f.pullback U).toAlgHom.toAddMonoidHom
  continuous U := f.continuous_pullback U
  natural h x := f.pullback_restrict h x
  app_smul U a x := map_mul (f.pullback U).toAlgHom a x
  app_parity U x := (f.pullback U).map_parity x

theorem pullbackMap_one (f : Supermanifold.Hom T S) (U : Opens S.space) :
    (pullbackMap f).app U (1 : S.functions U) = (1 : T.functions _) :=
  map_one (f.pullback U).toAlgHom

/-- Scalars act on an even section. -/
def ModuleSheaf.smulOperator (V : ModuleSheaf S) (v : V.sections ⊤) (hv : V.parity ⊤ v = v) :
    Operator (functionsSheaf S) V where
  app U :=
    { toFun := fun a => (show S.functions U from a) • V.restrict le_top v
      map_add' := fun a b => add_smul (show S.functions U from a) b _
      map_smul' := fun r a => smul_assoc r (show S.functions U from a) _ }
  continuous U := by
    let := functionsTopology S U
    exact (V.continuous_smul U).comp (Continuous.prodMk continuous_id continuous_const)
  natural {U U'} h x := by
    change (S.restrict h x) • V.restrict le_top v =
      V.restrict h ((show S.functions U' from x) • V.restrict le_top v)
    rw [V.restrict_smul, V.restrict_restrict]
  map_smul U a x := mul_smul a (show S.functions U from x) _
  map_parity U x := by
    change (S.functions U).parity x • V.restrict le_top v =
      V.parity U ((show S.functions U from x) • V.restrict le_top v)
    rw [V.parity_smul, ← V.restrict_parity, hv]

theorem ModuleSheaf.smulOperator_one {V : ModuleSheaf S} {v : V.sections ⊤}
    (hv : V.parity ⊤ v = v) : (smulOperator V v hv).app ⊤ (1 : S.functions ⊤) = v :=
  (one_smul (S.functions ⊤) _).trans (V.restrict_refl ⊤ v)

/-- The value at one of an operator out of the functions is even. -/
theorem ModuleSheaf.Operator.parity_one {V : ModuleSheaf S} (L : Operator (functionsSheaf S) V) :
    V.parity ⊤ (L.app ⊤ (1 : S.functions ⊤)) = L.app ⊤ (1 : S.functions ⊤) :=
  (L.map_parity ⊤ _).symm.trans (congrArg (L.app ⊤) (map_one (S.functions ⊤).parity))

/-- An operator out of the functions is determined by its value at one. -/
theorem ModuleSheaf.Operator.eq_smulOperator {V : ModuleSheaf S}
    (L : Operator (functionsSheaf S) V) :
    L = smulOperator V (L.app ⊤ (1 : S.functions ⊤)) L.parity_one := by
  ext U x
  refine ((congrArg (L.app U) ?_).trans (L.map_smul U x _)).trans
    (congrArg ((show S.functions U from x) • ·)
      (L.natural (le_top : U ≤ ⊤) (1 : S.functions ⊤)))
  exact ((congrArg ((show S.functions U from x) * ·)
    (map_one (S.restrict le_top).toAlgHom)).trans (mul_one _)).symm

/-- Operators out of the functions that agree at one are equal. -/
theorem ModuleSheaf.Operator.ext_one {V : ModuleSheaf S} {L L' : Operator (functionsSheaf S) V}
    (h : L.app ⊤ (1 : S.functions ⊤) = L'.app ⊤ (1 : S.functions ⊤)) : L = L' := by
  rw [L.eq_smulOperator, L'.eq_smulOperator]
  congr 1

theorem isPullback_pullbackMap (f : Supermanifold.Hom T S) : (pullbackMap f).IsPullback := by
  intro W ψ
  have hψ : W.parity ⊤ (ψ.app ⊤ (1 : S.functions ⊤)) = ψ.app ⊤ (1 : S.functions ⊤) :=
    (ψ.app_parity ⊤ _).symm.trans (congrArg (ψ.app ⊤) (map_one (S.functions ⊤).parity))
  refine ⟨smulOperator W _ hψ, fun U x => ?_, fun L hL => Operator.ext_one ?_⟩
  · have h := ψ.natural (le_top : U ≤ ⊤) (1 : S.functions ⊤)
    change (f.pullback U x) • W.restrict le_top (ψ.app ⊤ _) = ψ.app U x
    exact ((ψ.app_smul U x _).trans (congrArg (f.pullback U x • ·) h)).symm.trans
      (congrArg (ψ.app U) ((congrArg ((show S.functions U from x) * ·)
        (map_one (S.restrict le_top).toAlgHom)).trans (mul_one _)))
  · exact ((congrArg (L.app ⊤) (pullbackMap_one f ⊤).symm).trans (hL ⊤ (1 : S.functions ⊤))).trans
      (smulOperator_one hψ).symm

/-- Multiplication of functions. -/
def mulBilinear (S : Supermanifold.{u}) :
    Bilinear (functionsSheaf S) (functionsSheaf S) (functionsSheaf S) where
  app U := LinearMap.mul ℝ (S.functions U)
  continuous U := (functionsSheaf S).continuous_smul U
  natural {_ U'} h x y :=
    (map_mul (S.restrict h).toAlgHom (show S.functions U' from x) (show S.functions U' from y)).symm
  app_smul_left U a x y :=
    mul_assoc a (show S.functions U from x) (show S.functions U from y)
  app_smul_right U a x y := by
    suffices ∀ x y : S.functions U, x * (a * y) =
        evenPart a * (x * y) + oddComponent a * ((S.functions U).parity x * y) from this x y
    intro x y
    rw [← mul_assoc, mul_eq_evenPart_mul_add x a, add_mul, mul_assoc, mul_assoc]
  app_parity U x y :=
    map_mul (S.functions U).parity (show S.functions U from x) (show S.functions U from y)

theorem isTensor_mulBilinear (S : Supermanifold.{u}) : (mulBilinear S).IsTensor := by
  intro W b
  have h1 : (functionsSheaf S).parity ⊤ (1 : S.functions ⊤) = (1 : S.functions ⊤) :=
    map_one (S.functions ⊤).parity
  have hb : W.parity ⊤ (b.app ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤)) =
      b.app ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤) :=
    (b.app_parity ⊤ _ _).trans (congrArg₂ (b.app ⊤ · ·) h1 h1)
  refine ⟨smulOperator W _ hb, fun U x y => ?_, fun L hL => Operator.ext_one ?_⟩
  · have h := b.natural (le_top : U ≤ ⊤) (1 : S.functions ⊤) (1 : S.functions ⊤)
    have h1 : (functionsSheaf S).restrict (le_top : U ≤ ⊤) (1 : S.functions ⊤) =
        (1 : S.functions U) := map_one (S.restrict le_top).toAlgHom
    simp only [h1] at h
    change ((show S.functions U from x) * (show S.functions U from y)) •
      W.restrict le_top (b.app ⊤ _ _) = b.app U x y
    refine (congrArg (((show S.functions U from x) * (show S.functions U from y)) • ·)
      h.symm).trans ((mul_smul _ _ _).trans ?_)
    have hy : (show S.functions U from y) • b.app U (1 : S.functions U) (1 : S.functions U)
        = b.app U (1 : S.functions U) y := by
      refine Eq.trans ?_ (congrArg (b.app U (1 : S.functions U))
        (mul_one (show S.functions U from y)))
      refine Eq.trans ?_ (b.app_smul_right U (show S.functions U from y)
        (1 : S.functions U) (1 : S.functions U)).symm
      rw [show (functionsSheaf S).parity U (1 : S.functions U) = (1 : S.functions U) from
        map_one (S.functions U).parity, ← add_smul, evenPart_add_oddComponent]
    rw [hy]
    exact (b.app_smul_left U (show S.functions U from x) (1 : S.functions U) y).symm.trans
      (congrArg (fun z => b.app U z y) (mul_one (show S.functions U from x)))
  · exact ((congrArg (L.app ⊤) (mul_one (1 : S.functions ⊤)).symm).trans
      (hL ⊤ (1 : S.functions ⊤) (1 : S.functions ⊤))).trans (smulOperator_one hb).symm

end Supermanifold

end
