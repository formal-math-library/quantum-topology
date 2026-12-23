import Canon.Lemmas.Checks.Supergeometry.Flips
import Canon.Lemmas.Supergeometry.InternalTwist.OddFunctor
import Canon.Lemmas.Supergeometry.InternalTwist.OddInterchange
import Canon.Lemmas.Supergeometry.InternalTwist.RightFunctions

/-!
# The internal functor of a twist of dimension `0|1`

A twist of dimension `0|1` assigns to the empty manifold the functions on the parameter space, and
to a bordism a family of vector spaces, on which the functions act from both sides.

## Main definitions

* `Supermanifold.ModuleSheaf.bimodule V`: a family of vector spaces as a bimodule over functions.
* `Supermanifold.EuclideanTwist.toFunctor T`: the twist `T` as a functor of internal categories.
* `Supermanifold.OddInternalFunctor.constant I X`: the functor of the constant twist `T⁰`.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {S' S : Supermanifold.{u}}

/-- The pullback of functions as a map of algebras. -/
def functionsAlgebraMap (f : Hom S' S) : (functionsAlgebra S').Map f (functionsAlgebra S) where
  toCohomomorphism := pullbackMap f
  isPullback := isPullback_pullbackMap f
  map_mul U x y := map_mul (f.pullback U).toAlgHom (show S.functions U from x) y
  map_one := map_one (f.pullback ⊤).toAlgHom

/-- A family of vector spaces as a bimodule over the functions, which act from the right by the sign
rule. -/
def ModuleSheaf.bimodule (V : ModuleSheaf S) :
    BimoduleSheaf (functionsAlgebra S) (functionsAlgebra S) where
  obj := V
  left := V.mulLeft
  right := V.mulRight
  one_left U x := (congrArg (V.mulLeft.app U · x) (restrict_one U)).trans
    (one_smul (S.functions U) x)
  right_one U x := (congrArg (V.mulRight.app U x) (restrict_one U)).trans (V.smulRight_one x)
  mul_left U a b x := mul_smul (show S.functions U from a) (show S.functions U from b) x
  right_mul _ x a b := (smulRight_smulRight a b x).symm
  left_right U a x b := V.smulRight_smul b (show S.functions U from a) x

/-- A cartesian map of families of vector spaces as a map of bimodules. -/
def ModuleSheaf.Cohomomorphism.bimoduleMap {f : Hom S' S} {V : ModuleSheaf S} {V' : ModuleSheaf S'}
    (φ : Cohomomorphism f V V') (h : φ.IsPullback) : BimoduleSheaf.Map (functionsAlgebraMap f)
      (functionsAlgebraMap f) V'.bimodule V.bimodule where
  toCohomomorphism := φ
  isPullback := h
  map_left U a x := φ.app_smul U a x
  map_right _ x a := φ.app_smulRight a x

/-- The multiplication of a product of sections by a product of functions. -/
theorem ModuleSheaf.Bilinear.smul_mul_app {V V' W : ModuleSheaf S} (m : Bilinear V V' W)
    {U : Opens S.space} (a : S.functions U) {c : S.functions U} {x : V.sections U}
    (y : V'.sections U) {p q : ℕ} (hx : V.HasDegree x p)
    (hc : (S.functions U).parity c = (-1 : ℤ) ^ q • c) :
    (a * c) • m.app U x y = (-1 : ℤ) ^ (p * q) • m.app U (a • x) (c • y) := by
  rw [m.app_smul_left, m.app_smul_right_of_degree hc hx, mul_comm q, smul_comm a, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, mul_smul]

/-- The tensor product of families of vector spaces is that of the bimodules. -/
theorem ModuleSheaf.Bilinear.IsTensor.bimodule {V V' W : ModuleSheaf S} {m : Bilinear V V' W}
    (h : m.IsTensor) : BimoduleSheaf.IsTensor (B := V.bimodule) (C := V'.bimodule)
      (D := W.bimodule) (mulBilinear S) (mulBilinear S) m where
  isTensor := h
  left _ a _ _ y _ _ hx hc := m.smul_mul_app a y hx hc
  right _ x _ _ c _ _ ha hy := m.smulRight_mul_app c x ha hy

/-- The tensor product of families of vector spaces is the composite of the bimodules. -/
theorem ModuleSheaf.Bilinear.IsTensor.isComposite {V V' W : ModuleSheaf S} {m : Bilinear V V' W}
    (h : m.IsTensor) :
    BimoduleSheaf.IsComposite (B₂ := V.bimodule) (B₁ := V'.bimodule) (B := W.bimodule) m where
  isTensorOver := ⟨fun _ x a y => (m.app_smul a x y).symm, fun W b _ => h W b⟩
  left := m.app_smul_left
  right _ x y a := m.app_smulRight a x y

/-- Functions act on an even section from the right as they do from the left. -/
theorem ModuleSheaf.smulRight_of_even {V : ModuleSheaf S} {U : Opens S.space} {x : V.sections U}
    (hx : V.parity U x = x) (a : S.functions U) : V.smulRight a x = a • x := by
  rw [smulRight, hx, ← add_smul, evenPart_add_oddComponent]

/-- The functor that assigns the functions on the parameter space to the empty manifold. -/
def functionsFunctor : OddObjectFunctor.{u} where
  obj := functionsAlgebra
  map := functionsAlgebraMap
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  map_flip _ _ := rfl
  union := mulBilinear
  isTensor_union S :=
    { isTensor := isTensor_mulBilinear S
      one := one_mul (1 : S.functions ⊤)
      mul := fun U _ _ _ _ _ _ => (S.functions U).mul_mul_mul_comm_of_parity }
  map_union f := (functionsAlgebraMap f).map_mul
  union_comm {S} U _ _ _ _ := (S.functions U).mul_comm_of_parity
  union_assoc := (functionsAlgebra _).mul_assoc
  isFreeOn_one := isFreeOn_functionsSheaf
  one_union := (functionsAlgebra _).one_mul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- The second part of a disjoint union is the whole if the first is empty. -/
def EuclideanBordism.Union.rightHom {B₀ B B' : EuclideanBordism I X S} (w : Union B₀ B B')
    (hB : IsEmpty B₀.total.space) : Hom (.id S) B B' where
  toIsometry := w.right
  existsUnique t y hy := by
    obtain ⟨x | x, rfl⟩ := w.isUnion.1.2 y
    · exact hB.elim x
    · have h := congrArg (fun k : Supermanifold.Hom B.total S => k x) w.right.proj_comp
      exact ⟨x, ⟨h.symm.trans hy, rfl⟩, fun z hz => Sum.inr_injective (w.isUnion.1.1 hz.2)⟩
  toTarget_comp := w.isUnion.2.2

namespace EuclideanTwist

variable (T : EuclideanTwist I X)

/-- The unit section on an empty bordism is even. -/
theorem parity_one (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space) :
    (T.obj B).parity ⊤ (T.one B hB) = T.one B hB :=
  (T.map_flip B.flip rfl ⊤ _).symm.trans (T.map_one B.flip hB hB)

theorem parity_restrict_one (B : EuclideanBordism I X S) (hB : IsEmpty B.total.space)
    (U : Opens S.space) : (T.obj B).parity U ((T.obj B).restrict le_top (T.one B hB)) =
      (T.obj B).restrict le_top (T.one B hB) := by
  rw [← ModuleSheaf.restrict_parity, parity_one]

variable {B₀ B B' : EuclideanBordism I X S}

/-- The unit section on an empty bordism is a unit from the right. -/
theorem union_one (w : EuclideanBordism.Union B B₀ B') (hB : IsEmpty B₀.total.space)
    (h : EuclideanBordism.Hom (.id S) B B') (e : h.map = w.left.map) (U x) :
    (T.map h).app U ((T.union w).app U x ((T.obj B₀).restrict le_top (T.one B₀ hB))) = x := by
  have key (x p) (hx : (T.obj B).HasDegree x p) : (T.map h).app U ((T.union w).app U x
      ((T.obj B₀).restrict le_top (T.one B₀ hB))) = x := by
    rw [T.union_comm w w.symm rfl rfl U x _ p 0 hx ((T.parity_restrict_one B₀ hB U).trans
      (one_smul ℤ _).symm), mul_zero, pow_zero, one_smul]
    exact T.one_union w.symm hB h e U x
  refine induction_parity (fun x hx => key x 0 (hx.trans (one_smul ℤ _).symm))
    (fun x hx => key x 1 (hx.trans (neg_one_smul ℤ _).symm)) (fun x y hx hy => ?_) x
  rw [map_add, LinearMap.add_apply, map_add]
  exact congrArg₂ (· + ·) hx hy

theorem injective_map (h : B ⟶ B') (U : Opens S.space) : Function.Injective ((T.map h).app U) :=
  Function.LeftInverse.injective (g := (T.map (inv h)).app U) fun x =>
    (T.map_comp h (inv h) U x).symm.trans (T.map_id _ (congrArg
      (fun k : EuclideanBordism.Hom (.id S) B' B' => k.map) (IsIso.inv_hom_id h)) U x)

/-- The unit of a disjoint union of empty bordisms is the product of the units. -/
theorem union_one_one (w : EuclideanBordism.Union B₀ B B') (hB₀ : IsEmpty B₀.total.space)
    (hB : IsEmpty B.total.space) (hB' : IsEmpty B'.total.space) :
    (T.union w).app ⊤ (T.one B₀ hB₀) (T.one B hB) = T.one B' hB' := by
  refine T.injective_map (w.rightHom hB₀) ⊤ (Eq.trans ?_ (T.map_one _ hB hB').symm)
  refine Eq.trans ?_ (T.one_union w hB₀ (w.rightHom hB₀) rfl ⊤ (T.one B hB))
  rw [ModuleSheaf.restrict_refl]

/-- The functor on bordisms. -/
def bordismFunctor : OddBordismFunctor I X functionsFunctor where
  obj B := (T.obj B).bimodule
  map h := (T.map h).bimoduleMap (T.isPullback_map h)
  map_id := T.map_id
  map_comp := T.map_comp
  map_flip := T.map_flip
  union := T.union
  isTensor_union w := (T.isTensor_union w).bimodule
  map_union := T.map_union
  union_comm := T.union_comm
  union_assoc := T.union_assoc
  one := T.one
  map_one := T.map_one
  isFreeOn_one := T.isFreeOn_one
  one_union := T.one_union

/-- A **twist as a functor of internal categories** in dimension `0|1`. -/
def toFunctor : OddInternalFunctor I X where
  onObjects := functionsFunctor
  onBordisms := T.bordismFunctor
  mu := T.union
  isComposite_mu w := (T.isTensor_union w).isComposite
  map_mu := T.map_union
  mu_assoc := T.union_assoc
  mu_union := T.union_union_union
  eps B hB := smulOperator (T.obj B) (T.one B hB) (T.parity_one B hB)
  epsInv B hB := (T.isFreeOn_one B hB).coordinateOperator (T.parity_one B hB)
  epsInv_eps {S} B hB U a := ((T.isFreeOn_one B hB).coordinate.app U).map_smul
    (show S.functions U from a) _ |>.trans ((congrArg ((show S.functions U from a) * ·)
      ((T.isFreeOn_one B hB).coordinate_self U)).trans (mul_one _))
  eps_epsInv B hB U x := (T.isFreeOn_one B hB).coordinate_smul x
  eps_left {S} _ _ U a b := mul_smul (show S.functions U from a) (show S.functions U from b) _
  eps_right {S} B hB U a b := by
    refine (mul_smul (show S.functions U from a) (show S.functions U from b) _).trans ?_
    exact (congrArg ((show S.functions U from a) • ·) (smulRight_of_even
      (T.parity_restrict_one B hB U) _).symm).trans ((T.obj B).smulRight_smul _ _ _).symm
  map_eps {_ _ f _ B} h hB' hB U a := ((T.map h).app_smul U _ _).trans
    (congrArg (f.pullback U a • ·) (((T.map h).natural le_top _).trans
      (congrArg ((T.obj _).restrict _) (T.map_one h hB' hB))))
  eps_union {S B C D} w hB hC hD U a b := by
    refine Eq.trans ?_ (((T.union w).app_smul_left U (show S.functions U from a) _ _).trans
      (congrArg ((show S.functions U from a) • ·) (((T.union w).applyLeft
        (T.parity_one B hB)).map_smul U (show S.functions U from b) _))).symm
    refine (mul_smul (show S.functions U from a) (show S.functions U from b) _).trans ?_
    rw [← T.union_one_one w hB hC hD]
    exact congrArg (fun z => (show S.functions U from a) • (show S.functions U from b) • z)
      ((T.union w).natural le_top _ _).symm
  eps_one B hB := smulOperator_one _
  mu_eps_left w hB h e U a x :=
    (congrArg ((T.map h).app U) ((T.union w).app_smul_left U _ _ x)).trans
      (((T.map h).app_smul U _ _).trans (congrArg (_ • ·) (T.one_union w hB h e U x)))
  mu_eps_right w hB h e U x a := (congrArg ((T.map h).app U) ((T.union w).app_smul _ x _)).trans
    (T.union_one w hB h e U _)

end EuclideanTwist

variable (I X) in
/-- **The constant twist** `T⁰` as a functor of internal categories in dimension `0|1`: every
bordism goes to the functions on the parameter space as a bimodule over themselves. -/
def OddInternalFunctor.constant : OddInternalFunctor I X where
  onObjects := functionsFunctor
  onBordisms :=
    { obj := fun {S} _ => (functionsAlgebra S).bimodule
      map := fun {_ _ f} _ _ _ =>
        { toCohomomorphism := pullbackMap f
          isPullback := isPullback_pullbackMap f
          map_left := (functionsAlgebraMap f).map_mul
          map_right := (functionsAlgebraMap f).map_mul }
      map_id := fun _ _ _ _ => rfl
      map_comp := fun _ _ _ _ => rfl
      map_flip := fun _ _ _ _ => rfl
      union := fun {S} _ _ _ _ => mulBilinear S
      isTensor_union := fun {S} _ _ _ _ =>
        ⟨isTensor_mulBilinear S, (functionsFunctor.isTensor_union S).mul,
          (functionsFunctor.isTensor_union S).mul⟩
      map_union := fun {_ _ f} _ _ _ _ _ _ _ _ _ _ _ _ _ => (functionsAlgebraMap f).map_mul
      union_comm := fun _ _ _ _ => functionsFunctor.union_comm
      union_assoc := fun _ _ _ _ _ _ _ => functionsFunctor.union_assoc
      one := fun {S} _ _ => (1 : S.functions ⊤)
      map_one := fun {_ _ f} _ _ _ _ _ => (functionsAlgebraMap f).map_one
      isFreeOn_one := fun {S} _ _ => isFreeOn_functionsSheaf S
      one_union := fun _ _ _ _ => functionsFunctor.one_union }
  mu {S} _ _ _ _ := mulBilinear S
  isComposite_mu {S} _ _ _ _ := ⟨isTensorOver_mulBilinear S, (functionsAlgebra S).mul_assoc,
    fun U x y a => ((functionsAlgebra S).mul_assoc U x y a).symm⟩
  map_mu {_ _ f} _ _ _ _ _ _ _ _ _ _ _ _ _ := (functionsAlgebraMap f).map_mul
  mu_assoc _ _ _ _ _ _ _ := functionsFunctor.union_assoc
  mu_union _ _ _ _ _ _ _ _ _ _ U x₂ y₂ x₁ y₁ _ _ hx hy :=
    (functionsFunctor.isTensor_union _).mul U x₂ y₂ x₁ y₁ _ _ hx hy
  eps {S} _ _ := .id (functionsSheaf S)
  epsInv {S} _ _ := .id (functionsSheaf S)
  epsInv_eps _ _ _ _ := rfl
  eps_epsInv _ _ _ _ := rfl
  eps_left _ _ _ _ _ := rfl
  eps_right _ _ _ _ _ := rfl
  map_eps _ _ _ _ _ := rfl
  eps_union _ _ _ _ _ _ _ := rfl
  eps_one _ _ := rfl
  mu_eps_left _ _ _ _ _ _ _ := rfl
  mu_eps_right _ _ _ _ _ _ _ := rfl

end Supermanifold

end
