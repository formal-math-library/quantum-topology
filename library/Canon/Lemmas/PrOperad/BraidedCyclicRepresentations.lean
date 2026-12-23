/-
A braiding that is not symmetric on the representations of the cyclic group of order three.
-/
import Canon.Lemmas.PrOperad.CyclicRepresentations
import Mathlib.Algebra.Module.BigOperators

/-!
# A balanced braided category that is not symmetric

The representations over the field with seven elements of the cyclic group of order three,
graded by the eigenvalues `2 ^ j` of a generator, carry the braiding of the bicharacter
`(i, j) ↦ 2 ^ (i * j)` and the twist `j ↦ 2 ^ (j * j)`.  Both are written as operators of the
group algebra, so that each law is a convolution identity of coefficients in `ZMod 3`.

* `PrTensor.CyclicRep.characterBraiding`: the braiding.
* `PrTensor.CyclicRep.characterTwist`, `PrTensor.CyclicRep.isTwist_characterTwist`: its twist.
* `PrTensor.CyclicRep.double_braiding_seven`: the double braiding of two lines of degree one is
  the multiplication by `4`.
-/

namespace PrTensor.CyclicRep

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

/-- The power of `2`, a cube root of one, of an exponent modulo three. -/
def root (a : ZMod 3) : ZMod 7 := 2 ^ a.val

/-- The action of a class modulo three on a representation. -/
def act (X : Obj) (a : ZMod 3) : (X.V : Type) →ₗ[ZMod 7] (X.V : Type) :=
  (X.ρ (Multiplicative.ofAdd a)).hom

theorem act_act (X : Obj) (a b : ZMod 3) (x : X.V) : act X a (act X b x) = act X (a + b) x :=
  (congrArg (fun f => (f : X.V ⟶ X.V).hom x)
    (map_mul X.ρ (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))).symm

theorem act_zero (X : Obj) (x : X.V) : act X 0 x = x :=
  congrArg (fun f => (f : X.V ⟶ X.V).hom x) (map_one X.ρ)

theorem act_hom {X Y : Obj} (f : X ⟶ Y) (a : ZMod 3) (x : X.V) :
    f.hom.hom (act X a x) = act Y a (f.hom.hom x) :=
  congrArg (fun g => (g : X.V ⟶ Y.V).hom x) (f.comm (Multiplicative.ofAdd a))

theorem act_tensor (X Y : Obj) (a : ZMod 3) (x : X.V) (y : Y.V) :
    act (X ⊗ Y) a (x ⊗ₜ[ZMod 7] y) = act X a x ⊗ₜ[ZMod 7] act Y a y := rfl

/-- The operator on a tensor product of coefficients in the group algebra of the square. -/
def pairOp (X Y : Obj) (c : ZMod 3 → ZMod 3 → ZMod 7) :
    (X.V : Type) ⊗[ZMod 7] (Y.V : Type) →ₗ[ZMod 7] (X.V : Type) ⊗[ZMod 7] (Y.V : Type) :=
  ∑ a, ∑ b, c a b • TensorProduct.map (act X a) (act Y b)

theorem pairOp_tmul (X Y : Obj) (c : ZMod 3 → ZMod 3 → ZMod 7) (x : X.V) (y : Y.V) :
    pairOp X Y c (x ⊗ₜ[ZMod 7] y) = ∑ a, ∑ b, c a b • (act X a x ⊗ₜ[ZMod 7] act Y b y) := by
  simp only [pairOp, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]

/-- The convolution of coefficients. -/
def conv (c d : ZMod 3 → ZMod 3 → ZMod 7) (s t : ZMod 3) : ZMod 7 :=
  ∑ a, ∑ b, c a b * d (s - a) (t - b)

/-- The coefficients of one. -/
def unitCoeff (a b : ZMod 3) : ZMod 7 := if a = 0 ∧ b = 0 then 1 else 0

theorem sum_conv {M : Type} [AddCommGroup M] [Module (ZMod 7) M]
    (c d : ZMod 3 → ZMod 3 → ZMod 7) (G : ZMod 3 → ZMod 3 → M) :
    ∑ a, ∑ b, ∑ a', ∑ b', (c a b * d a' b') • G (a + a') (b + b') =
      ∑ s, ∑ t, conv c d s t • G s t := by
  simp only [conv, Finset.sum_smul]
  conv_rhs => enter [2, s]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => enter [2, s]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun a' => ?_
  refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun b' => ?_
  simp

theorem pairOp_comp (X Y : Obj) (c d : ZMod 3 → ZMod 3 → ZMod 7) :
    pairOp X Y c ∘ₗ pairOp X Y d = pairOp X Y (conv c d) := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, pairOp_tmul, map_sum, map_smul, Finset.smul_sum, smul_smul,
    act_act]
  rw [← sum_conv c d fun s t => act X s x ⊗ₜ[ZMod 7] act Y t y]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => enter [2, a']; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  simp only [mul_comm]

theorem pairOp_unitCoeff (X Y : Obj) : pairOp X Y unitCoeff = LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  rw [pairOp_tmul, Fintype.sum_eq_single 0, Fintype.sum_eq_single 0]
  · simp [unitCoeff, act_zero]
  · intro b hb; simp [unitCoeff, hb]
  · intro a ha; simp [unitCoeff, ha]

theorem pairOp_map {X X' Y Y' : Obj} (f : X ⟶ X') (g : Y ⟶ Y')
    (c : ZMod 3 → ZMod 3 → ZMod 7) :
    pairOp X' Y' c ∘ₗ TensorProduct.map f.hom.hom g.hom.hom =
      TensorProduct.map f.hom.hom g.hom.hom ∘ₗ pairOp X Y c := by
  refine TensorProduct.ext' fun x y => ?_
  simp [pairOp_tmul, act_hom]

/-- The coefficients of the bicharacter. -/
def braidCoeff (a b : ZMod 3) : ZMod 7 := 5 * root (-(a * b))

/-- The coefficients of the inverse bicharacter. -/
def braidInvCoeff (a b : ZMod 3) : ZMod 7 := 5 * root (a * b)

/-- The operator of the bicharacter, followed by the exchange. -/
def crossing (X Y : Obj) : (X.V : Type) ⊗[ZMod 7] (Y.V : Type) ≃ₗ[ZMod 7]
    (Y.V : Type) ⊗[ZMod 7] (X.V : Type) :=
  ((LinearEquiv.ofLinearMap (pairOp X Y braidCoeff) (pairOp X Y braidInvCoeff)
    (by rw [pairOp_comp, ← pairOp_unitCoeff X Y]; congr 1; decide +kernel)
    (by rw [pairOp_comp, ← pairOp_unitCoeff X Y]; congr 1; decide +kernel)) :
      (X.V : Type) ⊗[ZMod 7] (Y.V : Type) ≃ₗ[ZMod 7] (X.V : Type) ⊗[ZMod 7] (Y.V : Type)).trans
    (TensorProduct.comm (ZMod 7) X.V Y.V)

theorem crossing_tmul (X Y : Obj) (x : X.V) (y : Y.V) :
    crossing X Y (x ⊗ₜ[ZMod 7] y) =
      ∑ a, ∑ b, braidCoeff a b • (act Y b y ⊗ₜ[ZMod 7] act X a x) := by
  simp [crossing, pairOp_tmul]

/-- The crossing of two representations. -/
def crossingIso (X Y : Obj) : X ⊗ Y ≅ Y ⊗ X :=
  Action.mkIso (crossing X Y).toModuleIso fun g => by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    change crossing X Y (act X a x ⊗ₜ[ZMod 7] act Y a y) =
      TensorProduct.map (act Y a) (act X a) (crossing X Y (x ⊗ₜ[ZMod 7] y))
    simp [crossing_tmul, act_act, add_comm]

theorem sum_hexagon {M : Type} [AddCommGroup M] [Module (ZMod 7) M]
    (G : ZMod 3 → ZMod 3 → ZMod 3 → M) :
    ∑ a, ∑ b, ∑ a', ∑ b', (braidCoeff a b * braidCoeff a' b') • G (a + a') b b' =
      ∑ s, ∑ b, braidCoeff s b • G s b b := by
  have h : ∀ s b b', ∑ a, braidCoeff a b * braidCoeff (s - a) b' =
      if b = b' then braidCoeff s b else 0 := by decide +kernel
  calc _ = ∑ s, ∑ b, ∑ b', (∑ a, braidCoeff a b * braidCoeff (s - a) b') • G s b b' := by
        simp only [Finset.sum_smul]
        conv_rhs => enter [2, s, 2, b]; rw [Finset.sum_comm]
        conv_rhs => enter [2, s]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun a' => ?_
        simp
    _ = _ := by simp [h, ite_smul, Finset.sum_ite_eq]

set_option maxHeartbeats 400000 in
-- The hexagons unfold the structure maps of representations down to linear maps.
/-- The representations of the cyclic group, braided by the bicharacter. -/
abbrev characterBraiding : BraidedCategory Obj where
  braiding := crossingIso
  braiding_naturality_right X {Y Z} f := by
    refine Action.hom_ext _ _ (ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_))
    change crossing X Z (x ⊗ₜ[ZMod 7] f.hom.hom y) =
      TensorProduct.map f.hom.hom LinearMap.id (crossing X Y (x ⊗ₜ[ZMod 7] y))
    simp [crossing_tmul, act_hom]
  braiding_naturality_left {X Y} f Z := by
    refine Action.hom_ext _ _ (ModuleCat.hom_ext (TensorProduct.ext' fun x z => ?_))
    change crossing Y Z (f.hom.hom x ⊗ₜ[ZMod 7] z) =
      TensorProduct.map LinearMap.id f.hom.hom (crossing X Z (x ⊗ₜ[ZMod 7] z))
    simp [crossing_tmul, act_hom]
  hexagon_forward X Y Z := by
    refine Action.hom_ext _ _ (ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_))
    change TensorProduct.assoc (ZMod 7) Y.V Z.V X.V (crossing X (Y ⊗ Z) (x ⊗ₜ (y ⊗ₜ z))) =
      TensorProduct.map LinearMap.id (crossing X Z).toLinearMap
        (TensorProduct.assoc (ZMod 7) Y.V X.V Z.V
          (TensorProduct.map (crossing X Y).toLinearMap LinearMap.id ((x ⊗ₜ y) ⊗ₜ z)))
    simp only [crossing_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
      TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, act_tensor,
      TensorProduct.assoc_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum,
      smul_smul, act_act]
    refine (sum_hexagon fun s b b' => act Y b y ⊗ₜ (act Z b' z ⊗ₜ act X s x)).symm.trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [add_comm a]
  hexagon_reverse X Y Z := by
    refine Action.hom_ext _ _ (ModuleCat.hom_ext (TensorProduct.ext_threefold' fun x y z => ?_))
    change (TensorProduct.assoc (ZMod 7) Z.V X.V Y.V).symm
        (crossing (X ⊗ Y) Z ((x ⊗ₜ y) ⊗ₜ z)) =
      TensorProduct.map (crossing X Z).toLinearMap LinearMap.id
        ((TensorProduct.assoc (ZMod 7) X.V Z.V Y.V).symm
          (TensorProduct.map LinearMap.id (crossing Y Z).toLinearMap (x ⊗ₜ (y ⊗ₜ z))))
    simp only [crossing_tmul, TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
      TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul, act_tensor,
      TensorProduct.assoc_symm_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      Finset.smul_sum, smul_smul, act_act]
    have h : ∀ a b, braidCoeff a b = braidCoeff b a := fun a b => by simp [braidCoeff, mul_comm]
    refine Eq.trans ?_ ((sum_hexagon fun t u r =>
      (act Z t z ⊗ₜ act X r x) ⊗ₜ act Y u y).symm.trans ?_)
    · refine Finset.sum_comm.trans
        (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
      rw [h b a]
      exact congrArg _ (TensorProduct.assoc_symm_tmul _ _ _)
    · refine Finset.sum_comm.trans
        (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
      refine Finset.sum_comm.trans
        (Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_)
      rw [h b a, h b' a', add_comm b b']

/-- The coefficients of the twist: its value in degree `j` is `2 ^ (j * j)`. -/
def twistCoeff (a : ZMod 3) : ZMod 7 := ∑ j : ZMod 3, root (j * j) * (5 * root (-(j * a)))

/-- The coefficients of the inverse of the twist. -/
def twistInvCoeff (a : ZMod 3) : ZMod 7 := ∑ j : ZMod 3, root (-(j * j)) * (5 * root (-(j * a)))

theorem crossing_crossing (X Y : Obj) (x : X.V) (y : Y.V) :
    crossing Y X (crossing X Y (x ⊗ₜ[ZMod 7] y)) =
      pairOp X Y (conv braidCoeff braidCoeff) (x ⊗ₜ[ZMod 7] y) := by
  rw [← pairOp_comp, LinearMap.comp_apply, crossing_tmul, pairOp_tmul]
  simp only [map_sum, map_smul, crossing_tmul, pairOp_tmul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun b' _ => ?_))
  simp [braidCoeff, mul_comm]

/-- The operator of coefficients in the group algebra on one representation. -/
def singleOp (X : Obj) (t : ZMod 3 → ZMod 7) : (X.V : Type) →ₗ[ZMod 7] (X.V : Type) :=
  ∑ a, t a • act X a

theorem singleOp_apply (X : Obj) (t : ZMod 3 → ZMod 7) (x : X.V) :
    singleOp X t x = ∑ a, t a • act X a x := by
  simp [singleOp]

theorem singleOp_singleOp (X : Obj) (t t' : ZMod 3 → ZMod 7) (x : X.V) :
    singleOp X t (singleOp X t' x) = ∑ s, (∑ a, t a * t' (s - a)) • act X s x := by
  simp only [singleOp_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, act_act,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
  simp [mul_comm]

/-- The twist on one representation. -/
def twistIso (X : Obj) : X ≅ X :=
  Action.mkIso
    (LinearEquiv.toModuleIso
      ((LinearEquiv.ofLinearMap (singleOp X twistCoeff) (singleOp X twistInvCoeff)
        (LinearMap.ext fun x => by
          have h : ∀ s, ∑ a, twistCoeff a * twistInvCoeff (s - a) = if s = 0 then 1 else 0 := by
            decide +kernel
          simp [singleOp_singleOp, h, act_zero])
        (LinearMap.ext fun x => by
          have h : ∀ s, ∑ a, twistInvCoeff a * twistCoeff (s - a) = if s = 0 then 1 else 0 := by
            decide +kernel
          simp [singleOp_singleOp, h, act_zero])) :
        (X.V : Type) ≃ₗ[ZMod 7] (X.V : Type))) fun g => by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change singleOp X twistCoeff (act X a x) = act X a (singleOp X twistCoeff x)
    simp [singleOp_apply, act_act, add_comm]

/-- The twist of the bicharacter, as an automorphism of the identity functor. -/
def characterTwist : 𝟭 category.carrier ≅ 𝟭 category.carrier :=
  NatIso.ofComponents twistIso fun {X Y} f => Action.hom_ext _ _ (ModuleCat.hom_ext
    (LinearMap.ext fun x => by
      change singleOp Y twistCoeff (f.hom.hom x) = f.hom.hom (singleOp X twistCoeff x)
      simp [singleOp_apply, act_hom]))

theorem characterTwist_apply (X : Obj) (x : X.V) :
    (characterTwist.hom.app X).hom.hom x = singleOp X twistCoeff x := rfl

theorem crossingIso_apply (X Y : Obj) (t : (X.V : Type) ⊗[ZMod 7] (Y.V : Type)) :
    (crossingIso X Y).hom.hom.hom t = crossing X Y t := rfl

theorem twistIso_tensor (X Y : Obj) :
    (twistIso (X ⊗ Y)).hom =
      (crossingIso X Y).hom ≫ (crossingIso Y X).hom ≫ ((twistIso X).hom ⊗ₘ (twistIso Y).hom) := by
  refine Action.hom_ext _ _ (ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_))
  rw [Action.comp_hom, Action.comp_hom, Action.tensorHom_hom, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  change singleOp (X ⊗ Y) twistCoeff (x ⊗ₜ y) =
    TensorProduct.map (singleOp X twistCoeff) (singleOp Y twistCoeff)
      (crossing Y X (crossing X Y (x ⊗ₜ y)))
  have hmap : TensorProduct.map (singleOp X twistCoeff) (singleOp Y twistCoeff) =
      pairOp X Y fun a b => twistCoeff a * twistCoeff b := TensorProduct.ext' fun x y => by
    simp only [TensorProduct.map_tmul, singleOp_apply, pairOp_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      Finset.smul_sum]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm])
  have hdiag : conv (fun a b => twistCoeff a * twistCoeff b) (conv braidCoeff braidCoeff) =
      fun a b => if a = b then twistCoeff a else 0 := by
    decide +kernel
  rw [hmap, crossing_crossing, ← LinearMap.comp_apply, pairOp_comp, hdiag, pairOp_tmul,
    singleOp_apply]
  simp [ite_smul]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (act_tensor X Y a x y)

theorem isTwist_characterTwist :
    @TensorCat.IsTwist category.carrier _ _ characterBraiding characterTwist := fun X Y => by
  have h1 : ∀ Z : Obj, characterTwist.hom.app Z = (twistIso Z).hom := fun Z => rfl
  have h2 : ∀ Z W : Obj, (@BraidedCategory.braiding Obj _ _ characterBraiding Z W).hom =
      (crossingIso Z W).hom := fun Z W => rfl
  rw [h1, h1, h1, h2, h2]
  exact twistIso_tensor X Y

/-- The generator of the line `seven`. -/
def sevenOne : seven.V := (1 : ZMod 7)

theorem double_braiding_seven :
    crossing seven seven (crossing seven seven (sevenOne ⊗ₜ[ZMod 7] sevenOne)) =
      (4 : ZMod 7) • (sevenOne ⊗ₜ[ZMod 7] sevenOne) := by
  have hact : ∀ a, act seven a sevenOne = root a • sevenOne := fun a => rfl
  rw [crossing_crossing, pairOp_tmul]
  simp only [hact, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    ← Finset.sum_smul]
  congr 1

theorem twist_apply_seven_tensor :
    (twist.hom.app (seven ⊗ seven)).hom.hom (sevenOne ⊗ₜ[ZMod 7] sevenOne) =
      (4 : ZMod 7) • (sevenOne ⊗ₜ[ZMod 7] sevenOne) := by
  change act seven 1 sevenOne ⊗ₜ[ZMod 7] act seven 1 sevenOne = _
  rw [show act seven 1 sevenOne = (2 : ZMod 7) • sevenOne from rfl,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rfl

/-- For the braiding of the bicharacter the action of the generator is no twist. -/
theorem not_isTwist_twist_character :
    ¬ @TensorCat.IsTwist category.carrier _ _ characterBraiding twist := fun h => by
  have h2 : ∀ Z W : Obj, (@BraidedCategory.braiding Obj _ _ characterBraiding Z W).hom =
      (crossingIso Z W).hom := fun Z W => rfl
  have h1 := h seven seven
  rw [h2] at h1
  replace h1 := congrArg (fun f : seven ⊗ seven ⟶ seven ⊗ seven =>
    f.hom.hom (sevenOne ⊗ₜ[ZMod 7] sevenOne)) h1
  rw [Action.comp_hom, Action.comp_hom, Action.tensorHom_hom, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, crossingIso_apply,
    crossingIso_apply, twist_apply_seven_tensor, double_braiding_seven, map_smul] at h1
  change (4 : ZMod 7) • (sevenOne ⊗ₜ[ZMod 7] sevenOne) =
    (4 : ZMod 7) • (act seven 1 sevenOne ⊗ₜ[ZMod 7] act seven 1 sevenOne) at h1
  rw [show act seven 1 sevenOne = (2 : ZMod 7) • sevenOne from rfl, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, smul_smul] at h1
  have h3 := congrArg (TensorProduct.lid (ZMod 7) (ZMod 7)) h1
  exact absurd h3 (by decide +kernel)

end

end PrTensor.CyclicRep
