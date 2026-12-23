/-
The functional detecting the fundamental class of the surface with one hole, relative to it.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision.Holes
import Canon.Lemmas.StableMappingClass.Closing.Excision.Trivial
import Canon.Lemmas.StableMappingClass.Closing.DiscSystem
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.LinearCombination

/-!
# The pairing with the fundamental class

With `α`, `β` the exponents of the first handle, `(x, y) ↦ α x * β y` is a cocycle on the closed
surface group which becomes the coboundary of a function `pairing` on the free group of the
surface with one hole; that function is `-1` on the loop of the hole.  Together they give a
functional on the cone of filling the hole.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

variable {g : ℕ}

/-- The exponent of a handle generator on the closed surface group. -/
def handleExp (s : Fin g ⊕ Fin g) : Surface.surfaceGroup g →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun t => Multiplicative.ofAdd (if t = s then (1 : ℤ) else 0))
    fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, Surface.surfaceGroup.lift_surfaceRelator]
      exact List.prod_eq_one fun z hz => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
        rw [mul_right_comm _ _ (Multiplicative.ofAdd (if Sum.inl i = s then (1 : ℤ) else 0))⁻¹]
        simp

/-- The exponent on a generator. -/
@[simp]
theorem handleExp_of (s t : Fin g ⊕ Fin g) :
    (handleExp s (PresentedGroup.of t)).toAdd = if t = s then 1 else 0 := by
  simp [handleExp]

/-- The exponent of a handle as a function to `ℤ`. -/
def handleVal (s : Fin g ⊕ Fin g) (x : Surface.surfaceGroup g) : ℤ := (handleExp s x).toAdd

/-- The exponent is additive. -/
theorem handleVal_mul (s : Fin g ⊕ Fin g) (x y : Surface.surfaceGroup g) :
    handleVal s (x * y) = handleVal s x + handleVal s y := by
  simp [handleVal]

/-! ### The pairing on the surface with one hole -/

/-- The affine unipotent map with coefficients `a`, `b`. -/
def affineShear (a b : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun v := (v.1 + b, v.2 + a * v.1)
  invFun v := (v.1 - b, v.2 - a * (v.1 - b))
  left_inv v := by simp
  right_inv v := by simp

/-- The action of the surface with one hole on a plane by the first handle. -/
def pairingAction (g : ℕ) : holedGroup (g + 1) 0 →* Equiv.Perm (ℤ × ℤ) :=
  FreeGroup.lift fun x => affineShear (if x = Sum.inl (Sum.inl 0) then 1 else 0)
    (if x = Sum.inl (Sum.inr 0) then 1 else 0)

/-- The function whose coboundary is the pairing of the exponents of the first handle. -/
def pairing (g : ℕ) (x : holedGroup (g + 1) 0) : ℤ := (pairingAction g x (0, 0)).2

/-- The action by the exponents and the pairing. -/
theorem pairingAction_apply (x : holedGroup (g + 1) 0) : ∀ v : ℤ × ℤ, pairingAction g x v =
    (v.1 + handleVal (Sum.inr 0) (closeHom (g + 1) 0 x),
      v.2 + handleVal (Sum.inl 0) (closeHom (g + 1) 0 x) * v.1 + pairing g x) := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [pairing, handleVal]
  | of x =>
    rcases x with (i | i) | i
    · intro v
      by_cases h : i = 0 <;>
        simp [pairing, pairingAction, affineShear, handleVal, h]
    · intro v
      by_cases h : i = 0 <;>
        simp [pairing, pairingAction, affineShear, handleVal, h]
    · exact i.elim0
  | inv_of x ih =>
    intro v
    apply (pairingAction g (FreeGroup.of x)).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, ih]
    have h0 := congrArg (pairingAction g (FreeGroup.of x)) (show
      pairingAction g (FreeGroup.of x)⁻¹ (0, 0) =
        ((pairingAction g (FreeGroup.of x)⁻¹ (0, 0)).1, pairing g (FreeGroup.of x)⁻¹) from rfl)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, ih,
      Prod.mk.injEq] at h0
    simp only [handleVal, map_inv, toAdd_inv] at h0 ⊢
    refine Prod.ext (by simp) ?_
    dsimp only
    linear_combination h0.2 -
      (handleExp (Sum.inl 0) (closeHom (g + 1) 0 (FreeGroup.of x))).toAdd * h0.1
  | mul x y hx hy =>
    intro v
    have h : pairing g (x * y) = pairing g x + pairing g y +
        handleVal (Sum.inl 0) (closeHom (g + 1) 0 x) *
          handleVal (Sum.inr 0) (closeHom (g + 1) 0 y) := by
      rw [pairing, map_mul, Equiv.Perm.mul_apply, hy, hx]
      dsimp only
      ring
    rw [map_mul, Equiv.Perm.mul_apply, hy, hx, h, map_mul, handleVal_mul, handleVal_mul]
    dsimp only
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The coboundary of the pairing. -/
theorem pairing_mul (x y : holedGroup (g + 1) 0) :
    pairing g (x * y) = pairing g x + pairing g y +
      handleVal (Sum.inl 0) (closeHom (g + 1) 0 x) *
        handleVal (Sum.inr 0) (closeHom (g + 1) 0 y) := by
  rw [pairing, map_mul, Equiv.Perm.mul_apply, pairingAction_apply y, pairingAction_apply x]
  dsimp only
  ring

/-- The pairing is `-1` on the loop of the hole. -/
theorem pairing_circle : pairing g (circle (g + 1) 0 (Fin.last 0)) = -1 := by
  have hrest : ∀ w ∈ List.ofFn (fun i : Fin g => pairingAction g (handleHom (g + 1) 0
      (FreeGroup.of (Sum.inl i.succ) * FreeGroup.of (Sum.inr i.succ) *
        (FreeGroup.of (Sum.inl i.succ))⁻¹ * (FreeGroup.of (Sum.inr i.succ))⁻¹))), w = 1 := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    have h1 : affineShear 0 0 = 1 := Equiv.ext fun v => by simp [affineShear]
    simp [pairingAction, handleHom, h1, Fin.succ_ne_zero]
  have hc : circle (g + 1) 0 (Fin.last 0) = (handleProd (g + 1) 0)⁻¹ := by
    rw [circle, Fin.lastCases_last]
    simp
  rw [pairing, hc, handleProd, Surface.surfaceRelator_succ, map_mul, map_list_prod,
    List.map_ofFn, map_inv, map_mul, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def] at hrest ⊢
  rw [List.prod_eq_one hrest, mul_one]
  simp [pairingAction, handleHom, affineShear, Equiv.Perm.mul_apply]

/-! ### The functional on the cone of filling the hole -/

/-- The cocycle of the exponents of the first handle. -/
def cupEval (g : ℕ) : TrivDeg (Surface.surfaceGroup (g + 1)) 2 →+ ℤ :=
  Finsupp.liftAddHom fun h =>
    zmultiplesHom ℤ (handleVal (Sum.inl 0) (h 0) * handleVal (Sum.inr 0) (h 1))

/-- The cocycle on a generator. -/
@[simp]
theorem cupEval_single (h : Fin 2 → Surface.surfaceGroup (g + 1)) (m : ℤ) :
    cupEval g (single h m) = m * (handleVal (Sum.inl 0) (h 0) * handleVal (Sum.inr 0) (h 1)) := by
  simp [cupEval]

/-- The cocycle kills boundaries. -/
theorem cupEval_bdry (w : TrivDeg (Surface.surfaceGroup (g + 1)) 3) :
    cupEval g (bdry (trivCx _) 2 w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single h m =>
    rw [bdry_triv_single, map_add, map_sum, Fin.sum_univ_three, map_zsmul, map_zsmul, map_zsmul,
      cupEval_single, cupEval_single, cupEval_single, cupEval_single]
    simp [Fin.contractNth, handleVal_mul]
    ring

/-- The pairing on a boundary is the cocycle. -/
theorem oneEval_pairing_bdry (w : TrivDeg (holedGroup (g + 1) 0) 2) :
    oneEval (pairing g) (bdry (trivCx _) 1 w) =
      -cupEval g (chainMapDeg (closeHom (g + 1) 0) (AddMonoidHom.id ℤ) 2 w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]
  | single h m =>
    rw [show h = Fin.cons (h 0) fun _ => h 1 from funext fun i => by fin_cases i <;> rfl,
      bdry_pair, map_add, map_sub, map_zsmul, map_zsmul, map_zsmul, chainMapDeg_single,
      cupEval_single, oneEval_oneChain, oneEval_oneChain, oneEval_oneChain, pairing_mul]
    simp
    ring

/-- The component in degree `n` of a differential of trivial chains. -/
theorem trivChains_d_apply {G : Type} [Group G] (x : Chains (trivCx G)) (n : ℕ) :
    (Chains (trivCx G)).d x n = bdry (trivCx G) n (x (n + 1)) := by
  refine ((chainsLadder (trivCx G)).totD_apply x n).trans ?_
  rw [trivCx_level_d, smul_zero, zero_add]

/-- The components of the map of trivial chains of a homomorphism. -/
theorem trivMap_chains_apply {G H : Type} [Group G] [Group H] (f : G →* H)
    (x : Chains (trivCx G)) (n : ℕ) :
    (trivMap f).chains.f x n = chainMapDeg f (AddMonoidHom.id ℤ) n (x n) := rfl

/-- **The functional on the cone of filling the hole.** -/
def coneEval (g : ℕ) :
    Cx.Hom (Cx.cone (trivMap (closeHom (g + 1) 0)).chains) (Cx.ofGroup ℤ) where
  f := AddMonoidHom.coprod ((oneEval (pairing g)).comp (DFinsupp.evalAddMonoidHom 1))
    (-(cupEval g).comp (DFinsupp.evalAddMonoidHom 2))
  comm x := by
    obtain ⟨a, b⟩ := x
    change oneEval (pairing g) ((-(Chains (trivCx _)).d a) 1) +
      -cupEval g (((trivMap (closeHom (g + 1) 0)).chains.f a + (Chains (trivCx _)).d b) 2) = 0
    rw [DirectSum.add_apply, trivMap_chains_apply, map_add, trivChains_d_apply b, cupEval_bdry,
      show (-(Chains (trivCx (holedGroup (g + 1) 0))).d a) 1 =
        -((Chains (trivCx (holedGroup (g + 1) 0))).d a 1) from rfl, trivChains_d_apply a]
    rw [map_neg, oneEval_pairing_bdry]
    simp

/-- The value of the functional. -/
theorem coneEval_apply (a : Chains (trivCx (holedGroup (g + 1) 0)))
    (b : Chains (trivCx (Surface.surfaceGroup (g + 1)))) :
    (coneEval g).f (a, b) = oneEval (pairing g) (a 1) - cupEval g (b 2) :=
  (sub_eq_add_neg _ _).symm

end StableMappingClass.Closing
