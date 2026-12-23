import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic.Module

/-!
# The Lie bialgebra of a quasitriangular r-matrix

A solution `r` of the classical Yang–Baxter equation whose symmetric part is invariant makes
`x ↦ ⁅x, r⁆` the cobracket of a Lie bialgebra.  Write `r = a + s` with `a` antisymmetric and `s`
symmetric invariant: the co-Jacobi defect of `x ↦ ⁅x, a⁆` is `x` applied to the Yang–Baxter
expression of `a`, the mixed terms vanish and the expression of `s` is invariant.

## Main results

* `LieAlgebra.exists_lieBialgebra_coboundaryCobracket`: the Lie bialgebra of `r`.
-/

noncomputable section

open scoped TensorProduct

namespace LieAlgebra

universe u v

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Adding two equations and regrouping. -/
private theorem add_regroup {M : Type*} [AddCommGroup M] {a b c d a' b' c' d' : M}
    (h : a + b = c) (h' : a' + b' = c') (e : d = c + c' := by abel)
    (e' : d' = a + a' + (b + b') := by abel) :
    d' = d := by
  rw [e, e', ← h, ← h']
  abel

variable (R L) in
/-- The polarised Yang–Baxter expression: on `r ⊗ r` it is `classicalYangBaxter R r`. -/
def yangBaxterMap : (L ⊗[R] L) ⊗[R] (L ⊗[R] L) →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  let μ : L ⊗[R] L →ₗ[R] L := (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L)
  let t := (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap
  μ.rTensor (L ⊗[R] L) ∘ₗ t +
    (μ.rTensor L).lTensor L ∘ₗ (TensorProduct.assoc R L L L).symm.toLinearMap.lTensor L ∘ₗ
      (TensorProduct.assoc R L L (L ⊗[R] L)).toLinearMap +
    (TensorProduct.assoc R L L L).toLinearMap ∘ₗ μ.lTensor (L ⊗[R] L) ∘ₗ t

/-- The polarised expression gives back the Yang–Baxter expression. -/
theorem yangBaxterMap_self (r : L ⊗[R] L) :
    yangBaxterMap R L (r ⊗ₜ r) = classicalYangBaxter R r := rfl

/-- The polarised expression on pure tensors. -/
theorem yangBaxterMap_tmul (p q u v : L) :
    yangBaxterMap R L ((p ⊗ₜ q) ⊗ₜ (u ⊗ₜ v)) =
      ⁅p, u⁆ ⊗ₜ (q ⊗ₜ v) + p ⊗ₜ (⁅q, u⁆ ⊗ₜ v) + p ⊗ₜ (u ⊗ₜ ⁅q, v⁆) := by
  simp [yangBaxterMap]

/-- The co-Jacobi defect of a linear map `δ` at the value `v`. -/
def coJacobiDefect (δ : L →ₗ[R] L ⊗[R] L) : L ⊗[R] L →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  δ.lTensor L - (TensorProduct.assoc R L L L).toLinearMap ∘ₗ δ.rTensor L -
    (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
      (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
        (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ δ.lTensor L

/-- The co-Jacobi defect on a pure tensor, for a cobracket with pure value. -/
theorem coJacobiDefect_coboundary_tmul (w z p q : L) :
    coJacobiDefect (coboundaryCobracket R (p ⊗ₜ[R] q)) (w ⊗ₜ z) =
      w ⊗ₜ (⁅z, p⁆ ⊗ₜ q) + w ⊗ₜ (p ⊗ₜ ⁅z, q⁆) -
        (⁅w, p⁆ ⊗ₜ (q ⊗ₜ z) + p ⊗ₜ (⁅w, q⁆ ⊗ₜ z)) -
        (⁅z, p⁆ ⊗ₜ (w ⊗ₜ q) + p ⊗ₜ (w ⊗ₜ ⁅z, q⁆)) := by
  simp [coJacobiDefect, TensorProduct.tmul_add, TensorProduct.add_tmul]

/-- The cobracket is linear in the tensor. -/
theorem coboundaryCobracket_sub (a b : L ⊗[R] L) :
    coboundaryCobracket R (a - b) = coboundaryCobracket R a - coboundaryCobracket R b :=
  LinearMap.ext fun x => by simp [lie_sub]

/-- The co-Jacobi defect is subtractive in the cobracket. -/
theorem coJacobiDefect_sub (δ δ' : L →ₗ[R] L ⊗[R] L) :
    coJacobiDefect (δ - δ') = coJacobiDefect δ - coJacobiDefect δ' := by
  simp only [coJacobiDefect, LinearMap.lTensor_sub, LinearMap.rTensor_sub, LinearMap.comp_sub]
  abel

set_option maxRecDepth 4000 in
/-- The co-Jacobi defect of two antisymmetric pure tensors, symmetrised. -/
theorem coJacobiDefect_wedge (x p q u v : L) :
    coJacobiDefect (coboundaryCobracket R (u ⊗ₜ[R] v - v ⊗ₜ u)) ⁅x, p ⊗ₜ[R] q - q ⊗ₜ p⁆ +
        coJacobiDefect (coboundaryCobracket R (p ⊗ₜ[R] q - q ⊗ₜ p)) ⁅x, u ⊗ₜ[R] v - v ⊗ₜ u⁆ =
      ⁅x, yangBaxterMap R L ((p ⊗ₜ q - q ⊗ₜ p) ⊗ₜ (u ⊗ₜ v - v ⊗ₜ u)) +
        yangBaxterMap R L ((u ⊗ₜ v - v ⊗ₜ u) ⊗ₜ (p ⊗ₜ q - q ⊗ₜ p))⁆ := by
  have j : ∀ a b : L, ⁅x, ⁅a, b⁆⁆ = ⁅⁅x, a⁆, b⁆ - ⁅⁅x, b⁆, a⁆ := fun a b => by
    rw [leibniz_lie, ← lie_skew a ⁅x, b⁆, sub_eq_add_neg]
  have e1 : ⁅u, p⁆ = -⁅p, u⁆ := (lie_skew u p).symm
  have e2 : ⁅u, q⁆ = -⁅q, u⁆ := (lie_skew u q).symm
  have e3 : ⁅v, p⁆ = -⁅p, v⁆ := (lie_skew v p).symm
  have e4 : ⁅v, q⁆ = -⁅q, v⁆ := (lie_skew v q).symm
  simp only [coboundaryCobracket_sub, coJacobiDefect_sub, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, map_sub, map_add, lie_sub, lie_add,
    TensorProduct.LieModule.lie_tmul_right,
    LinearMap.sub_apply, coJacobiDefect_coboundary_tmul, yangBaxterMap_tmul, e1, e2, e3, e4,
    lie_neg, j, TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.tmul_add,
    TensorProduct.sub_tmul]
  abel

/-- Twice the co-Jacobi defect of an antisymmetric tensor, at the value on `x`, is twice `x`
applied to its Yang–Baxter expression; symmetrised in two antisymmetric tensors. -/
theorem coJacobiDefect_add_swap_of_mem_span {a b : L ⊗[R] L}
    (ha : a ∈ Submodule.span R {t | ∃ p q : L, t = p ⊗ₜ q - q ⊗ₜ p})
    (hb : b ∈ Submodule.span R {t | ∃ p q : L, t = p ⊗ₜ q - q ⊗ₜ p}) (x : L) :
    coJacobiDefect (coboundaryCobracket R b) ⁅x, a⁆ +
        coJacobiDefect (coboundaryCobracket R a) ⁅x, b⁆ =
      ⁅x, yangBaxterMap R L (a ⊗ₜ b) + yangBaxterMap R L (b ⊗ₜ a)⁆ := by
  have hadd : ∀ c d : L ⊗[R] L, coJacobiDefect (coboundaryCobracket R (c + d)) =
      coJacobiDefect (coboundaryCobracket R c) + coJacobiDefect (coboundaryCobracket R d) := by
    intro c d
    rw [show coboundaryCobracket R (c + d) =
      coboundaryCobracket R c + coboundaryCobracket R d from
        LinearMap.ext fun y => lie_add y c d]
    simp only [coJacobiDefect, LinearMap.lTensor_add, LinearMap.rTensor_add, LinearMap.comp_add]
    abel
  have hsmul : ∀ (r : R) (c : L ⊗[R] L), coJacobiDefect (coboundaryCobracket R (r • c)) =
      r • coJacobiDefect (coboundaryCobracket R c) := by
    intro r c
    rw [show coboundaryCobracket R (r • c) = r • coboundaryCobracket R c from
      LinearMap.ext fun y => lie_smul r y c]
    simp only [coJacobiDefect, LinearMap.lTensor_smul, LinearMap.rTensor_smul,
      LinearMap.comp_smul, smul_sub]
  let G : L ⊗[R] L →ₗ[R] L ⊗[R] L →ₗ[R] L ⊗[R] (L ⊗[R] L) := LinearMap.mk₂ R
    (fun a b => coJacobiDefect (coboundaryCobracket R b) ⁅x, a⁆ +
      coJacobiDefect (coboundaryCobracket R a) ⁅x, b⁆ -
      ⁅x, yangBaxterMap R L (a ⊗ₜ b) + yangBaxterMap R L (b ⊗ₜ a)⁆)
    (fun c d e => by
      simp only [hadd, lie_add, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
        TensorProduct.tmul_add]
      abel)
    (fun r c e => by
      simp only [hsmul, lie_smul, lie_add, map_smul, LinearMap.smul_apply,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_add])
    (fun c d e => by
      simp only [hadd, lie_add, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
        TensorProduct.tmul_add]
      abel)
    (fun r c e => by
      simp only [hsmul, lie_smul, lie_add, map_smul, LinearMap.smul_apply,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_add])
  have h1 : ∀ p q : L, G (p ⊗ₜ q - q ⊗ₜ p) b = 0 := fun p q => by
    refine (Submodule.span_le.mpr ?_ : Submodule.span R _ ≤
      LinearMap.ker (G (p ⊗ₜ q - q ⊗ₜ p))) hb
    rintro _ ⟨u, v, rfl⟩
    exact sub_eq_zero.mpr (coJacobiDefect_wedge x p q u v)
  refine sub_eq_zero.mp ((Submodule.span_le.mpr ?_ : Submodule.span R _ ≤
    LinearMap.ker (G.flip b)) ha)
  rintro _ ⟨p, q, rfl⟩
  exact h1 p q

/-- The polarised expression is equivariant. -/
theorem lie_yangBaxterMap (x : L) (a b : L ⊗[R] L) :
    ⁅x, yangBaxterMap R L (a ⊗ₜ b)⁆ =
      yangBaxterMap R L (⁅x, a⁆ ⊗ₜ b) + yangBaxterMap R L (a ⊗ₜ ⁅x, b⁆) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd =>
    simp only [lie_add, map_add, TensorProduct.add_tmul, hc, hd]
    abel
  | tmul p q =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd =>
      simp only [lie_add, map_add, TensorProduct.tmul_add, hc, hd]
      abel
    | tmul u v =>
      simp only [TensorProduct.LieModule.lie_tmul_right, TensorProduct.tmul_add,
        TensorProduct.add_tmul,
        map_add, yangBaxterMap_tmul, lie_add, leibniz_lie x]
      abel

/-- Putting an element in the middle of a two-tensor. -/
def insertMiddle (w : L) : L ⊗[R] L →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  ((TensorProduct.mk R L L) w).lTensor L

/-- The mixed Yang–Baxter terms of an antisymmetric pure tensor and any tensor are made of the
actions of the two elements on that tensor. -/
theorem yangBaxterMap_wedge_add (p q : L) (s : L ⊗[R] L) :
    yangBaxterMap R L ((p ⊗ₜ q - q ⊗ₜ p) ⊗ₜ s) + yangBaxterMap R L (s ⊗ₜ (p ⊗ₜ q - q ⊗ₜ p)) =
      p ⊗ₜ ⁅q, s⁆ - q ⊗ₜ ⁅p, s⁆ - TensorProduct.assoc R L L L (⁅p, s⁆ ⊗ₜ q) +
        TensorProduct.assoc R L L L (⁅q, s⁆ ⊗ₜ p) + insertMiddle q ⁅p, s⁆ -
        insertMiddle p ⁅q, s⁆ := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd =>
    simp only [lie_add, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at hc hd ⊢
    exact add_regroup hc hd
  | tmul u v =>
    have e1 : ⁅u, p⁆ = -⁅p, u⁆ := (lie_skew u p).symm
    have e2 : ⁅u, q⁆ = -⁅q, u⁆ := (lie_skew u q).symm
    have e3 : ⁅v, p⁆ = -⁅p, v⁆ := (lie_skew v p).symm
    have e4 : ⁅v, q⁆ = -⁅q, v⁆ := (lie_skew v q).symm
    simp only [insertMiddle, LinearMap.lTensor_tmul, TensorProduct.mk_apply,
      TensorProduct.LieModule.lie_tmul_right, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      map_sub, map_add,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.assoc_tmul,
      yangBaxterMap_tmul, e1, e2, e3, e4, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel

/-- The mixed terms vanish for an invariant tensor. -/
theorem yangBaxterMap_add_swap_of_invariant {a s : L ⊗[R] L}
    (ha : a ∈ Submodule.span R {t | ∃ p q : L, t = p ⊗ₜ q - q ⊗ₜ p})
    (hs : ∀ x : L, ⁅x, s⁆ = 0) :
    yangBaxterMap R L (a ⊗ₜ s) + yangBaxterMap R L (s ⊗ₜ a) = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨p, q, rfl⟩ := ha
    rw [yangBaxterMap_wedge_add, hs, hs]
    simp
  | zero => simp
  | add c d _ _ hc hd =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at hc hd ⊢
    exact add_regroup hc hd
  | smul r c _ hc =>
    simp only [map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← smul_add, hc,
      smul_zero]

/-- A tensor minus its flip lies in the span of the antisymmetric pure tensors. -/
theorem sub_comm_mem_span (r : L ⊗[R] L) :
    r - TensorProduct.comm R L L r ∈
      Submodule.span R {t | ∃ p q : L, t = p ⊗ₜ[R] q - q ⊗ₜ p} := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd =>
    rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hc hd
  | tmul p q => exact Submodule.subset_span ⟨p, q, by rw [TensorProduct.comm_tmul]⟩

/-- The action on a tensor square commutes with the flip. -/
theorem lie_comm_tensor (x : L) (r : L ⊗[R] L) :
    ⁅x, TensorProduct.comm R L L r⁆ = TensorProduct.comm R L L ⁅x, r⁆ := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add c d hc hd => simp only [map_add, lie_add, hc, hd]
  | tmul p q =>
    simp only [TensorProduct.comm_tmul, TensorProduct.LieModule.lie_tmul_right, map_add]
    abel

/-- **The quasitriangular Lie bialgebra.**  For `r` satisfying the classical Yang–Baxter equation
with `r + r₂₁` invariant, over a ring in which `2` is invertible, `x ↦ ⁅x, r⁆` is the cobracket
of a Lie bialgebra. -/
theorem exists_lieBialgebra_coboundaryCobracket [Invertible (2 : R)] (r : L ⊗[R] L)
    (hr : IsClassicalYangBaxter R r) (hinv : ∀ x : L, ⁅x, r + TensorProduct.comm R L L r⁆ = 0) :
    ∃ B : LieBialgebra R L, ∀ x : L, B.cobracket x = ⁅x, r⁆ := by
  let S := Submodule.span R {t | ∃ p q : L, t = p ⊗ₜ[R] q - q ⊗ₜ p}
  let a : L ⊗[R] L := (⅟(2 : R)) • (r - TensorProduct.comm R L L r)
  let s : L ⊗[R] L := (⅟(2 : R)) • (r + TensorProduct.comm R L L r)
  have hinv2 : ∀ z : L ⊗[R] (L ⊗[R] L), z + z = 0 → z = 0 := fun z hz => by
    rw [← two_smul R z] at hz
    simpa using congrArg (fun w => (⅟(2 : R)) • w) hz
  have ha : a ∈ S := Submodule.smul_mem _ _ (sub_comm_mem_span r)
  have hs : ∀ x : L, ⁅x, s⁆ = 0 := fun x => by simp only [s, lie_smul, hinv x, smul_zero]
  have hsum : r = a + s := by
    simp only [a, s, ← smul_add]
    rw [show r - TensorProduct.comm R L L r + (r + TensorProduct.comm R L L r) = (2 : R) • r by
      rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]
  have hδ : coboundaryCobracket R r = coboundaryCobracket R a :=
    LinearMap.ext fun x => by simp [hsum, lie_add, hs x]
  have hcyb : ∀ x : L, ⁅x, yangBaxterMap R L (a ⊗ₜ a)⁆ = 0 := fun x => by
    have e : yangBaxterMap R L (r ⊗ₜ r) = 0 := (yangBaxterMap_self r).trans hr
    rw [hsum, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add,
      map_add, map_add, add_assoc, ← add_assoc (yangBaxterMap R L (a ⊗ₜ s)),
      yangBaxterMap_add_swap_of_invariant ha hs, zero_add] at e
    have e' := congrArg (fun z => ⁅x, z⁆) e
    simp only [lie_add, lie_zero] at e'
    rw [lie_yangBaxterMap x s s, hs x] at e'
    simpa using e'
  refine ⟨{ cobracket := coboundaryCobracket R r
            cobracket_mem_span := fun x => ?_
            coJacobi := ?_
            cocycle := ?_ }, fun x => rfl⟩
  · have h : ⁅x, r⁆ = (⅟(2 : R)) • (⁅x, r⁆ - TensorProduct.comm R L L ⁅x, r⁆) := by
      have hz := hinv x
      rw [lie_add, lie_comm_tensor, add_eq_zero_iff_neg_eq] at hz
      rw [← hz, sub_neg_eq_add, ← two_smul R ⁅x, r⁆, smul_smul, invOf_mul_self, one_smul]
    rw [coboundaryCobracket_apply, h]
    exact Submodule.smul_mem _ _ (sub_comm_mem_span _)
  · rw [hδ]
    refine LinearMap.ext fun x => ?_
    have h := coJacobiDefect_add_swap_of_mem_span ha ha x
    rw [lie_add, hcyb x, add_zero] at h
    have h0 := hinv2 _ h
    simp only [coJacobiDefect, LinearMap.sub_apply, LinearMap.comp_apply] at h0
    simp only [LinearMap.add_apply, LinearMap.comp_apply, coboundaryCobracket_apply]
    rw [← sub_eq_zero, ← h0]
    abel
  · refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    rw [LieModule.Cohomology.twoCochain_val_apply, LieModule.Cohomology.twoCochain_val_apply,
      LieModule.Cohomology.d₁₂_apply_apply]
    simp [lie_lie]
    rfl

end LieAlgebra

end
