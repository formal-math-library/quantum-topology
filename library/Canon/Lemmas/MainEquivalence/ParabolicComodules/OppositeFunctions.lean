import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.OpenCell

/-!
# Functions that the opposite parabolic subgroup multiplies by a character

Let `P` be the attractor of a one-parameter group `l`, let `Q` be that of `-l`, and let `d` be a
function on the group that cuts out the open cell.  On `Q` it is a character.  The functions that
`Q` multiplies by the power `d ^ n` under left translations are determined by their values on `P`.

## Main definitions

* `MainEquivalence.oppositeFunctions φ l d n`: these functions.

## Main results

* `MainEquivalence.IsCellFunction.mem_oppositeFunctions`: they are found on the open cell.
* `MainEquivalence.IsCellFunction.eq_smul_pow`: those that the torus also multiplies by `d ^ n`
  under right translations are multiples of `d ^ n`.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- The values of a combination of right translates of a function. -/
theorem pointHom_regAct (ψ : H →ₗ[k] k) (f : H) {R : Type u} [CommRing R] [Algebra k R]
    (p : Points k H R) : pointHom p (FDComod.regAct ψ f) = TensorProduct.rid k R (ψ.lTensor R
      (pointHom (pointsMap k H (includeLeft : R →ₐ[k] R ⊗[k] H) p *
        Points.ofAlgHom k H includeRight) f)) := by
  rw [FDComod.regAct_apply, pointHom_mul]
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.lift_tmul]
    change _ = TensorProduct.rid k R (ψ.lTensor R ((pointHom p x ⊗ₜ[k] (1 : H)) * (1 ⊗ₜ y)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]

variable (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ) (d : H)

/-- The functions on the group that the attractor of `-l` multiplies by the power `d ^ n` under left
translations. -/
def oppositeFunctions (n : ℕ) : Submodule k H where
  carrier := {f | ∀ ⦃R : Type u⦄ [CommRing R] [Algebra k R] ⦃q : Points k H R⦄,
    (∀ a ∈ attractorIdeal (innerAction φ) (-l), pointHom q a = 0) → ∀ p,
      pointHom (q * p) f = pointHom q d ^ n * pointHom p f}
  add_mem' {f g} hf hg R _ _ q hq p := by rw [map_add, map_add, hf hq, hg hq, mul_add]
  zero_mem' _ _ _ _ _ _ := by rw [map_zero, map_zero, mul_zero]
  smul_mem' c f hf R _ _ q hq p := by rw [map_smul, map_smul, hf hq, mul_smul_comm]

variable {φ l d} {g : GroupLike k (ParabolicFunctions φ l)} {n : ℕ} {f : H}

/-- Right translations keep these functions. -/
theorem regAct_mem_oppositeFunctions (hf : f ∈ oppositeFunctions φ l d n) (ψ : H →ₗ[k] k) :
    FDComod.regAct ψ f ∈ oppositeFunctions φ l d n := fun R _ _ q hq p => by
  have h (r : R) (t : R ⊗[k] H) : TensorProduct.rid k R (ψ.lTensor R (r ⊗ₜ[k] 1 * t)) =
      r * TensorProduct.rid k R (ψ.lTensor R t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul x y => simp
  rw [pointHom_regAct, pointHom_regAct, map_mul, mul_assoc, hf fun a ha => ?_, ← h]
  · exact congrArg (fun t => TensorProduct.rid k R (ψ.lTensor R (t * _)))
      (map_pow (includeLeft : R →ₐ[k] R ⊗[k] H) (pointHom q d) n).symm
  · exact (congrArg (includeLeft : R →ₐ[k] R ⊗[k] H) (hq a ha)).trans (map_zero _)

/-- Products with a function of degree one. -/
theorem mul_mem_oppositeFunctions (hd : d ∈ oppositeFunctions φ l d 1)
    (hf : f ∈ oppositeFunctions φ l d n) : d * f ∈ oppositeFunctions φ l d (n + 1) :=
  fun R _ _ q hq p => by rw [map_mul, map_mul, hd hq, hf hq]; ring

/-- An identity between left translates by a closed subgroup holds if it holds where `d` is not
zero. -/
theorem pointHom_mul_eq_of_isUnit [IsDomain H] (hd : d ≠ 0) {I : Ideal H} [I.IsHopfIdeal k] {c : H}
    (h : ∀ {R : Type u} [CommRing R] [Algebra k R] {q p : Points k H R},
      (∀ a ∈ I, pointHom q a = 0) → IsUnit (pointHom p d) →
        pointHom (q * p) f = pointHom q c * pointHom p f)
    {R : Type u} [CommRing R] [Algebra k R] {q : Points k H R} (hq : ∀ a ∈ I, pointHom q a = 0)
    (p : Points k H R) : pointHom (q * p) f = pointHom q c * pointHom p f := by
  obtain ⟨q, rfl⟩ := exists_subgroupPoints_eq I hq
  let p₁ : Points k H (H ⊗[k] (H ⧸ I)) := Points.ofAlgHom k H includeLeft
  let q₁ : Points k (H ⧸ I) (H ⊗[k] (H ⧸ I)) := Points.ofAlgHom k (H ⧸ I) includeRight
  let L := Localization.Away (pointHom p₁ d)
  let ι : H ⊗[k] (H ⧸ I) →ₐ[k] L := IsScalarTower.toAlgHom k _ L
  have hι : Function.Injective ι := IsLocalization.injective L (M := .powers (pointHom p₁ d))
    (Submonoid.powers_le.2 (tmul_one_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd)))
  have h₁ := h (q := pointsMap k H ι (subgroupPoints I q₁)) (p := pointsMap k H ι p₁)
    (fun a ha => (congrArg ι (subgroupPoints_vanish I q₁ ha)).trans (map_zero ι))
    (IsLocalization.Away.algebraMap_isUnit (pointHom p₁ d))
  rw [← map_mul] at h₁
  have h₂ : pointHom (subgroupPoints I q₁ * p₁) f = pointHom (subgroupPoints I q₁) c *
    pointHom p₁ f := hι (h₁.trans (map_mul ι _ _).symm)
  let ψ : H ⊗[k] (H ⧸ I) →ₐ[k] R :=
    Algebra.TensorProduct.lift (pointHom p) (pointHom q) fun _ _ => Commute.all _ _
  have hp : pointsMap k H ψ p₁ = p := Units.ext (WithConv.ext
    (Algebra.TensorProduct.lift_comp_includeLeft (pointHom p) (pointHom q)
      fun _ _ => Commute.all _ _))
  have hq : pointsMap k (H ⧸ I) ψ q₁ = q := Units.ext (WithConv.ext
    (Algebra.TensorProduct.lift_comp_includeRight (pointHom p) (pointHom q)
      fun _ _ => Commute.all _ _))
  have h₃ := congrArg ψ h₂
  rw [map_mul] at h₃
  change pointHom (pointsMap k H ψ (subgroupPoints I q₁ * p₁)) f =
    pointHom (pointsMap k H ψ (subgroupPoints I q₁)) c * pointHom (pointsMap k H ψ p₁) f at h₃
  rwa [map_mul, pointsMap_subgroupPoints, hp, hq] at h₃

/-- The fixed points of a one-parameter group lie in the attractor of its opposite. -/
theorem pointHom_eq_zero_of_fixed {T : CharacterAction k H X} {R : Type u} [CommRing R]
    [Algebra k R] {m : Points k H R} (hm : ∀ a ∈ fixedIdeal T l, pointHom m a = 0) :
    ∀ a ∈ attractorIdeal T (-l), pointHom m a = 0 := by
  have h : attractorIdeal T (-l) ≤ fixedIdeal T l :=
    Ideal.span_mono fun _ ⟨x, hx, ha⟩ => ⟨x, (neg_lt_zero.1 hx).ne', ha⟩
  exact fun a ha => hm a (h ha)

variable [IsDomain H] (hd : IsCellFunction φ l d g)
include hd

/-- Functions that the opposite unipotent subgroup keeps and the Levi subgroup multiplies by `d ^ n`
on the attractor of `l`. -/
theorem IsCellFunction.mem_oppositeFunctions
    (hN : ∀ {R : Type u} [CommRing R] [Algebra k R] {u p : Points k H R},
      (∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) →
        pointHom (u * p) f = pointHom p f)
    (hM : ∀ {R : Type u} [CommRing R] [Algebra k R] {m p : Points k H R},
      (∀ a ∈ fixedIdeal (innerAction φ) l, pointHom m a = 0) →
        (∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) →
          pointHom (m * p) f = pointHom m d ^ n * pointHom p f) :
    f ∈ oppositeFunctions φ l d n := fun R _ _ q hq p => by
  rw [← map_pow]
  refine pointHom_mul_eq_of_isUnit hd.ne_zero (fun {R _ _ q p} hq hd' => ?_) hq p
  obtain ⟨m, u, hm, hu, rfl⟩ := exists_levi_mul_unipotent _ _ hq
  obtain ⟨v, p, hv, hp, rfl⟩ := hd.exists_mul_eq hd'
  have hl : fixedIdeal (innerAction φ) (-l) = fixedIdeal (innerAction φ) l := by simp [fixedIdeal]
  rw [hl] at hm
  have hconj {u : Points k H _} (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-l),
      pointHom u a = 0) :=
    conj_unipotentIdeal (innerAction φ) (-l) (pointHom_eq_zero_of_fixed hm) hu
  have huv : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom (u * v) a = 0 := by
    obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq _ hu
    obtain ⟨v, rfl⟩ := exists_subgroupPoints_eq _ hv
    rw [← map_mul]
    exact fun _ => subgroupPoints_vanish _ _
  have h₁ : m * u * (v * p) = m * (u * v) * m⁻¹ * (m * p) := by group
  have h₂ : m * u = m * u * m⁻¹ * m := by group
  rw [h₁, hN (hconj huv), hM hm hp, hN hv, map_pow, h₂, hd.pointHom_mul (hconj hu)]

/-- The values of a cell function at products with points of the attractor. -/
theorem IsCellFunction.pointHom_mul_of_mem {R : Type u} [CommRing R] [Algebra k R]
    {p : Points k H R} (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0)
    (q : Points k H R) :
    pointHom (q * p) d = pointHom q d * pointHom p d := by
  obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq _ hp
  have h := (lTensor_comul_eq_tmul_iff (π := (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction φ) l)))).1 hd.lTensor_comul q p
  rw [← hd.mk_eq] at h
  exact h

/-- The opposite parabolic subgroup multiplies a cell function by a character. -/
theorem IsCellFunction.self_mem_oppositeFunctions : d ∈ oppositeFunctions φ l d 1 :=
  hd.mem_oppositeFunctions hd.pointHom_mul fun _ hp => by rw [hd.pointHom_mul_of_mem hp, pow_one]

/-- The powers of a cell function. -/
theorem IsCellFunction.pow_mem_oppositeFunctions (n : ℕ) : d ^ n ∈ oppositeFunctions φ l d n :=
  fun R _ _ q hq p => by
    rw [map_pow, hd.self_mem_oppositeFunctions hq, pow_one, mul_pow, map_pow]

/-- These functions are determined by their values on the attractor of `l`. -/
theorem IsCellFunction.eq_zero_of_mk_eq_zero (hf : f ∈ oppositeFunctions φ l d n)
    (h : Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) f = 0) : f = 0 := by
  refine hd.cellHom_injective ?_
  rw [cellHom_of_forall fun {R _ _ u p} hu => ?_, h, TensorProduct.tmul_zero, map_zero]
  have h₁ := hd.pointHom_mul hu (p := 1)
  rw [mul_one, pointHom_one, hd.counit_eq, map_one] at h₁
  rw [hf (fun a ha => hu a (attractorIdeal_le_unipotentIdeal _ _ ha)), h₁, one_pow, one_mul]

/-- **Functions that the opposite parabolic subgroup and the torus multiply by a character** are
multiples of a power of the cell function. -/
theorem IsCellFunction.eq_smul_pow (hf : f ∈ oppositeFunctions φ l d n)
    (hT : ∀ {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) (p : Points k H R),
      pointHom (p * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) f =
        pointHom p f * pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) d ^ n) :
    f = Coalgebra.counit (R := k) f • d ^ n := by
  have htorus {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R) :
      ∀ a ∈ fixedIdeal (innerAction φ) l,
        pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) a = 0 := fun a ha =>
    (congrArg (AddMonoidAlgebra.lift k R X t) (apply_eq_zero_of_mem_fixedIdeal φ l ha)).trans
      (map_zero _)
  -- such functions are constant on the unipotent subgroup
  have key {n : ℕ} {f : H} (hf : f ∈ oppositeFunctions φ l d n)
      (hT : ∀ {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R)
        (p : Points k H R), pointHom (p * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) f =
          pointHom p f * pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t) d ^ n)
      {R : Type u} [CommRing R] [Algebra k R] {u : Points k H R}
      (hu : ∀ a ∈ unipotentIdeal (innerAction φ) l, pointHom u a = 0) :
      pointHom u f = algebraMap k R (Coalgebra.counit (R := k) f) := by
    have h : f ∈ (innerAction φ).grading 0 := by
      set t : Points k H (AddMonoidAlgebra H X) :=
        torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of H X) with ht
      have h₁ := hT (AddMonoidAlgebra.of H X) (CharacterAction.genericPoint * t⁻¹)
      rw [← ht, inv_mul_cancel_right, mul_comm, ← hf (pointHom_eq_zero_of_fixed (htorus _)),
        ← mul_assoc] at h₁
      exact (innerAction φ).mem_grading.2 h₁.symm
    have h₁ := hu _ (sub_algebraMap_counit_mem (innerAction φ) l h (map_zero l))
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h₁
  have hd₁ : d ∈ oppositeFunctions φ l d 1 := hd.self_mem_oppositeFunctions
  refine sub_eq_zero.1 (hd.eq_zero_of_mk_eq_zero (n := n)
    (sub_mem hf (Submodule.smul_mem _ _ (hd.pow_mem_oppositeFunctions n))) ?_)
  let p := subgroupPoints (attractorIdeal (innerAction φ) l) (universalPoint k _)
  change pointHom p _ = 0
  obtain ⟨m, u, hm, hu, h⟩ := exists_levi_mul_unipotent (innerAction φ) l (p := p)
    fun _ => subgroupPoints_vanish _ _
  have hm' := pointHom_eq_zero_of_fixed hm
  have hu₁ := key hd₁ (fun t p => by rw [pow_one, hd.pointHom_mul_of_mem fun a ha =>
    htorus t a (attractorIdeal_le_fixedIdeal _ _ ha)]) hu
  rw [← h, map_sub, map_smul, map_pow, hf hm', hd₁ hm', key hf hT hu, hu₁, hd.counit_eq, map_one,
    mul_one, pow_one, Algebra.smul_def, mul_comm, sub_self]

end MainEquivalence
