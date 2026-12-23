import Canon.Other.Proofs.HopfAlgebra.Dual
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The antipode of a finite-dimensional Hopf algebra is bijective

A coalgebra map, or one that reverses the coproduct, is determined by its composite with the
antipode, as that composite is its inverse for a convolution. Applied to a retraction onto the
image of a high power of the antipode this shows that the antipode is surjective.
-/

open scoped TensorProduct
open Coalgebra WithConv HopfAlgebra

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- A linear map that commutes with the coproduct and with the counit. -/
private def CommutesWithComul (f : H →ₗ[k] H) : Prop :=
  (∀ x, comul (R := k) (f x) = TensorProduct.map f f (comul x)) ∧
    ∀ x, counit (R := k) (f x) = counit x

/-- A linear map that reverses the coproduct and commutes with the counit. -/
private def ReversesComul (f : H →ₗ[k] H) : Prop :=
  (∀ x, comul (R := k) (f x) = TensorProduct.comm k H H (TensorProduct.map f f (comul x))) ∧
    ∀ x, counit (R := k) (f x) = counit x

private theorem CommutesWithComul.eq_of_antipode_comp_eq {f g : H →ₗ[k] H}
    (hf : CommutesWithComul f) (hg : CommutesWithComul g)
    (h : antipode k ∘ₗ f = antipode k ∘ₗ g) : f = g := by
  have inv : ∀ {φ : H →ₗ[k] H}, CommutesWithComul φ →
      toConv (antipode k ∘ₗ φ) * toConv φ = 1 ∧ toConv φ * toConv (antipode k ∘ₗ φ) = 1 := by
    intro φ hφ
    constructor <;>
    · refine WithConv.ext (LinearMap.ext fun x => ?_)
      have e := hφ.1 x
      rw [← (ℛ k x).eq] at e
      simp only [map_sum, TensorProduct.map_tmul] at e
      rw [(ℛ k x).convMul_apply, LinearMap.convOne_apply]
      simp only [LinearMap.comp_apply, ← hφ.2 x]
      first
        | exact sum_antipode_mul_eq_algebraMap_counit (R := k) (a := φ x)
            ⟨(ℛ k x).index, fun i => φ ((ℛ k x).left i), fun i => φ ((ℛ k x).right i), e.symm⟩
        | exact sum_mul_antipode_eq_algebraMap_counit (R := k) (a := φ x)
            ⟨(ℛ k x).index, fun i => φ ((ℛ k x).left i), fun i => φ ((ℛ k x).right i), e.symm⟩
  exact congrArg ofConv (left_inv_eq_right_inv (inv hf).2 (h ▸ (inv hg).1))

private theorem ReversesComul.eq_of_antipode_comp_eq {f g : H →ₗ[k] H} (hf : ReversesComul f)
    (hg : ReversesComul g) (h : antipode k ∘ₗ f = antipode k ∘ₗ g) : f = g := by
  let op : (H →ₗ[k] H) → WithConv (H →ₗ[k] Hᵐᵒᵖ) := fun φ =>
    toConv ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ φ)
  have inv : ∀ {φ : H →ₗ[k] H}, ReversesComul φ →
      op (antipode k ∘ₗ φ) * op φ = 1 ∧ op φ * op (antipode k ∘ₗ φ) = 1 := by
    intro φ hφ
    constructor <;>
    · refine WithConv.ext (LinearMap.ext fun x => ?_)
      have e := hφ.1 x
      rw [← (ℛ k x).eq] at e
      simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul] at e
      rw [(ℛ k x).convMul_apply, LinearMap.convOne_apply]
      refine MulOpposite.unop_injective ?_
      simp only [op, LinearMap.comp_apply, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv,
        ← hφ.2 x, Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_op,
        MulOpposite.algebraMap_apply]
      first
        | exact sum_antipode_mul_eq_algebraMap_counit (R := k) (a := φ x)
            ⟨(ℛ k x).index, fun i => φ ((ℛ k x).right i), fun i => φ ((ℛ k x).left i), e.symm⟩
        | exact sum_mul_antipode_eq_algebraMap_counit (R := k) (a := φ x)
            ⟨(ℛ k x).index, fun i => φ ((ℛ k x).right i), fun i => φ ((ℛ k x).left i), e.symm⟩
  have e := left_inv_eq_right_inv (inv hf).2 (h ▸ (inv hg).1)
  ext x
  exact MulOpposite.op_injective (LinearMap.congr_fun (congrArg ofConv e) x)

private theorem reversesComul_antipode : ReversesComul (antipode k : H →ₗ[k] H) :=
  ⟨comul_antipode, counit_antipode⟩

private theorem commutesWithComul_comp {f g : H →ₗ[k] H} (hf : CommutesWithComul f)
    (hg : CommutesWithComul g) : CommutesWithComul (f ∘ₗ g) :=
  ⟨fun x => by simp [hf.1, hg.1, ← TensorProduct.map_map],
    fun x => by simp [hf.2, hg.2]⟩

private theorem reversesComul_comp {f g : H →ₗ[k] H} (hf : ReversesComul f)
    (hg : CommutesWithComul g) :
    ReversesComul (f ∘ₗ g) :=
  ⟨fun x => by simp [hf.1, hg.1, ← TensorProduct.map_map],
    fun x => by simp [hf.2, hg.2]⟩

private theorem pow_parity (m : ℕ) :
    CommutesWithComul ((antipode k : Module.End k H) ^ (2 * m)) ∧
      ReversesComul ((antipode k : Module.End k H) ^ (2 * m + 1)) := by
  have step : ∀ f : H →ₗ[k] H, CommutesWithComul f →
      ReversesComul (antipode k ∘ₗ f) ∧ CommutesWithComul
          (antipode k ∘ₗ antipode k ∘ₗ f) := fun f hf => by
    refine ⟨reversesComul_comp reversesComul_antipode hf, fun x => ?_, fun x => by simp [hf.2]⟩
    have e := (reversesComul_comp reversesComul_antipode hf).1 x
    simp only [LinearMap.comp_apply] at e ⊢
    rw [comul_antipode, e]
    simp only [tensorFlip]
    rw [← (ℛ k x).eq]
    simp
  induction m with
  | zero => exact ⟨⟨fun x => by simp, fun x => by simp⟩, by simpa using reversesComul_antipode⟩
  | succ m ih =>
    have h := (step _ ih.1).2
    refine ⟨?_, ?_⟩
    · simpa [Nat.mul_succ, pow_succ', Module.End.mul_eq_comp] using h
    · simpa [Nat.mul_succ, pow_succ', Module.End.mul_eq_comp] using (step _ h).1

/-- The antipode of a finite-dimensional Hopf algebra over a field is bijective. -/
theorem antipode_bijective {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : Function.Bijective (antipode k : H → H) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (LinearMap.eventually_isCompl_ker_pow_range_pow (antipode k : Module.End k H))
  set T : H →ₗ[k] H := (antipode k : Module.End k H) ^ (2 * (N + 1)) with hT
  have hc : IsCompl (LinearMap.ker T) (LinearMap.range T) := hN _ (by omega)
  -- `T` and `T ∘ T` have the same kernel and the same image
  have hker : LinearMap.ker (T ∘ₗ T) ≤ LinearMap.ker T := fun x hx => by
    have h0 : T x ∈ LinearMap.ker T ⊓ LinearMap.range T :=
      ⟨by simpa using hx, LinearMap.mem_range_self T x⟩
    rw [hc.inf_eq_bot] at h0
    simpa using h0
  have hrange : LinearMap.range T ≤ LinearMap.range (T ∘ₗ T) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ LinearMap.ker T ⊔ LinearMap.range T := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨y, by simp [LinearMap.mem_ker.1 ha]⟩
  obtain ⟨U, hU⟩ := LinearMap.exists_extend
    ((Submodule.liftQ (LinearMap.ker (T ∘ₗ T)) T hker) ∘ₗ
      (T ∘ₗ T).quotKerEquivRange.symm.toLinearMap)
  have hUT : ∀ x, U (T (T x)) = T x := fun x => by
    have := LinearMap.congr_fun hU ⟨T (T x), x, rfl⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this, show (⟨T (T x), x, rfl⟩ : LinearMap.range (T ∘ₗ T)) =
      (T ∘ₗ T).quotKerEquivRange (Submodule.Quotient.mk x) from rfl]
    simp
  set e : H →ₗ[k] H := U ∘ₗ T with he
  have heT : ∀ x, ∃ y, T x = T (T y) := fun x => by
    obtain ⟨y, hy⟩ := hrange (LinearMap.mem_range_self T x)
    exact ⟨y, hy.symm⟩
  have hTe : ∀ x, T (e x) = T x := fun x => by
    obtain ⟨y, hy⟩ := heT x
    simp only [he, LinearMap.comp_apply, hy, hUT]
  have hTc : CommutesWithComul T := (pow_parity (N + 1)).1
  have hec : CommutesWithComul e := by
    refine ⟨fun x => ?_, fun x => by rw [← hTc.2 (e x), hTe, hTc.2]⟩
    obtain ⟨y, hy⟩ := heT x
    have hUT2 : U ∘ₗ T ∘ₗ T = T := LinearMap.ext hUT
    have h1 : e x = T y := by simp only [he, LinearMap.comp_apply, hy, hUT]
    calc comul (R := k) (e x)
        = TensorProduct.map T T (comul y) := by rw [h1, hTc.1]
      _ = TensorProduct.map (U ∘ₗ T ∘ₗ T) (U ∘ₗ T ∘ₗ T) (comul y) := by rw [hUT2]
      _ = TensorProduct.map U U (comul (T (T y))) := by
          rw [hTc.1, hTc.1, TensorProduct.map_map, TensorProduct.map_map, LinearMap.comp_assoc]
      _ = TensorProduct.map e e (comul x) := by
          rw [← hy, hTc.1, TensorProduct.map_map]
  have down : ∀ j, j ≤ 2 * (N + 1) →
      ((antipode k : Module.End k H) ^ (2 * (N + 1) - j) : H →ₗ[k] H) ∘ₗ e =
        ((antipode k : Module.End k H) ^ (2 * (N + 1) - j) : H →ₗ[k] H) := by
    intro j
    induction j with
    | zero => exact fun _ => LinearMap.ext hTe
    | succ j ih =>
      intro hj
      have hs : 2 * (N + 1) - j = 2 * (N + 1) - (j + 1) + 1 := by omega
      have h := ih (by omega)
      rw [hs, pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc] at h
      rcases Nat.even_or_odd' (2 * (N + 1) - (j + 1)) with ⟨m, hm | hm⟩
      · rw [hm] at h ⊢
        exact (commutesWithComul_comp (pow_parity m).1 hec).eq_of_antipode_comp_eq
            (pow_parity m).1 h
      · rw [hm] at h ⊢
        exact (reversesComul_comp (pow_parity m).2 hec).eq_of_antipode_comp_eq (pow_parity m).2 h
  have hid : e = LinearMap.id := by
    simpa [Module.End.one_eq_id] using down _ le_rfl
  have hinj : Function.Injective (antipode k : H → H) := fun a b hab => by
    have hp : T a = T b := by
      rw [hT, show 2 * (N + 1) = (2 * N + 1) + 1 by ring, pow_succ]
      simp [hab]
    simpa [he] using
      show LinearMap.id (R := k) a = LinearMap.id (R := k) b by rw [← hid]; simp [he, hp]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end Canon

namespace Canon

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The inverse of the antipode of a finite-dimensional Hopf algebra. -/
noncomputable def antipodeInv : H ≃ₗ[k] H :=
  (LinearEquiv.ofBijective (antipode k) (antipode_bijective (k := k) (H := H))).symm

variable {k H}

@[simp]
theorem antipode_antipodeInv (x : H) : antipode k (antipodeInv k H x) = x :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (antipode k) _) x

@[simp]
theorem antipodeInv_antipode (x : H) : antipodeInv k H (antipode k x) = x :=
  LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective (antipode k) _) x

/-- The inverse of the antipode reverses products. -/
theorem antipodeInv_mul (x y : H) :
    antipodeInv k H (x * y) = antipodeInv k H y * antipodeInv k H x :=
  (antipode_bijective (k := k)).1 (by simp [antipode_mul_antidistrib])

@[simp]
theorem antipodeInv_one : antipodeInv k H (1 : H) = 1 :=
  (antipode_bijective (k := k)).1 (by simp)

@[simp]
theorem counit_antipodeInv (x : H) : counit (R := k) (antipodeInv k H x) = counit x := by
  rw [← counit_antipode, antipode_antipodeInv]

/-- The inverse of the antipode satisfies `∑ S⁻¹(x₂) x₁ = ε(x)`. -/
theorem sum_antipodeInv_right_mul_left (x : H) :
    ∑ i ∈ (ℛ k x).index, antipodeInv k H ((ℛ k x).right i) * (ℛ k x).left i =
        counit (R := k) x • 1 := by
  refine (antipode_bijective (k := k)).1 ?_
  simp [antipode_mul_antidistrib, sum_antipode_mul_eq_smul (ℛ k x)]

/-- The inverse of the antipode satisfies `∑ x₂ S⁻¹(x₁) = ε(x)`. -/
theorem sum_right_mul_antipodeInv_left (x : H) :
    ∑ i ∈ (ℛ k x).index, (ℛ k x).right i * antipodeInv k H ((ℛ k x).left i) =
        counit (R := k) x • 1 := by
  refine (antipode_bijective (k := k)).1 ?_
  simp [antipode_mul_antidistrib, sum_mul_antipode_eq_smul (ℛ k x)]

/-- In the dual Hopf algebra the inverse of the antipode is the transpose. -/
theorem DualHopf.toDual_antipodeInv (f : DualHopf k H) (x : H) :
    DualHopf.toDual (antipodeInv k (DualHopf k H) f) x = DualHopf.toDual f (antipodeInv k H x) := by
  conv_rhs => rw [← antipode_antipodeInv (k := k) f, DualHopf.toDual_antipode, antipode_antipodeInv]

end Canon
