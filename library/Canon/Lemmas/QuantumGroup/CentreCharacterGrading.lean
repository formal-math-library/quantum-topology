/-
The grading of the comodules over `O_q(SL_n)` by the characters of the centre of `SL_n`.
-/
import Canon.QuantumGroup.OqSL.CenterGrading
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The grading by the characters of the centre

Over a field with a primitive `n`-th root of unity, as over `ℂ`, the characters of the centre of
`SL_n` are the powers `ζ ↦ ζ ^ a`. The centre acts on the comodules over `O_q(SL_n)` for every `q`,
since its elements are points of `O_q(SL_n)`, and `centerGrading` is the grading by the characters
through which it acts.

## Main results

* `QuantumGroup.OqSL.exists_mulEquiv_centreCharacters`
-/

noncomputable section

open Matrix Matrix.SpecialLinearGroup
open scoped TensorProduct

universe u

namespace QuantumGroup.OqSL

variable {k : Type u} [Field k]

/-- The characters of a cyclic group `Z` of order `n` are the powers of a faithful one. -/
private theorem exists_mulEquiv_pow {n : ℕ} [NeZero n] {Z : Type*} [Group Z] (τ : Z →* kˣ)
    (hτ : Function.Injective τ) (hn : ∀ z, τ z ^ n = 1) {z₀ : Z}
    (h₀ : IsPrimitiveRoot (τ z₀ : k) n) :
    ∃ e : Multiplicative (ZMod n) ≃* (Z →* kˣ), ∀ (a : ZMod n) (z : Z),
      e (.ofAdd a) z = τ z ^ a.val := by
  let f : Multiplicative (ZMod n) →* (Z →* kˣ) :=
    { toFun := fun c => (powMonoidHom (Multiplicative.toAdd c).val).comp τ
      map_one' := MonoidHom.ext fun z => by simp
      map_mul' := fun c d => MonoidHom.ext fun z => by
        simp only [MonoidHom.comp_apply, powMonoidHom_apply, MonoidHom.mul_apply, toAdd_mul]
        rw [ZMod.val_add, ← pow_eq_pow_mod _ (hn z), pow_add] }
  refine ⟨MulEquiv.ofBijective f ⟨?_, fun ψ => ?_⟩, fun a z => rfl⟩
  · refine (injective_iff_map_eq_one f).2 fun c hc => ?_
    have h : τ z₀ ^ (Multiplicative.toAdd c).val = 1 := DFunLike.congr_fun hc z₀
    have h1 : n ∣ (Multiplicative.toAdd c).val := h₀.dvd_of_pow_eq_one _
      (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])
    exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).1
      (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)))
  · have hz : z₀ ^ n = 1 := hτ (by rw [map_pow, hn, map_one])
    have h1 : (ψ z₀ : k) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hz, map_one, Units.val_one]
    obtain ⟨i, hi, hψ⟩ := h₀.eq_pow_of_pow_eq_one h1
    refine ⟨.ofAdd (i : ZMod n), MonoidHom.ext fun z => ?_⟩
    obtain ⟨j, hj, hz'⟩ := h₀.eq_pow_of_pow_eq_one (ξ := (τ z : k))
      (by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one])
    have hzj : z = z₀ ^ j := hτ (Units.ext (by rw [map_pow, Units.val_pow_eq_pow_val, hz']))
    change τ z ^ (i : ZMod n).val = ψ z
    refine Units.ext ?_
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hzj, map_pow, map_pow]
    push_cast
    rw [← hψ, ← pow_mul, ← pow_mul, mul_comm]

/-- An element of `V ⊗ k[ℤ/n]` vanishes if all characters of `ℤ/n` do on it. -/
private theorem eq_zero_of_forall_lTensor {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V]
    [Module k V] {w : k} (hw : IsPrimitiveRoot w n)
    (y : V ⊗[k] MonoidAlgebra k (Multiplicative (ZMod n)))
    (h : ∀ (j : ℕ) (f : MonoidAlgebra k (Multiplicative (ZMod n)) →ₗ[k] k),
      (∀ a, f (.single a 1) = (w ^ j) ^ (Multiplicative.toAdd a).val) → f.lTensor V y = 0) :
    y = 0 := by
  let b : Module.Basis (Multiplicative (ZMod n)) k (MonoidAlgebra k (Multiplicative (ZMod n))) :=
    .ofRepr (MonoidAlgebra.coeffLinearEquiv k)
  have hb : ∀ a, b a = .single a 1 := fun a => rfl
  obtain ⟨g, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective y
  have hsum : ∀ j : ℕ, ∑ a, (w ^ j) ^ (Multiplicative.toAdd a).val • g a = 0 := fun j => by
    have h1 := congrArg (TensorProduct.rid k V)
      (h j (b.constr k fun a => (w ^ j) ^ (Multiplicative.toAdd a).val) fun a => by
        rw [← hb, b.constr_basis])
    simpa [Finsupp.sum_fintype, b.constr_basis] using h1
  have hg : g = 0 := by
    ext a
    refine (Module.forall_dual_apply_eq_zero_iff k (g a)).1 fun f => ?_
    have hf : ∀ j : ℕ, ∑ a, f (g a) * (w ^ (Multiplicative.toAdd a).val) ^ j = 0 := fun j => by
      have h1 := congrArg f (hsum j)
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm, ← pow_mul, ← pow_mul, mul_comm j]
    have hval : ∀ i : Fin n, ((i : ℕ) : ZMod n).val = i := fun i => ZMod.val_natCast_of_lt i.isLt
    have h2 : (fun i : Fin n => f (g (.ofAdd ((i : ℕ) : ZMod n)))) = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun i : Fin n => w ^ (i : ℕ))
        (fun i j hij => Fin.ext (hw.pow_inj i.isLt j.isLt hij)) fun j => ?_
      rw [← hf j]
      refine Fintype.sum_bijective (fun i : Fin n => Multiplicative.ofAdd ((i : ℕ) : ZMod n))
        ⟨fun i j hij => Fin.ext ?_, fun a => ⟨⟨(Multiplicative.toAdd a).val, ZMod.val_lt _⟩, ?_⟩⟩
        _ _ fun i => ?_
      · rw [← hval i, ← hval j, Multiplicative.ofAdd.injective hij]
      · exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _)
      · rw [toAdd_ofAdd, hval]
    have h3 := congrFun h2 ⟨(Multiplicative.toAdd a).val, ZMod.val_lt _⟩
    simpa only [ZMod.natCast_zmod_val, ofAdd_toAdd, Pi.zero_apply] using h3
  rw [hg, map_zero]

/-- A point of `O_q(SL_n)` that factors over the restriction to the centre acts on a comodule
through this restriction. -/
private theorem lTensor_coact (q : kˣ) (n : ℕ) (χ : (OqSL k q n).1 →ₐ[k] k)
    (f : MonoidAlgebra k (Multiplicative (ZMod n)) →ₐ[k] k)
    (hf : ∀ i j, χ (x i j) = f (centerMap q n (x i j))) (M : FDComod k (OqSL k q n).1) (m : M) :
    χ.toLinearMap.lTensor M (M.coact m) = f.toLinearMap.lTensor M
      ((centerMap q n : (OqSL k q n).1 →ₗ[k] MonoidAlgebra k (Multiplicative (ZMod n))).lTensor M
        (M.coact m)) := by
  have hcomp : χ = f.comp
      (centerMap q n : (OqSL k q n).1 →ₐ[k] MonoidAlgebra k (Multiplicative (ZMod n))) :=
    hom_ext hf
  rw [hcomp, ← LinearMap.lTensor_comp_apply]
  rfl

/-- **The grading of the comodules over `O_q(SL_n)` is the grading by the character group of the
centre of `SL_n`**, over a field with a primitive `n`-th root of unity: `ℤ/n` is the character group
of the centre, and a comodule is homogeneous exactly when each element `z` of the centre, as a point
`χ` of `O_q(SL_n)`, acts on it by the value at `z` of the character of its degree. -/
theorem exists_mulEquiv_centreCharacters (q : kˣ) (n : ℕ) [NeZero n] {w : k}
    (hw : IsPrimitiveRoot w n) :
    ∃ e : Multiplicative (ZMod n) ≃* (Subgroup.center (SpecialLinearGroup (Fin n) k) →* kˣ),
      ∀ (c : Multiplicative (ZMod n)) (M : FDComod k (OqSL k q n).1),
        (centerGrading q n).component c M ↔
          ∀ (z : Subgroup.center (SpecialLinearGroup (Fin n) k)) (χ : (OqSL k q n).1 →ₐ[k] k),
            (∀ i j, χ (x i j) = z.1 i j) →
              ∀ m : M, χ.toLinearMap.lTensor M (M.coact m) = m ⊗ₜ[k] (e c z : k) := by
  let E := center_equiv_rootsOfUnity' (R := k) (0 : Fin n)
  let τ : Subgroup.center (SpecialLinearGroup (Fin n) k) →* kˣ :=
    (rootsOfUnity (Fintype.card (Fin n)) k).subtype.comp E.toMonoidHom
  have hτ : ∀ z i j, z.1 i j = if i = j then (τ z : k) else 0 := fun z i j => by
    have h1 : (τ z : k) = z.1 0 0 := by
      simp [τ, E, center_equiv_rootsOfUnity'_apply]
    rw [h1, ← scalar_eq_coe_self_center z 0]
    simp [Matrix.diagonal_apply]
  have hn : ∀ z, τ z ^ n = 1 := fun z => by
    have h1 : τ z ^ Fintype.card (Fin n) = 1 := (E z).2
    rwa [Fintype.card_fin] at h1
  obtain ⟨z₀, h₀⟩ : ∃ z₀, (τ z₀ : k) = w :=
    ⟨E.symm (rootsOfUnity.mkOfPowEq w (by rw [Fintype.card_fin, hw.pow_eq_one])), by simp [τ]⟩
  obtain ⟨e, he⟩ := exists_mulEquiv_pow τ (Subtype.val_injective.comp E.injective) hn (h₀ ▸ hw)
  let F (z : Subgroup.center (SpecialLinearGroup (Fin n) k)) :
      MonoidAlgebra k (Multiplicative (ZMod n)) →ₐ[k] k :=
    MonoidAlgebra.lift k k _ ((Units.coeHom k).comp ((MonoidHom.eval z).comp e.toMonoidHom))
  have hF : ∀ z a, F z (.single a 1) = (e a z : k) := fun z a => by
    simp [F]
  have hx : ∀ z i j, F z (centerMap q n (x i j)) = z.1 i j := fun z i j => by
    rw [centerMap_x, hτ]
    split_ifs
    · rw [hF, he, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hn z), pow_one]
    · rw [map_zero]
  refine ⟨e, fun c M => ⟨fun hM z χ hχ m => ?_, fun h m => ?_⟩⟩
  · rw [lTensor_coact q n χ (F z) (fun i j => (hχ i j).trans (hx z i j).symm) M m, hM m,
      LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hF]
  · refine sub_eq_zero.1 (eq_zero_of_forall_lTensor hw _ fun j f hf => ?_)
    let χ : (OqSL k q n).1 →ₐ[k] k := (F (z₀ ^ j)).comp
      (centerMap q n : (OqSL k q n).1 →ₐ[k] MonoidAlgebra k (Multiplicative (ZMod n)))
    have hfF : f = (F (z₀ ^ j)).toLinearMap := by
      refine MonoidAlgebra.lhom_ext' fun a => LinearMap.ext_ring ?_
      change f (.single a 1) = F (z₀ ^ j) (.single a 1)
      rw [hf, hF, ← ofAdd_toAdd a, he, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        h₀, toAdd_ofAdd]
    rw [map_sub, hfF, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hF, sub_eq_zero,
      ← lTensor_coact q n χ _ (fun _ _ => rfl) M m]
    exact h _ χ (hx _) m

end QuantumGroup.OqSL
