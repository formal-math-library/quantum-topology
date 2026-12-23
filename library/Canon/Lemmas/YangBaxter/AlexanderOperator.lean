import Canon.Lemmas.YangBaxter.OpenStrand
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The Alexander R-matrix of the plane

The Alexander R-matrix is the solution of the Yang–Baxter equation on the plane `K²` with
`e₀ ⊗ e₀ ↦ q e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ e₁ ⊗ e₀`, `e₁ ⊗ e₀ ↦ e₀ ⊗ e₁ + (q - q⁻¹) e₁ ⊗ e₀` and
`e₁ ⊗ e₁ ↦ -q⁻¹ e₁ ⊗ e₁`. With the enhancement `μ = diag(1, -1)`, of trace zero, and the scalars
`a = 1`, `b = q` it is an enhanced Yang–Baxter operator whose closed braids all have trace zero
and whose braids with one open string all give scalars.

## Main definitions

* `AlexanderOperator.charge`: the twisted sum `∑_k B^{⊗k} ⊗ ψ ⊗ id^{⊗(m-1-k)}` on `V^{⊗m}`.
* `AlexanderOperator.alexYB`: the enhanced Yang–Baxter operator of the Alexander R-matrix.

## Main results

* `AlexanderOperator.trace_braidWordHom_comp_map`: the trace of a braid word operator composed
  with `μ^{⊗(n+1)}` vanishes when the braiding commutes with a twisted sum that is odd for `μ`.
* `AlexanderOperator.trace_braidWordHom_alexR`: this vanishing for the Alexander R-matrix.
* `AlexanderOperator.conj_iterated_eq_smul_one`: for the Alexander R-matrix, over a field in
  which `2 ≠ 0`, the iterated partial trace of every braid word operator, with `μ` on every
  string but the first, is a scalar.
* `AlexanderOperator.partialTrace_alexR_sq`, `AlexanderOperator.partialTrace_alexR_symm_sq`: the
  partial traces `q² - 1` and `1 - q²` of the squares of the R-matrix and of its inverse.

The iterated partial trace enters through a family `P m : End (V^{⊗(m+1)}) → End (V^{⊗1})` that
starts with the identity and traces out the last factor at each step.
-/

open TensorProduct

namespace AlexanderOperator

/-! ### The twisted sum of an operator over the tensor factors -/

section Charge

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The family of endomorphisms of `V` that is `B` before the place `k`, `ψ` at `k` and the
identity after it. -/
def chargeFamily (B ψ : Module.End K V) (m : ℕ) (k j : Fin m) : Module.End K V :=
  if j < k then B else if j = k then ψ else 1

/-- The twisted sum `∑_k B^{⊗k} ⊗ ψ ⊗ id^{⊗(m-1-k)}` on `V^{⊗m}`: the operator `ψ` carried to the
tensor power by the coproduct `ψ ↦ ψ ⊗ id + B ⊗ ψ`. -/
noncomputable def charge (B ψ : Module.End K V) (m : ℕ) : Module.End K (⨂[K]^m V) :=
  ∑ k : Fin m, PiTensorProduct.map (chargeFamily B ψ m k)

variable (B ψ : Module.End K V) {m : ℕ}

/-- Before the place `k` the family `chargeFamily B ψ m k` is `B`. -/
theorem chargeFamily_of_lt {k j : Fin m} (h : j < k) : chargeFamily B ψ m k j = B :=
  if_pos h

/-- At the place `k` the family `chargeFamily B ψ m k` is `ψ`. -/
theorem chargeFamily_self (k : Fin m) : chargeFamily B ψ m k k = ψ := by
  simp [chargeFamily]

/-- After the place `k` the family `chargeFamily B ψ m k` is the identity. -/
theorem chargeFamily_of_gt {k j : Fin m} (h : k < j) : chargeFamily B ψ m k j = 1 := by
  rw [chargeFamily, if_neg (not_lt_of_gt h), if_neg h.ne']

/-- A tensor product of endomorphisms of `V` applied to a tensor in which two neighbouring
entries of a pure tensor have been replaced. -/
theorem map_insertPair (G : Fin m → Module.End K V) (i : Fin (m - 1)) (f : Fin m → V)
    (t : V ⊗[K] V) :
    PiTensorProduct.map G (TuraevBraid.insertPair m i f t) =
      TuraevBraid.insertPair m i (fun k => G k (f k))
        (TensorProduct.map (G (TuraevBraid.lo i)) (G (TuraevBraid.hi i)) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [TuraevBraid.insertPair_tmul', PiTensorProduct.map_tprod, TensorProduct.map_tmul,
      TuraevBraid.insertPair_tmul']
    congr 1
    funext k
    by_cases h1 : k = TuraevBraid.hi i
    · subst h1
      simp [TuraevBraid.upd2]
    · by_cases h2 : k = TuraevBraid.lo i
      · subst h2
        simp [TuraevBraid.upd2, h1]
      · simp [TuraevBraid.upd2, h1, h2]

/-- The map that replaces two neighbouring entries of a pure tensor does not depend on these
two entries. -/
theorem insertPair_congr (i : Fin (m - 1)) (f f' : Fin m → V)
    (h : ∀ k, k ≠ TuraevBraid.lo i → k ≠ TuraevBraid.hi i → f k = f' k) :
    TuraevBraid.insertPair (F := K) m i f = TuraevBraid.insertPair m i f' := by
  refine TensorProduct.ext' fun x y => ?_
  rw [TuraevBraid.insertPair_tmul', TuraevBraid.insertPair_tmul']
  congr 1
  funext k
  simp only [TuraevBraid.upd2, Function.update_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact h k h2 h1

/-- If the images of the generators of a free group under a homomorphism to the linear
automorphisms of `W` commute with `M`, so does every image. -/
theorem commute_of_forall_of {α W : Type*} [AddCommGroup W] [Module K W]
    (ρ : FreeGroup α →* (W ≃ₗ[K] W)) (M : Module.End K W)
    (h : ∀ a, Commute (ρ (FreeGroup.of a)).toLinearMap M) (x : FreeGroup α) :
    Commute (ρ x).toLinearMap M := by
  refine FreeGroup.induction_on x ?_ h ?_ ?_
  · rw [map_one]
    exact Commute.one_left M
  · intro a ha
    rw [map_inv]
    show (ρ (FreeGroup.of a)).symm.toLinearMap * M = M * (ρ (FreeGroup.of a)).symm.toLinearMap
    refine LinearMap.ext fun v => (ρ (FreeGroup.of a)).injective ?_
    have h' := LinearMap.congr_fun ha.eq ((ρ (FreeGroup.of a)).symm v)
    simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h' ⊢
    exact h'.symm
  · intro y z hy hz
    rw [map_mul]
    exact hy.mul_left hz

/-- Every braid word operator commutes with `g^{⊗m}` as soon as `c` commutes with `g ⊗ g`. -/
theorem commute_braidWordHom_map (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (g : Module.End K V)
    (hg : Commute c.toLinearMap (TensorProduct.map g g)) (x : FreeGroup (Fin (m - 1))) :
    Commute (QuantumGroup.braidWordHom c m x).toLinearMap
      (PiTensorProduct.map fun _ : Fin m => g) := by
  refine commute_of_forall_of _ _ (fun i => ?_) x
  rw [QuantumGroup.braidWordHom, FreeGroup.lift_apply_of]
  show _ * _ = _ * _
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, TuraevBraid.braidGeneratorAction_tprod, map_insertPair]
  congr 1
  have h := LinearMap.congr_fun hg.eq (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))
  simpa only [Module.End.mul_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe] using h

/-- The operator of an Artin generator commutes with the twisted sum `charge B ψ m` as soon as
`c` commutes with `B ⊗ B` and with `ψ ⊗ id + B ⊗ ψ`. -/
theorem commute_braidGeneratorAction_charge (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V)
    (hB : Commute c.toLinearMap (TensorProduct.map B B))
    (hψ : Commute c.toLinearMap (TensorProduct.map ψ 1 + TensorProduct.map B ψ))
    (i : Fin (m - 1)) :
    Commute (QuantumGroup.braidGeneratorAction c m i).toLinearMap (charge B ψ m) := by
  have hlo : TuraevBraid.lo i < TuraevBraid.hi i := by
    simp [TuraevBraid.lo, TuraevBraid.hi, Fin.lt_def]
  show _ * _ = _ * _
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, charge,
    LinearMap.sum_apply, map_sum, LinearEquiv.coe_coe, PiTensorProduct.map_tprod,
    TuraevBraid.braidGeneratorAction_tprod, map_insertPair]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_add (TuraevBraid.lo i) (TuraevBraid.hi i) hlo.ne]
  · rw [chargeFamily_self, chargeFamily_of_gt B ψ hlo, chargeFamily_of_lt B ψ hlo,
      chargeFamily_self]
    have hfam : TuraevBraid.insertPair (F := K) m i
          (fun k => chargeFamily B ψ m (TuraevBraid.hi i) k (f k)) =
        TuraevBraid.insertPair m i (fun k => chargeFamily B ψ m (TuraevBraid.lo i) k (f k)) := by
      refine insertPair_congr i _ _ fun k h1 h2 => ?_
      rcases lt_or_gt_of_ne h1 with h | h
      · rw [chargeFamily_of_lt B ψ h, chargeFamily_of_lt B ψ (h.trans hlo)]
      · have h' : TuraevBraid.hi i < k := by
          refine lt_of_le_of_ne ?_ (Ne.symm h2)
          simp only [TuraevBraid.lo, TuraevBraid.hi, Fin.lt_def, Fin.le_def] at h ⊢
          omega
        rw [chargeFamily_of_gt B ψ h', chargeFamily_of_gt B ψ h]
    have h := LinearMap.congr_fun hψ.eq (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))
    simp only [Module.End.mul_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
      LinearEquiv.coe_coe] at h
    rw [hfam, ← map_sub, ← map_sub, ← map_add, ← TensorProduct.map_tmul ψ 1,
      ← TensorProduct.map_tmul B ψ]
    have h0 : c ((TensorProduct.map ψ 1) (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))) -
          (TensorProduct.map ψ 1) (c (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))) +
        (c ((TensorProduct.map B ψ) (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))) -
          (TensorProduct.map B ψ) (c (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i)))) = 0 := by
      simp only [TensorProduct.map_tmul]
      rw [sub_add_sub_comm, h, sub_self]
    rw [h0, map_zero]
  · intro k _ hk
    have h : ∀ X : Module.End K V, Commute c.toLinearMap (TensorProduct.map X X) →
        c (X (f (TuraevBraid.lo i)) ⊗ₜ[K] X (f (TuraevBraid.hi i))) =
          TensorProduct.map X X (c (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))) := by
      intro X hX
      have h' := LinearMap.congr_fun hX.eq (f (TuraevBraid.lo i) ⊗ₜ[K] f (TuraevBraid.hi i))
      simpa only [Module.End.mul_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe] using h'
    rcases lt_or_gt_of_ne hk.1 with h1 | h1
    · rw [chargeFamily_of_gt B ψ h1, chargeFamily_of_gt B ψ (h1.trans hlo),
        h 1 (by rw [TensorProduct.map_one]; exact Commute.one_right _),
        sub_self]
    · have h2 : TuraevBraid.hi i < k := by
        refine lt_of_le_of_ne ?_ (Ne.symm hk.2)
        simp only [TuraevBraid.lo, TuraevBraid.hi, Fin.lt_def, Fin.le_def] at h1 ⊢
        omega
      rw [chargeFamily_of_lt B ψ h1, chargeFamily_of_lt B ψ h2, h B hB, sub_self]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Every braid word operator commutes with the twisted sum `charge B ψ m` as soon as `c`
commutes with `B ⊗ B` and with `ψ ⊗ id + B ⊗ ψ`. -/
theorem commute_braidWordHom_charge (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V)
    (hB : Commute c.toLinearMap (TensorProduct.map B B))
    (hψ : Commute c.toLinearMap (TensorProduct.map ψ 1 + TensorProduct.map B ψ))
    (x : FreeGroup (Fin (m - 1))) :
    Commute (QuantumGroup.braidWordHom c m x).toLinearMap (charge B ψ m) := by
  refine commute_of_forall_of _ _ (fun i => ?_) x
  rw [QuantumGroup.braidWordHom, FreeGroup.lift_apply_of]
  exact commute_braidGeneratorAction_charge B ψ c hB hψ i

/-- The twisted sum is odd for a grading operator `μ` that anticommutes with `ψ` and commutes
with `B`: it anticommutes with `μ^{⊗m}`. -/
theorem charge_mul_map (μ : Module.End K V) (hψ : ψ * μ = -(μ * ψ)) (hB : B * μ = μ * B) :
    charge B ψ m * PiTensorProduct.map (fun _ : Fin m => μ) =
      -(PiTensorProduct.map (fun _ : Fin m => μ) * charge B ψ m) := by
  rw [charge, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  have h : (fun j => chargeFamily B ψ m k j * μ) =
      Function.update (fun j => μ * chargeFamily B ψ m k j) k (-(μ * ψ)) := by
    funext j
    rcases lt_trichotomy j k with h | h | h
    · rw [Function.update_of_ne h.ne, chargeFamily_of_lt B ψ h, hB]
    · subst h
      rw [Function.update_self, chargeFamily_self, hψ]
    · rw [Function.update_of_ne h.ne', chargeFamily_of_gt B ψ h, one_mul, mul_one]
  have h' : (fun j => μ * chargeFamily B ψ m k j) =
      Function.update (fun j => μ * chargeFamily B ψ m k j) k (μ * ψ) := by
    have h0 := (Function.update_eq_self k fun j => μ * chargeFamily B ψ m k j).symm
    rwa [chargeFamily_self] at h0
  rw [h]
  conv_rhs => rw [h']
  exact (PiTensorProduct.mapMultilinear K (fun _ : Fin m => V) (fun _ => V)).map_update_neg _ _ _

/-- On `V^{⊗(n+1)}`, the twisted sum and an operator `θ` acting on the first factor have the
anticommutator `1`, if `ψ θ + θ ψ = 1` and `B θ + θ B = 0`. -/
theorem charge_mul_oneSite_add (n : ℕ) (θ : Module.End K V) (hψ : ψ * θ + θ * ψ = 1)
    (hB : B * θ + θ * B = 0) :
    charge B ψ (n + 1) * YangBaxter.oneSite K V (0 : Fin (n + 1)) θ +
        YangBaxter.oneSite K V (0 : Fin (n + 1)) θ * charge B ψ (n + 1) = 1 := by
  show charge B ψ (n + 1) *
        PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 θ) +
      PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 θ) *
        charge B ψ (n + 1) = 1
  have key : ∀ k : Fin (n + 1), PiTensorProduct.map (chargeFamily B ψ (n + 1) k) *
        PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 θ) +
      PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 θ) *
        PiTensorProduct.map (chargeFamily B ψ (n + 1) k) =
      PiTensorProduct.map (Function.update (chargeFamily B ψ (n + 1) k) 0
        (chargeFamily B ψ (n + 1) k 0 * θ + θ * chargeFamily B ψ (n + 1) k 0)) := by
    intro k
    rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul, PiTensorProduct.map_update_add]
    congr 2
    · funext j
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, mul_one]
    · funext j
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, one_mul]
  rw [charge, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Fin.sum_univ_succ, key,
    chargeFamily_self, hψ, Finset.sum_eq_zero, add_zero]
  · have h : Function.update (chargeFamily B ψ (n + 1) 0) 0 1 = fun _ => 1 := by
      funext j
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne hj, chargeFamily_of_gt B ψ (Fin.pos_of_ne_zero hj)]
    rw [h, PiTensorProduct.map_one]
  · intro k _
    rw [key, chargeFamily_of_lt B ψ (Fin.succ_pos k), hB]
    exact (PiTensorProduct.mapMultilinear K (fun _ : Fin (n + 1) => V)
      (fun _ => V)).map_update_zero _ _

/-- An operator `A` on the first tensor factor anticommutes with `μ^{⊗(n+1)}` if `A` anticommutes
with `μ`. -/
theorem oneSite_mul_map (n : ℕ) (A μ : Module.End K V) (h : A * μ = -(μ * A)) :
    YangBaxter.oneSite K V (0 : Fin (n + 1)) A * PiTensorProduct.map (fun _ : Fin (n + 1) => μ) =
      -(PiTensorProduct.map (fun _ : Fin (n + 1) => μ) *
        YangBaxter.oneSite K V (0 : Fin (n + 1)) A) := by
  show PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 A) *
      PiTensorProduct.map (fun _ : Fin (n + 1) => μ) =
    -(PiTensorProduct.map (fun _ : Fin (n + 1) => μ) *
      PiTensorProduct.map (Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 A))
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  have h1 : (fun j => Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 A j * μ) =
      Function.update (fun _ : Fin (n + 1) => μ) 0 (-(μ * A)) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [Function.update_self, Function.update_self, h]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, one_mul]
  have h2 : (fun j => μ * Function.update (fun _ : Fin (n + 1) => (1 : Module.End K V)) 0 A j) =
      Function.update (fun _ : Fin (n + 1) => μ) 0 (μ * A) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, mul_one]
  rw [h1, h2]
  exact (PiTensorProduct.mapMultilinear K (fun _ : Fin (n + 1) => V)
    (fun _ => V)).map_update_neg _ _ _

/-- The trace of `X P` vanishes if `X` commutes with an operator `Q` that anticommutes with `P`
and has the anticommutator `1` with some operator `Θ`. -/
theorem trace_mul_eq_zero {A : Type*} [AddCommGroup A] [Module K A] (X Q Θ P : Module.End K A)
    (h1 : Commute X Q) (h2 : Q * P = -(P * Q)) (h3 : Q * Θ + Θ * Q = 1) :
    LinearMap.trace K A (X * P) = 0 := by
  have h : X * P = Q * (X * Θ * P) - X * Θ * P * Q := by
    calc X * P = X * (Q * Θ + Θ * Q) * P := by rw [h3, mul_one]
      _ = X * Q * Θ * P + X * Θ * (Q * P) := by noncomm_ring
      _ = Q * X * Θ * P + X * Θ * -(P * Q) := by rw [h1.eq, h2]
      _ = Q * (X * Θ * P) - X * Θ * P * Q := by noncomm_ring
  rw [h, map_sub, LinearMap.trace_mul_comm, sub_self]

/-- The trace of a braid word operator composed with `μ^{⊗(n+1)}` vanishes, if `c` commutes
with `B ⊗ B` and with `ψ ⊗ id + B ⊗ ψ`, `μ` anticommutes with `ψ` and commutes with `B`, and
some `θ` has `ψ θ + θ ψ = 1` and `B θ + θ B = 0`. -/
theorem trace_braidWordHom_comp_map (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (μ θ : Module.End K V)
    (hB : Commute c.toLinearMap (TensorProduct.map B B))
    (hψ : Commute c.toLinearMap (TensorProduct.map ψ 1 + TensorProduct.map B ψ))
    (hψμ : ψ * μ = -(μ * ψ)) (hBμ : B * μ = μ * B) (hψθ : ψ * θ + θ * ψ = 1)
    (hBθ : B * θ + θ * B = 0) (n : ℕ) (x : FreeGroup (Fin n)) :
    LinearMap.trace K (⨂[K]^(n + 1) V)
      ((QuantumGroup.braidWordHom c (n + 1) x).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ : Fin (n + 1) => μ) = 0 :=
  trace_mul_eq_zero _ _ _ _ (commute_braidWordHom_charge (m := n + 1) B ψ c hB hψ x)
    (charge_mul_map B ψ μ hψμ hBμ) (charge_mul_oneSite_add B ψ n θ hψθ hBθ)

end Charge

/-! ### Iterated partial traces -/

section Iterated

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {P : (m : ℕ) → Module.End K (⨂[K]^(m + 1) V) →ₗ[K] Module.End K (⨂[K]^1 V)}

/-- The trace of `A` times an iterated partial trace of `Y` is the trace of `Y` with `A` put on
the first tensor factor. -/
theorem trace_mul_conj_iterated (h0 : P 0 = LinearMap.id)
    (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1)) (n : ℕ) (A : Module.End K V)
    (Y : Module.End K (⨂[K]^(n + 1) V)) :
    LinearMap.trace K V
        (A * (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj (P n Y)) =
      LinearMap.trace K (⨂[K]^(n + 1) V) (YangBaxter.oneSite K V (0 : Fin (n + 1)) A * Y) := by
  have hA : A * (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj (P n Y) =
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (YangBaxter.oneSite K V (0 : Fin 1) A * P n Y) := by
    rw [Module.End.mul_eq_comp (YangBaxter.oneSite K V (0 : Fin 1) A), LinearEquiv.conj_comp,
      OpenStrand.oneSite_fin_one, OpenStrand.subsingletonEquiv_conj_map]
    rfl
  rw [hA, LinearMap.trace_conj', ← OpenStrand.iterated_oneSite_mul h0 hs,
    OpenStrand.trace_iterated h0 hs]

/-- On two strings, the iterated partial trace of `X ∘ (id ⊗ μ)`, read on `V`, is the partial
trace of `X ∘ (id ⊗ μ)` over the second factor of `V ⊗ V`. -/
theorem conj_iterated_two (h0 : P 0 = LinearMap.id)
    (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1)) (μ : Module.End K V)
    (X : Module.End K (V ⊗[K] V)) :
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
        (P 1 (TensorPower.tensorSquareEquiv.conj X ∘ₗ
          PiTensorProduct.map fun j : Fin (1 + 1) => if j = 0 then LinearMap.id else μ)) =
      LinearMap.partialTrace K V V (X * μ.lTensor V) := by
  have h1 : P 1 = TensorPower.partialTrace 1 := by
    rw [hs 0, h0]
    rfl
  rw [h1, OpenStrand.map_ite_two, ← LinearEquiv.conj_comp,
    OpenStrand.tensorPower_partialTrace_one_conj, LinearEquiv.conj_conj_symm]
  rfl

omit [FiniteDimensional K V] in
/-- On two strings, the operator of the word `σ_1^{±1} σ_1^{±1}` is the square of `c^{±1}`, read
through `V ⊗ V ≃ V^{⊗2}`. -/
theorem braidWordHom_two_sq (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (ε : Bool) :
    (QuantumGroup.braidWordHom c (1 + 1)
        (FreeGroup.mk ([(0, ε), (0, ε)] : List (Fin 1 × Bool)))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj
        ((if ε then c else c.symm).toLinearMap * (if ε then c else c.symm).toLinearMap) := by
  have hw : FreeGroup.mk ([(0, ε), (0, ε)] : List (Fin 1 × Bool)) =
      FreeGroup.mk [(0, ε)] * FreeGroup.mk [(0, ε)] := rfl
  rw [hw, map_mul, Module.End.mul_eq_comp, LinearEquiv.conj_comp]
  cases ε
  · rw [if_neg Bool.false_ne_true, ← OpenStrand.braidWordHom_two_mk_false]
    rfl
  · rw [if_pos rfl, ← OpenStrand.braidWordHom_two_mk_true]
    rfl

omit [FiniteDimensional K V] in
/-- An endomorphism `Z` that anticommutes with an involution `G` has trace zero, over a field in
which `2 ≠ 0`. -/
theorem trace_eq_zero_of_anticommute {A : Type*} [AddCommGroup A] [Module K A]
    (h2 : (2 : K) ≠ 0) (Z G : Module.End K A) (hG : G * G = 1) (hZ : Z * G = -(G * Z)) :
    LinearMap.trace K A Z = 0 := by
  have h : LinearMap.trace K A Z = -LinearMap.trace K A Z := by
    calc LinearMap.trace K A Z = LinearMap.trace K A (Z * G * G) := by
          rw [mul_assoc, hG, mul_one]
      _ = LinearMap.trace K A (G * (Z * G)) := LinearMap.trace_mul_comm K _ _
      _ = -LinearMap.trace K A Z := by
          rw [hZ, mul_neg, ← mul_assoc, hG, one_mul, map_neg]
  have h' : (2 : K) * LinearMap.trace K A Z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left h2

omit [FiniteDimensional K V] in
/-- The trace of `Y` with `A` put on the first tensor factor vanishes, if `A` anticommutes with an
involution `μ` of `V` and `Y` commutes with `μ^{⊗(n+1)}`, over a field in which `2 ≠ 0`. -/
theorem trace_oneSite_mul_eq_zero (h2 : (2 : K) ≠ 0) (n : ℕ) (A μ : Module.End K V)
    (hμ : μ * μ = 1) (hA : A * μ = -(μ * A)) (Y : Module.End K (⨂[K]^(n + 1) V))
    (hY : Commute Y (PiTensorProduct.map fun _ : Fin (n + 1) => μ)) :
    LinearMap.trace K (⨂[K]^(n + 1) V) (YangBaxter.oneSite K V (0 : Fin (n + 1)) A * Y) = 0 := by
  refine trace_eq_zero_of_anticommute h2 _ (PiTensorProduct.map fun _ : Fin (n + 1) => μ) ?_ ?_
  · rw [← PiTensorProduct.map_mul]
    simp only [hμ]
    exact PiTensorProduct.map_one
  · rw [mul_assoc, hY.eq, ← mul_assoc, oneSite_mul_map n A μ hA, ← mul_assoc]
    exact neg_mul (α := Module.End K (⨂[K]^(n + 1) V)) _ _

end Iterated

/-! ### The plane -/

section Plane

open Matrix
open scoped Kronecker

variable (K : Type*) [Field K]

/-- The standard basis `e₀, e₁` of the plane `K²`. -/
noncomputable abbrev bV : Module.Basis (Fin 2) K (Fin 2 → K) := Pi.basisFun K (Fin 2)

/-- The basis `e_i ⊗ e_j` of `K² ⊗ K²`. -/
noncomputable abbrev bVV : Module.Basis (Fin 2 × Fin 2) K ((Fin 2 → K) ⊗[K] (Fin 2 → K)) :=
  (bV K).tensorProduct (bV K)

/-- The basis `e_i ⊗ (e_j ⊗ e_k)` of `K² ⊗ (K² ⊗ K²)`. -/
noncomputable abbrev bVVV : Module.Basis (Fin 2 × Fin 2 × Fin 2) K
    ((Fin 2 → K) ⊗[K] ((Fin 2 → K) ⊗[K] (Fin 2 → K))) :=
  (bV K).tensorProduct (bVV K)

variable {K}

/-- The `8 × 8` matrix with the entry `M (i, j) (i', j') δ_{k,k'}` at `(i, j, k), (i', j', k')`:
the matrix `M` acting on the first two of three indices. -/
def leftMat (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) K :=
  Matrix.of fun x y => M (x.1, x.2.1) (y.1, y.2.1) * (1 : Matrix (Fin 2) (Fin 2) K) x.2.2 y.2.2

/-- The matrix of `f ⊗ id` on `K² ⊗ (K² ⊗ K²)`, carried there by the associativity isomorphism
from `(K² ⊗ K²) ⊗ K²`, is `leftMat` of the matrix of `f`. -/
lemma toMatrix_conj_rTensor (f : Module.End K ((Fin 2 → K) ⊗[K] (Fin 2 → K))) :
    LinearMap.toMatrix (bVVV K) (bVVV K)
        ((TensorProduct.assoc K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K)).conj
          (f.rTensor (Fin 2 → K))) =
      leftMat (LinearMap.toMatrix (bVV K) (bVV K) f) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  have hf : f ((bV K) i' ⊗ₜ[K] (bV K) j') =
      ∑ x : Fin 2 × Fin 2, LinearMap.toMatrix (bVV K) (bVV K) f x (i', j') • (bVV K) x := by
    conv_lhs => rw [← Module.Basis.tensorProduct_apply, ← (bVV K).sum_repr (f ((bVV K) (i', j')))]
    simp only [LinearMap.toMatrix_apply]
  rw [LinearMap.toMatrix_apply, LinearEquiv.conj_apply_apply, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, hf,
    TensorProduct.sum_tmul, map_sum, map_sum, Finset.sum_apply']
  simp only [TensorProduct.smul_tmul', map_smul, Module.Basis.tensorProduct_apply,
    TensorProduct.assoc_tmul, Finsupp.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, leftMat, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases k' <;> simp

/-- The matrix of `id ⊗ f` on `K² ⊗ (K² ⊗ K²)` is the Kronecker product of the identity matrix
and the matrix of `f`. -/
lemma toMatrix_lTensor (f : Module.End K ((Fin 2 → K) ⊗[K] (Fin 2 → K))) :
    LinearMap.toMatrix (bVVV K) (bVVV K) (f.lTensor (Fin 2 → K)) =
      (1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ LinearMap.toMatrix (bVV K) (bVV K) f := by
  rw [LinearMap.lTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id]

/-- The matrix of the Alexander R-matrix of the plane, in the basis `e_i ⊗ e_j`: `q` on
`e₀ ⊗ e₀`, `-q⁻¹` on `e₁ ⊗ e₁`, `q - q⁻¹` on `e₁ ⊗ e₀`, and `1` at the two places that
exchange `e₀ ⊗ e₁` and `e₁ ⊗ e₀`. -/
def alexMat (q : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun a b =>
    if a = b then
      (if a = (0, 0) then q else if a = (1, 1) then -q⁻¹ else if a = (1, 0) then q - q⁻¹ else 0)
    else if (a = (0, 1) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 1)) then 1 else 0

/-- The matrix of the inverse: `q⁻¹` on `e₀ ⊗ e₀`, `-q` on `e₁ ⊗ e₁`, `q⁻¹ - q` on `e₀ ⊗ e₁`,
and `1` at the two exchanging places. -/
def alexInvMat (q : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  Matrix.of fun a b =>
    if a = b then
      (if a = (0, 0) then q⁻¹ else if a = (1, 1) then -q else if a = (0, 1) then q⁻¹ - q else 0)
    else if (a = (0, 1) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 1)) then 1 else 0

/-- The matrix `diag(1, -1)` of the enhancement. -/
def muMat : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else -1) else 0

/-- The matrix of the lowering operator `ψ`: `e₀ ↦ e₁`, `e₁ ↦ 0`. -/
def psiMat : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- The matrix of the raising operator `θ`: `e₁ ↦ e₀`, `e₀ ↦ 0`. -/
def thetaMat : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- For `q ≠ 0` the product of `alexMat q` and `alexInvMat q` is the identity matrix. -/
lemma alexMat_mul_alexInvMat (q : Kˣ) : alexMat (q : K) * alexInvMat (q : K) = 1 := by
  have hq := q.ne_zero
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [alexMat, alexInvMat, Matrix.mul_apply, Fintype.sum_prod_type]

/-- For `q ≠ 0` the product of `alexInvMat q` and `alexMat q` is the identity matrix. -/
lemma alexInvMat_mul_alexMat (q : Kˣ) : alexInvMat (q : K) * alexMat (q : K) = 1 := by
  have hq := q.ne_zero
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [alexMat, alexInvMat, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The square of the matrix `diag(1, -1)` of the enhancement is the identity matrix. -/
lemma muMat_mul_self : (muMat : Matrix (Fin 2) (Fin 2) K) * muMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [muMat, Matrix.mul_apply]

/-- The Alexander R-matrix at `q ≠ 0`, as an automorphism of `K² ⊗ K²`:
`e₀ ⊗ e₀ ↦ q e₀ ⊗ e₀`, `e₀ ⊗ e₁ ↦ e₁ ⊗ e₀`, `e₁ ⊗ e₀ ↦ e₀ ⊗ e₁ + (q - q⁻¹) e₁ ⊗ e₀` and
`e₁ ⊗ e₁ ↦ -q⁻¹ e₁ ⊗ e₁`. -/
noncomputable def alexR (q : Kˣ) :
    (Fin 2 → K) ⊗[K] (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
  Matrix.toLinOfInv (bVV K) (bVV K) (alexMat_mul_alexInvMat q) (alexInvMat_mul_alexMat q)

/-- The enhancement `μ = diag(1, -1)`, as an automorphism of `K²`. -/
noncomputable def alexMu : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  Matrix.toLinOfInv (bV K) (bV K) muMat_mul_self muMat_mul_self

/-- The matrix of the Alexander R-matrix in the basis `e_i ⊗ e_j` is `alexMat q`. -/
lemma toMatrix_alexR (q : Kˣ) :
    LinearMap.toMatrix (bVV K) (bVV K) (alexR q).toLinearMap = alexMat (q : K) := by
  rw [show (alexR q).toLinearMap = toLin (bVV K) (bVV K) (alexMat (q : K)) from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The matrix of the inverse of the Alexander R-matrix in the basis `e_i ⊗ e_j` is `alexInvMat q`.
-/
lemma toMatrix_alexR_symm (q : Kˣ) :
    LinearMap.toMatrix (bVV K) (bVV K) (alexR q).symm.toLinearMap = alexInvMat (q : K) := by
  rw [show (alexR q).symm.toLinearMap = toLin (bVV K) (bVV K) (alexInvMat (q : K)) from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The matrix of the enhancement `μ` in the standard basis of the plane is `muMat`. -/
lemma toMatrix_alexMu :
    LinearMap.toMatrix (bV K) (bV K) (alexMu (K := K)).toLinearMap = muMat := by
  rw [show (alexMu (K := K)).toLinearMap = toLin (bV K) (bV K) muMat from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The Yang–Baxter equation for `alexMat q`, row `e_0 ⊗ e_0 ⊗ e_0`. -/
lemma ybe_row_000 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (0, 0, 0) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (0, 0, 0) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `alexMat q`, row `e_0 ⊗ e_0 ⊗ e_1`. -/
lemma ybe_row_001 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (0, 0, 1) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (0, 0, 1) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `alexMat q`, row `e_0 ⊗ e_1 ⊗ e_0`. -/
lemma ybe_row_010 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (0, 1, 0) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (0, 1, 0) y := by
  have hq := q.ne_zero
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]
  field_simp

/-- The Yang–Baxter equation for `alexMat q`, row `e_0 ⊗ e_1 ⊗ e_1`. -/
lemma ybe_row_011 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (0, 1, 1) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (0, 1, 1) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Yang–Baxter equation for `alexMat q`, row `e_1 ⊗ e_0 ⊗ e_0`. -/
lemma ybe_row_100 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (1, 0, 0) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (1, 0, 0) y := by
  have hq := q.ne_zero
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply] <;>
    field_simp
  ring

/-- The Yang–Baxter equation for `alexMat q`, row `e_1 ⊗ e_0 ⊗ e_1`. -/
lemma ybe_row_101 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (1, 0, 1) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (1, 0, 1) y := by
  have hq := q.ne_zero
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]
  field_simp

/-- The Yang–Baxter equation for `alexMat q`, row `e_1 ⊗ e_1 ⊗ e_0`. -/
lemma ybe_row_110 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (1, 1, 0) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (1, 1, 0) y := by
  have hq := q.ne_zero
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply] <;>
    field_simp
  ring

/-- The Yang–Baxter equation for `alexMat q`, row `e_1 ⊗ e_1 ⊗ e_1`. -/
lemma ybe_row_111 (q : Kˣ) (y : Fin 2 × Fin 2 × Fin 2) :
    (leftMat (alexMat (q : K)) * ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) *
        leftMat (alexMat (q : K))) (1, 1, 1) y =
      (((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K)) * leftMat (alexMat (q : K)) *
        ((1 : Matrix (Fin 2) (Fin 2) K) ⊗ₖ alexMat (q : K))) (1, 1, 1) y := by
  obtain ⟨i', j', k'⟩ := y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leftMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, alexMat]
  fin_cases i' <;> fin_cases j' <;> fin_cases k' <;> simp [Matrix.one_apply]

/-- The Alexander R-matrix satisfies the Yang–Baxter equation, for every field `K` and every
`q ≠ 0`: the equation is checked entry by entry on `8 × 8` matrices. -/
theorem alexR_yangBaxter (q : Kˣ) :
    (TensorProduct.assoc K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K)).conj
          ((alexR q).toLinearMap.rTensor (Fin 2 → K)) * (alexR q).toLinearMap.lTensor (Fin 2 → K) *
        (TensorProduct.assoc K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K)).conj
          ((alexR q).toLinearMap.rTensor (Fin 2 → K)) =
      (alexR q).toLinearMap.lTensor (Fin 2 → K) *
          (TensorProduct.assoc K (Fin 2 → K) (Fin 2 → K) (Fin 2 → K)).conj
            ((alexR q).toLinearMap.rTensor (Fin 2 → K)) *
        (alexR q).toLinearMap.lTensor (Fin 2 → K) := by
  rw [← (LinearMap.toMatrix (bVVV K) (bVVV K)).injective.eq_iff]
  simp only [LinearMap.toMatrix_mul, toMatrix_conj_rTensor, toMatrix_lTensor, toMatrix_alexR]
  ext ⟨i, j, k⟩ y
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ybe_row_000 q y
  · exact ybe_row_001 q y
  · exact ybe_row_010 q y
  · exact ybe_row_011 q y
  · exact ybe_row_100 q y
  · exact ybe_row_101 q y
  · exact ybe_row_110 q y
  · exact ybe_row_111 q y

/-- The matrix of `id ⊗ μ` in the basis `e_i ⊗ e_j` is the Kronecker product of the identity matrix
and `muMat`. -/
lemma toMatrix_lTensor_alexMu :
    LinearMap.toMatrix (bVV K) (bVV K) ((alexMu (K := K)).toLinearMap.lTensor (Fin 2 → K)) =
      1 ⊗ₖ muMat := by
  rw [LinearMap.lTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id, toMatrix_alexMu]

/-- The Alexander R-matrix with the enhancement `μ = diag(1, -1)` and the scalars `a = 1`,
`b = q` is an enhanced Yang–Baxter operator on `K²`, for every field `K` and every `q ≠ 0`. -/
noncomputable def alexYB (q : Kˣ) : EnhancedYangBaxterOperator K (Fin 2 → K) where
  R := alexR q
  μ := alexMu
  a := 1
  b := q
  yangBaxter := alexR_yangBaxter q
  commute_map_μ := by
    show (alexR q).toLinearMap * TensorProduct.map alexMu.toLinearMap alexMu.toLinearMap =
      TensorProduct.map alexMu.toLinearMap alexMu.toLinearMap * (alexR q).toLinearMap
    apply (LinearMap.toMatrix (bVV K) (bVV K)).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
      toMatrix_alexR, toMatrix_alexMu]
    ext ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [alexMat, muMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  partialTrace_R := by
    rw [OpenStrand.partialTrace_eq_partialTraceRight]
    apply (LinearMap.toMatrix (bV K) (bV K)).injective
    ext i i'
    rw [YangBaxter.toMatrix_partialTraceRight (bV K) (bV K), LinearMap.toMatrix_mul,
      toMatrix_alexR, toMatrix_lTensor_alexMu]
    fin_cases i <;> fin_cases i' <;>
      simp [alexMat, muMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
  partialTrace_R_symm := by
    rw [OpenStrand.partialTrace_eq_partialTraceRight]
    apply (LinearMap.toMatrix (bV K) (bV K)).injective
    ext i i'
    rw [YangBaxter.toMatrix_partialTraceRight (bV K) (bV K), LinearMap.toMatrix_mul,
      toMatrix_alexR_symm, toMatrix_lTensor_alexMu]
    fin_cases i <;> fin_cases i' <;>
      simp [alexInvMat, muMat, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The enhancement of `alexYB q` has trace zero. -/
theorem trace_alexMu : LinearMap.trace K (Fin 2 → K) (alexMu (K := K)).toLinearMap = 0 := by
  rw [LinearMap.trace_eq_matrix_trace K (bV K), toMatrix_alexMu]
  simp [muMat, Matrix.trace, Fin.sum_univ_two]

/-- The lowering operator `ψ` of the plane: `e₀ ↦ e₁`, `e₁ ↦ 0`. -/
noncomputable def psi : Module.End K (Fin 2 → K) := toLin (bV K) (bV K) psiMat

/-- The raising operator `θ` of the plane: `e₁ ↦ e₀`, `e₀ ↦ 0`. -/
noncomputable def theta : Module.End K (Fin 2 → K) := toLin (bV K) (bV K) thetaMat

/-- The lowering operator `ψ` anticommutes with the enhancement `μ`. -/
lemma psi_mul_alexMu :
    (psi : Module.End K (Fin 2 → K)) * alexMu.toLinearMap = -(alexMu.toLinearMap * psi) := by
  apply (LinearMap.toMatrix (bV K) (bV K)).injective
  rw [map_neg, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_alexMu, psi,
    LinearMap.toMatrix_toLin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [psiMat, muMat, Matrix.mul_apply]

/-- The anticommutator of the lowering operator `ψ` and the raising operator `θ` is the identity. -/
lemma psi_mul_theta_add : (psi : Module.End K (Fin 2 → K)) * theta + theta * psi = 1 := by
  apply (LinearMap.toMatrix (bV K) (bV K)).injective
  rw [map_add, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, psi, theta,
    LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin, LinearMap.toMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [psiMat, thetaMat, Matrix.mul_apply]

/-- The anticommutator of the enhancement `μ` and the raising operator `θ` vanishes. -/
lemma alexMu_mul_theta_add :
    (alexMu (K := K)).toLinearMap * theta + theta * alexMu.toLinearMap = 0 := by
  apply (LinearMap.toMatrix (bV K) (bV K)).injective
  rw [map_add, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_alexMu, theta,
    LinearMap.toMatrix_toLin, map_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thetaMat, muMat, Matrix.mul_apply]

/-- The Alexander R-matrix commutes with `ψ ⊗ id + q⁻¹ μ ⊗ ψ`, the operator `ψ` on two tensor
factors. -/
lemma commute_alexR_psi (q : Kˣ) :
    Commute (alexR q).toLinearMap
      (TensorProduct.map psi 1 +
        TensorProduct.map (((q : K)⁻¹) • (alexMu (K := K)).toLinearMap) psi) := by
  have hq := q.ne_zero
  show _ * _ = _ * _
  apply (LinearMap.toMatrix (bVV K) (bVV K)).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, map_add, TensorProduct.toMatrix_map,
    TensorProduct.toMatrix_map, toMatrix_alexR, map_smul, toMatrix_alexMu, psi,
    LinearMap.toMatrix_toLin, LinearMap.toMatrix_one]
  ext ⟨i, j⟩ ⟨i', j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [alexMat, muMat, psiMat, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  field_simp
  ring

/-- The square of the enhancement `μ` is the identity. -/
lemma alexMu_mul_self :
    (alexMu (K := K)).toLinearMap * alexMu.toLinearMap = 1 := by
  apply (LinearMap.toMatrix (bV K) (bV K)).injective
  rw [LinearMap.toMatrix_mul, toMatrix_alexMu, muMat_mul_self, LinearMap.toMatrix_one]

/-- The raising operator `θ` anticommutes with the enhancement `μ`. -/
lemma theta_mul_alexMu :
    (theta : Module.End K (Fin 2 → K)) * alexMu.toLinearMap = -(alexMu.toLinearMap * theta) :=
  eq_neg_of_add_eq_zero_right alexMu_mul_theta_add

/-- The trace of every braid word operator of the Alexander R-matrix composed with `μ^{⊗(n+1)}`
vanishes: the operator commutes with the twisted sum of `ψ` over the tensor factors, which is odd
for the grading by `μ` and has the anticommutator `1` with `θ` on the first factor. -/
theorem trace_braidWordHom_alexR (q : Kˣ) (n : ℕ) (x : FreeGroup (Fin n)) :
    LinearMap.trace K (⨂[K]^(n + 1) (Fin 2 → K))
      ((QuantumGroup.braidWordHom (alexR q) (n + 1) x).toLinearMap ∘ₗ
        PiTensorProduct.map fun _ : Fin (n + 1) => (alexMu (K := K)).toLinearMap) = 0 := by
  have hB : Commute (alexR q).toLinearMap
      (TensorProduct.map (((q : K)⁻¹) • (alexMu (K := K)).toLinearMap)
        (((q : K)⁻¹) • (alexMu (K := K)).toLinearMap)) := by
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right]
    exact ((alexYB q).commute_map_μ.smul_right _).smul_right _
  exact trace_braidWordHom_comp_map (((q : K)⁻¹) • (alexMu (K := K)).toLinearMap) psi
    (alexR q) alexMu.toLinearMap theta hB (commute_alexR_psi q) psi_mul_alexMu
    (by rw [smul_mul_assoc, mul_smul_comm])
    psi_mul_theta_add
    (by rw [smul_mul_assoc, mul_smul_comm, ← smul_add, alexMu_mul_theta_add, smul_zero])
    n x

/-- An endomorphism `T` of the plane is a scalar as soon as the traces of `ψ T`, `θ T` and `μ T`
vanish: these are the two entries off the diagonal and the difference of the two on it. -/
theorem exists_eq_smul_one_of_trace (T : Module.End K (Fin 2 → K))
    (hψ : LinearMap.trace K (Fin 2 → K) (psi * T) = 0)
    (hθ : LinearMap.trace K (Fin 2 → K) (theta * T) = 0)
    (hμ : LinearMap.trace K (Fin 2 → K) (alexMu.toLinearMap * T) = 0) : ∃ c : K, T = c • 1 := by
  rw [LinearMap.trace_eq_matrix_trace K (bV K), LinearMap.toMatrix_mul] at hψ hθ hμ
  rw [psi, LinearMap.toMatrix_toLin] at hψ
  rw [theta, LinearMap.toMatrix_toLin] at hθ
  rw [toMatrix_alexMu] at hμ
  set M := LinearMap.toMatrix (bV K) (bV K) T with hM
  simp [psiMat, Matrix.trace, Matrix.mul_apply] at hψ
  simp [thetaMat, Matrix.trace, Matrix.mul_apply] at hθ
  simp [muMat, Matrix.trace, Matrix.mul_apply] at hμ
  refine ⟨M 0 0, (LinearMap.toMatrix (bV K) (bV K)).injective ?_⟩
  rw [map_smul, LinearMap.toMatrix_one, ← hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hψ, hθ]
  linear_combination -hμ

/-- For the Alexander R-matrix, over a field in which `2 ≠ 0`, the iterated partial trace of
every braid word operator, with `μ` on every string but the first, is a scalar on the plane. -/
theorem conj_iterated_eq_smul_one
    {P : (m : ℕ) → Module.End K (⨂[K]^(m + 1) (Fin 2 → K)) →ₗ[K]
      Module.End K (⨂[K]^1 (Fin 2 → K))}
    (h0 : P 0 = LinearMap.id) (hs : ∀ m, P (m + 1) = P m ∘ₗ TensorPower.partialTrace (m + 1))
    (h2 : (2 : K) ≠ 0) (q : Kˣ) (n : ℕ) (x : FreeGroup (Fin n)) :
    ∃ c : K, (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => Fin 2 → K) 0).conj
        (P n ((QuantumGroup.braidWordHom (alexR q) (n + 1) x).toLinearMap ∘ₗ
          PiTensorProduct.map fun j => if j = 0 then LinearMap.id else alexMu.toLinearMap)) =
      c • 1 := by
  have hXG : Commute (QuantumGroup.braidWordHom (alexR q) (n + 1) x).toLinearMap
      (PiTensorProduct.map fun _ : Fin (n + 1) => (alexMu (K := K)).toLinearMap) :=
    commute_braidWordHom_map (m := n + 1) (alexR q) _ (alexYB q).commute_map_μ x
  have hMG : Commute
      (PiTensorProduct.map fun j : Fin (n + 1) =>
        if j = 0 then LinearMap.id else (alexMu (K := K)).toLinearMap)
      (PiTensorProduct.map fun _ : Fin (n + 1) => (alexMu (K := K)).toLinearMap) := by
    show _ * _ = _ * _
    rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
    congr 1
    funext j
    split_ifs <;> rfl
  refine exists_eq_smul_one_of_trace _ ?_ ?_ ?_
  · rw [trace_mul_conj_iterated h0 hs]
    exact trace_oneSite_mul_eq_zero h2 n psi _ alexMu_mul_self psi_mul_alexMu _
      (hXG.mul_left hMG)
  · rw [trace_mul_conj_iterated h0 hs]
    exact trace_oneSite_mul_eq_zero h2 n theta _ alexMu_mul_self theta_mul_alexMu _
      (hXG.mul_left hMG)
  · rw [OpenStrand.trace_mul_conj_iterated h0 hs]
    exact trace_braidWordHom_alexR q n x

/-- The partial trace of `R² ∘ (id ⊗ μ)` for the Alexander R-matrix is `q² - 1`. -/
theorem partialTrace_alexR_sq (q : Kˣ) :
    LinearMap.partialTrace K (Fin 2 → K) (Fin 2 → K)
        ((alexR q).toLinearMap * (alexR q).toLinearMap *
          (alexMu (K := K)).toLinearMap.lTensor (Fin 2 → K)) =
      ((q : K) ^ 2 - 1) • 1 := by
  have hq := q.ne_zero
  rw [OpenStrand.partialTrace_eq_partialTraceRight]
  apply (LinearMap.toMatrix (bV K) (bV K)).injective
  ext i i'
  rw [YangBaxter.toMatrix_partialTraceRight (bV K) (bV K), LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul, toMatrix_alexR, toMatrix_lTensor_alexMu]
  fin_cases i <;> fin_cases i' <;>
    simp [alexMat, muMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> field_simp <;> ring

/-- The partial trace of `R⁻² ∘ (id ⊗ μ)` for the Alexander R-matrix is `1 - q²`. -/
theorem partialTrace_alexR_symm_sq (q : Kˣ) :
    LinearMap.partialTrace K (Fin 2 → K) (Fin 2 → K)
        ((alexR q).symm.toLinearMap * (alexR q).symm.toLinearMap *
          (alexMu (K := K)).toLinearMap.lTensor (Fin 2 → K)) =
      (1 - (q : K) ^ 2) • 1 := by
  have hq := q.ne_zero
  rw [OpenStrand.partialTrace_eq_partialTraceRight]
  apply (LinearMap.toMatrix (bV K) (bV K)).injective
  ext i i'
  rw [YangBaxter.toMatrix_partialTraceRight (bV K) (bV K), LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul, toMatrix_alexR_symm, toMatrix_lTensor_alexMu]
  fin_cases i <;> fin_cases i' <;>
    simp [alexInvMat, muMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply] <;> field_simp <;> ring

end Plane

end AlexanderOperator
