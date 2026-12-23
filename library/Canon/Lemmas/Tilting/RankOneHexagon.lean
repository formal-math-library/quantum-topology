/-
The hexagon identities for maps given by the formula of the R-matrix of rank one, and the
braiding of quantum `sl₂`.
-/
import Canon.Lemmas.Tilting.RankOneBraid
import Canon.Lemmas.Tilting.RankOneRMatrix
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# The hexagon identities in rank one, and the braiding of quantum `sl₂`

For three modules `U`, `V`, `W` of type 1 of a restricted quantum group of rank one on which the
divided powers of `E` are nilpotent, linear maps given on the tensors of weight vectors by the
formula of the R-matrix (`QuantumGroup.RestrictedUq.IsRankOneBraiding`), with a unit `s` whose
square is the parameter `q = ζ ^ d`, satisfy the two hexagon identities:

* `QuantumGroup.RestrictedUq.IsRankOneBraiding.hexagon_left`: the map of `U ⊗ V` and `W` is the
  map of `V` and `W` followed by the map of `U` and `W`;
* `QuantumGroup.RestrictedUq.IsRankOneBraiding.hexagon_right`: the map of `U` and `V ⊗ W` is the
  map of `U` and `V` followed by the map of `U` and `W`.

On the tensor of three weight vectors both sides are sums over pairs `(a, b)` of terms with
`F^(a) F^(b)` (resp. `E^(b) E^(a)`) on one factor; the terms agree by the coproduct of the
divided powers, the product `F^(a) F^(b) = [a + b choose a] F^(a + b)` and the identity
`c_a c_b [a + b choose a] q ^ (a b) = c_(a + b)` of the coefficients.

For the Cartan datum of type `A₁`, the braiding of the R-matrix along the one-letter word on
finite-dimensional modules of type 1 is such a map
(`QuantumGroup.RestrictedUq.isRankOneBraiding_braiding_typeA_one`), at every unit `s` of a
field, roots of unity included; hence it is natural (`braiding_typeA_one_naturality`), bijective
(`bijective_braiding_typeA_one`) and satisfies the hexagon identities
(`braiding_typeA_one_tensorRep_left`, `braiding_typeA_one_tensorRep_right`, in characteristic
zero).
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct Finset

section Coproduct

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The divided power `F_i^(t)` on the tensor of a vector `v` of weight `y` and a vector `w`:
`∑ₐ q_i ^ (a (t - a)) q_i ^ (-(t - a) y_i) F_i^(a) v ⊗ F_i^(t - a) w`. -/
theorem tensorRep_F_tmul_of_mem_weightSpace
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W)
    {y : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ y) (i : I) (t : ℕ) (w : W) :
    Hopf.tensorRep ρ σ (F (RootDatum.rootLattice C) k ζ i t) (v ⊗ₜ[k] w) =
      ∑ a ∈ range (t + 1),
        (((ζ ^ C.d i : kˣ) : k) ^ (a * (t - a)) *
          ((((ζ ^ C.d i) ^ y i)⁻¹ : kˣ) : k) ^ (t - a)) •
        (ρ (F (RootDatum.rootLattice C) k ζ i a) v ⊗ₜ[k]
          σ (F (RootDatum.rootLattice C) k ζ i (t - a)) w) := by
  rw [tensorRep_F_tmul]
  refine sum_congr rfl fun a _ => ?_
  rw [K_neg_root_pow_apply_of_mem_weightSpace hv, map_smul, ← TensorProduct.smul_tmul',
    smul_smul]

variable [Unique I]

/-- In rank one, the divided power `E^(t)` on the tensor of a vector `v` and a vector `w` of
weight `y`: `∑ₐ q ^ (-a (t - a)) q ^ (a (y + 2 (t - a))) E^(a) v ⊗ E^(t - a) w`. -/
theorem tensorRep_E_tmul_of_mem_weightSpace
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
    {y : I → ℤ} {w : W} (hw : w ∈ weightSpace σ y) (t : ℕ) (v : V) :
    Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) k ζ default t) (v ⊗ₜ[k] w) =
      ∑ a ∈ range (t + 1),
        ((((ζ ^ C.d default)⁻¹ : kˣ) : k) ^ (a * (t - a)) *
          (((ζ ^ C.d default) ^ (y default + 2 * ((t - a : ℕ) : ℤ)) : kˣ) : k) ^ a) •
        (ρ (E (RootDatum.rootLattice C) k ζ default a) v ⊗ₜ[k]
          σ (E (RootDatum.rootLattice C) k ζ default (t - a)) w) := by
  rw [tensorRep_E_tmul]
  refine sum_congr rfl fun a _ => ?_
  rw [K_root_pow_apply_of_mem_weightSpace (E_apply_mem_weightSpace hw (t - a)),
    TensorProduct.tmul_smul, smul_smul]

end Coproduct

section Hexagon

variable {I : Type*} [Unique I] {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  {ζ : kˣ}
variable {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {s : kˣ} {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

omit [Algebra ℚ k] in
/-- The powers of `s` in the second hexagon identity: with `q = s ^ 2`,
`q ^ (b a) s ^ ((x + 2 (a + b)) (y + z - 2 (a + b))) q ^ (a b) q ^ (-y b)` is
`s ^ ((x + 2 a) (y - 2 a)) s ^ ((x + 2 a + 2 b) (z - 2 b))`. -/
theorem val_zpow_hexagon_right (hs : s ^ 2 = ζ ^ C.d default) (x y z : ℤ) (a b : ℕ) :
    ((ζ ^ C.d default : kˣ) : k) ^ (b * a) *
        (((s ^ ((x + 2 * ((a + b : ℕ) : ℤ)) * (y + z - 2 * ((a + b : ℕ) : ℤ))) : kˣ) : k) *
          (((ζ ^ C.d default : kˣ) : k) ^ (a * b) *
            ((((ζ ^ C.d default) ^ y)⁻¹ : kˣ) : k) ^ b)) =
      ((s ^ ((x + 2 * (a : ℤ)) * (y - 2 * (a : ℤ))) : kˣ) : k) *
        ((s ^ ((x + 2 * (a : ℤ) + 2 * (b : ℤ)) * (z - 2 * (b : ℤ))) : kˣ) : k) := by
  rw [← hs]
  simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast
  ring

omit [Algebra ℚ k] in
/-- The powers of `s` in the first hexagon identity: with `q = s ^ 2`,
`q ^ (a b) s ^ ((x + y + 2 (a + b)) (z - 2 (a + b))) q ^ (-a b) q ^ (a (y + 2 b))` is
`s ^ ((y + 2 b) (z - 2 b)) s ^ ((x + 2 a) (z - 2 b - 2 a))`. -/
theorem val_zpow_hexagon_left (hs : s ^ 2 = ζ ^ C.d default) (x y z : ℤ) (a b : ℕ) :
    ((ζ ^ C.d default : kˣ) : k) ^ (a * b) *
        (((s ^ ((x + y + 2 * ((a + b : ℕ) : ℤ)) * (z - 2 * ((a + b : ℕ) : ℤ))) : kˣ) : k) *
          ((((ζ ^ C.d default)⁻¹ : kˣ) : k) ^ (a * b) *
            (((ζ ^ C.d default) ^ (y + 2 * (b : ℤ)) : kˣ) : k) ^ a)) =
      ((s ^ ((y + 2 * (b : ℤ)) * (z - 2 * (b : ℤ))) : kˣ) : k) *
        ((s ^ ((x + 2 * (a : ℤ)) * (z - 2 * (b : ℤ) - 2 * (a : ℤ))) : kˣ) : k) := by
  rw [← hs]
  simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add]
  congr 1
  push_cast
  ring

/-- **The second hexagon identity** for maps given by the formula of the R-matrix. -/
theorem IsRankOneBraiding.hexagon_right (hs : s ^ 2 = ζ ^ C.d default)
    {c₁ : U ⊗[k] V →ₗ[k] V ⊗[k] U} {c₂ : U ⊗[k] W →ₗ[k] W ⊗[k] U}
    {c : U ⊗[k] (V ⊗[k] W) →ₗ[k] (V ⊗[k] W) ⊗[k] U}
    (h₁ : IsRankOneBraiding s ρ σ c₁) (h₂ : IsRankOneBraiding s ρ τ c₂)
    (h : IsRankOneBraiding s ρ (Hopf.tensorRep σ τ) c)
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hτ : IsTypeOne τ)
    (hE : ∃ N : ℕ, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) = 0) :
    c = (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ c₂.lTensor V ∘ₗ
      (TensorProduct.assoc k V U W).toLinearMap ∘ₗ c₁.rTensor W ∘ₗ
      (TensorProduct.assoc k U V W).symm.toLinearMap := by
  obtain ⟨N, hN⟩ := hE
  have hN' : ∀ (u : U) t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) u = 0 :=
    fun u t ht => by rw [hN t ht, LinearMap.zero_apply]
  have key : c ∘ₗ (TensorProduct.assoc k U V W).toLinearMap =
      ((TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ c₂.lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ c₁.rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap) ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap := by
    refine hρ.ext_tmul_tmul hσ hτ fun x y z u hu v hv w hw => ?_
    have hc₂ : ∀ a, c₂ (ρ (E (RootDatum.rootLattice C) k ζ default a) u ⊗ₜ[k] w) = _ :=
      fun a => h₂ _ z _ w N (E_apply_mem_weightSpace hu a) hw (hN' _)
    have hF : ∀ t, Hopf.tensorRep σ τ (F (RootDatum.rootLattice C) k ζ default t)
        (v ⊗ₜ[k] w) = _ := fun t => tensorRep_F_tmul_of_mem_weightSpace τ hv default t w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
    rw [h₁ x y u v N hu hv (hN' u),
      h x (y + z) u (v ⊗ₜ[k] w) N hu (tmul_mem_weightSpace hv hw) (hN' u)]
    simp only [hF, TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, map_smul, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, hc₂, TensorProduct.assoc_symm_tmul, smul_sum, smul_smul,
      Pi.add_apply]
    refine Eq.trans ?_ (sum_range_sum_range_succ_eq _ N fun a b hab => ?_)
    · refine sum_congr rfl fun t _ => sum_congr rfl fun a ha => ?_
      obtain ⟨b, rfl⟩ : ∃ b, t = a + b := ⟨t - a, by have := mem_range.1 ha; omega⟩
      have h1 := quasiCoeff_mul_qFactorial_add (ζ ^ C.d default) b a
      rw [add_comm b a] at h1
      rw [Nat.add_sub_cancel_left,
        ← Module.End.mul_apply (ρ (E (RootDatum.rootLattice C) k ζ default b)), ← map_mul,
        E_mul_E, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, smul_smul,
        add_comm b a, ← h1]
      congr 1
      linear_combination (Sl2RMatrix.quasiCoeff (ζ ^ C.d default) b *
        qFactorial (ζ ^ C.d default) b * (Sl2RMatrix.quasiCoeff (ζ ^ C.d default) a *
        qFactorial (ζ ^ C.d default) a) * qBinomial (ζ ^ C.d default) (a + b) b) *
        val_zpow_hexagon_right hs (x default) (y default) (z default) a b
    · rw [← Module.End.mul_apply, ← map_mul, E_mul_E, map_smul, LinearMap.smul_apply,
        hN' u _ (by omega), smul_zero, TensorProduct.tmul_zero, smul_zero]
  refine LinearMap.ext fun t => ?_
  have ht := LinearMap.congr_fun key ((TensorProduct.assoc k U V W).symm t)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using ht

/-- **The first hexagon identity** for maps given by the formula of the R-matrix. -/
theorem IsRankOneBraiding.hexagon_left (hs : s ^ 2 = ζ ^ C.d default)
    {c₁ : U ⊗[k] W →ₗ[k] W ⊗[k] U} {c₂ : V ⊗[k] W →ₗ[k] W ⊗[k] V}
    {c : (U ⊗[k] V) ⊗[k] W →ₗ[k] W ⊗[k] (U ⊗[k] V)}
    (h₁ : IsRankOneBraiding s ρ τ c₁) (h₂ : IsRankOneBraiding s σ τ c₂)
    (h : IsRankOneBraiding s (Hopf.tensorRep ρ σ) τ c)
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hτ : IsTypeOne τ)
    (hEρ : ∃ N : ℕ, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) = 0)
    (hEσ : ∃ N : ℕ, ∀ t, N ≤ t → σ (E (RootDatum.rootLattice C) k ζ default t) = 0) :
    c = (TensorProduct.assoc k W U V).toLinearMap ∘ₗ c₁.rTensor V ∘ₗ
      (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ c₂.lTensor U ∘ₗ
      (TensorProduct.assoc k U V W).toLinearMap := by
  obtain ⟨N₁, hN₁⟩ := hEρ
  obtain ⟨N₂, hN₂⟩ := hEσ
  have hρ0 : ∀ (u : U) t, N₁ + N₂ ≤ t →
      ρ (E (RootDatum.rootLattice C) k ζ default t) u = 0 :=
    fun u t ht => by rw [hN₁ t (by omega), LinearMap.zero_apply]
  have hσ0 : ∀ (v : V) t, N₁ + N₂ ≤ t →
      σ (E (RootDatum.rootLattice C) k ζ default t) v = 0 :=
    fun v t ht => by rw [hN₂ t (by omega), LinearMap.zero_apply]
  refine hρ.ext_tmul_tmul hσ hτ fun x y z u hu v hv w hw => ?_
  have hc₁ : ∀ b, c₁ (u ⊗ₜ[k] τ (F (RootDatum.rootLattice C) k ζ default b) w) = _ :=
    fun b => h₁ x _ u _ (N₁ + N₂) hu (F_apply_mem_weightSpace hw b) (hρ0 u)
  have hEt : ∀ t, Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) k ζ default t)
      (u ⊗ₜ[k] v) = _ := fun t => tensorRep_E_tmul_of_mem_weightSpace ρ hv t u
  have h0 : ∀ t, N₁ + N₂ ≤ t →
      Hopf.tensorRep ρ σ (E (RootDatum.rootLattice C) k ζ default t) (u ⊗ₜ[k] v) = 0 := by
    intro t ht
    rw [hEt]
    refine sum_eq_zero fun a _ => ?_
    rcases le_or_gt N₁ a with ha | ha
    · rw [hN₁ a ha, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero]
    · rw [hN₂ (t - a) (by omega), LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul]
  rw [h₂ y z v w (N₁ + N₂) hv hw (hσ0 v),
    h (x + y) z (u ⊗ₜ[k] v) w (N₁ + N₂) (tmul_mem_weightSpace hu hv) hw h0]
  simp only [hEt, TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_sum, map_smul, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, hc₁, TensorProduct.assoc_tmul, smul_sum, smul_smul, Pi.add_apply]
  refine Eq.trans ?_ sum_comm
  refine Eq.trans ?_ (sum_range_sum_range_succ_eq _ _ fun a b hab => ?_)
  · refine sum_congr rfl fun t _ => sum_congr rfl fun a ha => ?_
    obtain ⟨b, rfl⟩ : ∃ b, t = a + b := ⟨t - a, by have := mem_range.1 ha; omega⟩
    rw [Nat.add_sub_cancel_left,
      ← Module.End.mul_apply (τ (F (RootDatum.rootLattice C) k ζ default a)), ← map_mul,
      F_mul_F, map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul', smul_smul,
      ← quasiCoeff_mul_qFactorial_add (ζ ^ C.d default) a b]
    congr 1
    linear_combination (Sl2RMatrix.quasiCoeff (ζ ^ C.d default) a *
      qFactorial (ζ ^ C.d default) a * (Sl2RMatrix.quasiCoeff (ζ ^ C.d default) b *
      qFactorial (ζ ^ C.d default) b) * qBinomial (ζ ^ C.d default) (a + b) a) *
      val_zpow_hexagon_left hs (x default) (y default) (z default) a b
  · rcases le_or_gt N₁ a with ha | ha
    · rw [hN₁ a ha, LinearMap.zero_apply, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        smul_zero]
    · rw [hN₂ b (by omega), LinearMap.zero_apply, TensorProduct.tmul_zero,
        TensorProduct.tmul_zero, smul_zero]

end Hexagon

section TypeAOne

variable {k : Type*} [Field k] (s : kˣ)
  {U V W U' V' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']
  {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k W}
  {ρ' : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k U'}
  {σ' : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V'}

/-- The braiding of the R-matrix of quantum `sl₂` on two finite-dimensional modules of type 1 is
given by the formula of the R-matrix, with the sum cut where the divided powers of `E` kill the
first vector. -/
theorem isRankOneBraiding_braiding_typeA_one [Module.Finite k U] [Module.Finite k V]
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) :
    IsRankOneBraiding s ρ σ (braiding (CartanDatum.typeA 1) s ρ σ [0]) := by
  intro x y u v N hu hv huN
  obtain ⟨N₀, hN₀⟩ := hρ.exists_forall_E_eq_zero
  obtain ⟨x, rfl⟩ : ∃ x' : ℤ, x = fun _ => x' :=
    ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ℤ, y = fun _ => y' :=
    ⟨y 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  rw [braiding_typeA_one_tmul s hρ hσ (N := N + N₀) (fun t ht => hN₀ t (by omega)) hu hv,
    sum_range_add, add_eq_left.2 (sum_eq_zero fun i _ => by
      rw [show ρ (E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
        (s ^ (CartanDatum.typeA 1).index) 0 (N + i)) u = 0 from huN (N + i) (by omega),
        TensorProduct.tmul_zero, smul_zero])]
  rfl

/-- The braiding of the R-matrix of quantum `sl₂` is natural in both modules, on
finite-dimensional modules of type 1 at every parameter. -/
theorem braiding_typeA_one_naturality [Module.Finite k U] [Module.Finite k V]
    [Module.Finite k U'] [Module.Finite k V'] (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (hρ' : IsTypeOne ρ') (hσ' : IsTypeOne σ') {f : U →ₗ[k] U'} {g : V →ₗ[k] V'}
    (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    braiding (CartanDatum.typeA 1) s ρ' σ' [0] ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ braiding (CartanDatum.typeA 1) s ρ σ [0] :=
  (isRankOneBraiding_braiding_typeA_one s hρ hσ).natural
    (isRankOneBraiding_braiding_typeA_one s hρ' hσ') hρ hσ hρ.exists_forall_E_eq_zero hf hg

/-- The braiding of the R-matrix of quantum `sl₂` is bijective, on finite-dimensional modules of
type 1 at every parameter. -/
theorem bijective_braiding_typeA_one [Module.Finite k U] [Module.Finite k V]
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) :
    Function.Bijective (braiding (CartanDatum.typeA 1) s ρ σ [0]) :=
  (isRankOneBraiding_braiding_typeA_one s hρ hσ).bijective hρ hσ

/-- The parameter `q = s ^ 2` of type `A₁`, as a square. -/
theorem sq_eq_parameter_typeA_one :
    s ^ 2 = (s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d default := by
  change s ^ 2 = (s ^ (CartanDatum.typeA 1).index) ^ (CartanDatum.typeA 1).d 0
  rw [parameter_typeA_one]
  exact (zpow_ofNat s 2).symm

variable [Algebra ℚ k]

/-- **The first hexagon identity** for the braiding of the R-matrix of quantum `sl₂`, on
finite-dimensional modules of type 1 at every parameter: the braiding of `U ⊗ V` with `W` is
the braiding of `V` with `W` followed by the braiding of `U` with `W`. -/
theorem braiding_typeA_one_tensorRep_left [Module.Finite k U] [Module.Finite k V]
    [Module.Finite k W] (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hτ : IsTypeOne τ) :
    braiding (CartanDatum.typeA 1) s (Hopf.tensorRep ρ σ) τ [0] =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (braiding (CartanDatum.typeA 1) s ρ τ [0]).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (braiding (CartanDatum.typeA 1) s σ τ [0]).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap :=
  IsRankOneBraiding.hexagon_left (sq_eq_parameter_typeA_one s)
    (isRankOneBraiding_braiding_typeA_one s hρ hτ) (isRankOneBraiding_braiding_typeA_one s hσ hτ)
    (isRankOneBraiding_braiding_typeA_one s (isTypeOne_tensorRep hρ hσ) hτ) hρ hσ hτ
    hρ.exists_forall_E_eq_zero hσ.exists_forall_E_eq_zero

/-- **The second hexagon identity** for the braiding of the R-matrix of quantum `sl₂`, on
finite-dimensional modules of type 1 at every parameter: the braiding of `U` with `V ⊗ W` is
the braiding of `U` with `V` followed by the braiding of `U` with `W`. -/
theorem braiding_typeA_one_tensorRep_right [Module.Finite k U] [Module.Finite k V]
    [Module.Finite k W] (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hτ : IsTypeOne τ) :
    braiding (CartanDatum.typeA 1) s ρ (Hopf.tensorRep σ τ) [0] =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (braiding (CartanDatum.typeA 1) s ρ τ [0]).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (braiding (CartanDatum.typeA 1) s ρ σ [0]).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap :=
  IsRankOneBraiding.hexagon_right (sq_eq_parameter_typeA_one s)
    (isRankOneBraiding_braiding_typeA_one s hρ hσ) (isRankOneBraiding_braiding_typeA_one s hρ hτ)
    (isRankOneBraiding_braiding_typeA_one s hρ (isTypeOne_tensorRep hσ hτ)) hρ hσ hτ
    hρ.exists_forall_E_eq_zero

end TypeAOne

end QuantumGroup.RestrictedUq
