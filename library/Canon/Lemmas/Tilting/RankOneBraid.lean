/-
Linear maps given on tensors of weight vectors by the formula of the R-matrix of rank one:
naturality and bijectivity.
-/
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Lemmas.Tilting.Representation
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.DividedIntertwine

/-!
# Maps given by the formula of the R-matrix in rank one

For two modules `V`, `W` of a restricted quantum group of rank one at `ζ`, with `q = ζ ^ d`, and
a unit `s`, a linear map `c : V ⊗ W → W ⊗ V` satisfies
`QuantumGroup.RestrictedUq.IsRankOneBraiding s ρ σ c` when on the tensor of a vector `v` of
weight `x` and a vector `w` of weight `y` it is

`v ⊗ w ↦ ∑ₜ κₜ [t]! s ^ ((x + 2 t) (y - 2 t)) F^(t) w ⊗ E^(t) v`,

with `κₜ = q ^ (t (t + 1) / 2) (1 - q⁻²) ^ t` (`QuantumGroup.Sl2RMatrix.quasiCoeff`).  The
braiding of the R-matrix of quantum `sl₂` is such a map; the properties are proved here from the
formula alone.

* `QuantumGroup.RestrictedUq.IsRankOneBraiding.natural`: such maps commute with the tensor
  products of homomorphisms of modules.
* `QuantumGroup.RestrictedUq.IsRankOneBraiding.bijective`: on finite-dimensional modules of
  type 1 such a map is bijective; the value on `v ⊗ w` is a unit multiple of `w ⊗ v` plus
  tensors whose second factor is killed by fewer divided powers of `E`.
* `QuantumGroup.RestrictedUq.quasiCoeff_mul_qFactorial_add`: the coefficients `cₜ = κₜ [t]!`
  satisfy `c_a c_b [a + b choose a] q ^ (a b) = c_(a + b)`.
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct Finset

/-- The coefficients `cₜ = κₜ [t]!` of the R-matrix of quantum `sl₂` satisfy
`c_a c_b [a + b choose a] q ^ (a b) = c_(a + b)`. -/
theorem quasiCoeff_mul_qFactorial_add {k : Type*} [CommRing k] (q : kˣ) (a b : ℕ) :
    Sl2RMatrix.quasiCoeff q a * qFactorial q a * (Sl2RMatrix.quasiCoeff q b * qFactorial q b) *
        qBinomial q (a + b) a * (q : k) ^ (a * b) =
      Sl2RMatrix.quasiCoeff q (a + b) * qFactorial q (a + b) := by
  have hexp : (a + b) * (a + b + 1) / 2 = a * (a + 1) / 2 + b * (b + 1) / 2 + a * b := by
    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self a).two_dvd
    obtain ⟨n, hn⟩ := (Nat.even_mul_succ_self b).two_dvd
    have e : (a + b) * (a + b + 1) = 2 * (m + n + a * b) := by
      calc (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by ring
        _ = 2 * (m + n + a * b) := by rw [hm, hn]; ring
    rw [e, hm, hn, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos]
  have hfac := qBinomial_mul_qFactorial q (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hfac
  rw [Sl2RMatrix.quasiCoeff_eq, Sl2RMatrix.quasiCoeff_eq, Sl2RMatrix.quasiCoeff_eq, hexp,
    pow_add, pow_add, pow_add, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val q (a * b),
    ← hfac]
  ring

/-- A double sum over the pairs `(a, b)` with `a + b < N`, written along the antidiagonals, is
the sum over the square when the terms with `a + b ≥ N` vanish. -/
theorem sum_range_sum_range_succ_eq {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) (N : ℕ)
    (h : ∀ a b, N ≤ a + b → G a b = 0) :
    ∑ t ∈ range N, ∑ a ∈ range (t + 1), G a (t - a) = ∑ a ∈ range N, ∑ b ∈ range N, G a b := by
  have h1 : ∀ t ∈ range N, ∑ a ∈ range (t + 1), G a (t - a) =
      ∑ p ∈ (range N ×ˢ range N) with p.1 + p.2 < N, if p.1 + p.2 = t then G p.1 p.2 else 0 := by
    intro t ht
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ G t, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    have := mem_range.1 ht
    simp only [mem_antidiagonal, mem_filter, mem_product, mem_range]
    omega
  have h2 : ∑ p ∈ range N ×ˢ range N, G p.1 p.2 =
      ∑ p ∈ (range N ×ˢ range N) with p.1 + p.2 < N, G p.1 p.2 := by
    refine (sum_filter_of_ne fun p _ hp => ?_).symm
    by_contra hcon
    exact hp (h p.1 p.2 (not_lt.1 hcon))
  have h3 : ∑ a ∈ range N, ∑ b ∈ range N, G a b = ∑ p ∈ range N ×ˢ range N, G p.1 p.2 :=
    (sum_product' _ _ _).symm
  rw [sum_congr rfl h1, sum_comm, h3, h2]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq, if_pos (mem_range.2 (mem_filter.1 hp).2)]

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {V W V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- In the tensor product of two modules of type 1, every submodule that contains the tensors
of weight vectors is everything. -/
theorem IsTypeOne.tmul_mem
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (S : Submodule k (V ⊗[k] W))
    (h : ∀ x y, ∀ v ∈ weightSpace ρ x, ∀ w ∈ weightSpace σ y, v ⊗ₜ[k] w ∈ S)
    (z : V ⊗[k] W) : z ∈ S := by
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul v w =>
    refine hρ.induction (p := fun v => v ⊗ₜ[k] w ∈ S)
      (by rw [TensorProduct.zero_tmul]; exact Submodule.zero_mem _)
      (fun a b ha hb => by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb)
      (fun x v hv => ?_) v
    exact hσ.induction (p := fun w => v ⊗ₜ[k] w ∈ S)
      (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb => by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb)
      (fun y w hw => h x y v hv w hw) w

variable [Unique I]

/-- A linear map `c : V ⊗ W → W ⊗ V`, for two modules `V` and `W` of the restricted quantum
group of rank one at `ζ`, is given by the formula of the R-matrix with the unit `s` when its
value on the tensor of a vector `v` of weight `x` and a vector `w` of weight `y` is
`∑ₜ κₜ [t]! s ^ ((x + 2 t) (y - 2 t)) F^(t) w ⊗ E^(t) v`, the sum over `t < N` for every bound
`N` from which on the divided powers `E^(t)` kill `v`.  Here
`κₜ = q ^ (t (t + 1) / 2) (1 - q⁻²) ^ t` at `q = ζ ^ d`. -/
def IsRankOneBraiding (s : kˣ)
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W)
    (c : V ⊗[k] W →ₗ[k] W ⊗[k] V) : Prop :=
  ∀ (x y : I → ℤ) (v : V) (w : W) (N : ℕ), v ∈ weightSpace ρ x → w ∈ weightSpace σ y →
    (∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) v = 0) →
    c (v ⊗ₜ[k] w) = ∑ t ∈ range N,
      (Sl2RMatrix.quasiCoeff (ζ ^ C.d default) t * qFactorial (ζ ^ C.d default) t *
        ((s ^ ((x default + 2 * (t : ℤ)) * (y default - 2 * (t : ℤ))) : kˣ) : k)) •
      (σ (F (RootDatum.rootLattice C) k ζ default t) w ⊗ₜ[k]
        ρ (E (RootDatum.rootLattice C) k ζ default t) v)

variable {s : kˣ} {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}
  {ρ' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V'}
  {σ' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W'}
  {c : V ⊗[k] W →ₗ[k] W ⊗[k] V} {c' : V' ⊗[k] W' →ₗ[k] W' ⊗[k] V'}

/-- Maps given by the formula of the R-matrix are natural: they commute with the tensor
products of homomorphisms of modules. -/
theorem IsRankOneBraiding.natural (hc : IsRankOneBraiding s ρ σ c)
    (hc' : IsRankOneBraiding s ρ' σ' c') (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (hE : ∃ N : ℕ, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) = 0)
    {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    c' ∘ₗ TensorProduct.map f g = TensorProduct.map g f ∘ₗ c := by
  obtain ⟨N, hN⟩ := hE
  refine hρ.ext_tmul hσ fun x y v hv w hw => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    hc x y v w N hv hw (fun t ht => by rw [hN t ht, LinearMap.zero_apply]),
    hc' x y (f v) (g w) N (map_weightSpace_le hf x ⟨v, hv, rfl⟩)
      (map_weightSpace_le hg y ⟨w, hw, rfl⟩)
      (fun t ht => by rw [← hf.apply, hN t ht, LinearMap.zero_apply, map_zero]), map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, TensorProduct.map_tmul, hf.apply, hg.apply]

/-- The tensor of a vector `w` of weight `y` and a vector `v` of weight `x` that the divided
powers `E^(t)`, `t ≥ n`, kill lies in the image of a map given by the formula of the R-matrix:
the image of `v ⊗ w` is a unit multiple of `w ⊗ v` plus tensors of vectors killed earlier. -/
theorem IsRankOneBraiding.tmul_mem_range (hc : IsRankOneBraiding s ρ σ c) (n : ℕ) :
    ∀ (x y : I → ℤ) (v : V) (w : W), v ∈ weightSpace ρ x → w ∈ weightSpace σ y →
      (∀ t, n ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) v = 0) →
      w ⊗ₜ[k] v ∈ LinearMap.range c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y v w hv hw hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 := hn 0 le_rfl
      rw [E_zero, map_one, Module.End.one_apply] at h0
      rw [h0, TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := hc x y v w (m + 1) hv hw hn
      rw [sum_range_succ'] at h
      have hrest : ∑ t ∈ range m,
          (Sl2RMatrix.quasiCoeff (ζ ^ C.d default) (t + 1) *
              qFactorial (ζ ^ C.d default) (t + 1) *
            ((s ^ ((x default + 2 * ((t + 1 : ℕ) : ℤ)) * (y default - 2 * ((t + 1 : ℕ) : ℤ))) :
              kˣ) : k)) •
          (σ (F (RootDatum.rootLattice C) k ζ default (t + 1)) w ⊗ₜ[k]
            ρ (E (RootDatum.rootLattice C) k ζ default (t + 1)) v) ∈ LinearMap.range c := by
        refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
        refine ih (m - t) (by have := mem_range.1 ht; omega) _ _ _ _
          (E_apply_mem_weightSpace hv (t + 1)) (F_apply_mem_weightSpace hw (t + 1))
          fun r hr => ?_
        rw [← Module.End.mul_apply, ← map_mul, E_mul_E, map_smul, LinearMap.smul_apply,
          hn _ (by have := mem_range.1 ht; omega), smul_zero]
      have hmem : (Sl2RMatrix.quasiCoeff (ζ ^ C.d default) 0 * qFactorial (ζ ^ C.d default) 0 *
            ((s ^ ((x default + 2 * ((0 : ℕ) : ℤ)) * (y default - 2 * ((0 : ℕ) : ℤ))) : kˣ) :
              k)) •
          (σ (F (RootDatum.rootLattice C) k ζ default 0) w ⊗ₜ[k]
            ρ (E (RootDatum.rootLattice C) k ζ default 0) v) ∈ LinearMap.range c := by
        rw [eq_sub_of_add_eq' h.symm]
        exact Submodule.sub_mem _ ⟨_, rfl⟩ hrest
      rw [Sl2RMatrix.quasiCoeff, qFactorial_zero, one_mul, one_mul, F_zero, E_zero, map_one,
        map_one, Module.End.one_apply, Module.End.one_apply] at hmem
      exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 hmem

/-- A map given by the formula of the R-matrix is surjective, for two modules of type 1 on the
first of which the divided powers `E^(t)` vanish for large `t`. -/
theorem IsRankOneBraiding.surjective (hc : IsRankOneBraiding s ρ σ c) (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ)
    (hE : ∃ N : ℕ, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) = 0) :
    Function.Surjective c := by
  obtain ⟨N, hN⟩ := hE
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z _
  exact hσ.tmul_mem hρ (LinearMap.range c) (fun y x w hw v hv =>
    hc.tmul_mem_range N x y v w hv hw fun t ht => by rw [hN t ht, LinearMap.zero_apply]) z

/-- In rank one the divided powers `E^(t)` vanish on a finite-dimensional module of type 1 for
large `t`. -/
theorem IsTypeOne.exists_forall_E_eq_zero [Module.Finite k V] (hρ : IsTypeOne ρ) :
    ∃ N : ℕ, ∀ t, N ≤ t → ρ (E (RootDatum.rootLattice C) k ζ default t) = 0 := by
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero
  exact ⟨N, fun t ht => (hN t ht).1⟩

/-- A map given by the formula of the R-matrix is bijective, for two finite-dimensional modules
of type 1. -/
theorem IsRankOneBraiding.bijective [Module.Finite k V] [Module.Finite k W]
    (hc : IsRankOneBraiding s ρ σ c) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) :
    Function.Bijective c :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, mul_comm])).2
      (hc.surjective hρ hσ hρ.exists_forall_E_eq_zero),
    hc.surjective hρ hσ hρ.exists_forall_E_eq_zero⟩

end QuantumGroup.RestrictedUq
