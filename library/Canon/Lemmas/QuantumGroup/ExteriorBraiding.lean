/-
The braiding of quantum exterior powers is the alternating sum of the ladders.
-/
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.QuantumGroup.ExteriorWebs.CrossingAction
import Canon.Lemmas.QuantumGroup.ExteriorWebs.CrossingHighest
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.QuantumGroup.RestrictedBraiding

/-!
# The braiding of quantum exterior powers

The braiding of two quantum exterior powers of the natural module of `U_q(sl_n)` is the alternating
sum of the ladders between strands that carry letters, up to a sign and a power of the parameter.
Both maps commute with the lowering operators, and they agree where the first factor is the highest
wedge.

## Main results

* `QuantumGroup.RestrictedUq.braiding_tmul_of_singular`: the braiding at a singular vector.
* `QuantumGroup.exteriorPower.map_toWedge_braiding`: the braiding of two quantum exterior powers.
* `QuantumGroup.exteriorPower.map_toWedge_eq_crossing_braiding`: its inverse.
-/

open TensorProduct Module

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- **The braiding at a singular vector.**  At a parameter that is not a root of unity, the
braiding sends `u ⊗ v` to `q ^ (x, y) • v ⊗ u` for a vector `u` of weight `x` that the raising
operators kill and a vector `v` of weight `y`. -/
theorem braiding_tmul_of_singular (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I} (hw : C.IsLongestWord w) {x y : I → ℤ}
    {u : V} {v : W} (hu : u ∈ weightSpace ρ x) (hv : v ∈ weightSpace σ y)
    (hE : ∀ i, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) u = 0) :
    braiding C s ρ σ w (u ⊗ₜ v) = ((s ^ C.scaledWeightForm y x : kˣ) : k) • v ⊗ₜ[k] u := by
  classical
  have hζ := val_qRoot_sub_val_inv_ne_zero hq
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  have h := (toMatrixAlgEquiv_endTensorEndAlgHom b c (rMatrix C s ρ σ w)).trans
    (braiding_uqMatrix hq hζ hρ hσ w).symm
  have hs : IsSingular C s (uqMatrix hζ ρ b) (b.equivFun u) := fun i => by
    refine (toMatrixAlgEquiv_mulVec_equivFun b (ρ (ofUq (RootDatum.rootLattice C) k
      (s ^ C.index) hζ (Uq.E k _ _ i))) u).trans ?_
    rw [ofUq_E, hE, map_zero]
  have h1 := braiding_mulVec_of_isSingular hq (iSup_weightVectors_uqMatrix (hζ := hζ) (b := c) hσ)
    (iSup_weightVectors_uqMatrix (hζ := hζ) (b := b) hρ) hw
    (mem_weightVectors.1 (equivFun_mem_weightVectors hv))
    (mem_weightVectors.1 (equivFun_mem_weightVectors hu)) hs
  have h2 : endTensorEndAlgHom (R := k) (S := k) (A := k) (rMatrix C s ρ σ w) (u ⊗ₜ[k] v) =
      ((s ^ C.scaledWeightForm y x : kˣ) : k) • u ⊗ₜ[k] v := by
    refine (b.tensorProduct c).equivFun.injective ?_
    have h3 : (b.tensorProduct c).equivFun (u ⊗ₜ[k] v) =
        fun p => b.equivFun u p.1 * c.equivFun v p.2 := by
      funext ⟨i, j⟩
      exact (Basis.tensorProduct_repr_tmul_apply b c u v i j).trans (mul_comm _ _)
    rw [← toMatrixAlgEquiv_mulVec_equivFun, h, map_smul, h3]
    refine (Matrix.submatrix_mulVec_equiv (QuantumGroup.braiding C s (uqMatrix hζ σ c)
      (uqMatrix hζ ρ b) w) _ id (Equiv.prodComm _ _)).trans ?_
    refine Eq.trans (congrArg (Matrix.mulVec _) (funext fun p => ?_)) h1
    exact mul_comm _ _
  rw [braiding, LinearMap.comp_apply, h2, map_smul]
  rfl

end RestrictedUq

namespace exteriorPower

variable {K : Type} [Field K] {n : ℕ}

/-- A set of letters that does not contain all smaller letters with a letter comes from a set with
a smaller sum by a lowering operator. -/
theorem exists_move_eq {k : ℕ} {A : Subsets n k} (hA : ¬∀ x ∈ A.1, ∀ y, y < x → y ∈ A.1) :
    ∃ (i : Fin (n - 1)) (T : Subsets n k), lower i ∈ T.1 ∧ upper i ∉ T.1 ∧
      ∑ x ∈ T.1, (x : ℕ) < ∑ x ∈ A.1, (x : ℕ) ∧
      move (K := K) k (upper i) (lower i) (Finsupp.single T 1) = Finsupp.single A 1 := by
  push Not at hA
  obtain ⟨x, hx, y, hyx, hy⟩ := hA
  have hne : {z ∈ A.1 | y < z}.Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, hyx⟩⟩
  obtain ⟨hz, hyz⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  have hmin : ∀ u ∈ A.1, y < u → Finset.min' _ hne ≤ u := fun u hu hyu =>
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hu, hyu⟩)
  generalize Finset.min' _ hne = z at hz hyz hmin
  have hz0 : (z : ℕ) ≠ 0 := fun h => by
    have := Fin.lt_def.1 hyz
    omega
  let i : Fin (n - 1) := ⟨z - 1, by have := z.isLt; omega⟩
  have hu : upper i = z := Fin.ext (show (z : ℕ) - 1 + 1 = z by omega)
  have hl : lower i ∉ A.1 := fun h => by
    have hlt : ((lower i : Fin n) : ℕ) = z - 1 := rfl
    rcases eq_or_ne (lower i) y with he | he
    · exact hy (he ▸ h)
    · have h1 : y < lower i := by
        have h2 := Fin.lt_def.1 hyz
        have h3 : ((lower i : Fin n) : ℕ) ≠ y := fun h => he (Fin.ext h)
        exact Fin.lt_def.2 (by omega)
      have := Fin.le_def.1 (hmin _ h h1)
      omega
  have hne' := lower_ne_upper i
  obtain ⟨T, hT, -⟩ := moved_of (K := K) k (x := lower i) (y := upper i) (S := A) ⟨hu ▸ hz, hl⟩
  refine ⟨i, T, by simp [hT], by simp [hT, hne'.symm], ?_, ?_⟩
  · rw [hT, Finset.sum_insert (by simp [hl]), ← Finset.add_sum_erase _ _ (hu ▸ hz : upper i ∈ A.1)]
    have : ((lower i : Fin n) : ℕ) < upper i := Nat.lt_succ_self _
    omega
  · obtain ⟨A', hA', e⟩ := moved_of (K := K) k (x := upper i) (y := lower i) (S := T)
      (by simp [hT, hne'.symm])
    rw [move_single, one_smul, e]
    congr 1
    refine Subtype.ext ?_
    rw [hA', hT, Finset.erase_insert (by simp [hl]), Finset.insert_erase (hu ▸ hz)]

/-- Two maps on a tensor product of two exterior powers that change in the same way under the
lowering operators are equal as soon as they agree where the first factor is the highest wedge. -/
theorem tensor_ext {k l : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    {f g : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K) →ₗ[K] M} (c : K)
    (T : Fin (n - 1) → M →ₗ[K] M)
    (hf : ∀ i (A : Subsets n k), lower i ∈ A.1 → upper i ∉ A.1 → ∀ y,
      f (move k (upper i) (lower i) (Finsupp.single A 1) ⊗ₜ y +
        c • Finsupp.single A 1 ⊗ₜ move l (upper i) (lower i) y) = T i (f (Finsupp.single A 1 ⊗ₜ y)))
    (hg : ∀ i (A : Subsets n k), lower i ∈ A.1 → upper i ∉ A.1 → ∀ y,
      g (move k (upper i) (lower i) (Finsupp.single A 1) ⊗ₜ y +
        c • Finsupp.single A 1 ⊗ₜ move l (upper i) (lower i) y) = T i (g (Finsupp.single A 1 ⊗ₜ y)))
    (h : ∀ A : Subsets n k, (∀ x ∈ A.1, ∀ y, y < x → y ∈ A.1) → ∀ B : Subsets n l,
      f (Finsupp.single A 1 ⊗ₜ Finsupp.single B 1) =
        g (Finsupp.single A 1 ⊗ₜ Finsupp.single B 1)) : f = g := by
  suffices hA : ∀ (m : ℕ) (A : Subsets n k), ∑ x ∈ A.1, (x : ℕ) = m → ∀ y,
      f (Finsupp.single A 1 ⊗ₜ y) = g (Finsupp.single A 1 ⊗ₜ y) from
    TensorProduct.curry_injective (Finsupp.lhom_ext' fun A => LinearMap.ext_ring
      (LinearMap.ext fun y => hA _ A rfl y))
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rintro A rfl y
    by_cases hA : ∀ x ∈ A.1, ∀ y, y < x → y ∈ A.1
    · exact LinearMap.congr_fun (f := (TensorProduct.curry f) (Finsupp.single A 1))
        (g := (TensorProduct.curry g) (Finsupp.single A 1))
        (Finsupp.lhom_ext' fun B => LinearMap.ext_ring (h A hA B)) y
    obtain ⟨i, T', hl, hu, hlt, hm⟩ := exists_move_eq (K := K) hA
    have hT := ih _ hlt T' rfl
    have h1 := hf i T' hl hu y
    rw [map_add, map_smul, hm, hT, hT, ← hg i T' hl hu y, map_add, map_smul, hm] at h1
    exact add_right_cancel h1

/-- A lowering operator on a tensor product of two exterior powers. -/
theorem map_toWedge_lowering {k l : ℕ} (v : Kˣ) {i : Fin (n - 1)} {A : Subsets n k}
    (hl : lower i ∈ A.1) (hu : upper i ∉ A.1) (y : Subsets n l →₀ K) :
    TensorProduct.map (toWedge k) (toWedge l)
        (move k (upper i) (lower i) (Finsupp.single A 1) ⊗ₜ y +
          ((v⁻¹ : Kˣ) : K) • Finsupp.single A 1 ⊗ₜ move l (upper i) (lower i) y) =
      ExteriorWebs.lowering v (lower i) (upper i)
        (TensorProduct.map (toWedge k) (toWedge l) (Finsupp.single A 1 ⊗ₜ y)) := by
  rw [map_add, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    ExteriorWebs.lowering_tmul, toWedge_move, toWedge_move, toWedge_single,
    show (Finsupp.single A.1 (1 : K)) = ExteriorWebs.bas A.1 from rfl, ExteriorWebs.torus_bas,
    ExteriorWebs.torusWeight, if_pos hl, if_neg hu, zero_sub, zpow_neg_one,
    TensorProduct.smul_tmul']

/-- **Positive and negative crossings are inverse to each other.** -/
theorem crossing_neg_one_crossing {k l : ℕ} (v : Kˣ)
    (z : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K)) :
    ExteriorWebs.crossing v (-1) l k (ExteriorWebs.crossing v 1 k l
        (TensorProduct.map (toWedge k) (toWedge l) z)) =
      TensorProduct.map (toWedge k) (toWedge l) z := by
  let f := ExteriorWebs.crossing v (-1) l k ∘ₗ ExteriorWebs.crossing v 1 k l ∘ₗ
    TensorProduct.map (toWedge (K := K) (n := n) k) (toWedge l)
  suffices h : f = TensorProduct.map (toWedge k) (toWedge l) from LinearMap.congr_fun h z
  refine tensor_ext (M := (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K)) ((v⁻¹ : Kˣ) : K)
    (fun i => ExteriorWebs.lowering v (lower i) (upper i)) ?_ ?_ ?_
  · intro i A hl hu y
    simp only [f, LinearMap.comp_apply]
    rw [map_toWedge_lowering v hl hu, ExteriorWebs.crossing_lowering v (lower_covBy_upper i),
      ExteriorWebs.crossing_lowering v (lower_covBy_upper i)]
  · exact fun i A hl hu y => map_toWedge_lowering v hl hu y
  · intro A hA B
    have h1 := ExteriorWebs.crossing_initial v hA B.1
    have h2 := ExteriorWebs.crossing_neg_initial v B.1 hA
    rw [A.2, B.2] at h1 h2
    simp only [f, LinearMap.comp_apply, TensorProduct.map_tmul, toWedge_single]
    refine (congrArg _ h1).trans ?_
    rw [map_smul, h2, smul_smul, Finset.inter_comm, mul_comm l k, mul_mul_mul_comm, ← mul_pow,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero]
    simp [ExteriorWebs.bas]

/-- The representation `ρ` of the restricted quantum group of `sl_n` is the quantum exterior power
in degree `k`: the `E_i` and `F_i` replace letters by their neighbours with coefficient `1`, and the
wedges are weight vectors. -/
structure IsRestricted {ζ : Kˣ} (k : ℕ)
    (ρ : RestrictedUq (RootDatum.rootLattice (glCartan n)) K ζ →ₐ[K]
      Module.End K (Subsets n k →₀ K)) : Prop where
  E_one : ∀ i, ρ (RestrictedUq.E _ K ζ i 1) = move k (lower i) (upper i)
  F_one : ∀ i, ρ (RestrictedUq.F _ K ζ i 1) = move k (upper i) (lower i)
  single_mem_weightSpace : ∀ S, Finsupp.single S 1 ∈
    RestrictedUq.weightSpace ρ fun i => torusExponent i S.1

namespace IsRestricted

variable {ζ : Kˣ} {k l : ℕ} {ρ : RestrictedUq (RootDatum.rootLattice (glCartan n)) K ζ →ₐ[K]
      Module.End K (Subsets n k →₀ K)}
  {σ : RestrictedUq (RootDatum.rootLattice (glCartan n)) K ζ →ₐ[K]
      Module.End K (Subsets n l →₀ K)}

/-- A quantum exterior power is of type 1. -/
theorem isTypeOne (hρ : IsRestricted k ρ) : RestrictedUq.IsTypeOne ρ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ (hf trivial) (hg trivial)
  | single S c =>
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (hρ.single_mem_weightSpace S))

/-- The inverse of `K_i` on subsets. -/
theorem toWedge_K_neg (hρ : IsRestricted k ρ) (i : Fin (n - 1)) (x : Subsets n k →₀ K) :
    toWedge k (ρ (RestrictedUq.K _ K ζ (-(RootDatum.rootLattice (glCartan n)).root i)) x) =
      ExteriorWebs.torus ζ (upper i) (lower i) (toWedge k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single S c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul,
      RestrictedUq.K_neg_root_apply_of_mem_weightSpace (hρ.single_mem_weightSpace S), map_smul,
      toWedge_single, show (Finsupp.single S.1 (1 : K)) = ExteriorWebs.bas S.1 from rfl,
      ExteriorWebs.torus_bas, ExteriorWebs.torusWeight, show (glCartan n).d i = 1 from rfl,
      pow_one, ← zpow_neg, torusExponent, neg_sub]

variable [Algebra ℚ K]

/-- The lowering operators on a tensor product of quantum exterior powers. -/
theorem toWedge_tensorRep_F (hρ : IsRestricted k ρ) (hσ : IsRestricted l σ) (i : Fin (n - 1))
    (z : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K)) :
    TensorProduct.map (toWedge k) (toWedge l)
        (Hopf.tensorRep ρ σ (RestrictedUq.F _ K ζ i 1) z) =
      ExteriorWebs.lowering ζ (lower i) (upper i)
        (TensorProduct.map (toWedge k) (toWedge l) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    rw [RestrictedUq.tensorRep_F_one_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, ExteriorWebs.lowering_tmul, hρ.toWedge_K_neg, hρ.F_one, hσ.F_one,
      toWedge_move, toWedge_move]

end IsRestricted

section Braiding

variable [Algebra ℚ K] {s : Kˣ} {k l : ℕ}
  {ρ : RestrictedUq (RootDatum.rootLattice (glCartan n)) K (s ^ (glCartan n).index) →ₐ[K]
      Module.End K (Subsets n k →₀ K)}
  {σ : RestrictedUq (RootDatum.rootLattice (glCartan n)) K (s ^ (glCartan n).index) →ₐ[K]
      Module.End K (Subsets n l →₀ K)}

/-- The form on the weights of two wedges. -/
theorem scaledWeightForm_torusExponent (hn : 0 < n) (S : Subsets n k) (T : Subsets n l) :
    (glCartan n).scaledWeightForm (fun i => torusExponent i S.1) (fun i => torusExponent i T.1) =
      n * ((S.1 ∩ T.1).card : ℤ) - k * l := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := CartanDatum.scaledWeightForm_typeAWeight (n := n) (fun j => if j ∈ S.1 then 1 else 0)
    (fun j => if j ∈ T.1 then 1 else 0)
  have e (U : Finset (Fin (n + 1))) : ∑ j, (if j ∈ U then (1 : ℤ) else 0) = U.card := by simp
  have e' : ∑ j, (if j ∈ S.1 then (1 : ℤ) else 0) * (if j ∈ T.1 then 1 else 0) =
      (S.1 ∩ T.1).card := by
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : j ∈ S.1 <;> by_cases h2 : j ∈ T.1 <;> simp [h1, h2]
  rw [e, e, e', S.2, T.2] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · push_cast
    rfl

/-- **The braiding of two quantum exterior powers is the crossing.**  At a parameter that is not a
root of unity, the braiding of the exterior powers in degrees `k` and `l` is the alternating sum of
the ladders between strands of these thicknesses, times `(-1) ^ (k l) s ^ (-k l)`. -/
theorem map_toWedge_braiding (hn : 0 < n)
    (hq : ∀ m : ℕ, m ≠ 0 → (s ^ (glCartan n).index) ^ m ≠ 1) (hρ : IsRestricted k ρ)
    (hσ : IsRestricted l σ) {w : List (Fin (n - 1))} (hw : (glCartan n).IsLongestWord w)
    (z : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K)) :
    TensorProduct.map (toWedge l) (toWedge k) (RestrictedUq.braiding (glCartan n) s ρ σ w z) =
      ((-1 : K) ^ (k * l) * ((s ^ (-(k * l : ℤ)) : Kˣ) : K)) •
        ExteriorWebs.crossing (s ^ (glCartan n).index) 1 k l
          (TensorProduct.map (toWedge k) (toWedge l) z) := by
  classical
  let f : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K) →ₗ[K] _ :=
    TensorProduct.map (toWedge l) (toWedge k) ∘ₗ RestrictedUq.braiding (glCartan n) s ρ σ w
  let g : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K) →ₗ[K] _ :=
    ((-1 : K) ^ (k * l) * ((s ^ (-(k * l : ℤ)) : Kˣ) : K)) •
      ExteriorWebs.crossing (s ^ (glCartan n).index) 1 k l ∘ₗ
        TensorProduct.map (toWedge k) (toWedge l)
  have hhom := RestrictedUq.isRepHom_braiding_of_field hq hρ.isTypeOne hσ.isTypeOne
    (Finsupp.basisSingleOne) (Finsupp.basisSingleOne) hw
  suffices h : f = g from LinearMap.congr_fun h z
  refine tensor_ext (M := (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K))
    (((s ^ (glCartan n).index)⁻¹ : Kˣ) : K)
    (fun i => ExteriorWebs.lowering (s ^ (glCartan n).index) (lower i) (upper i)) ?_ ?_ ?_
  · intro i A hl hu y
    have hF : Hopf.tensorRep ρ σ (RestrictedUq.F _ K _ i 1) (Finsupp.single A 1 ⊗ₜ y) =
        move k (upper i) (lower i) (Finsupp.single A 1) ⊗ₜ y +
          (((s ^ (glCartan n).index)⁻¹ : Kˣ) : K) •
            Finsupp.single A 1 ⊗ₜ[K] move l (upper i) (lower i) y := by
      rw [RestrictedUq.tensorRep_F_one_tmul, hρ.F_one, hσ.F_one,
        RestrictedUq.K_neg_root_apply_of_mem_weightSpace (hρ.single_mem_weightSpace A),
        show (glCartan n).d i = 1 from rfl, pow_one, torusExponent, if_pos hl, if_neg hu, sub_zero,
        zpow_one, TensorProduct.smul_tmul']
    simp only [f, LinearMap.comp_apply]
    rw [← hF, ← hσ.toWedge_tensorRep_F hρ]
    exact congrArg _ (LinearMap.congr_fun (hhom _) _)
  · intro i A hl hu y
    simp only [g, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    rw [map_toWedge_lowering _ hl hu, ExteriorWebs.crossing_lowering _ (lower_covBy_upper i)]
  · intro A hA B
    simp only [LinearMap.comp_apply, f, g, LinearMap.smul_apply, TensorProduct.map_tmul,
      toWedge_single]
    rw [RestrictedUq.braiding_tmul_of_singular hq hρ.isTypeOne hσ.isTypeOne hw
      (hρ.single_mem_weightSpace A) (hσ.single_mem_weightSpace B) fun i => ?_]
    · have hc := ExteriorWebs.crossing_initial (R := K) (s ^ (glCartan n).index) hA B.1
      rw [A.2, B.2] at hc
      refine Eq.trans ?_ (congrArg _ hc).symm
      rw [map_smul, TensorProduct.map_tmul, toWedge_single, toWedge_single, smul_smul,
        scaledWeightForm_torusExponent hn]
      have hi : (glCartan n).index = n := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        exact_mod_cast CartanDatum.index_typeA (n := n)
      have h1 : ((-1 : K) ^ (k * l)) * (-1) ^ (k * l) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      refine congrArg (· • _) ?_
      rw [mul_mul_mul_comm, h1, one_mul, hi, ← Units.val_mul, ← zpow_mul, ← zpow_add,
        neg_add_eq_sub, Finset.inter_comm, mul_comm (l : ℤ)]
    · rw [hρ.E_one, move_single, one_smul]
      refine moved_of_not k fun h => h.2 (hA _ h.1 _ (lower_covBy_upper i).lt)

/-- **The inverse of the braiding of two quantum exterior powers is the negative crossing**, times
`(-1) ^ (k l) s ^ (k l)`. -/
theorem map_toWedge_eq_crossing_braiding (hn : 0 < n)
    (hq : ∀ m : ℕ, m ≠ 0 → (s ^ (glCartan n).index) ^ m ≠ 1) (hρ : IsRestricted k ρ)
    (hσ : IsRestricted l σ) {w : List (Fin (n - 1))} (hw : (glCartan n).IsLongestWord w)
    (z : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K)) :
    TensorProduct.map (toWedge k) (toWedge l) z =
      ((-1 : K) ^ (k * l) * ((s ^ (k * l : ℤ) : Kˣ) : K)) •
        ExteriorWebs.crossing (s ^ (glCartan n).index) (-1) l k (TensorProduct.map (toWedge l)
          (toWedge k) (RestrictedUq.braiding (glCartan n) s ρ σ w z)) := by
  rw [map_toWedge_braiding hn hq hρ hσ hw, map_smul, crossing_neg_one_crossing, smul_smul,
    mul_mul_mul_comm, ← mul_pow, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero]
  simp

end Braiding

end exteriorPower

end QuantumGroup
