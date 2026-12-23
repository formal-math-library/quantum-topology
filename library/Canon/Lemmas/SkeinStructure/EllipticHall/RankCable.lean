/-
Iterated cablings in finitely many variables.
-/
import Canon.DAHA.TypeA.IteratedJones
import Canon.Lemmas.SkeinStructure.Deformation.RayElement
import Canon.Lemmas.SkeinStructure.EllipticHall.CableComparison
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Canon.Lemmas.SkeinStructure.Interface.IteratedJones

/-!
# Iterated cablings and Cherednik's maps

Let a projection `ι` to Laurent polynomials in `N = n + 1` variables carry `u_z`, `z.1 > 0`, to a
multiple of the ray element of `z`, the multiple being the twist `r^(z.1) (r v^n)^(z.2)` over
`r^(-d) - r^d`.  Then it carries the iterated cabling of a function of degree `d` to a monomial in
`r` and `r v^n`, which depends only on the vectors and on `d`, times the iterate of the maps
`f ↦ ĝ(f(X))⇓`.

## Main definitions

* `SkeinStructure.rankExponent d xs`: the exponents of the monomial.

## Main results

* `SkeinStructure.rankExponent_ofFn`: the exponents of a list given on `Fin l`.
* `SkeinStructure.rayMap_rank`: one cabling.
* `SkeinStructure.cabling_rank`: an iterated cabling.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra DAHA.TypeA Deformation

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {r v : Kˣ} {t : K}
  {ρ : nonnegative ((r ^ 2 : Kˣ) : K) t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
  {ι : MvPolynomial ℕ K →ₐ[K] Laurent K n}

/-- The exponents of `r` and `r v^n` by which an iterated cabling along `xs` of a function of
degree `d` differs from the iterate of Cherednik's maps. -/
def rankExponent (d : ℕ) : List (ℤ × ℤ) → ℤ × ℤ
  | [] => 0
  | x :: xs => rankExponent d xs +
      (((xs.map fun x : ℤ × ℤ => x.1.toNat).prod * d : ℕ) : ℤ) • (x.1 - 1, x.2)

/-- The rise of the degree plus the second exponent along a list given by a function on `Fin l`. -/
theorem rankExponent_ofFn (d : ℕ) {l : ℕ} (x : Fin l → Index) (hx : ∀ i, 0 ≤ (x i : ℤ × ℤ).1) :
    (((List.ofFn (α := Index) x).map fun y : Index => (y : ℤ × ℤ).1.toNat).prod * d : ℕ) - (d : ℤ) +
        (rankExponent d ((List.ofFn (α := Index) x).map Subtype.val)).2 =
      (d : ℤ) * ∏ i, (x i : ℤ × ℤ).1 - d +
        ∑ i, (d : ℤ) * (∏ j ∈ Finset.Ioi i, (x j : ℤ × ℤ).1) * (x i : ℤ × ℤ).2 := by
  have hD : ∀ {l : ℕ} (x : Fin l → Index), (∀ i, 0 ≤ (x i : ℤ × ℤ).1) →
      (((List.ofFn (α := Index) x).map fun y : Index => (y : ℤ × ℤ).1.toNat).prod : ℤ) =
        ∏ i, (x i : ℤ × ℤ).1 := by
    intro l x hx
    rw [List.map_ofFn, List.prod_ofFn, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => Int.toNat_of_nonneg (hx i)
  have he : ∀ {l : ℕ} (x : Fin l → Index), (∀ i, 0 ≤ (x i : ℤ × ℤ).1) →
      (rankExponent d ((List.ofFn (α := Index) x).map Subtype.val)).2 =
        ∑ i, (d : ℤ) * (∏ j ∈ Finset.Ioi i, (x j : ℤ × ℤ).1) * (x i : ℤ × ℤ).2 := by
    intro l
    induction l with
    | zero => intro x _; simp [rankExponent]
    | succ l ih =>
      intro x hx
      have h := hD (fun i => x i.succ) fun i => hx i.succ
      simp only [List.ofFn_succ, List.map_cons, rankExponent, List.map_map, Function.comp_def,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul, Nat.cast_mul, h,
        ih (fun i => x i.succ) fun i => hx i.succ, Fin.sum_univ_succ, Fin.prod_Ioi_zero,
        Fin.prod_Ioi_succ]
      ring
  rw [he x hx, Nat.cast_mul, hD x hx]
  ring

/-- A cabling along `(a, b)` of a function of degree `d` is `(r^(a-1) (r v^n)^b)^d` times the
image of the function under the automorphism of a word with that first column. -/
theorem rayMap_rank (hr : ∀ k : ℕ, 0 < k → (r : K) ^ (2 * k) ≠ 1)
    (hp : ∀ k : ℕ, 0 < k → ι (powerSum K k) = powerSumVars K n k)
    (hu : ∀ (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (f : MvPolynomial ℕ K),
      ι (ρ (nonnegativeU _ t z hz.le) f) =
        (((r ^ (z : ℤ × ℤ).1 * (r * v ^ n) ^ (z : ℤ × ℤ).2 : Kˣ) : K) /
          ((r : K) ^ (-(deg (z : ℤ × ℤ) : ℤ)) - (r : K) ^ deg (z : ℤ × ℤ))) •
        scaledRep n (r ^ 2) 1 v (rayElement n r v z) (ι f))
    (g : FreeGroup (Fin 2)) {x : Index} (hx : 0 < (x : ℤ × ℤ).1)
    (hg : (x : ℤ × ℤ) = ((modularImage g).1 0 0, (modularImage g).1 1 0))
    {φ : MvPolynomial ℕ K →ₐ[K] nonnegative ((r ^ 2 : Kˣ) : K) t}
    (hφ : IsRayMap (fun k => ((r ^ 2 : Kˣ) : K)⁻¹ ^ k - 1) x φ)
    {f : MvPolynomial ℕ K} {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d)
    (a : MvPolynomial ℕ K) :
    ι (ρ (φ f) a) =
      ((r ^ ((x : ℤ × ℤ).1 - 1) * (r * v ^ n) ^ (x : ℤ × ℤ).2 : Kˣ) : K) ^ d •
        scaledRep n (r ^ 2) 1 v (tauWord n r v g (scaledOfLaurent (ι f))) (ι a) := by
  set s : Kˣ := r ^ ((x : ℤ × ℤ).1 - 1) * (r * v ^ n) ^ (x : ℤ × ℤ).2 with hs
  let χ : Laurent K n →ₐ[K] Module.End K (Laurent K n) := (scaledRep n (r ^ 2) 1 v).comp
    ((tauWord n r v g : ScaledAlgebra n (r ^ 2) 1 v →ₐ[K] ScaledAlgebra n (r ^ 2) 1 v).comp
      scaledOfLaurent)
  have key : ∀ k, 0 < k → ∀ b, χ (ι (powerSum K k)) (ι b) =
      ((s⁻¹ : Kˣ) : K) ^ k • ι (ρ.comp φ (powerSum K k) b) := by
    intro k hk b
    have hk' : 0 < ((scale x k hk : Index) : ℤ × ℤ).1 := mul_pos (by exact_mod_cast hk) hx
    have hφk : φ (powerSum K k) = (((r ^ 2 : Kˣ) : K)⁻¹ ^ k - 1) •
        nonnegativeU _ t (scale x k hk) hk'.le := rayMap_powerSum
          (fun j hj => by rw [Units.val_pow_eq_pow_val, ← pow_mul]; exact hr j hj) hφ hk hk'.le
    have hd : deg ((scale x k hk : Index) : ℤ × ℤ) = k := by
      show deg ((k : ℤ) • (x : ℤ × ℤ)) = k
      rw [deg_zsmul (hg ▸ deg_column g), Int.natAbs_natCast]
    have hR : rayElement n r v ((scale x k hk : Index) : ℤ × ℤ) =
        tauWord n r v g (scaledOfLaurent (powerSumVars K n k)) := by
      refine rayElement_eq g (by exact_mod_cast hk.ne') ?_
      rw [← hg]
      rfl
    have e1 : ((scale x k hk : Index) : ℤ × ℤ).1 = k * (x : ℤ × ℤ).1 := rfl
    have e2 : ((scale x k hk : Index) : ℤ × ℤ).2 = k * (x : ℤ × ℤ).2 := rfl
    rw [show ρ.comp φ (powerSum K k) = ρ (φ (powerSum K k)) from rfl, hφk, map_smul,
      LinearMap.smul_apply, map_smul, hu _ hk', hd, hR, e1, e2, smul_smul, smul_smul, hp k hk]
    have hr0 : (r : K) ^ k ≠ 0 := pow_ne_zero _ r.ne_zero
    have hsc : (((r ^ 2 : Kˣ) : K)⁻¹ ^ k - 1) *
        (((r ^ ((k : ℤ) * (x : ℤ × ℤ).1) * (r * v ^ n) ^ ((k : ℤ) * (x : ℤ × ℤ).2) : Kˣ) : K) /
          ((r : K) ^ (-(k : ℤ)) - (r : K) ^ k)) = (s : K) ^ k := by
      have e : ((s ^ k : Kˣ) : K) * (r : K) ^ k =
          ((r ^ ((k : ℤ) * (x : ℤ × ℤ).1) * (r * v ^ n) ^ ((k : ℤ) * (x : ℤ × ℤ).2) : Kˣ) : K) := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, hs, mul_pow, ← zpow_natCast,
          ← zpow_natCast (((r * v ^ n) ^ (x : ℤ × ℤ).2)), ← zpow_mul, ← zpow_mul, mul_right_comm,
          ← zpow_natCast r, ← zpow_add]
        congr 3 <;> ring
      rw [← e, Units.val_pow_eq_pow_val, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, inv_pow,
        pow_right_comm]
      field_simp
      exact div_self (sub_ne_zero.2 fun e => hr k hk (by rw [pow_mul', ← e]))
    rw [mul_assoc, hsc, ← mul_pow, Units.inv_mul, one_pow, one_smul]
    rfl
  have h := algHom_intertwines ι χ (ρ.comp φ) key hf a
  show ι (ρ.comp φ f a) = _ • χ (ι f) (ι a)
  rw [h, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

/-- The iterate of the maps `f ↦ ĝ(f(X))⇓` is, up to the monomial, the image of the iterated
cabling. -/
theorem cabling_rank (hr : ∀ k : ℕ, 0 < k → (r : K) ^ (2 * k) ≠ 1)
    (hα : ∀ i, 0 < i → alpha ((r ^ 2 : Kˣ) : K) t i ≠ 0) (hq : ((r ^ 2 : Kˣ) : K)⁻¹ - 1 ≠ 0)
    (hspan : Submodule.span K {P | ∃ μ, IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) t μ P} = ⊤)
    (hρ : IsMacdonaldRepresentation ((r ^ 2 : Kˣ) : K) t ρ)
    (hp : ∀ k : ℕ, 0 < k → ι (powerSum K k) = powerSumVars K n k)
    (hu : ∀ (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (f : MvPolynomial ℕ K),
      ι (ρ (nonnegativeU _ t z hz.le) f) =
        (((r ^ (z : ℤ × ℤ).1 * (r * v ^ n) ^ (z : ℤ × ℤ).2 : Kˣ) : K) /
          ((r : K) ^ (-(deg (z : ℤ × ℤ) : ℤ)) - (r : K) ^ deg (z : ℤ × ℤ))) •
        scaledRep n (r ^ 2) 1 v (rayElement n r v z) (ι f))
    {xs : List Index} {gs : List (FreeGroup (Fin 2))}
    (hxg : List.Forall₂ (fun (x : Index) g => 0 < (x : ℤ × ℤ).1 ∧
      (x : ℤ × ℤ) = ((modularImage g).1 0 0, (modularImage g).1 1 0)) xs gs)
    {φ : Index → MvPolynomial ℕ K →ₐ[K] nonnegative ((r ^ 2 : Kˣ) : K) t}
    (hφ : ∀ x ∈ xs, IsRayMap (fun k => ((r ^ 2 : Kˣ) : K)⁻¹ ^ k - 1) x (φ x))
    {f : MvPolynomial ℕ K} {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d) :
    ι (xs.foldr (fun x G => ρ (φ x G) 1) f) =
      ((r ^ (rankExponent d (xs.map Subtype.val)).1 *
        (r * v ^ n) ^ (rankExponent d (xs.map Subtype.val)).2 : Kˣ) : K) •
      gs.foldr (cableMap n r v) (ι f) := by
  induction hxg with
  | nil => simp [rankExponent]
  | @cons x γ xs gs hx htail ih =>
    obtain ⟨hφx, hφ'⟩ := List.forall_mem_cons.1 hφ
    have hxs : ∀ y ∈ xs, 0 ≤ (y : ℤ × ℤ).1 := by
      clear ih hφ hφ'
      induction htail with
      | nil => simp
      | cons hy _ ih' => exact List.forall_mem_cons.2 ⟨hy.1.le, ih'⟩
    have hhom := isWeightedHomogeneous_cabling hα hq hspan hρ hxs hφ' hf
    rw [List.foldr_cons, rayMap_rank hr hp hu γ hx.1 hx.2 hφx hhom 1, map_one ι, ih hφ']
    simp only [List.foldr_cons, dahaCableMap_apply, map_smul, LinearMap.smul_apply, smul_smul]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    simp only [List.map_cons, rankExponent, List.map_map, Function.comp_def, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zpow_add]
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast ((r * v ^ n) ^ (x : ℤ × ℤ).2), ← zpow_mul,
      ← zpow_mul, mul_comm ((x : ℤ × ℤ).1 - 1), mul_comm (x : ℤ × ℤ).2]
    simp only [mul_assoc, mul_comm, mul_left_comm]

end SkeinStructure
