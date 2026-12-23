/-
The representation of the elliptic Hall algebra is graded.
-/
import Canon.Lemmas.SkeinStructure.EllipticHall.Generation
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SymmetricFunction.PowerSumBasis
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The degree of the operators of the representation

Weigh `h_k` by `k`.  In a representation of `E^≥` diagonal on the Macdonald functions the element
`u_(m,n)` raises the degree by `m`, so the ray map of a vector `(m, n)` turns a function of degree
`d` into an operator that raises it by `m d`, and a cabling along `x₁, …, x_r` of a function of
degree `d` has the degree `m₁ ⋯ m_r d`.

## Main results

* `SkeinStructure.raisesDegree_u`: the degree of `u_(m,n)`.
* `SkeinStructure.raisesDegree_algHom`: the degree of a map given on the power sums.
* `SkeinStructure.raisesDegree_rayMap`: the degree of a ray map.
* `SkeinStructure.isWeightedHomogeneous_cabling`: the degree of a cabling.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction

variable {K : Type*} [Field K]

/-- An operator on symmetric functions raises the degree by `m`. -/
def RaisesDegree (T : Module.End K (MvPolynomial ℕ K)) (m : ℕ) : Prop :=
  ∀ (f : MvPolynomial ℕ K) (D : ℕ),
    IsWeightedHomogeneous partWeight f D → IsWeightedHomogeneous partWeight (T f) (D + m)

variable {T U : Module.End K (MvPolynomial ℕ K)} {m k : ℕ}

/-- A multiple of an operator of a degree. -/
theorem RaisesDegree.smul (c : K) (hT : RaisesDegree T m) : RaisesDegree (c • T) m := fun f D hf =>
  (weightedHomogeneousSubmodule K partWeight (D + m)).smul_mem c (hT f D hf)

/-- The difference of two operators of one degree. -/
theorem RaisesDegree.sub (hT : RaisesDegree T m) (hU : RaisesDegree U m) :
    RaisesDegree (T - U) m :=
  fun f D hf => (weightedHomogeneousSubmodule K partWeight (D + m)).sub_mem (hT f D hf) (hU f D hf)

/-- Degrees add under composition. -/
theorem RaisesDegree.mul (hT : RaisesDegree T m) (hU : RaisesDegree U k) :
    RaisesDegree (T * U) (m + k) := fun f D hf => by
  have h := hT _ _ (hU f D hf)
  rwa [add_assoc, add_comm k m] at h

variable (K) in
/-- The identity has degree `0`. -/
theorem raisesDegree_one : RaisesDegree (1 : Module.End K (MvPolynomial ℕ K)) 0 :=
  fun _ _ hf => hf

/-- A finite sum of operators of one degree. -/
theorem raisesDegree_sum {ι : Type*} (s : Finset ι) {F : ι → Module.End K (MvPolynomial ℕ K)}
    (h : ∀ i ∈ s, RaisesDegree (F i) m) : RaisesDegree (∑ i ∈ s, F i) m := fun f D hf => by
  rw [LinearMap.sum_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun i hi => h i hi f D hf

/-- The degree of a product of a list of operators is the sum of their degrees. -/
theorem raisesDegree_ofFn {n : ℕ} {F : Fin n → Module.End K (MvPolynomial ℕ K)} {g : Fin n → ℕ}
    (h : ∀ i, RaisesDegree (F i) (g i)) : RaisesDegree (List.ofFn F).prod (∑ i, g i) := by
  induction n with
  | zero => simpa using raisesDegree_one K
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (h 0).mul (ih fun i => h i.succ)

open EllipticHall EllipticHall.HallAlgebra

variable {q t : K} {ρ : nonnegative q t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The vertical generators keep the degree when the Macdonald functions span. -/
theorem raisesDegree_vertical
    (hspan : Submodule.span K {P | ∃ μ, IsMacdonaldFunction q t μ P} = ⊤)
    (hρ : IsMacdonaldRepresentation q t ρ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (h0 : (x : ℤ × ℤ).1 = 0) : RaisesDegree (ρ (nonnegativeU q t x hx)) 0 := by
  intro f D hf
  have key : ρ (nonnegativeU q t x hx) ∘ₗ weightedHomogeneousComponent partWeight D =
      weightedHomogeneousComponent partWeight D ∘ₗ ρ (nonnegativeU q t x hx) := by
    refine LinearMap.ext_on hspan ?_
    rintro P ⟨μ, hP⟩
    have he : (x : ℤ × ℤ) = (0, (x : ℤ × ℤ).2) := Prod.ext h0 rfl
    have hhom := isWeightedHomogeneous_of_isMacdonaldFunction hP
    simp only [LinearMap.comp_apply]
    rw [hρ.vertical _ x hx he μ P hP, map_smul]
    rcases eq_or_ne μ.cells.card D with rfl | hne
    · rw [hhom.weightedHomogeneousComponent_same, hρ.vertical _ x hx he μ P hP]
    · rw [hhom.weightedHomogeneousComponent_ne _ hne.symm, map_zero, smul_zero]
  have h := LinearMap.congr_fun key f
  simp only [LinearMap.comp_apply, hf.weightedHomogeneousComponent_same] at h
  rw [h, add_zero]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- The horizontal generator raises the degree by one. -/
theorem raisesDegree_horizontal (hq : q⁻¹ - 1 ≠ 0) (hρ : IsMacdonaldRepresentation q t ρ)
    {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (h1 : (x : ℤ × ℤ) = (1, 0)) :
    RaisesDegree (ρ (nonnegativeU q t x hx)) 1 := by
  intro f D hf
  have h := hρ.horizontal x hx h1 f
  have hp : powerSum K 1 = X 0 := by
    rw [powerSum]
    simp [complete]
  have hh : IsWeightedHomogeneous partWeight (powerSum K 1 * f) (D + 1) := by
    rw [hp, add_comm]
    exact (isWeightedHomogeneous_X K partWeight 0).mul hf
  rw [← h] at hh
  have := (weightedHomogeneousSubmodule K partWeight (D + 1)).smul_mem (q⁻¹ - 1)⁻¹ hh
  rwa [inv_smul_smul₀ hq] at this

/-- The map of the free algebra to `E^≥` on the generators of the half plane. -/
def halfPlaneLift (q t : K) : FreeAlgebra K Index →ₐ[K] nonnegative q t :=
  FreeAlgebra.lift K fun x => if hx : 0 ≤ (x : ℤ × ℤ).1 then nonnegativeU q t x hx else 0

/-- The lift on a generator of the half plane. -/
theorem halfPlaneLift_gen (q t : K) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) :
    halfPlaneLift q t (gen x) = nonnegativeU q t x hx :=
  (FreeAlgebra.lift_ι_apply _ _).trans (dif_pos hx)

/-- The lift of `θ_z` for `z` in the half plane is `θ_z`, `q` being no root of unity. -/
theorem val_halfPlaneLift_theta (q t : K) (hroot : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) {z : Index}
    (hz : 0 ≤ (z : ℤ × ℤ).1) :
    (halfPlaneLift q t (theta q t z) : HallAlgebra q t) =
      RingQuot.mkAlgHom K (IsHallRelation (hallTerm q t)) (theta q t z) := by
  show (nonnegative q t).val (halfPlaneLift q t (theta q t z)) = _
  simp only [theta, expCoeff, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp : 0 ≤ (primitivePart (z : ℤ × ℤ)).1 := Int.ediv_nonneg hz (Int.natCast_nonneg _)
  refine congrArg (fun l : List (HallAlgebra q t) => (c.length.factorial : K)⁻¹ • l.prod)
    (congrArg List.ofFn (funext fun j => ?_))
  have hx : 0 ≤ ((scale (primitiveIndex z) _ (c.one_le_blocksFun j) : Index) : ℤ × ℤ).1 :=
    mul_nonneg (Int.natCast_nonneg _) hp
  rw [halfPlaneLift_gen q t hx]
  exact congrArg (alpha q t _ • ·) (coe_nonnegativeU hroot _ hx)

/-- The generator `u_(m,n)` raises the degree by `m`. -/
theorem raisesDegree_u (hα : ∀ i, 0 < i → alpha q t i ≠ 0) (hq : q⁻¹ - 1 ≠ 0)
    (hspan : Submodule.span K {P | ∃ μ, IsMacdonaldFunction q t μ P} = ⊤)
    (hρ : IsMacdonaldRepresentation q t ρ) (z : Index) (hz : 0 ≤ (z : ℤ × ℤ).1) :
    RaisesDegree (ρ (nonnegativeU q t z hz)) (z : ℤ × ℤ).1.toNat := by
  revert hz
  refine fun hz => halfPlane_induction
    (P := fun z => ∀ hz : 0 ≤ (z : ℤ × ℤ).1,
      RaisesDegree (ρ (nonnegativeU q t z hz)) (z : ℤ × ℤ).1.toNat) ?_ ?_ ?_ z hz hz
  · intro z h0 hz
    rw [h0]
    exact raisesDegree_vertical hspan hρ hz h0
  · intro z h1 hz
    rw [h1]
    exact raisesDegree_horizontal hq hρ hz h1
  · intro x y z hx he hxy hx0 hy0 hxP hyP hl hz
    have hzn : (z : ℤ × ℤ).1.toNat = (x : ℤ × ℤ).1.toNat + (y : ℤ × ℤ).1.toNat := by
      rw [hxy, Prod.fst_add, Int.toNat_add hx0 hy0]
    set S : K := (Int.sign (det (x : ℤ × ℤ) y) : K) * (alpha q t 1)⁻¹ with hS_def
    have hS : S ≠ 0 := by
      refine mul_ne_zero ?_ (inv_ne_zero (hα 1 one_pos))
      rcases lt_or_gt_of_ne he.1 with h | h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · simp [Int.sign_eq_one_of_pos h]
    have e1 : nonnegativeU q t y hy0 * nonnegativeU q t x hx0 -
        nonnegativeU q t x hx0 * nonnegativeU q t y hy0 =
          S • halfPlaneLift q t (theta q t z) := by
      refine Subtype.ext ?_
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, Subalgebra.coe_smul,
        coe_nonnegativeU hρ.not_root]
      rw [val_halfPlaneLift_theta q t hρ.not_root hz, u_commutator q t (hα 1 one_pos) hx he hxy,
        hS_def]
      exact smul_smul _ _ _
    have hcomm : RaisesDegree (S • ρ (halfPlaneLift q t (theta q t z))) (z : ℤ × ℤ).1.toNat := by
      rw [← map_smul, ← e1, map_sub, map_mul, map_mul, hzn]
      refine RaisesDegree.sub ?_ ((hxP hx0).mul (hyP hy0))
      rw [add_comm]
      exact (hyP hy0).mul (hxP hx0)
    have htheta := hcomm.smul S⁻¹
    rw [inv_smul_smul₀ hS, theta, expCoeff_eq_add_sum q t _ (deg_pos z.2), map_add, map_add,
      map_smul, map_smul, scale_primitiveIndex, halfPlaneLift_gen q t hz] at htheta
    have hp : 0 ≤ (primitivePart (z : ℤ × ℤ)).1 := Int.ediv_nonneg hz (Int.natCast_nonneg _)
    set a := (primitivePart (z : ℤ × ℤ)).1.toNat with ha
    have hza : (z : ℤ × ℤ).1.toNat = deg (z : ℤ × ℤ) * a := by
      conv_lhs => rw [← deg_zsmul_primitivePart (z : ℤ × ℤ), Prod.smul_fst, smul_eq_mul]
      rw [ha, Int.toNat_mul (Int.natCast_nonneg _) hp, Int.toNat_natCast]
    have hrest : RaisesDegree (ρ (halfPlaneLift q t
        (∑ c ∈ (Finset.univ.erase (Composition.single (deg (z : ℤ × ℤ)) (deg_pos z.2))),
          (c.length.factorial : K)⁻¹ • (List.ofFn fun j => alpha q t (c.blocksFun j) •
            gen (scale (primitiveIndex z) (c.blocksFun j) (c.one_le_blocksFun j))).prod)))
        (z : ℤ × ℤ).1.toNat := by
      simp only [map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def]
      refine raisesDegree_sum _ fun c hc => RaisesDegree.smul _ ?_
      have hsum : (∑ j, c.blocksFun j) * a = deg (z : ℤ × ℤ) * a := by rw [c.sum_blocksFun]
      rw [hza, ← hsum, Finset.sum_mul]
      refine raisesDegree_ofFn fun j => ?_
      have hj : 0 ≤ ((scale (primitiveIndex z) (c.blocksFun j) (c.one_le_blocksFun j) : Index) :
          ℤ × ℤ).1 := mul_nonneg (Int.natCast_nonneg _) hp
      have he' : ((scale (primitiveIndex z) (c.blocksFun j) (c.one_le_blocksFun j) : Index) :
          ℤ × ℤ).1.toNat = c.blocksFun j * a := by
        rw [ha]
        show ((c.blocksFun j : ℤ) * (primitivePart (z : ℤ × ℤ)).1).toNat = _
        rw [Int.toNat_mul (Int.natCast_nonneg _) hp, Int.toNat_natCast]
      rw [halfPlaneLift_gen q t hj, ← he']
      exact (hl _ _ ((Composition.ne_single_iff (deg_pos z.2)).1 (Finset.ne_of_mem_erase hc) j)
        hj).smul _
    have hu := (htheta.sub hrest).smul (alpha q t (deg (z : ℤ × ℤ)))⁻¹
    rwa [add_sub_cancel_right, inv_smul_smul₀ (hα _ (deg_pos z.2))] at hu

variable [CharZero K]

/-- A map on the symmetric functions whose values on the power sums `p_k` have the degree `k a`
takes a function of degree `d` to an operator of degree `d a`. -/
theorem raisesDegree_algHom (χ : MvPolynomial ℕ K →ₐ[K] Module.End K (MvPolynomial ℕ K)) {a : ℕ}
    (hps : ∀ k, 0 < k → RaisesDegree (χ (powerSum K k)) (k * a)) {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) : RaisesDegree (χ f) (d * a) := by
  have hc : ∀ j : ℕ, RaisesDegree (χ (complete K (j : ℤ))) (j * a) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero =>
        rw [SymmetricFunction.complete_zero, map_one, zero_mul]
        exact raisesDegree_one K
      | succ j =>
        have hj : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 j.succ_ne_zero
        have h := congrArg χ (succ_mul_complete K j)
        simp only [← map_natCast (algebraMap K (MvPolynomial ℕ K)), ← Algebra.smul_def,
          map_smul, map_sum, map_mul] at h
        rw [← inv_smul_smul₀ hj (χ (complete K ((j + 1 : ℕ) : ℤ))), h]
        refine (raisesDegree_sum _ fun i hi => ?_).smul _
        have hlt := Finset.mem_range.1 hi
        have := (hps (i + 1) i.succ_pos).mul (ih (j - i) (by omega))
        rwa [← add_mul, show i + 1 + (j - i) = j + 1 by omega] at this
  have hpow : ∀ (i e : ℕ), RaisesDegree (χ (X i ^ e)) (e * ((i + 1) * a)) := by
    intro i e
    induction e with
    | zero => simpa using raisesDegree_one K
    | succ e ihe =>
      rw [pow_succ, map_mul, add_mul, one_mul]
      refine ihe.mul ?_
      have h := hc (i + 1)
      rwa [SymmetricFunction.complete_succ] at h
  have hmon : ∀ (e : ℕ →₀ ℕ),
      RaisesDegree (χ (monomial e 1)) (Finsupp.weight partWeight e * a) := by
    intro e
    induction e using Finsupp.induction with
    | zero => simpa using raisesDegree_one K
    | single_add i b e _ _ ihe =>
      rw [map_add, add_mul, Finsupp.weight_apply, Finsupp.sum_single_index (by simp),
        smul_eq_mul, mul_assoc, ← one_mul (1 : K), ← monomial_mul, ← X_pow_eq_monomial, map_mul,
        partWeight]
      exact (hpow i b).mul ihe
  rw [f.as_sum, map_sum]
  refine raisesDegree_sum _ fun e he => ?_
  rw [← hf (mem_support_iff.1 he), ← mul_one (f.coeff e), ← smul_eq_mul, ← smul_monomial,
    map_smul]
  exact (hmon e).smul _

/-- The ray map of `(m, n)` takes a function of degree `d` to an operator of degree `m d`. -/
theorem raisesDegree_rayMap (hα : ∀ i, 0 < i → alpha q t i ≠ 0) (hq : q⁻¹ - 1 ≠ 0)
    (hspan : Submodule.span K {P | ∃ μ, IsMacdonaldFunction q t μ P} = ⊤)
    (hρ : IsMacdonaldRepresentation q t ρ) {c : ℕ → K} {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    {φ : MvPolynomial ℕ K →ₐ[K] nonnegative q t} (hφ : IsRayMap c x φ) {f : MvPolynomial ℕ K}
    {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d) :
    RaisesDegree (ρ (φ f)) (d * (x : ℤ × ℤ).1.toNat) := by
  refine raisesDegree_algHom (ρ.comp φ) (fun k hk => ?_) hf
  have hk' : 0 ≤ ((scale x k hk : Index) : ℤ × ℤ).1 := mul_nonneg (Int.natCast_nonneg k) hx
  have e : φ (powerSum K k) = c k • nonnegativeU q t (scale x k hk) hk' :=
    rayMap_powerSum hρ.not_root hφ hk hk'
  have e' : ((scale x k hk : Index) : ℤ × ℤ).1.toNat = k * (x : ℤ × ℤ).1.toNat := by
    show ((k : ℤ) * (x : ℤ × ℤ).1).toNat = _
    rw [Int.toNat_mul (Int.natCast_nonneg _) hx, Int.toNat_natCast]
  rw [AlgHom.comp_apply, e, map_smul, ← e']
  exact (raisesDegree_u hα hq hspan hρ _ hk').smul _

/-- A cabling of a function of degree `d` along `x₁, …, x_r` has the degree `m₁ ⋯ m_r d`. -/
theorem isWeightedHomogeneous_cabling (hα : ∀ i, 0 < i → alpha q t i ≠ 0) (hq : q⁻¹ - 1 ≠ 0)
    (hspan : Submodule.span K {P | ∃ μ, IsMacdonaldFunction q t μ P} = ⊤)
    (hρ : IsMacdonaldRepresentation q t ρ) {c : ℕ → K} {xs : List Index}
    (hxs : ∀ x ∈ xs, 0 ≤ (x : ℤ × ℤ).1) {φ : Index → MvPolynomial ℕ K →ₐ[K] nonnegative q t}
    (hφ : ∀ x ∈ xs, IsRayMap c x (φ x)) {f : MvPolynomial ℕ K} {d : ℕ}
    (hf : IsWeightedHomogeneous partWeight f d) :
    IsWeightedHomogeneous partWeight (xs.foldr (fun x G => ρ (φ x G) 1) f)
      ((xs.map fun x : Index => (x : ℤ × ℤ).1.toNat).prod * d) := by
  induction xs with
  | nil => simpa using hf
  | cons x xs ih =>
    have h1 := raisesDegree_rayMap hα hq hspan hρ (hxs x List.mem_cons_self)
      (hφ x List.mem_cons_self) (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        fun y hy => hφ y (List.mem_cons_of_mem _ hy)) 1 0 (isWeightedHomogeneous_one K _)
    rw [List.map_cons, List.prod_cons, mul_assoc, mul_comm]
    rwa [zero_add] at h1

end SkeinStructure

end
