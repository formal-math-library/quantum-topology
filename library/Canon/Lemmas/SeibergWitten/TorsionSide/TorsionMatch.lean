import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.SeibergWitten.TorsionSide.ClosedValue

/-!
# The torsion half of the final match

Let a closed manifold with infinite cyclic homology be obtained by surgery on a link with a
cable which is the closure of a braid `β`.  The torsion of the exterior of the cable is
`± t ^ k Δ_β / (t - 1)`; the cable rule and the surgery rule carry it to that of the manifold,
which is `± t ^ k Δ / (t - 1)²`.  So in `T = t^{1/2}` the Conway polynomial satisfies
`∇_β(T - T⁻¹) (T - T⁻¹) = ± T ^ m Δ(T²) P`, with `P` the product of the `T ^ a - T ^ (-a)` over
the cores and the cable.  Both sides are carried to `±` themselves by `T ↦ T⁻¹` when `Δ` is
symmetric, so `m = 0`, and the centred value of the manifold is `± Δ(T²) / (T - T⁻¹)²`.

* `Burau.exists_invert_aeval_conwayPolynomial_eq_smul`: the symmetry of the Conway polynomial.
* `Burau.associated_mul_listDenominator_of_torsion`: the rules as an identity of polynomials.
* `Burau.exists_aeval_conwayPolynomial_mul_eq_of_torsion`: the identity in `T`.
* `SeibergWitten.TorsionSide.exists_mul_factor_sq_eq_of_torsion`: the hypothesis on the value.
* `SeibergWitten.TorsionSide.Centring.exists_coeff_value_eq_sum_of_torsion`: the value.
-/

open GroupRing AddMonoidAlgebra
open scoped LaurentPolynomial
open LaurentPolynomial (T invert invert_T)

namespace Burau

/-- Substituting `T²` commutes with inverting the variable. -/
theorem invert_mapDomain_two_mul (p : ℤ[T;T⁻¹]) :
    invert (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hx, hy,
      AddMonoidAlgebra.mapDomain_add]
  | C_mul_T a r =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T, map_mul, map_mul,
      LaurentPolynomial.invert_C, invert_T, invert_T, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapDomain_single, mul_neg]

/-- The Conway polynomial at `T - T⁻¹` changes at most its sign when `T` is inverted. -/
theorem exists_invert_aeval_conwayPolynomial_eq_smul {n : ℕ} [NeZero n]
    (β : Braid.BraidGroup n) :
    ∃ ε : ℤˣ, invert (Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (conwayPolynomial β)) =
      (ε : ℤ) • Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (conwayPolynomial β) := by
  rw [aeval_conwayPolynomial]
  split_ifs with he
  · exact ⟨1, by rw [one_mul, invert_mapDomain_two_mul, invert_alexander β he, Units.val_one,
      one_smul]⟩
  · refine ⟨-1, ?_⟩
    let D : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
      AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
    have hD : ∀ p, AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p = D p := fun _ => rfl
    have hDT : D (T 1) = T 2 := AddMonoidAlgebra.mapDomain_single
    rw [map_mul, invert_mapDomain_two_mul,
      invert_alexander_of_odd β (Int.not_even_iff_odd.mp he), hD, hD, map_neg, map_neg, map_mul,
      hDT, invert_T, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_mul_neg, ← mul_assoc,
      ← LaurentPolynomial.T_add, neg_mul, neg_neg]
    norm_num

/-- **The rules for the torsion as an identity of polynomials.**  Let Laurent polynomials embed in
a ring by `θ`, and let `τA`, `τL`, `τM` satisfy, up to signs and powers of `t`:
`τA (t - 1) = Δ_β`, the cable rule `τA = ∏ (t ^ l - 1) τL`, the surgery rule
`τM ∏ (t ^ a - 1) = τL` and `τM (t - 1)² = Δ`.  Then `Δ` times all factors is `Δ_β (t - 1)` up to a
unit. -/
theorem associated_mul_listDenominator_of_torsion {K : Type*} [CommRing K]
    (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {n : ℕ} [NeZero n] (β : Braid.BraidGroup n)
    {cores cable : List ℤ} {Δ : ℤ[T;T⁻¹]} {τA τL τM : K}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (T 1) - 1) =
      ((ε : ℤ) : K) * θ (T k) * θ (alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : K) * θ (T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator cores) = ((ε : ℤ) : K) * θ (T k) * τL)
    (hM : ∃ (ε : ℤˣ) (k : ℤ), τM * (θ (T 1) - 1) ^ 2 = ((ε : ℤ) : K) * θ (T k) * θ Δ) :
    Associated (Δ * listDenominator (cores ++ cable)) (alexander β * (T 1 - 1)) := by
  obtain ⟨e₁, k₁, h₁⟩ := hA
  obtain ⟨e₂, k₂, h₂⟩ := hcable
  obtain ⟨e₃, k₃, h₃⟩ := hsurg
  obtain ⟨e₄, k₄, h₄⟩ := hM
  let u : ℤˣ → ℤ → ℤ[T;T⁻¹]ˣ := fun e k =>
    Units.map (Int.castRingHom ℤ[T;T⁻¹]).toMonoidHom e * (LaurentPolynomial.isUnit_T k).unit
  have hu : ∀ e k, (u e k : ℤ[T;T⁻¹]) = ((e : ℤ) : ℤ[T;T⁻¹]) * T k := fun e k => rfl
  have key : ((u e₂ k₂ * u e₄ k₄ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (Δ * listDenominator (cores ++ cable)) =
      ((u e₃ k₃ * u e₁ k₁ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * (alexander β * (T 1 - 1)) := by
    apply hθ
    simp only [Units.val_mul, hu, listDenominator_append, map_mul, map_sub, map_one, map_intCast]
    linear_combination (((e₃ : ℤ) : K) * θ (T k₃) * (θ (T 1) - 1)) * h₁ -
      (((e₃ : ℤ) : K) * θ (T k₃) * (θ (T 1) - 1) ^ 2) * h₂ +
      (((e₂ : ℤ) : K) * θ (T k₂) * θ (listDenominator cable) * (θ (T 1) - 1) ^ 2) * h₃ -
      (((e₂ : ℤ) : K) * θ (T k₂) * θ (listDenominator cores) * θ (listDenominator cable)) * h₄
  exact ((associated_unit_mul_left _ _ (u e₂ k₂ * u e₄ k₄).isUnit).symm.trans
    (Associated.of_eq key)).trans (associated_unit_mul_left _ _ (u e₃ k₃ * u e₁ k₁).isUnit)

/-- **The identity of polynomials in `T`.**  In a domain in which Laurent polynomials embed by `θ`,
let `τA`, `τL`, `τM` satisfy, up to signs and powers of `t`: `τA (t - 1) = Δ_β`, the cable rule
`τA = ∏ (t ^ l - 1) τL`, the surgery rule `τM ∏ (t ^ a - 1) = τL` and `τM (t - 1)² = Δ`.  If `Δ`
is symmetric and not zero and no exponent is zero, then in `T = t^{1/2}`
`∇_β(T - T⁻¹) (T - T⁻¹) = ± Δ(T²) ∏ (T ^ a - T ^ (-a))`. -/
theorem exists_aeval_conwayPolynomial_mul_eq_of_torsion {K : Type*} [CommRing K] [IsDomain K]
    (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {n : ℕ} [NeZero n] (β : Braid.BraidGroup n)
    {cores cable : List ℤ} (hl : ∀ a ∈ cores ++ cable, a ≠ 0) {Δ : ℤ[T;T⁻¹]}
    (hΔ : invert Δ = Δ) (hΔ₀ : Δ ≠ 0) {τA τL τM : K}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (T 1) - 1) =
      ((ε : ℤ) : K) * θ (T k) * θ (alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : K) * θ (T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator cores) = ((ε : ℤ) : K) * θ (T k) * τL)
    (hM : ∃ (ε : ℤˣ) (k : ℤ), τM * (θ (T 1) - 1) ^ 2 = ((ε : ℤ) : K) * θ (T k) * θ Δ) :
    ∃ σ : ℤˣ, Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (conwayPolynomial β) * (T 1 - T (-1)) =
      (σ : ℤ) • (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ *
        ((cores ++ cable).map fun a => T a - T (-a)).prod) := by
  obtain ⟨u, key⟩ := associated_mul_listDenominator_of_torsion θ hθ β hA hcable hsurg hM
  -- the variable `T`
  let D : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
  have hDT : ∀ a, D (T a) = T (2 * a) := fun a => AddMonoidAlgebra.mapDomain_single
  have hfac : ∀ a, D (T a - 1) = T a * (T a - T (-a)) := fun a => by
    rw [map_sub, map_one, hDT, mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, two_mul]
  have hden : ∀ l : List ℤ,
      D (listDenominator l) = T l.sum * (l.map fun a => T a - T (-a)).prod := fun l => by
    induction l with
    | nil => simp [listDenominator]
    | cons a l ih =>
      rw [listDenominator_cons, map_mul, ih, List.map_cons, List.prod_cons, List.sum_cons,
        show (single a 1 : ℤ[T;T⁻¹]) = T a from rfl, hfac, LaurentPolynomial.T_add]
      ring
  set A : ℤ[T;T⁻¹] := Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (conwayPolynomial β) with hA
  set P : ℤ[T;T⁻¹] := ((cores ++ cable).map fun a => T a - T (-a)).prod with hP
  set Δ₂ : ℤ[T;T⁻¹] := AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ with hΔ₂
  obtain ⟨v, hv⟩ : ∃ v : ℤ[T;T⁻¹]ˣ, D (alexander β) = (v : ℤ[T;T⁻¹]) * A := by
    rw [hA, aeval_conwayPolynomial]
    split_ifs
    · exact ⟨1, by rw [Units.val_one, one_mul, one_mul]; rfl⟩
    · refine ⟨((LaurentPolynomial.isUnit_T (R := ℤ) (-1)).neg).unit, ?_⟩
      rw [IsUnit.unit_spec, ← mul_assoc, neg_mul_neg, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, one_mul]
      rfl
  obtain ⟨w, hw⟩ : ∃ w : ℤ[T;T⁻¹]ˣ, A * (T 1 - T (-1)) = (w : ℤ[T;T⁻¹]) * (Δ₂ * P) := by
    refine ⟨(v * (LaurentPolynomial.isUnit_T 1).unit)⁻¹ * (Units.map D.toMonoidHom u *
      (LaurentPolynomial.isUnit_T (cores ++ cable).sum).unit), ?_⟩
    have h := congrArg D key
    rw [map_mul, map_mul, map_mul D (alexander β), hden, hfac, hv] at h
    rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, Units.val_mul, Units.val_mul,
      Units.coe_map, IsUnit.unit_spec, IsUnit.unit_spec]
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [show Δ₂ = D Δ from rfl, hP]
    linear_combination -h
  -- the symmetry
  obtain ⟨ε, hε⟩ := exists_invert_aeval_conwayPolynomial_eq_smul β
  have hPinv : invert P = (-1) ^ (cores ++ cable).length * P := by
    rw [hP]
    induction cores ++ cable with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_sub, invert_T, invert_T, neg_neg, ih,
        List.length_cons, pow_succ]
      ring
  have hne : Δ₂ * P ≠ 0 := by
    refine mul_ne_zero ?_ (hP ▸ List.prod_ne_zero fun h => ?_)
    · exact fun h => hΔ₀ (AddMonoidAlgebra.mapDomain_injective
        (fun a b hab => by simpa using hab) (h.trans (map_zero D).symm))
    · obtain ⟨a, ha, h0⟩ := List.mem_map.1 h
      have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff a) h0
      simp only [T, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
        Finsupp.single_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        if_pos] at this
      have := hl a ha
      split_ifs at * <;> omega
  have hinv := congrArg invert hw
  rw [map_mul, map_mul, map_mul, hε, map_sub, invert_T, invert_T, neg_neg, hΔ₂,
    invert_mapDomain_two_mul, hΔ, ← hΔ₂, hPinv, zsmul_eq_mul] at hinv
  have hsym : invert (w : ℤ[T;T⁻¹]) * (-1) ^ (cores ++ cable).length =
      -((ε : ℤ) : ℤ[T;T⁻¹]) * w := by
    refine mul_right_cancel₀ hne ?_
    linear_combination -hinv - ((ε : ℤ) : ℤ[T;T⁻¹]) * hw
  obtain ⟨j, hj⟩ := LaurentPolynomial.int_isUnit_iff.1 w.isUnit
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (w : ℤ[T;T⁻¹]) = single j (σ : ℤ) := by
    rcases hj with hj | hj
    · exact ⟨1, hj⟩
    · exact ⟨-1, hj.trans (AddMonoidAlgebra.single_neg _ _).symm⟩
  have hC : ∀ z : ℤ, (z : ℤ[T;T⁻¹]) = single 0 z := fun z =>
    (map_intCast (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) z).symm.trans (by rw [Int.cast_id]; rfl)
  have hj0 : j = 0 := by
    rw [hσ, LaurentPolynomial.single_eq_C_mul_T, map_mul, LaurentPolynomial.invert_C, invert_T,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      show ((-1 : ℤ[T;T⁻¹]) ^ (cores ++ cable).length) =
        (((-1 : ℤ) ^ (cores ++ cable).length : ℤ) : ℤ[T;T⁻¹]) by push_cast; rfl,
      hC, hC, neg_mul, single_mul_single, single_mul_single, ← AddMonoidAlgebra.single_neg,
      add_zero, zero_add] at hsym
    have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (-j)) hsym
    by_contra hne'
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show -j ≠ j by omega)] at this
    exact mul_ne_zero σ.ne_zero (pow_ne_zero _ (by norm_num)) this
  refine ⟨σ, hw.trans ?_⟩
  rw [hσ, hj0, zsmul_eq_mul, hC]

end Burau

namespace SeibergWitten.TorsionSide

/-- `T ^ a - T ^ (-a)` is not zero for `a ≠ 0`. -/
theorem Centring.factor_ne_zero {a : ℤ} (ha : a ≠ 0) : Centring.factor a ≠ 0 := fun h => by
  have := congrArg (fun s : LaurentSeries ℤ => s.coeff a) h
  simp [Centring.factor, show a ≠ -a by omega] at this

/-- A Laurent polynomial as a series in the same variable. -/
noncomputable def seriesHom : ℤ[T;T⁻¹] →ₐ[ℤ] LaurentSeries ℤ :=
  AddMonoidAlgebra.lift ℤ (LaurentSeries ℤ) ℤ
    { toFun := fun a => HahnSeries.single a.toAdd 1
      map_one' := rfl
      map_mul' := fun a b => by rw [HahnSeries.single_mul_single, mul_one, toAdd_mul] }

theorem seriesHom_single (a r : ℤ) : seriesHom (single a r) = HahnSeries.single a r := by
  rw [seriesHom, AddMonoidAlgebra.lift_single, Algebra.smul_def, eq_intCast,
    ← HahnSeries.single_zero_intCast]
  simp [HahnSeries.single_mul_single]

theorem seriesHom_sub (a : ℤ) : seriesHom (T a - T (-a)) = Centring.factor a := by
  rw [map_sub, T, T, seriesHom_single, seriesHom_single, Centring.factor]

/-- Reading a polynomial of `t = T²` in `T`. -/
theorem seriesHom_mapDomain_two (p : ℤ[T;T⁻¹]) :
    seriesHom (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) = doubleHom p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [AddMonoidAlgebra.mapDomain]
  | add x y hx hy => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hx, hy]
  | single a r => rw [AddMonoidAlgebra.mapDomain_single, seriesHom_single, doubleHom_single]

/-- **The hypothesis on the centred value.**  Under the rules for the torsion, if the value `N`
of the unknot times `T - T⁻¹` is `±1`, a series `± N ∇_β(T - T⁻¹)` times `(T - T⁻¹)²` is
`± Δ(T²)` times the factors of the cores and the cable. -/
theorem exists_mul_factor_sq_eq_of_torsion {K : Type*} [CommRing K] [IsDomain K]
    (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {n : ℕ} [NeZero n] (β : Braid.BraidGroup n)
    {cores cable : List ℤ} (hl : ∀ a ∈ cores ++ cable, a ≠ 0) {Δ : ℤ[T;T⁻¹]}
    (hΔ : invert Δ = Δ) (hΔ₀ : Δ ≠ 0) {τA τL τM : K}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (T 1) - 1) =
      ((ε : ℤ) : K) * θ (T k) * θ (Burau.alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : K) * θ (T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator cores) = ((ε : ℤ) : K) * θ (T k) * τL)
    (hM : ∃ (ε : ℤˣ) (k : ℤ), τM * (θ (T 1) - 1) ^ 2 = ((ε : ℤ) : K) * θ (T k) * θ Δ)
    {N X : LaurentSeries ℤ} {ε₀ σ₀ : ℤˣ}
    (hN : N * Centring.factor 1 = HahnSeries.single 0 (ε₀ : ℤ))
    (hX : X = HahnSeries.single 0 (σ₀ : ℤ) * (N *
      Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
        (Burau.conwayPolynomial β))) :
    ∃ σ : ℤˣ, X * Centring.factor 1 ^ 2 = HahnSeries.single 0 (σ : ℤ) * doubleHom Δ *
      ((cores ++ cable).map Centring.factor).prod := by
  obtain ⟨σ, h⟩ :=
    Burau.exists_aeval_conwayPolynomial_mul_eq_of_torsion θ hθ β hl hΔ hΔ₀ hA hcable hsurg hM
  have hS := congrArg seriesHom h
  rw [map_mul, map_zsmul, map_mul, seriesHom_mapDomain_two, map_list_prod, List.map_map,
    ← Polynomial.aeval_algHom_apply,
    show ((cores ++ cable).map (seriesHom ∘ fun a => T a - T (-a))) =
      (cores ++ cable).map Centring.factor from List.map_congr_left fun a _ => seriesHom_sub a,
    seriesHom_sub 1, zsmul_eq_mul, ← HahnSeries.single_zero_intCast, Int.cast_id] at hS
  refine ⟨σ₀ * ε₀ * σ, ?_⟩
  rw [hX, Units.val_mul, Units.val_mul,
    show HahnSeries.single (0 : ℤ) ((σ₀ : ℤ) * ε₀ * σ) = HahnSeries.single 0 (σ₀ : ℤ) *
      HahnSeries.single 0 (ε₀ : ℤ) * HahnSeries.single 0 (σ : ℤ) by
        simp [HahnSeries.single_mul_single]]
  rw [show Centring.factor 1 = HahnSeries.single 1 1 - HahnSeries.single (-1) 1 from rfl] at hN hS ⊢
  linear_combination
    (HahnSeries.single 0 (σ₀ : ℤ) *
      Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
        (Burau.conwayPolynomial β) *
      (HahnSeries.single 1 1 - HahnSeries.single (-1) 1)) * hN +
    (HahnSeries.single 0 (σ₀ : ℤ) * HahnSeries.single 0 (ε₀ : ℤ)) * hS

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}

/-- **The value from the torsion.**  If the centred value of a closed manifold times the factors
of a surgery presentation is `± N ∇_β(T - T⁻¹)` and the torsions obey the rules, the term of
degree `j` of the value is `± ∑ k a_{k-j}`, with `a` the coefficients of the Alexander
polynomial. -/
theorem Centring.exists_coeff_value_eq_sum_of_torsion {Z : Centring 𝒯} {M : 𝒯.Piece}
    {c : 𝒯.H M →+ ℤ} (hMc : 𝒯.IsAdmissible M c) {K : Type*} [CommRing K] [IsDomain K]
    (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {n : ℕ} [NeZero n] (β : Braid.BraidGroup n)
    {cores cable : List ℤ} (hl : ∀ a ∈ cores ++ cable, a ≠ 0) {Δ : ℤ[T;T⁻¹]}
    (hΔ : invert Δ = Δ) (hΔ₀ : Δ ≠ 0) {τA τL τM : K}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (T 1) - 1) =
      ((ε : ℤ) : K) * θ (T k) * θ (Burau.alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : K) * θ (T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator cores) = ((ε : ℤ) : K) * θ (T k) * τL)
    (hτM : ∃ (ε : ℤˣ) (k : ℤ), τM * (θ (T 1) - 1) ^ 2 = ((ε : ℤ) : K) * θ (T k) * θ Δ)
    {N : LaurentSeries ℤ} {ε₀ σ₀ : ℤˣ}
    (hN : N * Centring.factor 1 = HahnSeries.single 0 (ε₀ : ℤ))
    (hX : ((cores ++ cable).map Centring.factor).prod * Z.value J M c =
      HahnSeries.single 0 (σ₀ : ℤ) * (N *
        Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
          (Burau.conwayPolynomial β))) :
    ∃ σ : ℤˣ, ∀ j : ℤ, (Z.value J M c).coeff (2 * j) =
      σ * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j) := by
  obtain ⟨σ, hσ⟩ :=
    exists_mul_factor_sq_eq_of_torsion θ hθ β hl hΔ hΔ₀ hA hcable hsurg hτM hN rfl
  exact ⟨σ, Centring.coeff_value_eq_sum hMc (List.prod_ne_zero fun h => by
    obtain ⟨a, ha, h0⟩ := List.mem_map.1 h
    exact Centring.factor_ne_zero (hl a ha) h0) hX hΔ hΔ₀ hσ⟩

end SeibergWitten.TorsionSide
