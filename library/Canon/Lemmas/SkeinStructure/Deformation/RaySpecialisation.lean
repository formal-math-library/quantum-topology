/-
The specialised family, ray maps and cablings.
-/
import Canon.Lemmas.SkeinStructure.Deformation.HallTermLimit
import Canon.Lemmas.SkeinStructure.EllipticHall.Grading
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation

/-!
# Representations of `E^≥` at `q = t = s²`

Let `ρ` be a representation of `E^≥` on symmetric functions in which `u_(1,0)` and the vertical
generators specialise at `q = t = s²`.  Then every generator does, and the specialised family
satisfies the relations of the algebra with `θ_z / α₁ = [d]² u_z`.  So ray maps of a normalisation
`c_k` with the values `c'_k` specialise to the maps `p_k ↦ c'_k U_(k x)`, and cablings to the
iterated cablings of the latter.

## Main results

* `SkeinStructure.Deformation.exists_specialisedFamily`: the specialised generators.
* `SkeinStructure.Deformation.specialisedFamily_triangle`: their relations.
* `SkeinStructure.Deformation.exists_specialisedRayMap`: the specialised ray maps.
* `SkeinStructure.Deformation.polySpecializesTo_cabling`: the value of an iterated cabling.
-/

noncomputable section

namespace SkeinStructure.Deformation

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra

variable {A L R : Type*} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L] [Field R]
  [CharZero R] {g : A →+* R} {q t : L} {s : Rˣ}
  (hq : SpecializesTo g q ((s : R) ^ 2)) (ht : SpecializesTo g t ((s : R) ^ 2))
  (hs : ∀ k : ℤ, k ≠ 0 → s ^ k ≠ 1) (hα : ∀ i, 0 < i → alpha q t i ≠ 0)
  {ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L)}

omit [IsFractionRing A L] [Algebra A L] [CommRing A] in
/-- The commutator of an empty triangle of the half plane in a representation. -/
theorem commutator_halfPlane {q t : L} (hroot : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (hα : alpha q t 1 ≠ 0) (ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L))
    {x y z : Index}
    (hx : deg (x : ℤ × ℤ) = 1) (he : IsEmptyTriangle x y) (hz : (z : ℤ × ℤ) = x + y)
    (hx0 : 0 ≤ (x : ℤ × ℤ).1) (hy0 : 0 ≤ (y : ℤ × ℤ).1) :
    ρ (nonnegativeU q t y hy0) * ρ (nonnegativeU q t x hx0) -
        ρ (nonnegativeU q t x hx0) * ρ (nonnegativeU q t y hy0) =
      (Int.sign (det x y) : L) • ρ (halfPlaneLift q t (hallTerm q t z)) := by
  have hz0 : 0 ≤ (z : ℤ × ℤ).1 := by rw [hz, Prod.fst_add]; omega
  rw [← map_mul, ← map_mul, ← map_sub, ← map_smul]
  refine congrArg ρ (Subtype.ext ?_)
  rw [Subalgebra.coe_smul, hallTerm_of_ne q t hα, map_smul, Subalgebra.coe_smul,
    val_halfPlaneLift_theta q t hroot hz0]
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, coe_nonnegativeU hroot]
  exact u_commutator q t hα hx he hz

omit [CharZero R] in
include hq hs in
/-- The parameter `q` specialises to the square of a parameter of infinite order: it is no root of
unity. -/
theorem pow_ne_one_of_specializesTo : ∀ k : ℕ, 0 < k → q ^ k ≠ 1 := fun k hk e => by
  have h := hq.pow k
  rw [← pow_mul, e] at h
  refine hs (2 * k) (by omega) (Units.ext ?_)
  rw [Units.val_one, show ((2 : ℤ) * k) = ((2 * k : ℕ) : ℤ) by norm_num, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact h.unique SpecializesTo.one

include hq ht hs hα

/-- All generators of the half plane specialise when those of the two lines do. -/
theorem exists_specialisedFamily
    (h : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ).1 = 0 ∨ (x : ℤ × ℤ) = (1, 0) →
      ∃ G, OperatorSpecializesTo g (ρ (nonnegativeU _ _ x hx)) G) :
    ∃ U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R), ∀ (z : Index) (hz : 0 ≤ (z : ℤ × ℤ).1),
      OperatorSpecializesTo g (ρ (nonnegativeU _ _ z hz)) (U z) := by
  have key : ∀ (z : Index) (hz : 0 ≤ (z : ℤ × ℤ).1),
      ∃ G, OperatorSpecializesTo g (ρ (nonnegativeU _ _ z hz)) G := by
    suffices ∀ z : Index, 0 ≤ (z : ℤ × ℤ).1 → ∀ hz : 0 ≤ (z : ℤ × ℤ).1,
        ∃ G, OperatorSpecializesTo g (ρ (nonnegativeU _ _ z hz)) G from fun z hz => this z hz hz
    intro z hz
    refine halfPlane_induction (P := fun z => ∀ hz : 0 ≤ (z : ℤ × ℤ).1,
      ∃ G, OperatorSpecializesTo g (ρ (nonnegativeU _ _ z hz)) G)
      (fun z e hz => h z hz (.inl e)) (fun z e hz => h z hz (.inr e)) ?_ z hz
    intro x y z hx he hxy hx0 hy0 hxP hyP hline hz
    obtain ⟨Gx, hGx⟩ := hxP hx0
    obtain ⟨Gy, hGy⟩ := hyP hy0
    have hp : 0 ≤ (primitivePart (z : ℤ × ℤ)).1 := Int.ediv_nonneg hz (Int.natCast_nonneg _)
    have hreg : ∀ (r : ℕ) (hr : 0 < r), r < deg (z : ℤ × ℤ) → ∃ G, OperatorSpecializesTo g
        (ρ.comp (halfPlaneLift _ _) (gen (scale (primitiveIndex z) r hr))) G := fun r hr hlt => by
      rw [AlgHom.comp_apply, halfPlaneLift_gen _ _ (mul_nonneg (Int.natCast_nonneg r) hp)]
      exact hline r hr hlt _
    have hsign : ((Int.sign (det (x : ℤ × ℤ) y) : L) * (Int.sign (det (x : ℤ × ℤ) y) : L)) = 1 := by
      rcases lt_or_gt_of_ne he.1 with h | h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · simp [Int.sign_eq_one_of_pos h]
    have hθ := ((hGy.mul hGx).sub (hGx.mul hGy)).smul
      (SpecializesTo.intCast (L := L) (g := g) (Int.sign (det (x : ℤ × ℤ) y)))
    rw [commutator_halfPlane (pow_ne_one_of_specializesTo hq hs) (hα 1 one_pos) ρ hx he hxy hx0 hy0,
      smul_smul, hsign, one_smul] at hθ
    have hgen := operatorSpecializesTo_gen (φ := ρ.comp (halfPlaneLift _ _)) hq ht hs hα z hθ hreg
    rw [AlgHom.comp_apply, halfPlaneLift_gen _ _ hz] at hgen
    exact ⟨_, hgen⟩
  refine ⟨fun p => if hp : p ≠ 0 ∧ 0 ≤ p.1 then (key ⟨p, hp.1⟩ hp.2).choose else 0,
    fun z hz => ?_⟩
  dsimp only
  rw [dif_pos ⟨z.2, hz⟩]
  exact (key z hz).choose_spec

omit hα in
/-- The specialised generators satisfy the relation of an empty triangle. -/
theorem specialisedFamily_triangle (hα : alpha q t 1 ≠ 0)
    {U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R)}
    (hU : ∀ (z : Index) (hz : 0 ≤ (z : ℤ × ℤ).1),
      OperatorSpecializesTo g (ρ (nonnegativeU _ _ z hz)) (U z))
    {x y : ℤ × ℤ} (hx : deg x = 1) (he : IsEmptyTriangle x y) (hx0 : 0 ≤ x.1) (hy0 : 0 ≤ y.1) :
    U y * U x - U x * U y =
      ((Int.sign (det x y) : R) * QuantumGroup.qInt s (deg (x + y) : ℤ) ^ 2) • U (x + y) := by
  have hd : det x y ≠ 0 := he.1
  let X : Index := ⟨x, fun e => hd (by simp [e, det])⟩
  let Y : Index := ⟨y, fun e => hd (by simp [e, det])⟩
  let Z : Index := ⟨x + y, fun e => hd (by
    rw [show y = -x from eq_neg_of_add_eq_zero_right e]
    simp [det]
    ring)⟩
  have hz0 : 0 ≤ (Z : ℤ × ℤ).1 := by simp only [Z, Prod.fst_add]; omega
  have hp : 0 ≤ (primitivePart (Z : ℤ × ℤ)).1 := Int.ediv_nonneg hz0 (Int.natCast_nonneg _)
  let ψ : FreeAlgebra R Index →ₐ[R] Module.End R (MvPolynomial ℕ R) :=
    FreeAlgebra.lift R fun w => U w
  have hψ : ψ (gen Z) = U (x + y) := FreeAlgebra.lift_ι_apply _ _
  have hθ := operatorSpecializesTo_hallTerm (φ := ρ.comp (halfPlaneLift _ _)) (ψ := ψ)
    hq ht hs hα Z (by rw [AlgHom.comp_apply, halfPlaneLift_gen _ _ hz0, hψ]; exact hU Z hz0)
    fun r hr _ => ⟨_, by
      rw [AlgHom.comp_apply, halfPlaneLift_gen _ _ (mul_nonneg (Int.natCast_nonneg r) hp)]
      exact hU _ _⟩
  have hr := hθ.smul (SpecializesTo.intCast (L := L) (g := g) (Int.sign (det x y)))
  rw [AlgHom.comp_apply, diagonalTerm, map_smul, hψ, smul_smul,
    ← commutator_halfPlane (pow_ne_one_of_specializesTo hq hs) hα ρ (x := X) (y := Y) (z := Z) hx he
      rfl hx0 hy0] at hr
  exact (((hU Y hy0).mul (hU X hx0)).sub ((hU X hx0).mul (hU Y hy0))).unique hr

omit ht hα in
/-- The maps `p_k ↦ c'_k U_(k x)`, and they are the specialisations of the ray maps of a
normalisation `c` with the values `c'`. -/
theorem exists_specialisedRayMap [CharZero L] {c : ℕ → L} {c' : ℕ → R}
    (hc : ∀ k, 0 < k → SpecializesTo g (c k) (c' k))
    {U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R)}
    (hU : ∀ (z : Index) (hz : 0 ≤ (z : ℤ × ℤ).1),
      OperatorSpecializesTo g (ρ (nonnegativeU _ _ z hz)) (U z)) :
    ∃ ψ : ℤ × ℤ → (MvPolynomial ℕ R →ₐ[R] Module.End R (MvPolynomial ℕ R)),
      ∀ x : Index, 0 ≤ (x : ℤ × ℤ).1 →
        (∀ k : ℕ, 0 < k →
          ψ x (powerSum R k) = c' k • U ((k : ℤ) • (x : ℤ × ℤ))) ∧
        ∀ φ, IsRayMap c x φ → ∀ f f',
          PolySpecializesTo g f f' → OperatorSpecializesTo g (ρ (φ f)) (ψ x f') := by
  suffices key : ∀ x : Index, ∃ ψ : MvPolynomial ℕ R →ₐ[R] Module.End R (MvPolynomial ℕ R),
      0 ≤ (x : ℤ × ℤ).1 →
        (∀ k : ℕ, 0 < k → ψ (powerSum R k) = c' k • U ((k : ℤ) • (x : ℤ × ℤ))) ∧
        ∀ φ, IsRayMap c x φ → ∀ f f',
          PolySpecializesTo g f f' → OperatorSpecializesTo g (ρ (φ f)) (ψ f') by
    choose ψ hψ using key
    refine ⟨fun p => if hp : p ≠ 0 then ψ ⟨p, hp⟩ else ψ ⟨(1, 0), by decide⟩, fun x hx => ?_⟩
    dsimp only
    rw [dif_pos x.2]
    exact hψ x hx
  intro x
  by_cases hx : 0 ≤ (x : ℤ × ℤ).1
  swap
  · exact ⟨(Algebra.ofId R _).comp (aeval fun _ => (0 : R)), fun h => absurd h hx⟩
  obtain ⟨φ₀, hφ₀, huniq⟩ :=
    existsUnique_isRayMap (t := t) (pow_ne_one_of_specializesTo hq hs) c x hx
  have hφk : ∀ k : ℕ, 0 < k → OperatorSpecializesTo g (ρ (φ₀ (powerSum L k)))
      (c' k • U ((k : ℤ) • (x : ℤ × ℤ))) := fun k hk => by
    have hk0 := mul_nonneg (Int.natCast_nonneg k) hx
    rw [rayMap_powerSum (pow_ne_one_of_specializesTo hq hs) hφ₀ hk hk0, map_smul]
    exact (hU (scale x k hk) hk0).smul (hc k hk)
  have hcomm : ∀ i j : ℕ, 0 < i → 0 < j →
      Commute (c' i • U ((i : ℤ) • (x : ℤ × ℤ)))
        (c' j • U ((j : ℤ) • (x : ℤ × ℤ))) := fun i j hi hj => by
    have hj' := (hφk j hj).mul (hφk i hi)
    rw [← map_mul, ← map_mul, mul_comm (powerSum L j)] at hj'
    have hi' := (hφk i hi).mul (hφk j hj)
    rw [← map_mul, ← map_mul] at hi'
    exact hi'.unique hj'
  obtain ⟨ψ, hψ, -⟩ := existsUnique_algHom_powerSum (K := R) _ hcomm
  refine ⟨ψ, fun _ => ⟨hψ, fun φ hφ => ?_⟩⟩
  obtain rfl := huniq φ hφ
  have hscalar : ∀ {a : L} {b : R}, SpecializesTo g a b →
      OperatorSpecializesTo g (algebraMap L (Module.End L (MvPolynomial ℕ L)) a)
        (algebraMap R (Module.End R (MvPolynomial ℕ R)) b) := fun hab x y hxy => by
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact hxy.smul hab
  have hh : ∀ j : ℕ, OperatorSpecializesTo g (ρ (φ (complete L (j : ℤ))))
      (ψ (complete R (j : ℤ))) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero =>
        rw [SymmetricFunction.complete_zero, SymmetricFunction.complete_zero]
        simp only [map_one]
        exact fun _ _ h => h
      | succ j =>
        have hL : complete L ((j + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : L)⁻¹ •
            ∑ i ∈ Finset.range (j + 1), powerSum L (i + 1) * complete L ((j - i : ℕ) : ℤ) := by
          rw [← succ_mul_complete, ← map_natCast (algebraMap L (MvPolynomial ℕ L)),
            ← Algebra.smul_def, inv_smul_smul₀ (Nat.cast_ne_zero.2 j.succ_ne_zero)]
        have hR : complete R ((j + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : R)⁻¹ •
            ∑ i ∈ Finset.range (j + 1), powerSum R (i + 1) * complete R ((j - i : ℕ) : ℤ) := by
          rw [← succ_mul_complete, ← map_natCast (algebraMap R (MvPolynomial ℕ R)),
            ← Algebra.smul_def, inv_smul_smul₀ (Nat.cast_ne_zero.2 j.succ_ne_zero)]
        rw [hL, hR, map_smul, map_smul, map_smul, map_sum, map_sum, map_sum]
        refine OperatorSpecializesTo.smul
          ((SpecializesTo.natCast _).inv (Nat.cast_ne_zero.2 j.succ_ne_zero)) fun a b hab => ?_
        simp only [LinearMap.sum_apply, map_mul, Module.End.mul_apply]
        refine PolySpecializesTo.sum fun i _ => ?_
        rw [hψ (i + 1) i.succ_pos]
        exact hφk (i + 1) i.succ_pos _ _ (ih (j - i) (by omega) a b hab)
  intro f f' hf
  obtain ⟨z, rfl, rfl⟩ := hf.exists_map
  induction z using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C]
    rw [← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, AlgHom.commutes]
    exact hscalar ⟨a.2, rfl⟩
  | add p p' hp hp' =>
    simp only [map_add]
    exact (hp (polySpecializesTo_map p)).add (hp' (polySpecializesTo_map p'))
  | mul_X p m hp =>
    simp only [map_mul, map_X]
    refine (hp (polySpecializesTo_map p)).mul ?_
    have h := hh (m + 1)
    rwa [SymmetricFunction.complete_succ, SymmetricFunction.complete_succ] at h

omit hq ht hs hα [CharZero R] in
/-- Iterated cablings specialise to the iterated cablings of the specialised ray maps. -/
theorem polySpecializesTo_cabling {c : ℕ → L}
    {ψ : ℤ × ℤ → (MvPolynomial ℕ R →ₐ[R] Module.End R (MvPolynomial ℕ R))} {xs : List Index}
    (hψ : ∀ x ∈ xs, ∀ φ, IsRayMap c x φ → ∀ f f',
      PolySpecializesTo g f f' → OperatorSpecializesTo g (ρ (φ f)) (ψ x f'))
    {φ : Index → MvPolynomial ℕ L →ₐ[L] nonnegative q t} (hφ : ∀ x ∈ xs, IsRayMap c x (φ x))
    {f : MvPolynomial ℕ L} {f' : MvPolynomial ℕ R} (hf : PolySpecializesTo g f f') :
    PolySpecializesTo g (xs.foldr (fun x G => ρ (φ x G) 1) f)
      ((xs.map fun x : Index => (x : ℤ × ℤ)).foldr (fun x a => ψ x a 1) f') := by
  induction xs with
  | nil => exact hf
  | cons x xs ih =>
    exact hψ x List.mem_cons_self _ (hφ x List.mem_cons_self) _ _
      (ih (fun y hy => hψ y (List.mem_cons_of_mem _ hy))
        fun y hy => hφ y (List.mem_cons_of_mem _ hy)) 1 1 polySpecializesTo_one

end SkeinStructure.Deformation

end
