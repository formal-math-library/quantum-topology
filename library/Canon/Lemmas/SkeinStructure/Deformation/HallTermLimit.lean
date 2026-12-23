/-
The terms of the commutation relations on the diagonal.
-/
import Canon.Lemmas.EllipticHall.QuantumTorus
import Canon.Lemmas.SkeinStructure.Deformation.Specialisation
import Canon.Lemmas.SkeinStructure.EllipticHall.Generation
import Mathlib.Algebra.CharZero.Defs

/-!
# The terms `θ / α₁` at `q = t = s²`

When `q` and `t` take the value `s²`, every constant `α_i` takes the value `0` and `α_d / α₁` the
value `[d]²`.  So `θ_z / α₁` takes the value `[d(z)]² u_z`, as soon as the shorter generators on the
line of `z` are regular.

## Main results

* `SkeinStructure.Deformation.specializesTo_alpha_div`: the value of `α_d / α₁`.
* `SkeinStructure.Deformation.operatorSpecializesTo_hallTerm`: the value of `θ_z / α₁`.
* `SkeinStructure.Deformation.operatorSpecializesTo_gen`: the value of `u_z` from that of
  `θ_z / α₁`.
-/

noncomputable section

namespace SkeinStructure.Deformation

open EllipticHall Finset

variable {A L R : Type*} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L] [Field R]
  [CharZero R] {g : A →+* R} {q t : L} {s : Rˣ}
  (hq : SpecializesTo g q ((s : R) ^ 2)) (ht : SpecializesTo g t ((s : R) ^ 2))
  (hs : ∀ k : ℤ, k ≠ 0 → s ^ k ≠ 1)

include hq ht

/-- The constants `α_i` vanish on the diagonal. -/
theorem specializesTo_alpha (i : ℕ) : SpecializesTo g (alpha q t i) 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa [alpha] using SpecializesTo.zero (g := g) (L := L)
  have hw : SpecializesTo g (q⁻¹ * t) (((s : R) ^ 2)⁻¹ * (s : R) ^ 2) :=
    (hq.inv (pow_ne_zero _ s.ne_zero)).mul ht
  rw [inv_mul_cancel₀ (pow_ne_zero _ s.ne_zero)] at hw
  have h := (((SpecializesTo.one.sub (hq.pow i)).mul
    (SpecializesTo.one.sub ((ht.inv (pow_ne_zero _ s.ne_zero)).pow i))).mul
    (SpecializesTo.one.sub (hw.pow i))).mul
      ((SpecializesTo.natCast i).inv (Nat.cast_ne_zero.2 hi.ne'))
  simp only [one_pow, sub_self, mul_zero, zero_mul] at h
  rwa [← div_eq_mul_inv] at h

include hs

/-- The quotient `α_d / α₁` takes the value `[d]²`. -/
theorem specializesTo_alpha_div (hα : alpha q t 1 ≠ 0) {d : ℕ} (hd : 0 < d) :
    SpecializesTo g (alpha q t d / alpha q t 1) (QuantumGroup.qInt s d ^ 2) := by
  set w := q⁻¹ * t with hw_def
  have hs2 : ((s : R) ^ 2) ≠ 0 := pow_ne_zero _ s.ne_zero
  have hne : ∀ k : ℕ, 0 < k → (1 : R) - ((s : R) ^ 2) ^ k ≠ 0 := fun k hk =>
    sub_ne_zero.2 fun e => hs (2 * k : ℕ) (by exact_mod_cast (by omega : 2 * k ≠ 0))
      (Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, ← e, Units.val_one]))
  have hw : SpecializesTo g w (1 : R) := by
    have := (hq.inv hs2).mul ht
    rwa [inv_mul_cancel₀ hs2] at this
  have hgeom : SpecializesTo g (∑ l ∈ range d, w ^ l) (d : R) := by
    simpa using SpecializesTo.sum (s := range d) fun l _ => hw.pow l
  have e1 : (1 : R) - ((s : R) ^ 2)⁻¹ ≠ 0 := sub_ne_zero.2 fun e =>
    hne 1 one_pos (by rw [pow_one, inv_eq_one.1 e.symm, sub_self])
  have h := (((SpecializesTo.one.sub (hq.pow d)).mul
    (SpecializesTo.one.sub ((ht.inv hs2).pow d))).mul
      (((SpecializesTo.one.sub hq).mul (SpecializesTo.one.sub (ht.inv hs2))).inv
        (mul_ne_zero (by simpa using hne 1 one_pos) e1))).mul
      (hgeom.mul ((SpecializesTo.natCast (L := L) d).inv (Nat.cast_ne_zero.2 hd.ne')))
  convert h using 1
  · simp only [alpha, pow_one, Nat.cast_one, div_one, ← hw_def] at hα ⊢
    rw [show (1 : L) - w ^ d = (1 - w) * ∑ l ∈ range d, w ^ l from (mul_neg_geom_sum w d).symm]
    have hw0 : 1 - w ≠ 0 := right_ne_zero_of_mul hα
    generalize (∑ l ∈ range d, w ^ l) = G
    field_simp
  · have hd' := qDiff_one_mul_qInt s d
    have h1 : qDiff s 1 ≠ 0 := fun e => hs 2 two_ne_zero (by
      rw [qDiff, sub_eq_zero, Units.val_inj] at e
      rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add]
      nth_rewrite 2 [e]
      rw [← zpow_add, add_neg_cancel, zpow_zero])
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hd.ne' : (d : R) ≠ 0), mul_one,
      eq_mul_inv_iff_mul_eq₀ (mul_ne_zero (by simpa using hne 1 one_pos) e1)]
    simp only [qDiff, zpow_neg, zpow_natCast, zpow_one, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val] at hd' h1
    generalize QuantumGroup.qInt (R := R) s d = Q at hd'
    have hsd : ((s : R) ^ d) ≠ 0 := pow_ne_zero _ s.ne_zero
    rw [inv_pow, pow_right_comm (s : R) 2 d]
    field_simp at hd' ⊢
    linear_combination
      -(((s : R) ^ 2 - 1) * Q * (s : R) ^ d + (((s : R) ^ d) ^ 2 - 1) * (s : R)) * hd'

variable {ι : Type*} {φ : FreeAlgebra L Index →ₐ[L] Module.End L (MvPolynomial ι L)}

/-- Apart from the term of `u_z` the element `θ_z / α₁` vanishes on the diagonal. -/
theorem operatorSpecializesTo_hallTerm_sub (hα : alpha q t 1 ≠ 0)
    (z : Index) (hreg : ∀ (r : ℕ) (hr : 0 < r), r < deg (z : ℤ × ℤ) →
      ∃ G, OperatorSpecializesTo g (φ (gen (scale (primitiveIndex z) r hr))) G) :
    OperatorSpecializesTo g
      (φ (hallTerm q t z) - (alpha q t (deg (z : ℤ × ℤ)) / alpha q t 1) • φ (gen z)) 0 := by
  rw [hallTerm_of_ne q t hα, theta, expCoeff_eq_add_sum q t _ (deg_pos z.2), map_smul, map_add,
    map_smul, scale_primitiveIndex, smul_add, smul_smul, ← div_eq_inv_mul, add_sub_cancel_left,
    map_sum, smul_sum]
  intro x y hxy
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  suffices hzero : ∀ c ∈ (univ.erase (Composition.single _ (deg_pos z.2)) :
      Finset (Composition (deg (z : ℤ × ℤ)))), PolySpecializesTo g
        (((alpha q t 1)⁻¹ • φ ((c.length.factorial : L)⁻¹ • (List.ofFn fun j =>
          alpha q t (c.blocksFun j) •
            gen (scale (primitiveIndex z) (c.blocksFun j) (c.one_le_blocksFun j))).prod)) x) 0 by
    simpa using PolySpecializesTo.sum hzero
  intro c hc
  obtain ⟨hpos, hlt⟩ : (∀ j, 0 < c.blocksFun j) ∧ ∀ j, c.blocksFun j < deg (z : ℤ × ℤ) :=
    ⟨c.one_le_blocksFun, (Composition.ne_single_iff (deg_pos z.2)).1 (ne_of_mem_erase hc)⟩
  have hlen : 2 ≤ c.length := by
    by_contra hc'
    have h0 := c.length_pos_of_pos (deg_pos z.2)
    exact ne_of_mem_erase hc ((Composition.eq_single_iff_length _).2 (by omega))
  let F : Fin c.length → Module.End L (MvPolynomial ι L) := fun j =>
    alpha q t (c.blocksFun j) • φ (gen (scale (primitiveIndex z) (c.blocksFun j) (hpos j)))
  have hF : ∀ j, OperatorSpecializesTo g (F j) 0 := fun j => by
    obtain ⟨G, hG⟩ := hreg _ (hpos j) (hlt j)
    simpa using hG.smul (specializesTo_alpha hq ht (c.blocksFun j))
  have hprod : ∀ (l : List (Fin c.length)), l ≠ [] →
      OperatorSpecializesTo g (l.map F).prod 0 := by
    intro l hl
    induction l with
    | nil => exact absurd rfl hl
    | cons a l ih =>
      rcases eq_or_ne l [] with rfl | hl'
      · simpa using hF a
      · simpa using (hF a).mul (ih hl')
  obtain ⟨j₀, l, hl, hlist⟩ : ∃ (j₀ : Fin c.length) (l : List (Fin c.length)),
      l ≠ [] ∧ List.finRange c.length = j₀ :: l := by
    rcases e : List.finRange c.length with _ | ⟨a, _ | ⟨b, l⟩⟩
    · have := congrArg List.length e
      rw [List.length_finRange, List.length_nil] at this
      omega
    · have := congrArg List.length e
      rw [List.length_finRange, List.length_singleton] at this
      omega
    · exact ⟨a, b :: l, List.cons_ne_nil _ _, rfl⟩
  obtain ⟨G, hG⟩ := hreg _ (hpos j₀) (hlt j₀)
  have hfac : SpecializesTo g ((c.length.factorial : L)⁻¹) ((c.length.factorial : R)⁻¹) :=
    (SpecializesTo.natCast _).inv (Nat.cast_ne_zero.2 c.length.factorial_ne_zero)
  have h := ((hG.smul (specializesTo_alpha_div hq ht hs hα (hpos j₀))).mul
    (hprod l hl)).smul hfac
  rw [mul_zero, smul_zero] at h
  convert h x y hxy using 2
  · rw [map_smul, map_list_prod, List.map_ofFn, List.ofFn_eq_map, hlist, List.map_cons,
      List.prod_cons, smul_comm, div_eq_inv_mul, mul_smul, smul_mul_assoc]
    simp [Function.comp_def, F]
  · rfl

/-- The value of `θ_z / α₁` is `[d(z)]² u_z`. -/
theorem operatorSpecializesTo_hallTerm (hα : alpha q t 1 ≠ 0)
    (z : Index) {ψ : FreeAlgebra R Index →ₐ[R] Module.End R (MvPolynomial ι R)}
    (hz : OperatorSpecializesTo g (φ (gen z)) (ψ (gen z)))
    (hreg : ∀ (r : ℕ) (hr : 0 < r), r < deg (z : ℤ × ℤ) →
      ∃ G, OperatorSpecializesTo g (φ (gen (scale (primitiveIndex z) r hr))) G) :
    OperatorSpecializesTo g (φ (hallTerm q t z)) (ψ (diagonalTerm s z)) := by
  have h := (operatorSpecializesTo_hallTerm_sub hq ht hs hα z hreg).add
    (hz.smul (specializesTo_alpha_div hq ht hs hα (deg_pos z.2)))
  rw [sub_add_cancel, zero_add] at h
  rwa [diagonalTerm, map_smul]

/-- The value of `u_z` from that of `θ_z / α₁`. -/
theorem operatorSpecializesTo_gen (hα : ∀ i, 0 < i → alpha q t i ≠ 0)
    (z : Index) {G : Module.End R (MvPolynomial ι R)}
    (hθ : OperatorSpecializesTo g (φ (hallTerm q t z)) G)
    (hreg : ∀ (r : ℕ) (hr : 0 < r), r < deg (z : ℤ × ℤ) →
      ∃ G', OperatorSpecializesTo g (φ (gen (scale (primitiveIndex z) r hr))) G') :
    OperatorSpecializesTo g (φ (gen z))
      ((QuantumGroup.qInt s (deg (z : ℤ × ℤ)) ^ 2)⁻¹ • G) := by
  have hd := deg_pos z.2
  have hd0 : QuantumGroup.qInt (R := R) s (deg (z : ℤ × ℤ)) ≠ 0 := fun e => by
    have h := qDiff_one_mul_qInt s (deg (z : ℤ × ℤ))
    rw [e, mul_zero, qDiff, eq_comm, sub_eq_zero, Units.val_inj] at h
    refine hs (deg (z : ℤ × ℤ) + deg (z : ℤ × ℤ)) (by omega) ?_
    rw [zpow_add]
    nth_rewrite 2 [h]
    rw [← zpow_add, add_neg_cancel, zpow_zero]
  have hsc := (specializesTo_alpha_div hq ht hs (hα 1 one_pos) hd).inv (pow_ne_zero 2 hd0)
  have h := (hθ.sub (operatorSpecializesTo_hallTerm_sub hq ht hs (hα 1 one_pos) z hreg)).smul hsc
  rwa [sub_sub_cancel, sub_zero, smul_smul,
    inv_mul_cancel₀ (div_ne_zero (hα _ hd) (hα 1 one_pos)), one_smul] at h

end SkeinStructure.Deformation

end
