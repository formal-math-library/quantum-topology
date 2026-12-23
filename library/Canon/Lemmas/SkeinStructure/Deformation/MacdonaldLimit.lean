/-
Macdonald functions at `q = t`.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.Lemmas.SkeinStructure.Deformation.RaySpecialisation
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SkeinStructure.Macdonald.Degrees
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Macdonald functions on the diagonal

For `q` and `t` with one value `u`, not a root of unity, the scalar product of Macdonald
specialises to that of Hall, in which the Schur functions are orthonormal.  So the Gram matrix
below a partition has a unit determinant among the regular elements: there is a Macdonald
function which is regular and has the Schur function as value.  Hence the vertical
operators of the representation specialise to operators diagonal on Schur functions.

## Main results

* `SkeinStructure.Deformation.exists_isMacdonaldFunction`,
  `SkeinStructure.Deformation.polySpecializesTo_of_isMacdonaldFunction`: the Macdonald function is
  regular, and its value is the Schur function.
* `SkeinStructure.Deformation.exists_operatorSpecializesTo_vertical`: the vertical operators.
* `SkeinStructure.Deformation.exists_specialisedRepresentation`: the specialised representation.
-/

noncomputable section

namespace SkeinStructure.Deformation

open MvPolynomial SymmetricFunction Finset

/-- Change of coefficients commutes with the expansion in Schur functions. -/
theorem schurBasis_repr_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (z : MvPolynomial ℕ S) (A : YoungDiagram) :
    (schurBasis T).repr (MvPolynomial.map f z) A = f ((schurBasis S).repr z A) := by
  classical
  conv_lhs => rw [← (schurBasis S).linearCombination_repr z, Finsupp.linearCombination_apply,
    map_finsuppSum]
  simp only [schurBasis_apply, smul_eq_C_mul, map_mul, map_C, map_schur]
  simp only [← smul_eq_C_mul, Finsupp.sum, map_sum, map_smul, ← schurBasis_apply,
    Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq',
    Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_ne_iff.1 h, map_zero]

variable {A L R : Type*} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L] [Field R]
  {g : A →+* R}

/-- Rational numbers specialise to themselves. -/
theorem SpecializesTo.ratCast [CharZero R] (c : ℚ) : SpecializesTo g (c : L) (c : R) := by
  rw [Rat.cast_def, Rat.cast_def, div_eq_mul_inv, div_eq_mul_inv]
  exact (SpecializesTo.intCast _).mul
    ((SpecializesTo.natCast _).inv (Nat.cast_ne_zero.2 c.den_ne_zero))

/-- The coefficients in Schur functions specialise with the polynomial. -/
theorem PolySpecializesTo.schurBasis_repr {x : MvPolynomial ℕ L} {y : MvPolynomial ℕ R}
    (h : PolySpecializesTo g x y) (B : YoungDiagram) :
    SpecializesTo g ((schurBasis L).repr x B) ((schurBasis R).repr y B) := by
  obtain ⟨z, rfl, rfl⟩ := h.exists_map
  rw [schurBasis_repr_map, schurBasis_repr_map]
  exact ⟨Subtype.coe_prop _, rfl⟩

/-- An operator specialises when it does on every Schur function. -/
theorem operatorSpecializesTo_of_schur {F : Module.End L (MvPolynomial ℕ L)}
    {G : Module.End R (MvPolynomial ℕ R)}
    (h : ∀ B, PolySpecializesTo g (F (schur L B)) (G (schur R B))) :
    OperatorSpecializesTo g F G := by
  classical
  intro x y hxy
  obtain ⟨z, rfl, rfl⟩ := hxy.exists_map
  rw [← (schurBasis _).linearCombination_repr z, Finsupp.linearCombination_apply, map_finsuppSum,
    map_finsuppSum, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine PolySpecializesTo.sum fun B _ => ?_
  simp only [schurBasis_apply, smul_eq_C_mul, map_mul, map_C, map_schur]
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul]
  exact (h B).smul ⟨Subtype.coe_prop _, rfl⟩

variable [CharZero R] [CharZero L] {q t : L} {u : R}
  (hq : SpecializesTo g q u) (ht : SpecializesTo g t u) (hu : ∀ k, 0 < k → u ^ k ≠ 1)

include hq ht hu

/-- The scalar product of two Schur functions takes the value `1` or `0`. -/
theorem specializesTo_schurPairing (B C : YoungDiagram) [Decidable (B = C)] :
    SpecializesTo g (schurPairing q t B C) (if B = C then 1 else 0) := by
  have hone : ∀ m : ℕ, SpecializesTo g ((1 - q ^ (m + 1)) / (1 - t ^ (m + 1))) (1 : R) :=
    fun m => by
    have hne : (1 : R) - u ^ (m + 1) ≠ 0 := sub_ne_zero.2 (hu _ m.succ_pos).symm
    simpa [hne, div_eq_mul_inv] using (SpecializesTo.one.sub (hq.pow (m + 1))).mul
      ((SpecializesTo.one.sub (ht.pow (m + 1))).inv hne)
  have hsum := SpecializesTo.sum (g := g) (s := (powerSumExpansion B).support) fun α _ =>
    (SpecializesTo.ratCast (L := L) ((powerSumExpansion B).coeff α *
      (powerSumExpansion C).coeff α * cycleTypeCentralizer α)).mul
      (SpecializesTo.prod (s := α.support) fun m _ => (hone m).pow (α m))
  simp only [one_pow, prod_const_one, mul_one] at hsum
  rw [← Rat.cast_sum] at hsum
  simp only [mul_assoc] at hsum
  rw [Macdonald.sum_coeff_mul_coeff_mul_centralizer, apply_ite (Rat.cast (K := R)), Rat.cast_one,
    Rat.cast_zero] at hsum
  simp only [schurPairing_eq, mul_assoc, Finsupp.prod]
  convert hsum

omit hq ht hu [CharZero R] [CharZero L] in
/-- There are finitely many diagrams at most `μ`. -/
theorem finite_dominanceLE (μ : YoungDiagram) :
    {ν : YoungDiagram | DominanceLE ν μ ∧ ν ≠ μ}.Finite := by
  refine Set.Finite.of_injOn (f := fun ν => ν.cells)
    (t := (((Finset.range μ.cells.card ×ˢ Finset.range μ.cells.card).powerset :
      Finset (Finset (ℕ × ℕ))) : Set (Finset (ℕ × ℕ))))
    (fun ν hν => ?_) (fun _ _ _ _ h => YoungDiagram.ext h) (Finset.finite_toSet _)
  obtain ⟨⟨hcard, -⟩, -⟩ := hν
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
  rintro ⟨i, j⟩ hij
  rw [YoungDiagram.mem_cells] at hij
  have hrow : (Finset.range (j + 1)).image (fun b => (i, b)) ⊆ ν.cells := by
    rintro _ h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    exact (YoungDiagram.mem_cells _).2
      (ν.up_left_mem le_rfl (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) hij)
  have hcol : (Finset.range (i + 1)).image (fun a => (a, j)) ⊆ ν.cells := by
    rintro _ h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact (YoungDiagram.mem_cells _).2
      (ν.up_left_mem (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) le_rfl hij)
  have h1 := (Finset.card_le_card hrow).trans hcard.le
  have h2 := (Finset.card_le_card hcol).trans hcard.le
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.1 h).2), Finset.card_range] at h1
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.1 h).1), Finset.card_range] at h2
  simp only [Finset.mem_product, Finset.mem_range]
  omega

/-- The diagrams below `μ` and the coefficients of its Macdonald function: the Gram matrix below
`μ` is a unit matrix among the regular elements. -/
theorem exists_macdonaldCoefficients (μ : YoungDiagram) :
    ∃ (s : Finset YoungDiagram) (c : YoungDiagram → L), (∀ ν, ν ∈ s ↔ DominanceLE ν μ ∧ ν ≠ μ) ∧
      (∀ ν ∈ s, SpecializesTo g (c ν) 0) ∧
      ∀ d : YoungDiagram → L,
        (∀ ν ∈ s, ∑ B ∈ s, d B * schurPairing q t B ν + schurPairing q t μ ν = 0) ↔
          ∀ ν ∈ s, d ν = c ν := by
  classical
  set s := (finite_dominanceLE μ).toFinset with hs_def
  have hs : ∀ ν, ν ∈ s ↔ DominanceLE ν μ ∧ ν ≠ μ := fun ν => by simp [hs_def]
  have hG := fun B C => specializesTo_schurPairing hq ht hu B C
  let O := regularSubring (L := L) g
  let GO : Matrix s s O := fun B C => ⟨schurPairing q t B.1 C.1, (hG B.1 C.1).1⟩
  let bO : s → O := fun C => ⟨-schurPairing q t μ C.1, neg_mem (hG μ C.1).1⟩
  have hGspec : GO.map (specializeHom g) = 1 := by
    ext B C
    rw [Matrix.map_apply, Matrix.one_apply]
    refine (hG B.1 C.1).2.trans ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext h1) h2
    · exact absurd (congrArg Subtype.val h2) h1
    · rfl
  have hdet : IsUnit GO.det := by
    have h1 : SpecializesTo g ((GO.det : O) : L) (1 : R) :=
      ⟨GO.det.2, by rw [RingHom.map_det, RingHom.mapMatrix_apply, hGspec, Matrix.det_one]⟩
    have h2 := h1.inv one_ne_zero
    refine IsUnit.of_mul_eq_one ⟨_, h2.1⟩ (Subtype.ext (mul_inv_cancel₀ ?_))
    intro e
    rw [e] at h1
    exact one_ne_zero (h1.unique SpecializesTo.zero)
  let cO : s → O := Matrix.vecMul bO GO⁻¹
  refine ⟨s, fun ν => if h : ν ∈ s then (cO ⟨ν, h⟩ : L) else 0, hs, fun ν hν => ?_, fun d => ?_⟩
  · simp only [dif_pos hν]
    refine ⟨(cO ⟨ν, hν⟩).2, ?_⟩
    show specializeHom g (cO ⟨ν, hν⟩) = 0
    simp only [cO, Matrix.vecMul, dotProduct, map_sum, map_mul]
    refine sum_eq_zero fun C _ => ?_
    have hb : specializeHom g (bO C) = 0 := by
      have h := hG μ C.1
      rw [if_neg ((hs C.1).1 C.2).2.symm] at h
      exact h.neg.2.trans neg_zero
    rw [hb, zero_mul]
  have hc : Matrix.vecMul (fun B : s => (cO B : L)) (GO.map O.subtype) = fun C => (bO C : L) := by
    funext C
    have h := congrArg (fun w => ((w C : O) : L))
      ((Matrix.vecMul_vecMul bO GO⁻¹ GO).trans
        (by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.vecMul_one]))
    simpa [cO, Matrix.vecMul, dotProduct] using h
  have hdetL : (GO.map O.subtype).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun e => hdet.ne_zero (Subtype.ext e)
  have hd : (∀ ν ∈ s, ∑ B ∈ s, d B * schurPairing q t B ν + schurPairing q t μ ν = 0) ↔
      Matrix.vecMul (fun B : s => d B) (GO.map O.subtype) = fun C => (bO C : L) := by
    constructor
    · intro h
      funext C
      have := h C.1 C.2
      rw [← sum_coe_sort] at this
      exact eq_neg_of_add_eq_zero_left this
    · intro h ν hν
      have := congrFun h ⟨ν, hν⟩
      rw [← sum_coe_sort]
      exact add_eq_zero_iff_eq_neg.2 this
  rw [hd]
  constructor
  · intro h ν hν
    have hzero : Matrix.vecMul (fun B : s => d B - (cO B : L)) (GO.map O.subtype) = 0 := by
      rw [show (fun B : s => d B - (cO B : L)) = (fun B : s => d B) - fun B : s => (cO B : L) from
        rfl, Matrix.sub_vecMul, h, hc, sub_self]
    simp only [dif_pos hν]
    exact sub_eq_zero.1 (congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdetL hzero) ⟨ν, hν⟩)
  · intro h
    rw [show (fun B : s => d B) = fun B : s => (cO B : L) from
      funext fun B => (h B.1 B.2).trans (dif_pos B.2), hc]

/-- There is a Macdonald function with regular coefficients whose value is the Schur function. -/
theorem exists_isMacdonaldFunction (μ : YoungDiagram) :
    ∃ P, IsMacdonaldFunction q t μ P ∧ PolySpecializesTo g P (schur R μ) := by
  classical
  obtain ⟨s, c, hs, hspec, hc⟩ := exists_macdonaldCoefficients hq ht hu μ
  have hμ : μ ∉ s := fun h => ((hs μ).1 h).2 rfl
  set d : YoungDiagram → L := fun ν => if ν = μ then 1 else c ν with hd
  let e : YoungDiagram →₀ L := Finsupp.indicator (insert μ s) fun ν _ => d ν
  have hin : ∀ ν ∈ insert μ s, e ν = d ν := fun ν h => Finsupp.indicator_of_mem h _
  have hsupp : e.support ⊆ insert μ s := Finsupp.support_indicator_subset _ _
  have ht1 : ∀ k : ℕ, t ^ (k + 1) ≠ 1 := fun k h =>
    hu (k + 1) k.succ_pos ((h ▸ ht.pow (k + 1)).unique SpecializesTo.one)
  refine ⟨∑ ν ∈ insert μ s, d ν • schur L ν,
    isMacdonaldFunction_of_coeff ht1 e ⟨?_, fun ν hν => ?_, fun ν hle hne => ?_⟩ ?_ ?_, ?_⟩
  · rw [hin μ (mem_insert_self μ s)]
    exact if_pos rfl
  · rcases mem_insert.1 (hsupp hν) with rfl | h
    · exact ⟨rfl, fun _ => le_rfl⟩
    · exact ((hs ν).1 h).1
  · rw [Finsupp.sum_of_support_subset e hsupp (fun B a => a * schurPairing q t B ν)
      (fun _ _ => zero_mul _), sum_insert hμ,
      hin μ (mem_insert_self μ s), show d μ = 1 from if_pos rfl, one_mul, add_comm]
    refine (congrArg (· + schurPairing q t μ ν) (sum_congr rfl fun B hB => ?_)).trans
      ((hc c).2 (fun _ _ => rfl) ν ((hs ν).2 ⟨hle, hne⟩))
    rw [hin B (mem_insert_of_mem hB), show d B = c B from if_neg fun h : B = μ => hμ (h ▸ hB)]
  · rw [Finsupp.sum_of_support_subset e hsupp (fun ν a => a • schur L ν) (fun _ _ => zero_smul L _)]
    exact sum_congr rfl fun ν h => by rw [hin ν h]
  · rintro c' ⟨h1, h2, h3⟩
    have hsub : c'.support ⊆ insert μ s := fun B hB => mem_insert.2
      (or_iff_not_imp_left.2 fun hne => (hs B).2 ⟨h2 B hB, hne⟩)
    have heq := (hc c').1 fun ν hν => by
      have h := h3 ν ((hs ν).1 hν).1 ((hs ν).1 hν).2
      rwa [Finsupp.sum_of_support_subset c' hsub (fun B a => a * schurPairing q t B ν)
        (fun _ _ => zero_mul _), sum_insert hμ, h1, one_mul, add_comm] at h
    refine Finsupp.ext fun B => ?_
    by_cases hB : B ∈ insert μ s
    · rw [hin B hB]
      rcases mem_insert.1 hB with rfl | hB'
      · rw [h1, hd]; exact (if_pos rfl).symm
      · rw [heq B hB']; exact (if_neg fun h : B = μ => hμ (h ▸ hB')).symm
    · rw [Finsupp.notMem_support_iff.1 fun h => hB (hsub h),
        Finsupp.notMem_support_iff.1 fun h => hB (hsupp h)]
  · have h : PolySpecializesTo g (∑ ν ∈ insert μ s, d ν • schur L ν)
        (∑ ν ∈ insert μ s, (if ν = μ then (1 : R) else 0) • schur R ν) :=
      PolySpecializesTo.sum fun ν hν => (polySpecializesTo_schur ν).smul (by
        rcases mem_insert.1 hν with rfl | hν
        · simp only [hd, if_pos rfl]
          exact SpecializesTo.one
        · have hne : ν ≠ μ := ((hs ν).1 hν).2
          simp only [hd, if_neg hne]
          exact hspec ν hν)
    simpa [sum_insert hμ, Finset.sum_ite_eq', hμ] using h

/-- The Macdonald function has regular coefficients, and its value is the Schur function. -/
theorem polySpecializesTo_of_isMacdonaldFunction {μ : YoungDiagram} {P : MvPolynomial ℕ L}
    (hP : IsMacdonaldFunction q t μ P) : PolySpecializesTo g P (schur R μ) := by
  obtain ⟨P', ⟨_, _, c', hc', hP', _⟩, hspec⟩ := exists_isMacdonaldFunction hq ht hu μ
  obtain ⟨_, _, c, _, hP, huniq⟩ := hP
  rwa [hP, ← huniq c' hc', ← hP']

open EllipticHall EllipticHall.HallAlgebra in
/-- A vertical generator of the representation specialises to an operator diagonal on Schur
functions. -/
theorem exists_operatorSpecializesTo_vertical
    {ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation q t ρ) (hu' : u ≠ 0) {k : ℤ} {x : Index}
    (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxk : (x : ℤ × ℤ) = (0, k)) :
    ∃ G, OperatorSpecializesTo g (ρ (nonnegativeU q t x hx)) G ∧
      ∀ μ, G (schur R μ) = verticalEigenvalue u u μ k • schur R μ := by
  classical
  set G : Module.End R (MvPolynomial ℕ R) :=
    (schurBasis R).constr R fun μ => verticalEigenvalue u u μ k • schur R μ with hG_def
  have hG : ∀ μ, G (schur R μ) = verticalEigenvalue u u μ k • schur R μ := fun μ => by
    conv_lhs => rw [hG_def, ← schurBasis_apply, Module.Basis.constr_basis]
  refine ⟨G, operatorSpecializesTo_of_schur fun μ => ?_, hG⟩
  induction hn : Macdonald.rowPotential μ using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
  subst hn
  obtain ⟨P, hP, hPs⟩ := exists_isMacdonaldFunction hq ht hu μ
  have hPmac := hρ.vertical k x hx hxk μ P hP
  obtain ⟨e, he, hle, hPe, -⟩ := exists_coeff_of_isMacdonaldFunction hP
  have hrest : P = schur L μ + ∑ ν ∈ e.support.erase μ, e ν • schur L ν := by
    rw [hPe, Finsupp.sum, ← add_sum_erase _ _ (Finsupp.mem_support_iff.2 (he ▸ one_ne_zero)), he,
      one_smul]
  have he0 : ∀ ν ∈ e.support.erase μ, SpecializesTo g (e ν) 0 := fun ν hν => by
    have h := hPs.schurBasis_repr ν
    rw [hPe, Finsupp.sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h
    simp only [map_smul, ← schurBasis_apply, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq'] at h
    rwa [if_pos (mem_of_mem_erase hν), if_neg (ne_of_mem_erase hν).symm] at h
  have heig : SpecializesTo g (verticalEigenvalue q t μ k) (verticalEigenvalue u u μ k) := by
    rw [verticalEigenvalue_eq, verticalEigenvalue_eq]
    refine (SpecializesTo.intCast _).mul (SpecializesTo.sum fun b _ => ?_)
    have hb := ((hq.inv hu').pow b.2).mul (ht.pow b.1)
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · simpa only [zpow_natCast] using hb.pow m
    · simpa only [zpow_neg, zpow_natCast] using
        (hb.pow m).inv (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu'))
          (pow_ne_zero _ hu')))
  have hlow : ∀ ν ∈ e.support.erase μ,
      PolySpecializesTo g (ρ (nonnegativeU q t x hx) (schur L ν)) (G (schur R ν)) := fun ν hν => by
    have hνμ := hle ν (mem_of_mem_erase hν)
    obtain ⟨hle', heq⟩ := Macdonald.rowPotential_le hνμ
    exact ih _ (hle'.lt_of_ne fun e => ne_of_mem_erase hν (heq e.ge)) ν rfl
  have hsum := PolySpecializesTo.sum fun ν hν => (hlow ν hν).smul (he0 ν hν)
  have h := (hPs.smul heig).sub hsum
  simp only [zero_smul, sum_const_zero, sub_zero, ← hPmac] at h
  rw [hG μ]
  convert h using 1
  rw [hrest, map_add, map_sum]
  simp only [map_smul, add_sub_cancel_right]

open EllipticHall EllipticHall.HallAlgebra in
omit [CharZero L] [CharZero R] hq ht hu in
/-- The horizontal generator specialises to a multiple of multiplication by `p₁`. -/
theorem operatorSpecializesTo_horizontal (hq : SpecializesTo g q u) (hu' : u ≠ 0) (hu1 : u ≠ 1)
    (hq0 : q⁻¹ - 1 ≠ 0) {ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation q t ρ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hx1 : (x : ℤ × ℤ) = (1, 0)) :
    OperatorSpecializesTo g (ρ (nonnegativeU q t x hx))
      ((u⁻¹ - 1)⁻¹ • LinearMap.mulLeft R (powerSum R 1)) := by
  have h : ρ (nonnegativeU q t x hx) = (q⁻¹ - 1)⁻¹ • LinearMap.mulLeft L (powerSum L 1) :=
    LinearMap.ext fun f => by
      rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, ← hρ.horizontal x hx hx1 f, smul_smul,
        inv_mul_cancel₀ hq0, one_smul]
  rw [h]
  exact (operatorSpecializesTo_mulLeft (polySpecializesTo_powerSum 1)).smul
    (((hq.inv hu').sub SpecializesTo.one).inv (sub_ne_zero.2 fun e => hu1 (inv_eq_one.1 e)))

open EllipticHall EllipticHall.HallAlgebra in
omit hq ht hu in
/-- The specialised family of the representation at `q = t = s²`, with its values on the two
lines. -/
theorem exists_specialisedRepresentation {s : Rˣ}
    (hq : SpecializesTo g q ((s : R) ^ 2)) (ht : SpecializesTo g t ((s : R) ^ 2))
    (hs : ∀ k : ℤ, k ≠ 0 → s ^ k ≠ 1) (hα : ∀ i, 0 < i → alpha q t i ≠ 0)
    {ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation q t ρ) :
    ∃ U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R),
      (∀ (z : Index) (hz : 0 ≤ (z : ℤ × ℤ).1),
        OperatorSpecializesTo g (ρ (nonnegativeU _ _ z hz)) (U z)) ∧
      (∀ a, (((s : R) ^ 2)⁻¹ - 1) • U (1, 0) a = powerSum R 1 * a) ∧
      ∀ (k : ℤ), k ≠ 0 → ∀ μ, U (0, k) (schur R μ) =
        verticalEigenvalue ((s : R) ^ 2) ((s : R) ^ 2) μ k • schur R μ := by
  have hu : ∀ k : ℕ, 0 < k → ((s : R) ^ 2) ^ k ≠ 1 := fun k hk e =>
    hs ((2 * k : ℕ) : ℤ) (by omega) (Units.ext (by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, e, Units.val_one]))
  have hs0 : ((s : R) ^ 2) ≠ 0 := pow_ne_zero _ s.ne_zero
  have hs1 : ((s : R) ^ 2) ≠ 1 := fun e => hu 1 one_pos (by rw [pow_one, e])
  have hq0 : q⁻¹ - 1 ≠ 0 := fun e => hs1 (SpecializesTo.unique
    (by simpa [inv_eq_one.1 (sub_eq_zero.1 e)] using hq) (SpecializesTo.one (L := L)))
  have hV := fun k (x : Index) hx hxk =>
    exists_operatorSpecializesTo_vertical hq ht hu hρ hs0 (k := k) (x := x) hx hxk
  have hH := fun (x : Index) hx hx1 =>
    operatorSpecializesTo_horizontal hq hs0 hs1 hq0 hρ (x := x) hx hx1
  obtain ⟨U, hU⟩ := exists_specialisedFamily (ρ := ρ) hq ht hs hα fun x hx h => by
    rcases h with h | h
    · obtain ⟨G, hG, -⟩ := hV (x : ℤ × ℤ).2 x hx (Prod.ext h rfl)
      exact ⟨G, hG⟩
    · exact ⟨_, hH x hx h⟩
  refine ⟨U, hU, fun a => ?_, fun k hk μ => ?_⟩
  · rw [(hU ⟨(1, 0), by simp⟩ zero_le_one).unique (hH ⟨(1, 0), by simp⟩ zero_le_one rfl),
      LinearMap.smul_apply, smul_inv_smul₀ (sub_ne_zero.2 fun e => hs1 (inv_eq_one.1 e)),
      LinearMap.mulLeft_apply]
  · obtain ⟨G, hG, hG'⟩ := hV k ⟨(0, k), by simp [hk]⟩ le_rfl rfl
    rw [(hU ⟨(0, k), by simp [hk]⟩ le_rfl).unique hG, hG']

end SkeinStructure.Deformation

end
