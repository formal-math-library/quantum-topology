import Canon.Lemmas.FurtherProofs.SemistableCriterion.LineDegree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.LineSum

/-!
# Functions with few poles

At the points of a curve let `t x` be a scaling and `a x` a translation of the line, both trivial
at almost all points. If the orders of the scalings add up to more than twice the genus, then some
function `f` is such that the orders of `f + a x`, cut off at the orders of `t x`, have a positive
sum.

## Main result

* `CurveField.exists_degree_pos_of_lt_degree`
-/

open AlgebraicSet Module

namespace CurveField

variable {K : Type*} [Field K]

/-- A triangular change of coordinates of the plane. -/
def shearEquiv (t a : K) (ht : t ≠ 0) : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v := ![t * v 0 - a * v 1, v 1]
  map_add' v w := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
      ring
    · simp
  invFun v := ![(v 0 + a * v 1) / t, v 1]
  left_inv v := by
    ext i
    fin_cases i
    · simp [ht]
    · simp
  right_inv v := by
    ext i
    fin_cases i
    · simp [mul_div_cancel₀ _ ht]
    · simp

/-- The determinant of a triangular change of coordinates. -/
theorem det_shearEquiv (t a : K) (ht : t ≠ 0) : (Pi.basisFun K (Fin 2)).det
    ((Pi.basisFun K (Fin 2)).map (shearEquiv t a ht)) = t := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, shearEquiv]

variable {k : Type*} [Field k] [Algebra k K]

/-- The lattice of the columns of a triangular change of coordinates. -/
theorem mem_basisLattice_shearEquiv {t a : K} {ht : t ≠ 0} {x : Place k K} {v : Fin 2 → K} :
    v ∈ basisLattice ((Pi.basisFun K (Fin 2)).map (shearEquiv t a ht)) x ↔
      (v 0 + a * v 1) / t ∈ x.ring ∧ v 1 ∈ x.ring := by
  rw [mem_basisLattice, Fin.forall_fin_two]
  simp [shearEquiv]

/-- The degree of a divisor as a sum over all places. -/
theorem degree_eq_finsum (D : Place k K →₀ ℤ) : degree D = ∑ᶠ x, D x :=
  (finsum_eq_sum_of_support_subset _ fun _ hx => Finsupp.mem_support_iff.2 hx).symm

/-- The bound for the elements of a place that multiply a given element into its ring. -/
theorem eq_of_forall_ord_le_iff {x : Place k K} {z : K} {n : ℤ}
    (h : ∀ f : K, f ≠ 0 → (n ≤ ord x f ↔ f * z ∈ x.ring ∧ f ∈ x.ring)) :
    (z ∈ x.ring → n = 0) ∧ (z ∉ x.ring → n = -ord x z) := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 := (h (π ^ n) (zpow_ne_zero _ hπ0)).1 (by rw [ord_zpow, hπ, mul_one])
  constructor
  · intro hz
    have h2 := (h 1 one_ne_zero).2 ⟨by rwa [one_mul], one_mem _⟩
    have h3 := (mem_ring_iff x (zpow_ne_zero n hπ0)).1 h1.2
    rw [ord_one] at h2
    rw [ord_zpow, hπ, mul_one] at h3
    exact le_antisymm h2 h3
  · intro hz
    have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
    have h2 := (h z⁻¹ (inv_ne_zero hz0)).2 ⟨by rw [inv_mul_cancel₀ hz0]; exact one_mem _,
      (x.ring.mem_or_inv_mem z).resolve_left hz⟩
    have h3 := (mem_ring_iff x (mul_ne_zero (zpow_ne_zero n hπ0) hz0)).1 h1.1
    rw [ord_inv] at h2
    rw [ord_mul x (zpow_ne_zero n hπ0) hz0, ord_zpow, hπ, mul_one] at h3
    omega

variable [IsAlgClosed k] [IsCurveField k K]

/-- **A function with few poles.** -/
theorem exists_degree_pos_of_lt_degree {t a : Place k K → K} (ht : ∀ x, t x ≠ 0)
    (ht1 : {x | t x ≠ 1}.Finite) (ha : {x | a x ≠ 0}.Finite)
    (h : 2 * (genus k K : ℤ) < ∑ᶠ x, ord x (t x)) :
    ∃ (f : K) (m : Place k K →₀ ℤ), 0 < degree m ∧ ∀ x,
      ((f + a x) / t x ∈ x.ring → m x = ord x (t x)) ∧
      ((f + a x) / t x ∉ x.ring → m x = ord x (f + a x)) := by
  let b := Pi.basisFun K (Fin 2)
  let bx := fun x => b.map (shearEquiv (t x) (a x) (ht x))
  let L := fun x => basisLattice (bx x) x
  have hmem : ∀ x v, v ∈ L x ↔ (v 0 + a x * v 1) / t x ∈ x.ring ∧ v 1 ∈ x.ring :=
    fun x v => mem_basisLattice_shearEquiv
  have hfin : {x | L x ≠ basisLattice b x}.Finite := (ht1.union ha).subset fun x hx => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    refine hx (Submodule.ext fun v => (hmem x v).trans ?_)
    rw [mem_basisLattice, Fin.forall_fin_two, hn.1, hn.2, zero_mul, add_zero, div_one]
    simp [b]
  have hL : IsLatticeFamily L :=
    SatakeTheory.CoarseFunctor.Lambda.isLatticeFamily_of_exists_basis (fun x => ⟨bx x, rfl⟩) hfin
  obtain ⟨-, -, hchi⟩ := chi_eq b bx (fun _ => rfl) hfin
  let T := Finsupp.ofSupportFinite (fun x => ord x (t x)) (ht1.subset fun x hx h1 => hx (by
    change ord x (t x) = 0
    rw [h1, ord_one]))
  have hTd : degree T = ∑ᶠ x, ord x (t x) := degree_eq_finsum T
  have hdL : bundleDegree L = -degree T := by
    rw [bundleDegree, hchi, finrank_fin_fun, Fintype.card_fin, hTd]
    simp only [b, bx, det_shearEquiv]
    ring
  -- the line of largest degree
  obtain ⟨v, hv, hdeg⟩ := exists_bundleDegree_le hL
  obtain ⟨D, hD, hDv⟩ := exists_divisor_restrict hL hv
  rw [hdL, finrank_fin_fun, hD] at hdeg
  push_cast at hdeg
  have hord : ∀ x (f : K), f ≠ 0 →
      (-D x ≤ ord x f ↔ (f * v 0 + a x * (f * v 1)) / t x ∈ x.ring ∧ f * v 1 ∈ x.ring) :=
    fun x f hf => by
      have h1 := hDv x f
      rw [hmem, mem_ordGE, or_iff_right hf] at h1
      exact h1.symm
  have hv1 : v 1 ≠ 0 := fun h1 => by
    have hv0 : v 0 ≠ 0 := fun h0 => hv (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
    have h2 : degree D ≤ degree (principal (v 0) - T) := degree_mono fun x => by
      obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
      have h3 := ((hord x (π ^ (-D x)) (zpow_ne_zero _ hπ0)).1 (by
        rw [ord_zpow, hπ, mul_one])).1
      rw [h1, mul_zero, mul_zero, add_zero, mem_ring_iff x (div_ne_zero (mul_ne_zero
        (zpow_ne_zero _ hπ0) hv0) (ht x)), div_eq_mul_inv, ord_mul x (mul_ne_zero
        (zpow_ne_zero _ hπ0) hv0) (inv_ne_zero (ht x)), ord_inv, ord_mul x (zpow_ne_zero _ hπ0) hv0,
        ord_zpow, hπ] at h3
      change D x ≤ ord x (v 0) - ord x (t x)
      omega
    rw [degree_sub, degree_principal] at h2
    omega
  refine ⟨v 0 / v 1, (D - principal (v 1) + T : Place k K →₀ ℤ), ?_, fun x => ?_⟩
  · rw [SatakeTheory.CoarseFunctor.Lambda.degree_add, degree_sub, degree_principal]
    omega
  · have h1 := eq_of_forall_ord_le_iff (x := x) (z := (v 0 / v 1 + a x) / t x)
      (n := ord x (v 1) - D x) fun f hf => by
        have h2 := hord x (f / v 1) (div_ne_zero hf hv1)
        rw [div_mul_cancel₀ _ hv1, div_eq_mul_inv, ord_mul x hf (inv_ne_zero hv1), ord_inv] at h2
        rw [show f * ((v 0 / v 1 + a x) / t x) = (f * (v 1)⁻¹ * v 0 + a x * f) / t x by ring, ← h2]
        omega
    have h3 : (D - principal (v 1) + T : Place k K →₀ ℤ) x = D x - ord x (v 1) + ord x (t x) := rfl
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have := h1.1 h2
      omega
    · have h4 := h1.2 h2
      have h5 : (v 0 / v 1 + a x) ≠ 0 := fun h5 => h2 (by rw [h5, zero_div]; exact zero_mem _)
      rw [div_eq_mul_inv _ (t x), ord_mul x h5 (inv_ne_zero (ht x)), ord_inv] at h4
      omega

end CurveField
