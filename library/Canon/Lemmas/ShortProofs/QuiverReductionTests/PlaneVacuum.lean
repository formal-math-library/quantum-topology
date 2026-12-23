/-
A vector of the quantum plane killed by a moment ideal, and a Frobenius image that is not.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.Equivariance
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PlaneDerivation
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.SingleEdge
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence
import Canon.Lemmas.ChainFactorization.QuiverMomentMap

/-!
# The plane at which `Fr(x₀²)` is moved out of the moment ideal by `E^(ℓ)`

For an arrow from a line to a plane and `ξ = (1, q²)`, the algebra acts on the quantum plane and
the moment ideal kills one, at which the image of `x₀ x₁` under quantum Frobenius is a monomial.
So the image of `x₀²` is fixed by the small quantum group, and `E^(ℓ)` takes it outside the ideal.
The file uses the moment ideal only, not the reduction built on it.

## Main results

* `ShortProofs.QuiverReductionTests.exists_plane_vacuum`: the representation and the vector.
* `ShortProofs.QuiverReductionTests.frobenius_square`: the value, the fixed point and the move.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum Matrix
open scoped Kronecker

namespace ShortProofs.QuiverReductionTests

section Model

variable (q : ℂˣ)

/-- Left multiplication by the two generators of the plane. -/
def planeRow : Matrix (Fin 1) (Fin 2) (Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ)) :=
  Matrix.of fun _ j => planeOp q j

/-- The two twisted derivations, normalised as the reverse arrow. -/
def planeColumn : Matrix (Fin 2) (Fin 1) (Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ)) :=
  Matrix.of fun i _ => (q : ℂ) • derOp q i

/-- Multiplication of a monomial of degree `n` by `q ^ (-2 n)`. -/
def degreeInv : Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun m : Fin 2 → ℕ =>
    Finsupp.single m (((q : ℂ) ^ 2) ^ (m 0 + m 1))⁻¹

/-- The degree above the first and above the second exponent. -/
theorem degAbove_fin_two (m : Fin 2 → ℕ) : degAbove m 0 = m 1 ∧ degAbove m 1 = 0 := by
  constructor
  · rw [degAbove, show Finset.Ioi (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
  · rw [degAbove, show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.sum_empty]

/-- `1 + c X D` multiplies a monomial of degree `n` by `q ^ (2 n)`. -/
theorem sourceFactor_single (m : Fin 2 → ℕ) (r : ℂ) :
    (1 + ((q : ℂ) - (↑q⁻¹ : ℂ)) • (planeRow q * planeColumn q) :
        Matrix (Fin 1) (Fin 1) (Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ))) 0 0 (Finsupp.single m r) =
      Finsupp.single m (r * ((q : ℂ) ^ 2) ^ (m 0 + m 1)) := by
  have h : ∀ j : Fin 2, planeOp q j (derOp q j (Finsupp.single m r)) =
      Finsupp.single m (r * (q : ℂ) ^ (2 * degAbove m j) * qSqInt q (m j)) := by
    intro j
    rw [derOp_single, planeOp_single]
    rcases eq_or_ne (m j) 0 with h | h
    · simp [derCoeff_eq_zero q h, h, qSqInt]
    · rw [show m - Pi.single j 1 + Pi.single j 1 = m from funext fun a => by
          rcases eq_or_ne a j with rfl | ha <;> simp [*]; omega,
        show degAbove (m - Pi.single j 1) j = degAbove m j from
          Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_Ioi.1 ha).ne'],
        derCoeff, two_mul, pow_add]
      ring_nf
  obtain ⟨h0, h1⟩ := degAbove_fin_two m
  simp only [planeRow, planeColumn, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply_eq, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, map_smul, smul_add, h,
    Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
  congr 1
  have e : ((q : ℂ) - ↑q⁻¹) * (q : ℂ) = (q : ℂ) ^ 2 - 1 := by
    rw [sub_mul, Units.inv_mul]; ring
  have e0 := sub_one_mul_qSqInt q (m 0)
  have e1 := sub_one_mul_qSqInt q (m 1)
  rw [h0, h1, pow_add, pow_mul]
  linear_combination r * ((q : ℂ) ^ 2) ^ m 1 * e0 + r * e1 +
    r * (((q : ℂ) ^ 2) ^ m 1 * qSqInt q (m 0) + qSqInt q (m 1)) * e

/-- The exchange of the two derivations. -/
theorem derOp_exchange :
    derOp q (1 : Fin 2) * derOp q 0 = (q : ℂ) • (derOp q (0 : Fin 2) * derOp q 1) := by
  refine Finsupp.lhom_ext fun m r => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, derOp_single, Finsupp.smul_single,
    smul_eq_mul]
  rw [tsub_right_comm]
  congr 1
  rcases hm : m 1 with _ | n
  · simp [derCoeff, qSqInt, hm]
  · simp [derCoeff, (degAbove_fin_two _).1, (degAbove_fin_two _).2, hm, pow_succ]
    ring

/-- The two matrices satisfy the equations of an edge. -/
theorem isEdgePair_plane : IsEdgePair q (planeRow q) (planeColumn q) where
  xx := by
    refine Matrix.ext fun ⟨i, j⟩ ⟨a, b⟩ => ?_
    obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    have h : planeOp q (0 : Fin 2) * planeOp q 1 =
        (q : ℂ) • (planeOp q (1 : Fin 2) * planeOp q 0) :=
      isPlane_planeOp q (N := 2) 0 1 (by decide)
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, glRMatrix, planeRow,
        Algebra.algebraMap_eq_smul_one, h] <;> match_scalars <;> field_simp <;> ring
  dd := by
    refine Matrix.ext fun ⟨i, j⟩ ⟨a, b⟩ => ?_
    obtain rfl := Fin.eq_zero a
    obtain rfl := Fin.eq_zero b
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, glRMatrix, planeColumn,
        Algebra.algebraMap_eq_smul_one, derOp_exchange] <;> match_scalars <;> field_simp <;> ring
  dx := by
    refine Matrix.ext fun ⟨i, j⟩ ⟨a, b⟩ => ?_
    obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero b
    refine Finsupp.lhom_ext fun m r => ?_
    fin_cases j <;> fin_cases a <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, glRMatrix, flipMat,
        planeRow, planeColumn, Algebra.algebraMap_eq_smul_one, derOp_planeOp, glRDiag, glROff,
        -Finsupp.single_mul] <;> module

end Model

variable {q : ℂˣ} {ℓ : ℕ}

/-- **A vector killed by the moment ideal.**  The algebra of an arrow from a line to a plane acts
on the quantum plane with the arrow by multiplication, and at `ξ = (1, q²)` the moment ideal
kills one. -/
theorem exists_plane_vacuum (q : ℂˣ) :
    ∃ φ : DetLocalizedQuantumQuiverAlgebra q oneArrow ![1, 2] →ₐ[ℂ]
        Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ),
      (∀ j : Fin 2, φ (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2] (.inl 0)
          (0 : Fin 1) j) = planeOp q j) ∧
        ∀ z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow ![1, 2]
          (fun v => ((![1, q ^ 2] : Fin 2 → ℂˣ) v : ℂ)),
          φ z (Finsupp.single 0 1) = 0 := by
  let G : oneArrow.MatrixFamily ![1, 2] (Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ))
    | .inl _ => planeRow q
    | .inr _ => planeColumn q
  let Ys : ∀ e : oneArrow.I₁, Matrix (Fin ((![1, 2] : Fin 2 → ℕ) (oneArrow.s e)))
      (Fin ((![1, 2] : Fin 2 → ℕ) (oneArrow.s e))) (Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ)) :=
    fun _ => Matrix.of fun (_ _ : Fin 1) => degreeInv q
  have hne : ∀ e : oneArrow.I₁, oneArrow.s e ≠ oneArrow.t e :=
    fun _ => show (0 : Fin 2) ≠ 1 by decide
  have hq2 : ∀ n : ℕ, ((q : ℂ) ^ 2) ^ n ≠ 0 := fun n => pow_ne_zero _ (pow_ne_zero _ q.ne_zero)
  let F : Matrix (Fin 1) (Fin 1) (Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ)) :=
    1 + ((q : ℂ) - (↑q⁻¹ : ℂ)) • (planeRow q * planeColumn q)
  have hF : F * Matrix.of (fun (_ _ : Fin 1) => degreeInv q) = 1 ∧
      Matrix.of (fun (_ _ : Fin 1) => degreeInv q) * F = 1 := by
    constructor <;> refine Matrix.ext fun i j => Finsupp.lhom_ext fun m r => ?_ <;>
      obtain rfl := Fin.eq_zero i <;> obtain rfl := Fin.eq_zero j <;>
      simp only [F, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Module.End.mul_apply,
        degreeInv, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        sourceFactor_single, Matrix.one_apply_eq, Module.End.one_apply] <;>
      rw [mul_assoc] <;> simp [hq2]
  have hloc := isLocalizedFamily_of_edge hne G Ys (fun _ => isEdgePair_plane q)
    (fun e => by simp only [sourceFactor, dif_neg (hne e)]; exact hF.1)
    (fun e => by simp only [sourceFactor, dif_neg (hne e)]; exact hF.2)
  let φ := (localizedLift G Ys _ hloc).comp
    (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q oneArrow ![1, 2]).symm.toAlgHom
  have hgen : ∀ x i j, φ (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2] x i j) =
      G x i j := by
    intro x i j
    change localizedLift G Ys _ hloc ((DetLocalizedQuantumQuiverAlgebra.localizationEquiv q oneArrow
      ![1, 2]).symm _) = _
    rw [← DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q oneArrow ![1, 2] x i j,
      AlgEquiv.symm_apply_apply]
    exact localizedLift_gen G hloc x i j
  refine ⟨φ, fun j => hgen (.inl 0) (0 : Fin 1) j, fun z hz => ?_⟩
  have hs : (sourceFactor ((q : ℂ) - ↑q⁻¹)
      (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2]) 0).map φ = F := by
    refine Matrix.ext fun i j => ?_
    simp only [sourceFactor, dif_neg (hne 0)]
    simp [F, Matrix.mul_apply, hgen, G, Matrix.one_apply, apply_ite φ]
  have ht : ∀ i j : Fin 2, φ (targetFactor ((q : ℂ) - ↑q⁻¹)
      (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2]) 0 i j) (Finsupp.single 0 1) =
        if i = j then Finsupp.single 0 ((q : ℂ) ^ 2) else 0 := by
    intro i j
    simp only [targetFactor, dif_neg (hne 0)]
    simp [Matrix.mul_apply, hgen, G, Matrix.one_apply, apply_ite φ, planeRow, planeColumn,
      derOp_planeOp, derOp_single, derCoeff_eq_zero, -Finsupp.single_mul]
    split_ifs with h <;> simp [sub_mul, pow_two, -Finsupp.single_mul]
  have hinv : (Ring.inverse (sourceFactor ((q : ℂ) - ↑q⁻¹)
      (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2]) 0)).map φ =
        Matrix.of (fun (_ _ : Fin 1) => degreeInv q) := by
    have h := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneArrow)
      (d := ![1, 2])
    have hu : IsUnit (sourceFactor ((q : ℂ) - ↑q⁻¹)
        (DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2]) 0) :=
      ⟨⟨_, _, h.source_mul 0, h.mul_source 0⟩, rfl⟩
    refine left_inv_eq_right_inv (a := F) ?_ hF.1
    rw [← hs]
    refine (Matrix.map_mul (f := φ)).symm.trans ?_
    rw [Ring.inverse_mul_cancel _ hu, Matrix.map_one _ (map_zero φ) (map_one φ)]
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, i, j, rfl⟩ := hz
    rw [Matrix.sub_apply, Matrix.smul_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, sub_eq_zero]
    fin_cases v
    · obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
      obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
      have e := congrFun (congrFun hinv (0 : Fin 1)) (0 : Fin 1)
      simp only [Matrix.map_apply] at e
      simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment,
        atVertexMatrix, -Units.val_inv_eq_inv_val]
      erw [e]
      simp [degreeInv]
    · simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment,
        atVertexMatrix, -Units.val_inv_eq_inv_val]
      erw [ht i j]
      rw [Matrix.one_apply]
      split_ifs <;> simp_all
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha, smul_eq_mul]

/-- The value of quantum Frobenius on a coordinate of the arrow. -/
theorem frobenius_coordinate (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (j : Fin 2) :
    frobeniusEmbedding oneArrow ![1, 2] hℓ hℓ1 hq
        (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) j) =
      ((q : ℂ) - ↑q⁻¹) ^ ℓ •
        DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2] (.inl 0) (0 : Fin 1) j ^ ℓ := by
  have h := frobeniusEmbedding_gen (Q := oneArrow) (d := ![1, 2]) hℓ hℓ1 hq (.inl 0) (0 : Fin 1) j
  simp only [powerMatrices, frobMatrix, dif_neg (show ¬((0 : Fin 2) = 1) by decide),
    Matrix.of_apply] at h
  refine h.trans ((map_smul _ _ _).trans (congrArg _ ((map_pow _ _ _).trans
    (congrArg (· ^ ℓ) ?_))))
  exact DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q oneArrow ![1, 2] (.inl 0) _ j

/-- The image of `x₀ x₁` is outside the moment ideal. -/
theorem frobenius_product_notMem (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    frobeniusEmbedding oneArrow ![1, 2] hℓ hℓ1 hq
        (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (0 : Fin 2) *
          FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (1 : Fin 2)) ∉
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow ![1, 2]
          (fun v => ((![1, q ^ 2] : Fin 2 → ℂˣ) v : ℂ)) := by
  intro h
  obtain ⟨φ, hX, hI⟩ := exists_plane_vacuum q
  have hc : ((q : ℂ) - ↑q⁻¹) ^ ℓ ≠ 0 := by
    refine pow_ne_zero _ fun h => ?_
    have h2 : (q : ℂ) ^ 2 = 1 := by
      have h' := congrArg (· * (q : ℂ)) h
      simp only [sub_mul, Units.inv_mul, zero_mul, sub_eq_zero] at h'
      rw [pow_two, h']
    exact (hq.pow_of_coprime 2 hℓ.coprime_two_left).ne_one hℓ1 h2
  have hv : ∀ j : Fin 2, φ (frobeniusEmbedding oneArrow ![1, 2] hℓ hℓ1 hq
      (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) j)) =
        ((q : ℂ) - ↑q⁻¹) ^ ℓ • planeOp q j ^ ℓ := by
    intro j
    rw [frobenius_coordinate hℓ hℓ1 hq j, map_smul, map_pow, hX]
  have h0 := hI _ h
  rw [map_mul, map_mul, hv, hv] at h0
  have hp : ∀ (j : Fin 2) (n : ℕ) (m : Fin 2 → ℕ) (r : ℂ), ∃ s : ℂ, (r ≠ 0 → s ≠ 0) ∧
      (planeOp q j ^ n) (Finsupp.single m r) = Finsupp.single (m + Pi.single j n) s := by
    intro j n
    induction n with
    | zero => exact fun m r => ⟨r, id, by simp⟩
    | succ n ih =>
      intro m r
      obtain ⟨s, hs, e⟩ := ih m r
      refine ⟨s * (q : ℂ) ^ degAbove (m + Pi.single j n) j,
        fun hr => mul_ne_zero (hs hr) (pow_ne_zero _ q.ne_zero), ?_⟩
      rw [pow_succ', Module.End.mul_apply, e, planeOp_single, add_assoc, ← Pi.single_add]
  obtain ⟨s, hs, e⟩ := hp 1 ℓ 0 1
  obtain ⟨t, ht, e'⟩ := hp 0 ℓ (0 + Pi.single 1 ℓ) s
  rw [smul_mul_smul_comm, LinearMap.smul_apply, Module.End.mul_apply, e, e', Finsupp.smul_single,
    Finsupp.single_eq_zero, smul_eq_mul] at h0
  exact mul_ne_zero (mul_ne_zero hc hc) (ht (hs one_ne_zero)) h0

/-- The image `a` of `x₀²` is a multiple of a power of the coordinate, the small quantum group
fixes it exactly, and `E^(ℓ)` takes it outside the moment ideal. -/
theorem frobenius_square (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    let ρ := DetLocalizedQuantumQuiverAlgebra.action oneArrow ![1, 2] q
    let a := frobeniusEmbedding oneArrow ![1, 2] hℓ hℓ1 hq
      (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (0 : Fin 2) ^ 2)
    (∃ c : ℂ, a = c •
        DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2] (.inl 0) (0 : Fin 1) (0 : Fin 2) ^
          (ℓ * 2)) ∧
      (∀ v, (∀ μ, (ρ.atVertex v).act (RestrictedUq.K (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum
          ℂ q μ) a = a) ∧
        ∀ p, (ρ.atVertex v).act (RestrictedUq.E (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum
            ℂ q p 1) a = 0 ∧
          (ρ.atVertex v).act (RestrictedUq.F (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum
            ℂ q p 1) a = 0) ∧
      (ρ.atVertex (1 : Fin 2)).act (RestrictedUq.E (gl ((![1, 2] : Fin 2 → ℕ) 1)).latticeDatum
          ℂ q ⟨0, Nat.one_pos⟩ ℓ) a ∉
        DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow ![1, 2]
          (fun v => ((![1, q ^ 2] : Fin 2 → ℂˣ) v : ℂ)) := by
  intro ρ a
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have hF : ∀ w, (gl ((![1, 2] : Fin 2 → ℕ) w)).IsQuantumFrobenius q
      ((gl ((![1, 2] : Fin 2 → ℕ) w)).quantumFrobenius q) := fun w =>
    isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder
      ⟨hord ▸ hℓ1, hord ▸ hℓ, fun _ => Nat.coprime_one_right _⟩
  have heq := QuiverReduction.isFrobeniusEquivariant_frobeniusEmbedding (Q := oneArrow)
    (d := ![1, 2]) hℓ hℓ1 hq hF
  refine ⟨⟨(((q : ℂ) - ↑q⁻¹) ^ ℓ) ^ 2, ?_⟩, fun v => ⟨fun μ => ?_, fun p => ?_⟩, fun h' => ?_⟩
  · simp only [a, map_pow, frobenius_coordinate hℓ hℓ1 hq, smul_pow, ← pow_mul]
  · rw [heq v, map_K_eq_one, map_one, Module.End.one_apply]
  · rw [heq v, heq v, (hF v).map_E, (hF v).map_F, hord,
      if_neg (by rw [Nat.dvd_one]; omega), if_neg (by rw [Nat.dvd_one]; omega)]
    simp
  · set σ := FramedCoordinateRing.action oneArrow ![1, 2]
    let p₀ : Fin ((![1, 2] : Fin 2 → ℕ) 1 - 1) := ⟨0, Nat.one_pos⟩
    set X : Fin 2 → FramedCoordinateRing ℂ oneArrow ![1, 2] := fun j =>
      FramedCoordinateRing.gen ℂ oneArrow ![1, 2] (.inl 0) (0 : Fin 1) j
    have he : (σ.atVertex (1 : Fin 2)).act (envelopingAlgebra.ι _ ℂ
        (lieAlgebra.e (gl ((![1, 2] : Fin 2 → ℕ) 1)) ℂ p₀)) (X 0) = -X 1 := by
      refine ((isNaturalAction_framedAction (Q := oneArrow) (d := ![1, 2])).act_e
        (1 : Fin 2) (.inl 0) (0 : Fin 1) (0 : Fin 2) p₀).trans ?_
      simp [SourceTargetQuiver.doubledSource, SourceTargetQuiver.doubledTarget, X, p₀]
    have hE : envelopingAlgebra.E (gl ((![1, 2] : Fin 2 → ℕ) 1)) ℂ p₀ 1 =
        envelopingAlgebra.ι _ ℂ (lieAlgebra.e _ ℂ p₀) := by
      simp [envelopingAlgebra.E]
    have hmul : ∀ x y, (σ.atVertex (1 : Fin 2)).act (envelopingAlgebra.ι _ ℂ
        (lieAlgebra.e (gl ((![1, 2] : Fin 2 → ℕ) 1)) ℂ p₀)) (x * y) =
          (σ.atVertex (1 : Fin 2)).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.e _ ℂ p₀)) x * y +
            x * (σ.atVertex (1 : Fin 2)).act
              (envelopingAlgebra.ι _ ℂ (lieAlgebra.e _ ℂ p₀)) y := by
      intro x y
      rw [(σ.atVertex (1 : Fin 2)).act_mul, envelopingAlgebra.comul_ι, TensorProduct.add_tmul]
      simp [TensorProduct.tensorTensorTensorComm]
    rw [heq, (hF _).map_E, hord, if_pos dvd_rfl, Nat.div_self (by omega), hE,
      pow_two (FramedCoordinateRing.gen ℂ oneArrow ![1, 2] _ _ _)] at h'
    rw [hmul] at h'
    erw [he] at h'
    rw [show -X 1 * X 0 + X 0 * -X 1 = (-2 : ℂ) • (X 0 * X 1) by
      rw [neg_mul, mul_neg, mul_comm (X 1), neg_smul, two_smul, neg_add], map_smul] at h'
    have h2 := Submodule.smul_of_tower_mem _ (-2 : ℂ)⁻¹ h'
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h2
    exact frobenius_product_notMem hℓ hℓ1 hq h2

end ShortProofs.QuiverReductionTests

end
