import Canon.Lemmas.NilHecke.StrandAcyclic
import Canon.Lemmas.NilHecke.StrandMorita

/-!
# The data of the categorification of `u⁺`

The p-DG algebra `NilHecke.dotSquareAlg k p n` is `NH_n` with the derivation `x ↦ x²`,
`δ ↦ 1 - 2 x δ`; the p-DG module `NilHecke.balancedPoly k p n` is the polynomials with the
differential `D + ∑ (i + 1 - n) x i` and degrees balanced around zero
(`NilHecke.balancedPoly_grading_iff`). For `n = m + 1` it is a shift of the module of
`NilHecke.polyModule` (`NilHecke.strandRepHom_eq_polyRep`).
-/

noncomputable section

open MvPolynomial

namespace NilHecke

universe u

section Rep

variable (k : Type u) [CommRing k] [IsDomain k] (n : ℕ)

/-- The action of `NH_n` on polynomials. -/
def strandRepHom : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k) :=
  (exists_strandRep k n).choose

/-- It is faithful. -/
theorem strandRepHom_injective : Function.Injective (strandRepHom k n) :=
  (exists_strandRep k n).choose_spec.1

variable {k n}

/-- Dots multiply. -/
theorem strandRepHom_dot (i : Fin n) :
    strandRepHom k n (dot k i) = LinearMap.mulLeft k (X i) :=
  (exists_strandRep k n).choose_spec.2.1 i

/-- Crossings act by divided differences. -/
theorem strandRepHom_crossing (j : Fin (n - 1)) (P : MvPolynomial (Fin n) k) :
    (X (leftStrand j) - X (rightStrand j)) * strandRepHom k n (crossing k j) P =
      P - rename (Equiv.swap (leftStrand j) (rightStrand j)) P :=
  (exists_strandRep k n).choose_spec.2.2 j P

/-- The action is determined by dots and crossings. -/
theorem strandRepHom_unique {ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k)}
    (hx : ∀ i, ρ (dot k i) = LinearMap.mulLeft k (X i))
    (hu : ∀ j P, (X (leftStrand j) - X (rightStrand j)) * ρ (crossing k j) P =
      P - rename (Equiv.swap (leftStrand j) (rightStrand j)) P) :
    ρ = strandRepHom k n := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n) ?_
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · rw [hx, strandRepHom_dot]
  · refine LinearMap.ext fun P => mul_left_cancel₀ (sub_ne_zero.mpr ((X_injective (R := k)).ne
      (Fin.ne_of_val_ne (by simp [leftStrand, rightStrand]) : leftStrand j ≠ rightStrand j))) ?_
    rw [hu, strandRepHom_crossing]

end Rep

section Field

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)

/-- For `n = m + 1` the action is that of `polyRep`. -/
theorem strandRepHom_eq_polyRep (m : ℕ) :
    strandRepHom k (m + 1) = polyRep (k := k) (m := m) := by
  refine (strandRepHom_unique (fun i => ?_) fun j P => ?_).symm
  · rw [polyRep, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandEquiv_dot,
      ← NilHeckeAlgebra.polynomialInclusion_X_eq_x,
      NilHeckeAlgebra.polynomialRep_polynomialInclusion]
  · rw [polyRep, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandEquiv_crossing k m j,
      NilHeckeAlgebra.polynomialRep_u_eq_divDiff]
    exact NilHeckeAlgebra.sub_mul_divDiff k j P

/-- The derivation of `NH_n` that squares the dots. -/
def dotSquareD : StrandAlgebra k n →ₗ[k] StrandAlgebra k n :=
  (existsUnique_strandDerivation p k n).choose

/-- `NH_n` as a p-DG algebra. -/
abbrev dotSquareAlg : PDG.Alg k p 2 :=
  ⟨StrandAlgebra k n, strandGrading k n, dotSquareD k p n,
    (existsUnique_strandDerivation p k n).choose_spec.2.2.1⟩

variable {k p n}

/-- It squares the dots. -/
theorem dotSquareD_dot (i : Fin n) : dotSquareD k p n (dot k i) = dot k i ^ 2 :=
  (existsUnique_strandDerivation p k n).choose_spec.1 i

/-- Its value on a crossing. -/
theorem dotSquareD_crossing (j : Fin (n - 1)) :
    dotSquareD k p n (crossing k j) =
      -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j) :=
  (existsUnique_strandDerivation p k n).choose_spec.2.1 j

/-- Its value on a crossing, with the dot on the left. -/
theorem dotSquareD_crossing' (j : Fin (n - 1)) :
    dotSquareD k p n (crossing k j) = 1 - 2 • (dot k (leftStrand j) * crossing k j) := by
  have h : dot k (leftStrand j) * crossing k j = crossing k j * dot k (rightStrand j) + 1 := by
    simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) j)
  rw [dotSquareD_crossing, h, two_nsmul]
  abel

variable (k p n)

/-- With no strands the derivation is zero. -/
theorem dotSquareD_zero : dotSquareD k p 0 = 0 := by
  refine linearMap_leibniz_ext (adjoin_range_dot_union_range_crossing k 0)
    (existsUnique_strandDerivation p k 0).choose_spec.2.2.1.leibniz (fun a b => by simp) ?_
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  exacts [i.elim0, j.elim0]

/-- For `p ≤ n` some element of degree `-2` has derivative `1`. -/
theorem exists_dotSquareD_eq_one (hn : p ≤ n) :
    ∃ b ∈ (dotSquareAlg k p n).grading (-2), (dotSquareAlg k p n).d b = 1 :=
  exists_derivation_eq_one (Fact.out : p.Prime).one_le (CharP.cast_eq_zero k p) hn
    (existsUnique_strandDerivation p k n).choose_spec.2.2.1.leibniz dotSquareD_dot
    dotSquareD_crossing

/-- The differential of the balanced polynomial module. -/
def balancedD : Module.End k (MvPolynomial (Fin n) k) :=
  (mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)).toLinearMap +
    LinearMap.mulLeft k (∑ i : Fin n, C (((i : ℕ) : k) + 1 - (n : k)) * X i)

/-- The degrees of the balanced polynomial module. -/
def balancedGrading (d : ℤ) : Submodule k (MvPolynomial (Fin n) k) :=
  weightedHomogeneousSubmodule k (fun _ => (2 : ℤ)) (d + n.choose 2)

/-- For `n = m + 1` the differential is that of the staircase. -/
theorem balancedD_eq_staircaseDifferential (m : ℕ) :
    balancedD k (m + 1) = staircaseDifferential (squareDerivation m) := by
  rw [balancedD, staircaseDifferential, squareDerivation]
  refine congrArg (fun g => _ + LinearMap.mulLeft k g) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← smul_eq_C_mul, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]

/-- The degrees form a grading. -/
theorem isInternal_balancedGrading : DirectSum.IsInternal (balancedGrading k n) := by
  let _ := weightedDecomposition k (fun _ : Fin n => (2 : ℤ))
  have h := DirectSum.Decomposition.isInternal
    (weightedHomogeneousSubmodule k (fun _ : Fin n => (2 : ℤ)))
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.comp (add_left_injective _), ?_⟩
  rw [← h.2]
  exact (Equiv.addRight (n.choose 2 : ℤ)).iSup_comp
    (g := weightedHomogeneousSubmodule k fun _ : Fin n => (2 : ℤ))

/-- An element of degree `i` of the algebra raises degrees by `i`. -/
theorem strandRepHom_mem {i j : ℤ} {a : StrandAlgebra k n} {P : MvPolynomial (Fin n) k}
    (ha : a ∈ strandGrading k n i) (hP : P ∈ balancedGrading k n j) :
    strandRepHom k n a P ∈ balancedGrading k n (i + j) := by
  cases n with
  | zero =>
    refine Submodule.span_induction
      (p := fun a _ => strandRepHom k 0 a P ∈ balancedGrading k 0 (i + j)) ?_
      (by simp) (fun a b _ _ ha hb => by simpa using add_mem ha hb)
      (fun c a _ ha => by simpa using Submodule.smul_mem _ c ha) ha
    rintro _ ⟨l, rfl, rfl⟩
    rcases l with _ | ⟨g, l⟩
    · simpa using hP
    · rcases g with g | g <;> exact g.elim0
  | succ m =>
    rw [strandRepHom_eq_polyRep]
    have h := polyRep_isWeightedHomogeneous ha hP
    change IsWeightedHomogeneous _ _ _
    rwa [add_comm i, add_right_comm]

/-- The Leibniz rule for the polynomial module. -/
theorem balancedD_strandRepHom (a : StrandAlgebra k n) (P : MvPolynomial (Fin n) k) :
    balancedD k n (strandRepHom k n a P) =
      strandRepHom k n (dotSquareD k p n a) P + strandRepHom k n a (balancedD k n P) := by
  cases n with
  | zero =>
    have hd : balancedD k 0 = 0 := by
      refine LinearMap.ext fun Q => ?_
      induction Q using MvPolynomial.induction_on with
      | C c => simp [balancedD]
      | add P Q hP hQ => rw [map_add, hP, hQ]; simp
      | mul_X P i => exact i.elim0
    simp [hd, dotSquareD_zero]
  | succ m =>
    rw [balancedD_eq_staircaseDifferential, strandRepHom_eq_polyRep]
    exact (polyModule (m := m) (existsUnique_strandDerivation p k (m + 1)).choose_spec.2.2.1
      dotSquareD_dot dotSquareD_crossing).leibniz a P

/-- The differential has degree `2`. -/
theorem balancedD_mem {i : ℤ} {P : MvPolynomial (Fin n) k} (hP : P ∈ balancedGrading k n i) :
    balancedD k n P ∈ balancedGrading k n (i + 2) := by
  cases n with
  | zero =>
    have : balancedD k 0 P = 0 := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [balancedD]
      | add P Q hP' hQ' =>
        rw [show P + Q = C (constantCoeff (P + Q)) from eq_C_of_isEmpty (P + Q)]
        simp [balancedD]
      | mul_X P i => exact i.elim0
    rw [this]
    exact zero_mem _
  | succ m =>
    rw [balancedD_eq_staircaseDifferential]
    change IsWeightedHomogeneous _ _ _
    rw [add_right_comm]
    exact staircaseDifferential_isWeightedHomogeneous hP

/-- The polynomials in `n` variables as a p-DG module over `NH_n`, with balanced degrees. -/
abbrev balancedPoly : PDG.Mod (dotSquareAlg k p n) :=
  letI : Module (StrandAlgebra k n) (MvPolynomial (Fin n) k) :=
    Module.compHom _ (strandRepHom k n).toRingHom
  haveI : IsScalarTower k (StrandAlgebra k n) (MvPolynomial (Fin n) k) :=
    ⟨fun c a P => LinearMap.congr_fun (map_smul (strandRepHom k n) c a) P⟩
  { carrier := MvPolynomial (Fin n) k
    grading := balancedGrading k n
    d := balancedD k n
    isInternal := isInternal_balancedGrading k n
    smul_mem := fun _ _ _ _ ha hP => strandRepHom_mem k n ha hP
    map_mem := fun _ _ hP => balancedD_mem k n hP
    leibniz := fun a P => balancedD_strandRepHom k p n a P
    pow_eq_zero := by
      cases n with
      | zero =>
        refine LinearMap.ext fun P => ?_
        rw [show P = C (constantCoeff P) from eq_C_of_isEmpty P,
          ← Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos, pow_succ, Module.End.mul_apply,
          show balancedD k 0 (C (constantCoeff P)) = 0 by simp [balancedD], map_zero]
        rfl
      | succ m =>
        rw [balancedD_eq_staircaseDifferential]
        exact staircaseDifferential_pow_char (squareDerivation_X m) p }

/-- The degree of a polynomial is twice its monomials' degrees less `n choose 2`. -/
theorem balancedPoly_grading_iff (d : ℤ) (P : MvPolynomial (Fin n) k) :
    P ∈ balancedGrading k n d ↔
      ∀ b ∈ P.support, 2 * (b.sum fun _ r => (r : ℤ)) - (n.choose 2 : ℤ) = d := by
  refine forall_congr' fun b => ?_
  rw [mem_support_iff]
  refine imp_congr_right fun _ => ?_
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [nsmul_eq_mul, mul_comm _ (2 : ℤ)]
  omega

end Field

end NilHecke
