/-
The destabilised representations form a Zariski closed set.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.GenericBasis
import Canon.Lemmas.ShortProofs.QuiverStability.Specialisation
import Canon.Lemmas.ShortProofs.QuiverStability.ValuationDiagonal
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Destabilised representations are Zariski closed

A representation at which every polynomial vanishing on the destabilised ones vanishes is
destabilised: a valuation of the function field of the incidence variety brings the generic
subspaces to the limit.

## Main results

* `ShortProofs.QuiverStability.exists_valuationSubring_of_image`: a valuation ring at a point of
  the closure of an image.
* `ShortProofs.QuiverStability.isDestabilised_of_forall_eval_eq_zero`: closedness.
-/

noncomputable section

universe u v w

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix MvPolynomial

/-- If no polynomial of a proper ideal takes the value `1` at `z`, some valuation ring contains
`z` and the constants and has the values of the ideal in its maximal ideal. -/
theorem exists_valuationSubring_of_image {σ : Type*} {F : Type w} [Field F] [Algebra ℂ F]
    (z : σ → F) (L : Ideal (MvPolynomial σ ℂ)) (h : ∀ P ∈ L, aeval z P ≠ 1) :
    ∃ O : ValuationSubring F, (∀ c : ℂ, algebraMap ℂ F c ∈ O) ∧ (∀ e, z e ∈ O) ∧
      ∀ P ∈ L, aeval z P ∈ O.nonunits := by
  let φ : MvPolynomial σ ℂ →+* F := (aeval (R := ℂ) z).toRingHom
  have hI : L.map φ.rangeRestrict ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_map_iff_of_surjective _ φ.rangeRestrict_surjective]
    rintro ⟨P, hP, hP1⟩
    exact h P hP (congrArg Subtype.val hP1)
  obtain ⟨O, hO, hIO⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨O, fun c => hO ⟨C c, aeval_C _ c⟩, fun e => hO ⟨X e, aeval_X _ e⟩, fun P hP => ?_⟩
  exact hIO ⟨φ.rangeRestrict P, Ideal.mem_map_of_mem _ hP, rfl⟩

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The entries outside a pattern of preserved coordinate subspaces are free, the others zero. -/
def patternEntries {R : Type w} [Zero R] [∀ v, DecidableEq (Fin (d v))]
    (S : ∀ v, Finset (Fin (d v))) (f : Q.Entry d → R) : Q.Entry d → R := fun e =>
  if e.2.1 ∈ S (Q.doubledSource e.1) ∧ e.2.2 ∉ S (Q.doubledTarget e.1) then 0 else f e

/-- The matrices of the coordinate projections onto index sets. -/
def coordinateProjection {R : Type w} [Zero R] [One R] (S : ∀ v, Finset (Fin (d v))) :
    VertexMatrices Q d R := fun v => Matrix.diagonal fun i => if i ∈ S v then 1 else 0

/-- A pattern preserves its coordinate subspaces. -/
theorem projection_mul_pattern {R : Type w} [CommRing R] (S : ∀ v, Finset (Fin (d v)))
    (f : Q.Entry d → R) (x : Q.I₁ ⊕ Q.I₁) :
    coordinateProjection S (Q.doubledSource x) * arrowMatrix (patternEntries S f) x =
      coordinateProjection S (Q.doubledSource x) * arrowMatrix (patternEntries S f) x *
        coordinateProjection S (Q.doubledTarget x) := by
  ext i j
  simp only [coordinateProjection, Matrix.mul_diagonal, Matrix.diagonal_mul, arrowMatrix,
    patternEntries, Matrix.of_apply]
  by_cases hi : i ∈ S (Q.doubledSource x) <;> by_cases hj : j ∈ S (Q.doubledTarget x) <;>
    simp [hi, hj]

variable [Fintype Q.I₀] [Fintype Q.I₁]

/-- The closure of one pattern of preserved subspaces consists of destabilised representations. -/
theorem isDestabilised_of_forall_pattern (θ : Q.I₀ → ℤ) (S : ∀ v, Finset (Fin (d v)))
    (h₁ : ∃ v, (S v).Nonempty) (h₂ : ∃ v, S v ≠ Finset.univ)
    (h₃ : 0 ≤ ∑ v, θ v * ((S v).card : ℤ)) (y : Q.Entry d → ℂ)
    (hy : ∀ P : MvPolynomial (Q.Entry d) ℂ,
      (∀ (k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) (b : Q.Entry d → ℂ),
        eval (conjugate (fun v => (((k v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ))
          (fun v => (k v : Matrix _ _ ℂ)) (patternEntries S b)) P = 0) →
      eval y P = 0) :
    IsDestabilised θ y := by
  classical
  let R := BasisRing Q d (Q.Entry d)
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  let G : VertexMatrices Q d R := fun v => (genericBasis (d := d) (Q.Entry d) v).val
  let G' : VertexMatrices Q d R := fun v =>
    ((genericBasis (d := d) (Q.Entry d) v)⁻¹).val
  let B : Q.Entry d → R := patternEntries S fun e => freeVariable e
  let zR : Q.Entry d → R := conjugate G' G B
  let z : Q.Entry d → F := ι ∘ zR
  have hker : ∀ P, aeval z P = 0 → eval y P = 0 := fun P hP => hy P fun k b => by
    have hPR : aeval zR P = 0 := by
      refine IsFractionRing.injective R F ?_
      rw [map_zero, ← hP]
      exact (aeval_algebraMap_apply F zR P).symm
    obtain ⟨ε, hεk, hεb⟩ := exists_evaluation k b
    have hpt : ε ∘ zR = conjugate (fun v => (((k v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ))
        (fun v => (k v : Matrix _ _ ℂ)) (patternEntries S b) := funext fun e => by
      refine (map_conjugate ε.toRingHom G' G B e).trans ?_
      have hB : ε.toRingHom ∘ B = patternEntries S b := funext fun e => by
        simp only [B, patternEntries, Function.comp_apply]
        split_ifs
        · exact map_zero _
        · exact hεb e
      rw [hB]
      refine congrFun (congrArg₂ (fun a c => conjugate a c _) (funext fun v => ?_)
        (funext fun v => ?_)) e
      · rw [← hεk v, ← map_inv]; rfl
      · rw [← hεk v]; rfl
    rw [← hpt, ← coe_aeval_eq_eval]
    exact ((comp_aeval_apply (f := zR) ε P).symm.trans (by rw [hPR, map_zero]))
  obtain ⟨O, hOC, -, hO⟩ := exists_valuationSubring_of_image z (RingHom.ker (eval y))
    (fun P hP h1 => by
      have := hker (P - 1) (by rw [map_sub, map_one, h1, sub_self])
      rw [map_sub, map_one, RingHom.mem_ker.1 hP] at this
      norm_num at this)
  have hz : ∀ e, z e - algebraMap ℂ F (y e) ∈ O.nonunits := fun e => by
    have h := hO (X e - C (y e)) (RingHom.mem_ker.2 (by rw [map_sub, eval_X, eval_C, sub_self]))
    rwa [map_sub, aeval_X, aeval_C] at h
  -- the generic subspace at each vertex in a basis over the valuation ring
  choose p k a hM using fun v => exists_units_mul_diagonal_mul O
    (coordinateProjection S v * (G v).map ι)
  let S' : ∀ v, Finset (Fin (d v)) := fun v => Finset.univ.filter fun i => a v i ≠ 0
  have hcard : ∀ v, (S' v).card = (S v).card := by
    intro v
    have hu : ∀ u : (Matrix (Fin (d v)) (Fin (d v)) O)ˣ,
        IsUnit (ofIntegral O (u : Matrix (Fin (d v)) (Fin (d v)) O)).det := fun u =>
      (Matrix.isUnit_iff_isUnit_det _).1 (u.isUnit.map (ofIntegral O))
    have hG : IsUnit ((G v).map ι).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 ((genericBasis (d := d) (Q.Entry d) v).isUnit.map ι.mapMatrix)
    have e := congrArg Matrix.rank (hM v)
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hG,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hu _),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hu _), coordinateProjection,
      Matrix.rank_diagonal, Matrix.rank_diagonal] at e
    simp only [S', Fintype.card_subtype] at e ⊢
    simpa using e.symm
  obtain ⟨k₀, hk₀⟩ := exists_specialisation O hOC k z y hz
  refine ⟨k₀, S', ?_, ?_, by simpa only [hcard] using h₃, fun e he he' => ?_⟩
  · obtain ⟨v, hv⟩ := h₁
    exact ⟨v, Finset.card_pos.1 (hcard v ▸ Finset.card_pos.2 hv)⟩
  · obtain ⟨v, hv⟩ := h₂
    exact ⟨v, fun h => hv (Finset.eq_univ_of_card _ (by rw [← hcard v, h, Finset.card_univ]))⟩
  · have key := hk₀ (X e)
    simp only [aeval_X, eval_X] at key
    refine key ?_
    suffices hzero : conjugate (fun v => (k v : Matrix _ _ O).map O.subtype)
        (fun v => (((k v)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O).map O.subtype) z e = 0 by
      rw [hzero]
      exact O.nonunits.zero_mem
    obtain ⟨x, i, j⟩ := e
    change i ∈ S' (Q.doubledSource x) at he
    change j ∉ S' (Q.doubledTarget x) at he'
    let r := Q.doubledSource x
    let c := Q.doubledTarget x
    let E : VertexMatrices Q d F := coordinateProjection S
    let BF := arrowMatrix (ι ∘ B) x
    have hproj : E r * BF = E r * BF * E c := by
      have : ι ∘ B = patternEntries S (ι ∘ fun e => freeVariable e) := funext fun e => by
        simp only [B, patternEntries, Function.comp_apply, apply_ite ι, map_zero]
      simp only [BF, this]
      exact projection_mul_pattern S _ x
    have hcancel : (G r).map ι * arrowMatrix z x = BF * (G c).map ι := by
      have e : arrowMatrix z x = ((G' r) * arrowMatrix B x * G c).map ι := rfl
      rw [e, ← Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show G r * G' r = 1 from (genericBasis (d := d) (Q.Entry d) r).mul_inv, Matrix.one_mul,
        Matrix.map_mul]
      rfl
    let kF : ∀ v, Matrix (Fin (d v)) (Fin (d v)) F := fun v => ofIntegral O (k v : Matrix _ _ O)
    let kF' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) F := fun v =>
      ofIntegral O (((k v)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O)
    let pF : ∀ v, Matrix (Fin (d v)) (Fin (d v)) F := fun v => ofIntegral O (p v : Matrix _ _ O)
    let pF' : ∀ v, Matrix (Fin (d v)) (Fin (d v)) F := fun v =>
      ofIntegral O (((p v)⁻¹ : (Matrix _ _ O)ˣ) : Matrix _ _ O)
    have hk : kF c * kF' c = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have hp : pF' r * pF r = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have hM' : ∀ v, E v * (G v).map ι = pF v * Matrix.diagonal (a v) * kF v := hM
    have main : Matrix.diagonal (a r) * (kF r * arrowMatrix z x * kF' c) =
        pF' r * (E r * BF) * pF c * Matrix.diagonal (a c) := by
      calc Matrix.diagonal (a r) * (kF r * arrowMatrix z x * kF' c)
          = pF' r * pF r * Matrix.diagonal (a r) * kF r * arrowMatrix z x * kF' c := by
            rw [hp, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = pF' r * (E r * (G r).map ι) * arrowMatrix z x * kF' c := by
            rw [hM']; simp only [Matrix.mul_assoc]
        _ = pF' r * (E r * BF * E c) * (G c).map ι * kF' c := by
            rw [← hproj]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((G r).map ι), hcancel]
            simp only [Matrix.mul_assoc]
        _ = pF' r * (E r * BF) * (pF c * Matrix.diagonal (a c) * kF c) * kF' c := by
            rw [← hM']; simp only [Matrix.mul_assoc]
        _ = pF' r * (E r * BF) * pF c * Matrix.diagonal (a c) := by
            simp only [Matrix.mul_assoc, hk, Matrix.mul_one]
    have hij := congrFun (congrFun main i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hi : a r i ≠ 0 := by simpa [S'] using he
    have hj : a c j = 0 := by simpa [S'] using he'
    rw [hj, mul_zero] at hij
    exact (mul_eq_zero.1 hij).resolve_left hi

/-- **The destabilised representations are Zariski closed.** -/
theorem isDestabilised_of_forall_eval_eq_zero (θ : Q.I₀ → ℤ) (y : Q.Entry d → ℂ)
    (h : ∀ P : MvPolynomial (Q.Entry d) ℂ,
      (∀ y', IsDestabilised θ y' → eval y' P = 0) → eval y P = 0) :
    IsDestabilised θ y := by
  classical
  let valid : Finset (∀ v, Finset (Fin (d v))) := Finset.univ.filter fun S =>
    (∃ v, (S v).Nonempty) ∧ (∃ v, S v ≠ Finset.univ) ∧ 0 ≤ ∑ v, θ v * ((S v).card : ℤ)
  by_contra hy
  have key : ∀ S : valid, ∃ P : MvPolynomial (Q.Entry d) ℂ,
      (∀ (k : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) (b : Q.Entry d → ℂ),
        eval (conjugate (fun v => (((k v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ))
          (fun v => (k v : Matrix _ _ ℂ)) (patternEntries S.1 b)) P = 0) ∧ eval y P ≠ 0 := by
    intro S
    by_contra hS
    push Not at hS
    obtain ⟨h₁, h₂, h₃⟩ := (Finset.mem_filter.1 S.2).2
    exact hy (isDestabilised_of_forall_pattern θ S.1 h₁ h₂ h₃ y hS)
  choose P hP hPy using key
  have := h (∏ S, P S) fun y' ⟨k, S, h₁, h₂, h₃, h₄⟩ => by
    have hS : S ∈ valid := Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂, h₃⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨S, hS⟩) ?_
    let b := conjugate (fun v => (k v : Matrix _ _ ℂ))
      (fun v => (((k v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ)) y'
    have hb : patternEntries S b = b := funext fun e => by
      simp only [patternEntries]
      split_ifs with he
      · exact (h₄ e he.1 he.2).symm
      · rfl
    have hy' : conjugate (fun v => (((k v)⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ))
        (fun v => (k v : Matrix _ _ ℂ)) b = y' := by
      simp only [b, conjugate_conjugate, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        conjugate_one]
    simpa only [hb, hy'] using hP ⟨S, hS⟩ k b
  rw [map_prod] at this
  exact (Finset.prod_ne_zero_iff.2 fun S _ => hPy S) this

end ShortProofs.QuiverStability
