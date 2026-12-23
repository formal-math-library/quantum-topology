import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedLinkDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Operators
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairOperators

/-!
# The two differentials of a cube as sums over rows and over crossings

The differential of the factorizations is the sum of one term for each row, and that of the cube
the sum of one term for each crossing. A map that commutes up to sign with the operators of a
crossing or a row and with the marks next to it commutes up to the same sign with its term.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside

/-- A map at a pair of rows commutes with rational multiples. -/
lemma pairMap_rat_smul {R : Type*} [CommRing R] [Algebra ℚ R] {N K : ℕ} (c : Fin N)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) R) (q : ℚ) (w : Finset (Fin (N * 2 + K)) → R) :
    PairMap.map c U (q • w) = q • PairMap.map c U w := by
  funext S
  simp [PairMap.map_apply, Finset.smul_sum]

namespace LinkMarking

variable {D D' : LinkDiagram} (μ : LinkMarking D) (n : ℕ)

/-- The term of the row `r` in the differential of the factorizations. -/
def rowTerm (r : Fin μ.numRows) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    ((koszulTerm (μ.first n s) (μ.second s) r).restrictScalars ℚ).comp (LinearMap.proj s)

/-- The term of the crossing `c` in the differential of the cube. -/
def crossingTerm (c : Fin D.numCrossings) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    if (c ∈ s ↔ D.isPositive c = false) then
      (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) •
        ((μ.neighbourMap n s c).restrictScalars ℚ).comp (LinearMap.proj (symmDiff s {c}))
    else 0

/-- The differential of the factorizations is the sum of the terms of the rows. -/
lemma totalDifferential_eq_sum : μ.totalDifferential n = ∑ r, μ.rowTerm n r := by
  refine LinearMap.ext fun v => funext fun s => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply]
  show koszulDifferential (μ.first n s) (μ.second s) (v s) = _
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply]
  rfl

/-- The differential of the cube is the sum of the terms of the crossings. -/
lemma edgeDifferential_eq_sum : μ.edgeDifferential n = ∑ c, μ.crossingTerm n c := by
  refine LinearMap.ext fun v => funext fun s => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [edgeDifferential, crossingTerm, LinearMap.pi_apply, LinearMap.sum_apply]

variable {μ n} {μ' : LinkMarking D'} {f : μ.Chain →ₗ[ℚ] μ'.Chain}

variable (f) in
/-- The pairs of polynomials with which `f` commutes. -/
def scalarPairs : Subring (μ.Ring × μ'.Ring) where
  carrier := {x | ∀ v, f (x.1 • v) = x.2 • f v}
  mul_mem' {x y} hx hy v := by
    show f ((x.1 * y.1) • v) = (x.2 * y.2) • f v
    rw [mul_smul, mul_smul, hx, hy]
  one_mem' v := by simp
  add_mem' {x y} hx hy v := by
    show f ((x.1 + y.1) • v) = (x.2 + y.2) • f v
    rw [add_smul, add_smul, map_add, hx, hy]
  zero_mem' v := by simp
  neg_mem' {x} hx v := by
    show f ((-x.1) • v) = (-x.2) • f v
    have h₁ : (-x.1) • v + x.1 • v = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
    have h₂ : (-x.2) • f v + x.2 • f v = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
    rw [eq_neg_of_add_eq_zero_left h₁, map_neg, hx v, eq_neg_of_add_eq_zero_left h₂]

lemma one_mem_scalarPairs : ((1 : μ.Ring), (1 : μ'.Ring)) ∈ scalarPairs f :=
  (scalarPairs f).one_mem

lemma zero_mem_scalarPairs : ((0 : μ.Ring), (0 : μ'.Ring)) ∈ scalarPairs f :=
  (scalarPairs f).zero_mem

lemma neg_one_mem_scalarPairs : ((-1 : μ.Ring), (-1 : μ'.Ring)) ∈ scalarPairs f :=
  fun v => by
    have h₁ : (-1 : μ.Ring) • v + (1 : μ.Ring) • v = 0 := by
      rw [← add_smul, neg_add_cancel, zero_smul]
    have h₂ : (-1 : μ'.Ring) • f v + (1 : μ'.Ring) • f v = 0 := by
      rw [← add_smul, neg_add_cancel, zero_smul]
    rw [one_smul] at h₁ h₂
    show f ((-1 : μ.Ring) • v) = (-1 : μ'.Ring) • f v
    rw [eq_neg_of_add_eq_zero_left h₁, map_neg, eq_neg_of_add_eq_zero_left h₂]

lemma mul_mem_scalarPairs {a b : μ.Ring} {a' b' : μ'.Ring} (ha : (a, a') ∈ scalarPairs f)
    (hb : (b, b') ∈ scalarPairs f) : (a * b, a' * b') ∈ scalarPairs f := fun v => by
  show f ((a * b) • v) = (a' * b') • f v
  rw [mul_smul, mul_smul]
  exact (ha (b • v)).trans (congrArg (a' • ·) (hb v))

lemma sub_mem_scalarPairs {a b : μ.Ring} {a' b' : μ'.Ring} (ha : (a, a') ∈ scalarPairs f)
    (hb : (b, b') ∈ scalarPairs f) : (a - b, a' - b') ∈ scalarPairs f := fun v => by
  have h₁ : (a - b) • v + b • v = a • v := by rw [← add_smul, sub_add_cancel]
  have h₂ : (a' - b') • f v + b' • f v = a' • f v := by rw [← add_smul, sub_add_cancel]
  show f ((a - b) • v) = (a' - b') • f v
  rw [eq_sub_of_add_eq h₁, map_sub, ha v, hb v, eq_sub_of_add_eq h₂]

lemma skew_of_mem_scalarPairs {x : μ.Ring × μ'.Ring} (hx : x ∈ scalarPairs f) :
    Skew f (DistribSMul.toLinearMap ℚ μ.Chain x.1) (DistribSMul.toLinearMap ℚ μ'.Chain x.2) 1 :=
  .of_apply fun v => by simpa using hx v

/-- The projection to the resolutions wide at `c`. -/
lemma wideUp_wideDown_apply (c : Fin D.numCrossings) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) :
    μ.wideUp c (μ.wideDown c v) s = if c ∈ s then v s else 0 := by
  rw [wideUp_apply, wideDown_apply]
  by_cases h : c ∈ s <;>
    simp [h, Finset.mem_symmDiff, koszulSign_symmDiff, smul_smul, koszulSign_mul_self]

/-- The projection to the resolutions smoothed at `c`. -/
lemma wideDown_wideUp_apply (c : Fin D.numCrossings) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) :
    μ.wideDown c (μ.wideUp c v) s = if c ∈ s then 0 else v s := by
  rw [wideDown_apply, wideUp_apply]
  by_cases h : c ∈ s <;>
    simp [h, Finset.mem_symmDiff, koszulSign_symmDiff, smul_smul, koszulSign_mul_self]

/-- The multiplication by a polynomial, as an operator on the chains. -/
abbrev scale (μ : LinkMarking D) (P : μ.Ring) : μ.Chain →ₗ[ℚ] μ.Chain :=
  DistribSMul.toLinearMap ℚ μ.Chain P

/-- A row whose coefficients do not depend on the resolution. -/
lemma rowTerm_eq_const (r : Fin μ.numRows) {a b : μ.Ring}
    (ha : ∀ s : Finset (Fin D.numCrossings), μ.first n s r = a)
    (hb : ∀ s : Finset (Fin D.numCrossings), μ.second s r = b) :
    μ.rowTerm n r = scale μ a ∘ₗ μ.rowUp r + scale μ b ∘ₗ μ.rowDown r := by
  refine LinearMap.ext fun v => funext fun s => funext fun S => ?_
  show koszulTerm (μ.first n s) (μ.second s) r (v s) S = _
  simp only [LinearMap.add_apply, LinearMap.comp_apply, scale, DistribSMul.toLinearMap_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowUp_apply_apply, rowDown_apply_apply]
  by_cases h : r ∈ S <;> simp [koszulTerm, h, ha, hb] <;> ring

/-- A row whose coefficients depend on whether `c` is wide. -/
lemma rowTerm_eq_ite (r : Fin μ.numRows) (c : Fin D.numCrossings) {a a' b b' : μ.Ring}
    (ha : ∀ s : Finset (Fin D.numCrossings), μ.first n s r = if c ∈ s then a else a')
    (hb : ∀ s : Finset (Fin D.numCrossings), μ.second s r = if c ∈ s then b else b') :
    μ.rowTerm n r =
      (scale μ a ∘ₗ μ.rowUp r + scale μ b ∘ₗ μ.rowDown r) ∘ₗ μ.wideUp c ∘ₗ μ.wideDown c +
      (scale μ a' ∘ₗ μ.rowUp r + scale μ b' ∘ₗ μ.rowDown r) ∘ₗ μ.wideDown c ∘ₗ μ.wideUp c := by
  refine LinearMap.ext fun v => funext fun s => funext fun S => ?_
  show koszulTerm (μ.first n s) (μ.second s) r (v s) S = _
  simp only [LinearMap.add_apply, LinearMap.comp_apply, scale, DistribSMul.toLinearMap_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowUp_apply_apply, rowDown_apply_apply,
    wideUp_wideDown_apply, wideDown_wideUp_apply]
  by_cases hc : c ∈ s <;> by_cases h : r ∈ S <;> simp [koszulTerm, h, hc, ha, hb] <;> ring

variable (f) in
/-- The map commutes up to the signs `ε`, `δ` with the operators of two crossings and up to
nothing with the variables at their corners. -/
structure RespectsCrossing (c : Fin D.numCrossings) (c' : Fin D'.numCrossings) (ε δ : ℚ) :
    Prop where
  corner : ∀ k, (μ.cornerVariable c k, μ'.cornerVariable c' k) ∈ scalarPairs f
  rowUp : ∀ t, Skew f (μ.rowUp (PairMap.row c t)) (μ'.rowUp (PairMap.row c' t)) ε
  rowDown : ∀ t, Skew f (μ.rowDown (PairMap.row c t)) (μ'.rowDown (PairMap.row c' t)) ε
  wideUp : Skew f (μ.wideUp c) (μ'.wideUp c') δ
  wideDown : Skew f (μ.wideDown c) (μ'.wideDown c') δ

/-- Operators with corresponding coefficients commute with `f` up to the sign of the operators. -/
lemma skew_scale_comp {A : μ.Chain →ₗ[ℚ] μ.Chain} {B : μ'.Chain →ₗ[ℚ] μ'.Chain} {P : μ.Ring}
    {P' : μ'.Ring} {ε : ℚ} (hP : (P, P') ∈ scalarPairs f) (h : Skew f A B ε) :
    Skew f (scale μ P ∘ₗ A) (scale μ' P' ∘ₗ B) ε :=
  one_mul ε ▸ (skew_of_mem_scalarPairs hP).comp h

variable {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} {ε δ : ℚ}

lemma RespectsCrossing.first_mem (h : RespectsCrossing f c c' ε δ) (P : Prop) [Decidable P]
    (t : Fin 2) :
    ((if P then ![wideEdgeFirst n (μ.cornerVariable c 0) (μ.cornerVariable c 1)
          (μ.cornerVariable c 2) (μ.cornerVariable c 3),
          wideEdgeSecond n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
            (μ.cornerVariable c 3)]
        else ![arcPolynomial n (μ.cornerVariable c 0) (μ.cornerVariable c 3),
          arcPolynomial n (μ.cornerVariable c 1) (μ.cornerVariable c 2)]) t,
      (if P then ![wideEdgeFirst n (μ'.cornerVariable c' 0) (μ'.cornerVariable c' 1)
          (μ'.cornerVariable c' 2) (μ'.cornerVariable c' 3),
          wideEdgeSecond n (μ'.cornerVariable c' 0) (μ'.cornerVariable c' 1)
            (μ'.cornerVariable c' 2) (μ'.cornerVariable c' 3)]
        else ![arcPolynomial n (μ'.cornerVariable c' 0) (μ'.cornerVariable c' 3),
          arcPolynomial n (μ'.cornerVariable c' 1) (μ'.cornerVariable c' 2)]) t) ∈
      scalarPairs f := by
  let S := scalarPairs f
  let z : Fin 4 → S := fun k => ⟨_, h.corner k⟩
  let w : S := (if P then ![wideEdgeFirst n (z 0) (z 1) (z 2) (z 3),
      wideEdgeSecond n (z 0) (z 1) (z 2) (z 3)]
    else ![arcPolynomial n (z 0) (z 3), arcPolynomial n (z 1) (z 2)]) t
  suffices hh : (w : μ.Ring × μ'.Ring) = (_, _) from hh ▸ w.2
  exact Prod.ext (Marking.map_crossingFirst ((RingHom.fst _ _).comp S.subtype) n (fun _ => rfl) t)
    (Marking.map_crossingFirst ((RingHom.snd _ _).comp S.subtype) n (fun _ => rfl) t)

lemma RespectsCrossing.second_mem (h : RespectsCrossing f c c' ε δ) (P : Prop) [Decidable P]
    (t : Fin 2) :
    ((if P then ![μ.cornerVariable c 0 + μ.cornerVariable c 1 - μ.cornerVariable c 2 -
          μ.cornerVariable c 3, μ.cornerVariable c 0 * μ.cornerVariable c 1 -
          μ.cornerVariable c 2 * μ.cornerVariable c 3]
        else ![μ.cornerVariable c 0 - μ.cornerVariable c 3,
          μ.cornerVariable c 1 - μ.cornerVariable c 2]) t,
      (if P then ![μ'.cornerVariable c' 0 + μ'.cornerVariable c' 1 - μ'.cornerVariable c' 2 -
          μ'.cornerVariable c' 3, μ'.cornerVariable c' 0 * μ'.cornerVariable c' 1 -
          μ'.cornerVariable c' 2 * μ'.cornerVariable c' 3]
        else ![μ'.cornerVariable c' 0 - μ'.cornerVariable c' 3,
          μ'.cornerVariable c' 1 - μ'.cornerVariable c' 2]) t) ∈ scalarPairs f := by
  let S := scalarPairs f
  let z : Fin 4 → S := fun k => ⟨_, h.corner k⟩
  let w : S := (if P then ![z 0 + z 1 - z 2 - z 3, z 0 * z 1 - z 2 * z 3]
    else ![z 0 - z 3, z 1 - z 2]) t
  suffices hh : (w : μ.Ring × μ'.Ring) = (_, _) from hh ▸ w.2
  exact Prod.ext (Marking.map_crossingSecond ((RingHom.fst _ _).comp S.subtype) (fun _ => rfl) t)
    (Marking.map_crossingSecond ((RingHom.snd _ _).comp S.subtype) (fun _ => rfl) t)

/-- A map that respects a crossing commutes with the term of each of its rows. -/
lemma RespectsCrossing.skew_rowTerm (h : RespectsCrossing f c c' ε δ) (hδ : δ * δ = 1)
    (t : Fin 2) :
    Skew f (μ.rowTerm n (PairMap.row c t)) (μ'.rowTerm n (PairMap.row c' t)) ε := by
  have hc : ∀ {E : LinkDiagram} (ν : LinkMarking E) (d : Fin E.numCrossings)
      (s : Finset (Fin E.numCrossings)),
      ν.first n s (PairMap.row d t) =
          (if d ∈ s then ![wideEdgeFirst n (ν.cornerVariable d 0) (ν.cornerVariable d 1)
              (ν.cornerVariable d 2) (ν.cornerVariable d 3),
              wideEdgeSecond n (ν.cornerVariable d 0) (ν.cornerVariable d 1)
                (ν.cornerVariable d 2) (ν.cornerVariable d 3)] t
            else ![arcPolynomial n (ν.cornerVariable d 0) (ν.cornerVariable d 3),
              arcPolynomial n (ν.cornerVariable d 1) (ν.cornerVariable d 2)] t) ∧
        ν.second s (PairMap.row d t) =
          (if d ∈ s then ![ν.cornerVariable d 0 + ν.cornerVariable d 1 - ν.cornerVariable d 2 -
              ν.cornerVariable d 3, ν.cornerVariable d 0 * ν.cornerVariable d 1 -
              ν.cornerVariable d 2 * ν.cornerVariable d 3] t
            else ![ν.cornerVariable d 0 - ν.cornerVariable d 3,
              ν.cornerVariable d 1 - ν.cornerVariable d 2] t) := by
    intro E ν d s
    have e : finProdFinEquiv.symm (finProdFinEquiv (d, t)) = (d, t) :=
      Equiv.symm_apply_apply _ _
    refine ⟨(Fin.append_left _ _ _).trans ?_, (Fin.append_left _ _ _).trans ?_⟩ <;> erw [e] <;>
      by_cases hd : d ∈ s <;>
      first
        | exact (congrFun (if_pos hd) t).trans (if_pos hd).symm
        | exact (congrFun (if_neg hd) t).trans (if_neg hd).symm
  rw [rowTerm_eq_ite _ c (fun s => (hc μ c s).1) (fun s => (hc μ c s).2),
    rowTerm_eq_ite _ c' (fun s => (hc μ' c' s).1) (fun s => (hc μ' c' s).2)]
  have h₁ := fun (P : Prop) [Decidable P] => h.first_mem (n := n) P t
  have h₂ := fun (P : Prop) [Decidable P] => h.second_mem P t
  have w₁ := ((skew_scale_comp (h₁ True) (h.rowUp t)).add
    (skew_scale_comp (h₂ True) (h.rowDown t))).comp (h.wideUp.comp h.wideDown)
  have w₀ := ((skew_scale_comp (h₁ False) (h.rowUp t)).add
    (skew_scale_comp (h₂ False) (h.rowDown t))).comp (h.wideDown.comp h.wideUp)
  rw [hδ, mul_one] at w₁ w₀
  simpa using w₁.add w₀

/-- The combination of the two operators of a row with the coefficients `x`. -/
def rowPair (μ : LinkMarking D) (r : Fin μ.numRows) (x : μ.Ring × μ.Ring) :
    μ.Chain →ₗ[ℚ] μ.Chain :=
  scale μ x.1 ∘ₗ μ.rowUp r + scale μ x.2 ∘ₗ μ.rowDown r

/-- A combination of the two operators of a row is a one-row operator with constant entries. -/
lemma rowPair_apply (r : Fin μ.numRows) (x : μ.Ring × μ.Ring) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) :
    rowPair μ r x v s = koszulTerm (fun _ => x.1) (fun _ => x.2) r (v s) := by
  funext S
  simp only [rowPair, LinearMap.add_apply, LinearMap.comp_apply, scale,
    DistribSMul.toLinearMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowUp_apply_apply,
    rowDown_apply_apply]
  by_cases hS : r ∈ S <;> simp [koszulTerm, hS] <;> ring

/-- The map at the two rows of a crossing, on every resolution. -/
def atCrossing (μ : LinkMarking D) (c : Fin D.numCrossings)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) μ.Ring) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s => ((PairMap.map c U).restrictScalars ℚ).comp (LinearMap.proj s)

/-- The term of a crossing is the map `χ` there after the change of the crossing. -/
lemma crossingTerm_eq (c : Fin D.numCrossings) :
    μ.crossingTerm n c = atCrossing μ c
      (if D.isPositive c then chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1)
          (μ.cornerVariable c 2) (μ.cornerVariable c 3)
        else chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
          (μ.cornerVariable c 3)) ∘ₗ
        (if D.isPositive c then μ.wideDown c else μ.wideUp c) := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [crossingTerm, LinearMap.comp_apply, LinearMap.pi_apply]
  cases hp : D.isPositive c <;> by_cases hs : c ∈ s
  · rw [if_pos (iff_of_true hs rfl)]
    have e : μ.neighbourMap n s c = PairMap.map c (chiZero n (μ.cornerVariable c 0)
        (μ.cornerVariable c 1) (μ.cornerVariable c 2) (μ.cornerVariable c 3)) :=
      congrArg (PairMap.map c) (if_pos hs)
    show (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) •
      μ.neighbourMap n s c (v _) = PairMap.map c _ (μ.wideUp c v s)
    rw [e, wideUp_apply, if_pos hs, edgeSign_eq_koszulSign]
    exact (pairMap_rat_smul c _ _ _).symm
  · rw [if_neg fun h => hs (h.2 rfl)]
    show (0 : Finset (Fin μ.numRows) → μ.Ring) = PairMap.map c _ (μ.wideUp c v s)
    rw [wideUp_apply, if_neg hs]
    exact (map_zero _).symm
  · rw [if_neg fun h => Bool.noConfusion (h.1 hs)]
    show (0 : Finset (Fin μ.numRows) → μ.Ring) = PairMap.map c _ (μ.wideDown c v s)
    rw [wideDown_apply, if_pos hs]
    exact (map_zero _).symm
  · rw [if_pos (iff_of_false hs Bool.noConfusion)]
    have e : μ.neighbourMap n s c = PairMap.map c (chiOne n (μ.cornerVariable c 0)
        (μ.cornerVariable c 1) (μ.cornerVariable c 2) (μ.cornerVariable c 3)) :=
      congrArg (PairMap.map c) (if_neg hs)
    show (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) •
      μ.neighbourMap n s c (v _) = PairMap.map c _ (μ.wideDown c v s)
    rw [e, wideDown_apply, if_neg hs, edgeSign_eq_koszulSign]
    exact (pairMap_rat_smul c _ _ _).symm

/-- The map at the rows of a crossing as a sum of composites of operators of these rows. -/
lemma atCrossing_eq_sum (c : Fin D.numCrossings) (U : Fin 2 → Matrix (Fin 2) (Fin 2) μ.Ring) :
    atCrossing μ c U = ∑ A : Finset (Fin 2),
      (scale μ (localEntry U A A) ∘ₗ
          ((rowPair μ (PairMap.row c 0) (PairMap.indicator A 0) ∘ₗ
              rowPair μ (PairMap.row c 0) (1, 1)) ∘ₗ
            (rowPair μ (PairMap.row c 1) (PairMap.indicator A 1) ∘ₗ
              rowPair μ (PairMap.row c 1) (1, 1))) +
        scale μ (localEntry U A Aᶜ * (if 1 ∈ A then -1 else 1)) ∘ₗ
          (rowPair μ (PairMap.row c 0) (PairMap.indicator A 0) ∘ₗ
            rowPair μ (PairMap.row c 1) (PairMap.indicator A 1))) := by
  refine LinearMap.ext fun v => funext fun s => ?_
  show PairMap.map c U (v s) = _
  refine (PairMap.map_eq_sum c U (v s)).trans ?_
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, rowPair_apply, scale,
    DistribSMul.toLinearMap_apply, Pi.add_apply, Pi.smul_apply]
  rfl

/-- Corresponding matrices have corresponding entries at pairs of sets. -/
lemma localEntry_mem_scalarPairs {U : Fin 2 → Matrix (Fin 2) (Fin 2) μ.Ring}
    {U' : Fin 2 → Matrix (Fin 2) (Fin 2) μ'.Ring}
    (hU : ∀ p i j, (U p i j, U' p i j) ∈ scalarPairs f) (A B : Finset (Fin 2)) :
    (localEntry U A B, localEntry U' A B) ∈ scalarPairs f := by
  unfold localEntry
  split
  · exact hU _ _ _
  · exact zero_mem_scalarPairs

/-- The indicators of membership correspond. -/
lemma indicator_mem_scalarPairs (A : Finset (Fin 2)) (u : Fin 2) :
    ((PairMap.indicator (R := μ.Ring) A u).1, (PairMap.indicator (R := μ'.Ring) A u).1) ∈
        scalarPairs f ∧
      ((PairMap.indicator (R := μ.Ring) A u).2, (PairMap.indicator (R := μ'.Ring) A u).2) ∈
        scalarPairs f := by
  unfold PairMap.indicator
  split
  · exact ⟨one_mem_scalarPairs, zero_mem_scalarPairs⟩
  · exact ⟨zero_mem_scalarPairs, one_mem_scalarPairs⟩

/-- A map that respects a crossing commutes with the maps at its two rows. -/
lemma RespectsCrossing.skew_atCrossing (h : RespectsCrossing f c c' ε δ) (hε : ε * ε = 1)
    {U : Fin 2 → Matrix (Fin 2) (Fin 2) μ.Ring} {U' : Fin 2 → Matrix (Fin 2) (Fin 2) μ'.Ring}
    (hU : ∀ p i j, (U p i j, U' p i j) ∈ scalarPairs f) :
    Skew f (atCrossing μ c U) (atCrossing μ' c' U') 1 := by
  have hloc := localEntry_mem_scalarPairs hU
  have hind := indicator_mem_scalarPairs (f := f)
  have hop : ∀ (t : Fin 2) {x : μ.Ring × μ.Ring} {x' : μ'.Ring × μ'.Ring},
      (x.1, x'.1) ∈ scalarPairs f → (x.2, x'.2) ∈ scalarPairs f →
      Skew f (rowPair μ (PairMap.row c t) x) (rowPair μ' (PairMap.row c' t) x') ε :=
    fun t _ _ hx hy =>
      (skew_scale_comp hx (h.rowUp t)).add (skew_scale_comp hy (h.rowDown t))
  rw [atCrossing_eq_sum c U, atCrossing_eq_sum c' U']
  refine Skew.sum Finset.univ fun A _ => ?_
  have hsign : ((if 1 ∈ A then (-1) else 1 : μ.Ring), (if 1 ∈ A then (-1) else 1 : μ'.Ring)) ∈
      scalarPairs f := by
    split
    · exact neg_one_mem_scalarPairs
    · exact one_mem_scalarPairs
  have e₀ := (hop 0 (hind A 0).1 (hind A 0).2).comp
    (hop 0 (x := (1, 1)) (x' := (1, 1)) one_mem_scalarPairs one_mem_scalarPairs)
  have e₁ := (hop 1 (hind A 1).1 (hind A 1).2).comp
    (hop 1 (x := (1, 1)) (x' := (1, 1)) one_mem_scalarPairs one_mem_scalarPairs)
  have e := e₀.comp e₁
  have e₂ := (hop 0 (hind A 0).1 (hind A 0).2).comp (hop 1 (hind A 1).1 (hind A 1).2)
  rw [hε, one_mul] at e
  rw [hε] at e₂
  exact Skew.add
    (skew_scale_comp (P := localEntry U A A) (P' := localEntry U' A A) (hloc A A) e)
    (skew_scale_comp (P := localEntry U A Aᶜ * (if 1 ∈ A then (-1) else 1))
      (P' := localEntry U' A Aᶜ * (if 1 ∈ A then (-1) else 1))
      (mul_mem_scalarPairs (hloc A Aᶜ) hsign) e₂)

/-- A map that respects two crossings of one sign commutes with their terms. -/
lemma RespectsCrossing.skew_crossingTerm (h : RespectsCrossing f c c' ε δ) (hε : ε * ε = 1)
    (hp : D'.isPositive c' = D.isPositive c) :
    Skew f (μ.crossingTerm n c) (μ'.crossingTerm n c') δ := by
  rw [crossingTerm_eq, crossingTerm_eq, hp]
  have hU : ∀ p i j, ((if D.isPositive c then chiOne n (μ.cornerVariable c 0)
        (μ.cornerVariable c 1) (μ.cornerVariable c 2) (μ.cornerVariable c 3)
      else chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)) p i j,
      (if D.isPositive c then chiOne n (μ'.cornerVariable c' 0) (μ'.cornerVariable c' 1)
        (μ'.cornerVariable c' 2) (μ'.cornerVariable c' 3)
      else chiZero n (μ'.cornerVariable c' 0) (μ'.cornerVariable c' 1) (μ'.cornerVariable c' 2)
        (μ'.cornerVariable c' 3)) p i j) ∈ scalarPairs f := by
    intro p i j
    let S := scalarPairs f
    let z : Fin 4 → S := fun k => ⟨_, h.corner k⟩
    let P : Prop := D.isPositive c = false
    let w : S := (if P then chiZero n (z 0) (z 1) (z 2) (z 3)
      else chiOne n (z 0) (z 1) (z 2) (z 3)) p i j
    suffices hh : (w : μ.Ring × μ'.Ring) = (_, _) from hh ▸ w.2
    exact Prod.ext
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) μ.Ring => M i j)
        (Marking.map_chi ((RingHom.fst _ _).comp S.subtype) n (P := P) (q := D.isPositive c)
          Iff.rfl (x' := fun k => μ.cornerVariable c k) (fun _ => rfl) p))
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) μ'.Ring => M i j)
        (Marking.map_chi ((RingHom.snd _ _).comp S.subtype) n (P := P) (q := D.isPositive c)
          Iff.rfl (x' := fun k => μ'.cornerVariable c' k) (fun _ => rfl) p))
  cases hq : D.isPositive c
  · simpa [hq] using (h.skew_atCrossing hε (fun p i j => by simpa [hq] using hU p i j)).comp
      h.wideUp
  · simpa [hq] using (h.skew_atCrossing hε (fun p i j => by simpa [hq] using hU p i j)).comp
      h.wideDown

/-- A map that commutes with the operators of two arcs and with their ends commutes with their
terms. -/
lemma skew_rowTerm_arc {j : Fin μ.arcs.length} {j' : Fin μ'.arcs.length}
    (hfst : ((μ.arcs.get j).1, (μ'.arcs.get j').1) ∈ scalarPairs f)
    (hsnd : ((μ.arcs.get j).2, (μ'.arcs.get j').2) ∈ scalarPairs f)
    (hup : Skew f (μ.rowUp (Fin.natAdd _ j)) (μ'.rowUp (Fin.natAdd _ j')) ε)
    (hdown : Skew f (μ.rowDown (Fin.natAdd _ j)) (μ'.rowDown (Fin.natAdd _ j')) ε) :
    Skew f (μ.rowTerm n (Fin.natAdd _ j)) (μ'.rowTerm n (Fin.natAdd _ j')) ε := by
  have hpoly : (arcPolynomial n (μ.arcs.get j).1 (μ.arcs.get j).2,
      arcPolynomial n (μ'.arcs.get j').1 (μ'.arcs.get j').2) ∈ scalarPairs f := by
    let S := scalarPairs f
    let w : S := arcPolynomial n (⟨_, hfst⟩ : S) ⟨_, hsnd⟩
    suffices hh : (w : μ.Ring × μ'.Ring) = (_, _) from hh ▸ w.2
    exact Prod.ext (map_arcPolynomial ((RingHom.fst _ _).comp S.subtype) n _ _)
      (map_arcPolynomial ((RingHom.snd _ _).comp S.subtype) n _ _)
  rw [rowTerm_eq_const (Fin.natAdd _ j) (fun _ => Fin.append_right _ _ j)
      (fun _ => Fin.append_right _ _ j),
    rowTerm_eq_const (Fin.natAdd _ j') (fun _ => Fin.append_right _ _ j')
      (fun _ => Fin.append_right _ _ j')]
  exact (skew_scale_comp hpoly hup).add (skew_scale_comp (sub_mem_scalarPairs hfst hsnd) hdown)

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky
