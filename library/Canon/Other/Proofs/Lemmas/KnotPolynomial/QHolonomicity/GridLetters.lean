import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableFrame
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GridSum

/-!
# The states of a cable as a sum over letters on its parallels

When the loops of every state of a cable are the sums over letters with the weights of the model,
the sum over all states is the state sum of the cable: the arcs and caps at each crossing of the
cable give the weight of the crossing, and the port and start of each parallel leave the turning of
its letter.
-/

noncomputable section

namespace Canon.QHolonomicity

open BracketTransfer Loops

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The arcs at a crossing of the cable in a smoothing, at the letters where the upper and the
lower strand enter (`iu`, `il`) and leave (`ou`, `ol`). -/
def smoothingArcs (pos isB : Bool) (iu il ou ol : Bool) : R :=
  if pos then
    if isB then cupWeight A iu il * cupWeight A ol ou else cupWeight A ou il * cupWeight A iu ol
  else
    if isB then cupWeight A il ou * cupWeight A ol iu else cupWeight A il iu * cupWeight A ou ol

/-- The cap between the letter `p` before a crossing and the letter `i` at its entrance. -/
def entranceCap (left : Bool) (p i : Bool) : R :=
  if left then capWeight A p i else capWeight A i p

/-- The arc between the port and the start of a parallel. -/
def portArc (left : Bool) (port start : Bool) : R :=
  if left then cupWeight A port start else cupWeight A start port

theorem entranceCap_eq_zero {left p i : Bool} (h : i ≠ !p) : entranceCap A left p i = 0 := by
  cases left <;> cases p <;> cases i <;> simp_all [entranceCap, capWeight]

theorem portArc_eq_zero {left port start : Bool} (h : port ≠ !start) :
    portArc A left port start = 0 := by
  cases left <;> cases port <;> cases start <;> simp_all [portArc, cupWeight]

/-- The smoothings of a crossing with the caps at its two entrances give its weight. -/
theorem smoothing_contract (pos : Bool) (pu pl ou ol : Bool) :
    ((A : R) * smoothingArcs A pos false (!pu) (!pl) ou ol +
        (↑A⁻¹ : R) * smoothingArcs A pos true (!pu) (!pl) ou ol) *
      (entranceCap A pos pu (!pu) * entranceCap A (!pos) pl (!pl)) =
        crossingWeight A pos pu pl ou ol := by
  have h1 := A.mul_inv
  cases pos <;> cases pu <;> cases pl <;> cases ou <;> cases ol <;>
    simp [smoothingArcs, entranceCap, crossingWeight, cupWeight, capWeight] <;> grind

/-- The port, the start and the edge to them leave the turning of the letter. -/
theorem port_contract (left : Bool) (y z : Bool) (e : ℤ) :
    portArc A left (!z) z * (capWeight A y (!z) * ((turnWeight A y ^ e : Rˣ) : R)) =
      if y = z then
        (((-A ^ 2) ^ (((if left then 0 else 1) - e) * (if z then 1 else -1)) : Rˣ) : R)
      else 0 := by
  have h1 : portArc A left (!z) z * capWeight A z (!z) =
      (((-A ^ 2) ^ ((if left then 0 else 1) * (if z then 1 else -1) : ℤ) : Rˣ) : R) := by
    have h := A.mul_inv
    cases left <;> cases z <;> simp [portArc, cupWeight, capWeight, ← inv_pow] <;> grind
  have h2 : turnWeight A z ^ e = (-A ^ 2) ^ (-e * (if z then 1 else -1)) := by
    cases z <;> simp [turnWeight, ← inv_zpow, inv_neg]
  by_cases h : y = z
  · subst h
    rw [if_pos rfl, ← mul_assoc, h1, h2, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  · rw [if_neg h]
    cases y <;> cases z <;> first | exact absurd rfl h | simp [capWeight]

theorem zpow_finsum_eq_prod {G : Type*} [CommGroup G] (g : G) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) : g ^ (∑ i ∈ s, f i) = ∏ i ∈ s, g ^ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

variable {D : LinkDiagram} {j : D.Component → ℕ}

/-- The letters along each parallel at a visit, from its start to the end of its grid. -/
abbrev Paths (D : LinkDiagram) (j : D.Component → ℕ) : Type :=
  ∀ q : Parallel D j, Fin (D.crossedCopies j q.1 + 1) → Bool

/-- The letters on the points of the model given by the letters along the parallels. -/
def pointLetters (X : Paths D j) : ModelPoint D j → Bool
  | .inl (q, true) => X q 0
  | .inl (q, false) => !X q 0
  | .inr (a, true) => X ⟨a.1, a.2.1⟩ a.2.2.succ
  | .inr (a, false) => !X ⟨a.1, a.2.1⟩ a.2.2.castSucc

/-- The letters along the parallels at their starts and exits. -/
def pathLetters (t : ModelPoint D j → Bool) : Paths D j := fun q =>
  Fin.cons (t (.inl (q, true))) fun p => t (.inr (⟨q.1, q.2, p⟩, true))

theorem pathLetters_pointLetters (X : Paths D j) : pathLetters (pointLetters X) = X :=
  funext fun q => funext fun i => by cases i using Fin.cases <;> rfl

theorem apply_modelEdge_entrance (t : ModelPoint D j → Bool) (a : D.CableVisit j) :
    t (modelEdge (.inr (a, false))) = pathLetters t ⟨a.1, a.2.1⟩ a.2.2.castSucc := by
  obtain ⟨v, k, p, hp⟩ := a
  cases p with
  | zero => simp [modelEdge, pathLetters]
  | succ p => simp [modelEdge, pathLetters, Fin.castSucc_mk]; rfl

theorem apply_lastPoint (t : ModelPoint D j → Bool) (q : Parallel D j) :
    t (lastPoint q) = pathLetters t q (Fin.last _) := by
  rw [lastPoint]
  split_ifs with h
  · have e : Fin.last (D.crossedCopies j q.1) =
        (⟨D.crossedCopies j q.1 - 1, by omega⟩ : Fin (D.crossedCopies j q.1)).succ :=
      Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)
    rw [e, pathLetters, Fin.cons_succ]
  · have e : Fin.last (D.crossedCopies j q.1) = 0 := Fin.ext (by simp; omega)
    rw [e, pathLetters, Fin.cons_zero]

variable (D j)

/-- A crossing of the cable and one of its strands as a visit. -/
def crossingVisit : Fin (D.cable j).numCrossings × Bool ≃ D.CableVisit j :=
  ((D.cableNumbering j).symm.prodCongr (Equiv.refl Bool)).trans (D.cableVisitEquiv j)

theorem isLeftVisit_crossingVisit (x : Fin (D.cable j).numCrossings) (b : Bool) :
    isLeftVisit D (crossingVisit D j (x, b)).1 = ((D.cable j).isPositive x == b) := by
  have h : ∀ y : D.CableCrossing j, (D.cableVisitEquiv j (y, b)).1 = (y.1, b) := by
    rintro ⟨c, a, a'⟩
    cases b <;> rfl
  show (D.isPositive (D.cableVisitEquiv j ((D.cableNumbering j).symm x, b)).1.1 ==
    (D.cableVisitEquiv j ((D.cableNumbering j).symm x, b)).1.2) = _
  rw [h]
  rfl

/-- Next parallels as an equivalence. -/
def nextParallel : Equiv.Perm (Parallel D j) :=
  ⟨Parallel.next, Parallel.prev, Parallel.prev_next, Parallel.next_prev⟩

/-- The paths as pairs of families at each crossing. -/
def pathPairs : Paths D j ≃ ∀ c, (Fin (D.strandCopies j (c, true)) →
    Fin (D.strandCopies j (c, false) + 1) → Bool) ×
      (Fin (D.strandCopies j (c, false)) → Fin (D.strandCopies j (c, true) + 1) → Bool) where
  toFun X c := (fun b => X ⟨(c, true), b⟩, fun a => X ⟨(c, false), a⟩)
  invFun Y
    | ⟨(c, true), b⟩ => (Y c).1 b
    | ⟨(c, false), a⟩ => (Y c).2 a
  left_inv X := by funext ⟨⟨c, b⟩, k⟩; cases b <;> rfl
  right_inv Y := rfl

/-- The exponents of the turnings that the ports and starts leave. -/
def portTurning (e : Fin D.numCrossings × Bool → ℤ) (v : Fin D.numCrossings × Bool) : ℤ :=
  (if isLeftVisit D v then 0 else 1) - e (D.nextVisit.symm v)

variable {D j}

/-- The weight of the arcs of a state of the cable. -/
theorem arcProduct_modelPairing (B : Finset (Fin (D.cable j).numCrossings))
    (t : Finset (ModelPoint D j)) :
    arcProduct A Finset.univ (modelPlace D j) (modelPairing D j B) t =
      (∏ q : Parallel D j, portArc A (isLeftVisit D q.1) (decide (Sum.inl (q, false) ∈ t))
          (decide (Sum.inl (q, true) ∈ t))) *
        ∏ x, smoothingArcs A ((D.cable j).isPositive x) (decide (x ∈ B))
          (decide (Sum.inr (crossingVisit D j (x, true), false) ∈ t))
          (decide (Sum.inr (crossingVisit D j (x, false), false) ∈ t))
          (decide (Sum.inr (crossingVisit D j (x, true), true) ∈ t))
          (decide (Sum.inr (crossingVisit D j (x, false), true) ∈ t)) := by
  rw [arcProduct, Fintype.prod_sum_type, Fintype.prod_prod_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun q _ => ?_) ?_
  · obtain ⟨v, k⟩ := q
    rw [Fintype.prod_bool]
    have := k.isLt
    cases h : isLeftVisit D v
    · simp only [modelPairing, modelPlace, h, portArc, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, if_false, if_true]
      rw [if_pos (by omega), if_neg (by omega), mul_one]
    · simp only [modelPairing, modelPlace, h, portArc, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, if_false, if_true]
      rw [if_neg (by omega), if_pos (by omega), one_mul]
  · rw [← Fintype.prod_equiv (slotPoint D j) _ _ (fun _ => rfl), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hs : ∀ i, slotPoint D j (x, i) = (crossingVisit D j (x, decide (i = 1 ∨ i = 3)),
        ![false, (D.cable j).isPositive x, true, !(D.cable j).isPositive x] i) := fun _ => rfl
    simp only [modelPairing, Equiv.symm_apply_apply, UnorientedDiagram.smoothPartner]
    simp only [hs,
      modelPlace, isLeftVisit_crossingVisit, Fin.prod_univ_four]
    cases hp : (D.cable j).isPositive x <;> by_cases hB : x ∈ B <;>
      (simp [smoothingArcs, hB]; try ring)

/-- The weights of the two entrances of a crossing of the cable, all crossings together. -/
theorem prod_entranceCap (t : Finset (ModelPoint D j)) :
    (∏ a : D.CableVisit j,
      if isLeftVisit D a.1 then capWeight A (decide (modelEdge (.inr (a, false)) ∈ t))
        (decide ((Sum.inr (a, false) : ModelPoint D j) ∈ t))
      else capWeight A (decide ((Sum.inr (a, false) : ModelPoint D j) ∈ t))
        (decide (modelEdge (.inr (a, false)) ∈ t))) =
    ∏ x, entranceCap A ((D.cable j).isPositive x)
        (decide (modelEdge (.inr (crossingVisit D j (x, true), false)) ∈ t))
        (decide ((Sum.inr (crossingVisit D j (x, true), false) : ModelPoint D j) ∈ t)) *
      entranceCap A (!(D.cable j).isPositive x)
        (decide (modelEdge (.inr (crossingVisit D j (x, false), false)) ∈ t))
        (decide ((Sum.inr (crossingVisit D j (x, false), false) : ModelPoint D j) ∈ t)) := by
  rw [← (crossingVisit D j).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [Fintype.prod_bool, isLeftVisit_crossingVisit, entranceCap]
  cases (D.cable j).isPositive x <;> rfl

/-- All states of a crossing together. -/
theorem sum_prod_smoothingArcs {N : ℕ} (F : Fin N → Bool → R) :
    ∑ B : Finset (Fin N), ((A ^ ((N : ℤ) - 2 * B.card) : Rˣ) : R) * ∏ x, F x (decide (x ∈ B)) =
      ∏ x, ((A : R) * F x false + (↑A⁻¹ : R) * F x true) := by
  rw [Finset.prod_congr rfl (fun x (_ : x ∈ Finset.univ) => add_comm ((A : R) * F x false) _),
    Fintype.prod_add]
  refine Finset.sum_congr rfl fun B _ => ?_
  have h : ((A ^ ((N : ℤ) - 2 * B.card) : Rˣ) : R) =
      (↑A⁻¹ : R) ^ B.card * (A : R) ^ Bᶜ.card := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast A, inv_zpow, ← zpow_neg, ← zpow_add, Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using B.card_le_univ)]
    congr 2
    ring
  rw [h, ← Finset.prod_mul_prod_compl B, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const]
  rw [Finset.prod_congr rfl fun x hx => show F x (decide (x ∈ B)) = F x true by simp [hx],
    Finset.prod_congr (s₁ := Bᶜ) rfl fun x hx => show F x (decide (x ∈ B)) = F x false by
      simp [Finset.mem_compl.1 hx]]
  ring

/-- The product at a labelling that comes from letters along the parallels. -/
def statePathsWeight (e : Fin D.numCrossings × Bool → ℤ) (X : Paths D j) : R :=
  (∏ q : Parallel D j, if X q (Fin.last _) = X q.next 0 then
      (((-A ^ 2) ^ (portTurning D e q.next.1 * (if X q.next 0 then 1 else -1)) : Rˣ) : R) else 0) *
    ∏ c, pathProduct A (D.isPositive c) (pathPairs D j X c).1 (pathPairs D j X c).2

/-- The weight of a state of letters on the points, all smoothings together. -/
def lettersWeight (e : Fin D.numCrossings × Bool → ℤ) (τ : ModelPoint D j → Bool) : R :=
  (∏ q : Parallel D j, portArc A (isLeftVisit D q.1) (τ (.inl (q, false))) (τ (.inl (q, true)))) *
    (∏ q : Parallel D j, capWeight A (τ (lastPoint q)) (τ (.inl (q.next, false))) *
      ((turnWeight A (τ (lastPoint q)) ^ e q.1 : Rˣ) : R)) *
    ∏ x, ((A : R) * smoothingArcs A ((D.cable j).isPositive x) false
          (τ (.inr (crossingVisit D j (x, true), false)))
          (τ (.inr (crossingVisit D j (x, false), false)))
          (τ (.inr (crossingVisit D j (x, true), true)))
          (τ (.inr (crossingVisit D j (x, false), true))) +
        (↑A⁻¹ : R) * smoothingArcs A ((D.cable j).isPositive x) true
          (τ (.inr (crossingVisit D j (x, true), false)))
          (τ (.inr (crossingVisit D j (x, false), false)))
          (τ (.inr (crossingVisit D j (x, true), true)))
          (τ (.inr (crossingVisit D j (x, false), true)))) *
      (entranceCap A ((D.cable j).isPositive x)
          (τ (modelEdge (.inr (crossingVisit D j (x, true), false))))
          (τ (.inr (crossingVisit D j (x, true), false))) *
        entranceCap A (!(D.cable j).isPositive x)
          (τ (modelEdge (.inr (crossingVisit D j (x, false), false))))
          (τ (.inr (crossingVisit D j (x, false), false))))

theorem lettersWeight_eq_zero {e : Fin D.numCrossings × Bool → ℤ} {τ : ModelPoint D j → Bool}
    (h : τ ∉ Set.range (pointLetters (D := D) (j := j))) : lettersWeight A e τ = 0 := by
  by_contra h0
  refine h ⟨pathLetters τ, funext ?_⟩
  rintro (⟨q, _ | _⟩ | ⟨a, _ | _⟩)
  · by_contra hq
    refine h0 (mul_eq_zero_of_left (mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ q) (portArc_eq_zero A ?_)) _) _)
    exact fun h' => hq (by rw [h']; rfl)
  · rfl
  · by_contra ha
    obtain ⟨⟨x, b⟩, rfl⟩ := (crossingVisit D j).surjective a
    refine h0 (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x)
      (mul_eq_zero_of_right _ ?_)))
    have hb : τ (.inr (crossingVisit D j (x, b), false)) ≠
        !τ (modelEdge (.inr (crossingVisit D j (x, b), false))) := fun h' =>
      ha (by rw [h', apply_modelEdge_entrance τ]; rfl)
    cases b
    · exact mul_eq_zero_of_right _ (entranceCap_eq_zero A hb)
    · exact mul_eq_zero_of_left (entranceCap_eq_zero A hb) _
  · rfl

theorem lettersWeight_pointLetters (e : Fin D.numCrossings × Bool → ℤ) (X : Paths D j) :
    lettersWeight A e (pointLetters X) = statePathsWeight A e X := by
  rw [lettersWeight, statePathsWeight, ← Equiv.prod_comp (nextParallel D j)
    (fun q : Parallel D j => portArc A (isLeftVisit D q.1) (pointLetters X (.inl (q, false)))
      (pointLetters X (.inl (q, true)))), ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun q _ => ?_) ?_
  · rw [apply_lastPoint (pointLetters X), pathLetters_pointLetters]
    have he : D.nextVisit.symm q.next.1 = q.1 := D.nextVisit.symm_apply_apply q.1
    rw [portTurning, he]
    exact port_contract A _ _ _ _
  · refine (Equiv.prod_comp (D.cableNumbering j) _).symm.trans ?_
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [pathProduct, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    have hp : (D.cable j).isPositive (D.cableNumbering j ⟨c, a, b⟩) = D.isPositive c := by
      show D.isPositive ((D.cableNumbering j).symm (D.cableNumbering j ⟨c, a, b⟩)).1 = _
      rw [Equiv.symm_apply_apply]
    have hv : ∀ u, crossingVisit D j (D.cableNumbering j ⟨c, a, b⟩, u) =
        D.cableVisitEquiv j (⟨c, a, b⟩, u) := fun u => by
      show D.cableVisitEquiv j ((D.cableNumbering j).symm (D.cableNumbering j _), u) = _
      rw [Equiv.symm_apply_apply]
    simp only [hp, hv, fun a => apply_modelEdge_entrance (pointLetters X) a,
      pathLetters_pointLetters]
    exact smoothing_contract A _ _ _ _ _

theorem sum_statePathsWeight (e : Fin D.numCrossings × Bool → ℤ) :
    ∑ X : Paths D j, statePathsWeight A e X = cableStateSum A D (portTurning D e) j := by
  have hw : ∀ w : Letters D j, ∏ v,
      (((-A ^ 2) ^ (portTurning D e v * wordWeight (w v)) : Rˣ) : R) =
        ∏ q : Parallel D j,
          (((-A ^ 2) ^ (portTurning D e q.1 * (if w q.1 q.2 then 1 else -1)) : Rˣ) : R) := by
    intro w
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [wordWeight, Finset.mul_sum, zpow_finsum_eq_prod, Units.coe_prod]
  simp only [cableStateSum, hw, gridWeight_eq_sum, ← Fintype.sum_prod_type', Fintype.prod_sum,
    Finset.sum_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← (pathPairs D j).sum_comp]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single fun v k => X ⟨v, k⟩ 0]
  · rw [Fintype.prod_ite_zero, ite_mul, zero_mul, statePathsWeight]
    by_cases hc : ∀ q : Parallel D j, X q (Fin.last _) = X q.next 0
    · rw [if_pos, Finset.prod_congr rfl fun q _ => if_pos (hc q), mul_comm,
        ← Equiv.prod_comp (nextParallel D j) (fun q : Parallel D j =>
          (((-A ^ 2) ^ (portTurning D e q.1 * (if X q 0 then 1 else -1)) : Rˣ) : R))]
      · rfl
      · exact fun c => ⟨fun b => ⟨rfl, hc _⟩, fun a => ⟨rfl, hc _⟩⟩
    · rw [if_neg]
      · obtain ⟨q, hq⟩ := not_forall.1 hc
        exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)) _
      · refine fun h => hc ?_
        rintro ⟨⟨c, _ | _⟩, k⟩
        exacts [((h c).2 k).2, ((h c).1 k).2]
  · intro w _ hw'
    refine mul_eq_zero_of_left ?_ _
    obtain ⟨⟨c, b⟩, hv⟩ := Function.ne_iff.1 hw'
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    refine Finset.prod_eq_zero (Finset.mem_univ c) (if_neg fun h => hk ?_)
    cases b
    exacts [((h.2 k).1).symm, ((h.1 k).1).symm]
  · simp

/-- The states of a cable with loops given by the model weight sum to its state sum. -/
theorem sum_states_eq_cableStateSum (e : Fin D.numCrossings × Bool → ℤ)
    (h : HasModelWeight (j := j) A e) :
    ∑ B : Finset (Fin (D.cable j).numCrossings),
        ((A ^ (((D.cable j).numCrossings : ℤ) - 2 * B.card) : Rˣ) : R) *
          (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ loops modelEdge (modelPairing D j B) Finset.univ =
      cableStateSum A D (portTurning D e) j := by
  have key : ∀ t : Finset (ModelPoint D j),
      ∑ B : Finset (Fin (D.cable j).numCrossings),
        ((A ^ (((D.cable j).numCrossings : ℤ) - 2 * B.card) : Rˣ) : R) *
          (arcProduct A Finset.univ (modelPlace D j) (modelPairing D j B) t *
            modelWeight D j A e t) = lettersWeight A e fun z => decide (z ∈ t) := by
    intro t
    let F : Fin (D.cable j).numCrossings → Bool → R := fun x b =>
      smoothingArcs A ((D.cable j).isPositive x) b
        (decide (Sum.inr (crossingVisit D j (x, true), false) ∈ t))
        (decide (Sum.inr (crossingVisit D j (x, false), false) ∈ t))
        (decide (Sum.inr (crossingVisit D j (x, true), true) ∈ t))
        (decide (Sum.inr (crossingVisit D j (x, false), true) ∈ t))
    simp only [arcProduct_modelPairing, modelWeight, prod_entranceCap, lettersWeight]
    rw [Finset.prod_mul_distrib (f := fun x => (A : R) * F x false + (↑A⁻¹ : R) * F x true),
      ← sum_prod_smoothingArcs A F, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by ring
  let φ : Finset (ModelPoint D j) ≃ (ModelPoint D j → Bool) :=
    { toFun := fun t z => decide (z ∈ t)
      invFun := fun τ => Finset.univ.filter fun z => τ z = true
      left_inv := fun t => by ext; simp
      right_inv := fun τ => by ext; simp }
  rw [Finset.sum_congr rfl fun B _ => by rw [h B, Finset.mul_sum]]
  rw [Finset.sum_comm, Finset.powerset_univ, Finset.sum_congr rfl fun t _ => key t,
    ← sum_statePathsWeight]
  refine (Fintype.sum_of_injective (fun X => φ.symm (pointLetters X))
    (φ.symm.injective.comp
      (Function.LeftInverse.injective (g := pathLetters) pathLetters_pointLetters)) _ _
    (fun t ht => lettersWeight_eq_zero A ?_) fun X => ?_).symm
  · rintro ⟨X, hX⟩
    exact ht ⟨X, (congrArg φ.symm hX).trans (φ.symm_apply_apply t)⟩
  · exact (lettersWeight_pointLetters A e X).symm.trans
      (congrArg (lettersWeight A e) (φ.apply_symm_apply (pointLetters X)).symm)

end Canon.QHolonomicity

end
