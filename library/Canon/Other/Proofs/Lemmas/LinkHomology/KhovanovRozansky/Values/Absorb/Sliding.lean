import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedCube
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.PairMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.InnerDifferential
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SelfReplacement

/-!
# Marks slide along the strands inside a disc

Relative to the outside of a replacement the difference of the two marks of an arc inside acts as
zero up to homotopy, with exterior multiplication by the row of the arc as the homotopy, and so
does the difference of the two marks of one strand at a crossing inside, with the map across the
crossing against the direction of the edges of the cube as the homotopy. A polynomial multiple of
a map that is null is null,
multiplication by a homogeneous polynomial being a chain map.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside MvPolynomial

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)

/-- The two maps across a crossing compose to multiplication by `x₁ - x₃`. -/
lemma neighbourMap_neighbourMap (c : Fin D.numCrossings) (s : Finset (Fin D.numCrossings))
    (w : Finset (Fin μ.numRows) → μ.Ring) :
    μ.neighbourMap n s c (μ.neighbourMap n (symmDiff s {c}) c w) =
      (μ.cornerVariable c 0 - μ.cornerVariable c 2) • w := by
  refine (PairMap.map_map c _ _ w).trans ((congrArg (fun U => PairMap.map c U w)
    (funext fun e => ?_)).trans (PairMap.map_smul_one c _ w))
  by_cases hc : c ∈ s
  · rw [if_pos hc, if_neg (by simp [Finset.mem_symmDiff, hc])]
    exact (chiOne_mul_chiZero n _ _ _ _ e).2
  · rw [if_neg hc, if_pos (by simp [Finset.mem_symmDiff, hc])]
    exact (chiOne_mul_chiZero n _ _ _ _ e).1

/-- The maps at one crossing depend only on whether it is wide. -/
lemma neighbourMap_congr {s t : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (h : c ∈ s ↔ c ∈ t) : μ.neighbourMap n s c = μ.neighbourMap n t c := by
  simp only [neighbourMap, h]

/-- The map across a crossing commutes with the operator of a row of no other pair. -/
lemma neighbourMap_koszulTerm (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings)
    (x y : Fin μ.numRows → μ.Ring) {r : Fin μ.numRows} (hr : ∀ t, PairMap.row c t ≠ r)
    (w : Finset (Fin μ.numRows) → μ.Ring) :
    μ.neighbourMap n s c (koszulTerm x y r w) = koszulTerm x y r (μ.neighbourMap n s c w) :=
  (PairMap.koszulTerm_map c hr rfl rfl _ w).symm

/-- The map across a crossing keeps the parity and raises the degree by one. -/
lemma neighbourMap_degree (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) {p : ZMod 2}
    {d : ℤ} {f : Finset (Fin μ.numRows) → μ.Ring}
    (hp : ∀ S, f S ≠ 0 → (S.card : ZMod 2) = p)
    (hf : ∀ S, HasTotalDegree (f S) (d + (symmDiff s {c}).card -
      ∑ r ∈ S, μ.rowDegree n (symmDiff s {c}) r)) (S : Finset (Fin μ.numRows)) :
    (μ.neighbourMap n s c f S ≠ 0 → (S.card : ZMod 2) = p) ∧
      HasTotalDegree (μ.neighbourMap n s c f S)
        (d + 1 + s.card - ∑ r ∈ S, μ.rowDegree n s r) := by
  classical
  have hsum : μ.neighbourMap n s c f S = ∑ T, localEntry (if c ∈ s then
      chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)
    else chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)) (PairMap.localSet c S) T * f (PairMap.replaceSet c S T) := rfl
  rw [hsum]
  refine ⟨fun hne => ?_, HasTotalDegree.sum _ fun T _ =>
    ((μ.hasTotalDegree_localEntry n c s _ T).mul (hf _)).congr ?_⟩
  · obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have he : (localIndex (PairMap.localSet c S)).1 = (localIndex T).1 := by
      by_contra he
      exact left_ne_zero_of_mul hT (if_neg he)
    rw [← hp _ (right_ne_zero_of_mul hT)]
    conv_lhs => rw [← PairMap.replaceSet_localSet c S]
    rw [PairMap.card_replaceSet, PairMap.card_replaceSet, Nat.cast_add, Nat.cast_add]
    exact congrArg _ ((ZMod.natCast_eq_natCast_iff' _ _ _).2 (congrArg Fin.val he))
  · have hout : ∑ r ∈ PairMap.outerSet c S, μ.rowDegree n (symmDiff s {c}) r =
        ∑ r ∈ PairMap.outerSet c S, μ.rowDegree n s r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [PairMap.outerSet, PairMap.mem_replaceSet, Finset.notMem_empty, false_and,
        exists_false, or_false] at hr
      induction r using Fin.addCases with
      | right f => simp [rowDegree]
      | left q =>
        have hq : q.divNat ≠ c := fun h => hr.2 (finProdFinEquiv.symm q).2 (by
          rw [PairMap.row, ← h, finProdFinEquiv_symm_apply, ← finProdFinEquiv_symm_apply,
            Equiv.apply_symm_apply])
        simp [rowDegree, Finset.mem_symmDiff, hq]
    have hS : ∑ r ∈ S, μ.rowDegree n s r = ∑ r ∈ PairMap.outerSet c S, μ.rowDegree n s r +
        ∑ t ∈ PairMap.localSet c S, μ.rowDegree n s (PairMap.row c t) := by
      conv_lhs => rw [← PairMap.replaceSet_localSet c S]
      exact PairMap.sum_replaceSet c S _ _
    rw [PairMap.sum_replaceSet, hout, hS]
    ring

end Marking

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) (n : ℕ)

/-- The homogeneous chains, coefficient by coefficient. -/
lemma mem_part_iff_hasTotalDegree {p : ZMod 2} {i j : ℤ} {v : μ.Chain} :
    v ∈ μ.part n p i j ↔ ∀ s S, (v s S ≠ 0 →
        (S.card : ZMod 2) = p ∧ resolutionHeight D s = i) ∧
      HasTotalDegree (v s S) (j - resolutionShift n D s + s.card - ∑ r ∈ S, μ.rowDegree n s r) := by
  constructor
  · intro h s S
    refine ⟨fun hne => ?_, fun a b hab => ?_⟩
    · obtain ⟨a, ha⟩ := exists_coeff_ne_zero hne
      obtain ⟨b, hb⟩ := exists_coeff_ne_zero ha
      exact ⟨(h s S a b hb).1, (h s S a b hb).2.1⟩
    · have := (h s S a b hab).2.2
      rw [show b = 0 from Subsingleton.elim _ _, map_zero, Nat.cast_zero, add_zero]
      linarith
  · intro h s S a b hab
    have hne : v s S ≠ 0 := fun e => hab (by simp [e])
    have hdeg := (h s S).2 a b hab
    rw [show b = 0 from Subsingleton.elim _ _, map_zero, Nat.cast_zero, add_zero] at hdeg
    exact ⟨((h s S).1 hne).1, ((h s S).1 hne).2, by linarith⟩

/-- The map at a crossing against the edges of the cube: out of the smoothing at a right-handed
crossing and out of the wide edge at a left-handed one, with the sign of an edge. -/
def backTerm (c : Fin D.numCrossings) : μ.Chain →ₗ[ℚ] μ.Chain :=
  LinearMap.pi fun s =>
    if (c ∈ s ↔ D.isPositive c = true) then
      (Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) s c : ℚ) •
        ((μ.neighbourMap n s c).restrictScalars ℚ).comp (LinearMap.proj (symmDiff s {c}))
    else 0

lemma backTerm_apply (c : Fin D.numCrossings) (v : μ.Chain) (s : Finset (Fin D.numCrossings)) :
    μ.backTerm n c v s = if (c ∈ s ↔ D.isPositive c = true) then
      (koszulSign s c : ℚ) • μ.neighbourMap n s c (v (symmDiff s {c})) else 0 := by
  simp only [backTerm, LinearMap.pi_apply]
  split <;> simp [edgeSign_eq_koszulSign]

lemma crossingTerm_apply (c : Fin D.numCrossings) (v : μ.Chain)
    (s : Finset (Fin D.numCrossings)) :
    μ.crossingTerm n c v s = if (c ∈ s ↔ D.isPositive c = false) then
      (koszulSign s c : ℚ) • μ.neighbourMap n s c (v (symmDiff s {c})) else 0 := by
  simp only [crossingTerm, LinearMap.pi_apply]
  split <;> simp [edgeSign_eq_koszulSign]

/-- The map against the edges at a crossing and the term of the crossing anticommute to
multiplication by `x₁ - x₃`. -/
lemma crossingTerm_backTerm_add (c : Fin D.numCrossings) :
    μ.crossingTerm n c ∘ₗ μ.backTerm n c + μ.backTerm n c ∘ₗ μ.crossingTerm n c =
      scale μ (μ.cornerVariable c 0 - μ.cornerVariable c 2) := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, scale,
    DistribSMul.toLinearMap_apply, Pi.smul_apply, crossingTerm_apply, backTerm_apply,
    symmDiff_symmDiff_cancel_right, koszulSign_symmDiff, lt_irrefl, if_false, one_mul]
  have hs : (c ∈ symmDiff s {c}) ↔ c ∉ s := by
    by_cases h : c ∈ s <;> simp [Finset.mem_symmDiff, h]
  have h2 := koszulSign_mul_self (R := ℚ) s c
  cases hp : D.isPositive c <;> by_cases hc : c ∈ s <;>
    simp [hs, hc, LinearMap.map_smul_of_tower, smul_smul, h2] <;>
    exact Marking.neighbourMap_neighbourMap μ n c s (v s)

/-- The term of the row of an arc and exterior multiplication by it anticommute to multiplication
by the difference of the two marks. -/
lemma rowTerm_rowUp_add (j : Fin μ.arcs.length) :
    μ.rowTerm n (Fin.natAdd _ j) ∘ₗ μ.rowUp (Fin.natAdd _ j) +
        μ.rowUp (Fin.natAdd _ j) ∘ₗ μ.rowTerm n (Fin.natAdd _ j) =
      scale μ ((μ.arcs.get j).1 - (μ.arcs.get j).2) := by
  refine LinearMap.ext fun v => ?_
  rw [rowTerm_eq_const (Fin.natAdd _ j) (fun _ => Fin.append_right _ _ j)
    (fun _ => Fin.append_right _ _ j)]
  generalize arcPolynomial n (μ.arcs.get j).1 (μ.arcs.get j).2 = A
  generalize (μ.arcs.get j).1 - (μ.arcs.get j).2 = B
  generalize (Fin.natAdd _ j : Fin μ.numRows) = r
  have e : μ.rowUp r (μ.rowUp r v) = 0 := LinearMap.congr_fun (μ.rowUp_rowUp r) v
  have e' : μ.rowDown r (μ.rowUp r v) + μ.rowUp r (μ.rowDown r v) = v :=
    LinearMap.congr_fun (μ.rowDown_rowUp_add r) v
  have s₁ : ∀ (P : μ.Ring) (w : μ.Chain), μ.rowUp r (P • w) = P • μ.rowUp r w := fun P w =>
    ((μ.skew_smul_row P r).1.apply w).trans (one_smul _ _)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, scale, DistribSMul.toLinearMap_apply,
    map_add, s₁, e, smul_zero, zero_add]
  rw [← smul_add, e']

/-- The map against the edges commutes with the factorizations. -/
lemma totalDifferential_backTerm (c : Fin D.numCrossings) :
    μ.totalDifferential n ∘ₗ μ.backTerm n c = μ.backTerm n c ∘ₗ μ.totalDifferential n := by
  refine LinearMap.ext fun v => funext fun s => ?_
  show koszulDifferential (μ.first n s) (μ.second s) (μ.backTerm n c v s) =
    μ.backTerm n c (μ.totalDifferential n v) s
  simp only [backTerm_apply]
  split
  · rw [LinearMap.map_smul_of_tower]
    exact congrArg _ (Marking.neighbourMap_koszulDifferential μ n s c _)
  · exact map_zero _

/-- The map against the edges commutes with multiplication by polynomials. -/
lemma skew_backTerm_scale (c : Fin D.numCrossings) (P : μ.Ring) :
    Skew (μ.backTerm n c) (scale μ P) (scale μ P) 1 := by
  refine .of_apply fun v => funext fun s => ?_
  rw [one_smul]
  show μ.backTerm n c (P • v) s = P • μ.backTerm n c v s
  rw [backTerm_apply, backTerm_apply]
  split
  · rw [Pi.smul_apply, map_smul]
    exact smul_comm _ _ _
  · exact (smul_zero _).symm

/-- The map against the edges commutes with the operators of the rows of no other pair. -/
lemma skew_backTerm_row (c : Fin D.numCrossings) {r : Fin μ.numRows}
    (hr : ∀ t, PairMap.row c t ≠ r) :
    Skew (μ.backTerm n c) (μ.rowUp r) (μ.rowUp r) 1 ∧
      Skew (μ.backTerm n c) (μ.rowDown r) (μ.rowDown r) 1 := by
  constructor <;> refine .of_apply fun v => funext fun s => ?_ <;> rw [one_smul]
  · rw [backTerm_apply, rowUp_apply_eq_koszulTerm, rowUp_apply_eq_koszulTerm, backTerm_apply]
    split
    · exact (congrArg _ (Marking.neighbourMap_koszulTerm μ n s c _ _ hr _)).trans
        (LinearMap.map_smul_of_tower _ _ _).symm
    · exact (map_zero _).symm
  · rw [backTerm_apply, rowDown_apply_eq_koszulTerm, rowDown_apply_eq_koszulTerm, backTerm_apply]
    split
    · exact (congrArg _ (Marking.neighbourMap_koszulTerm μ n s c _ _ hr _)).trans
        (LinearMap.map_smul_of_tower _ _ _).symm
    · exact (map_zero _).symm

/-- The map against the edges anticommutes with the changes of the other crossings. -/
lemma skew_backTerm_crossing {c d : Fin D.numCrossings} (hd : d ≠ c) :
    Skew (μ.backTerm n c) (μ.wideUp d) (μ.wideUp d) (-1) ∧
      Skew (μ.backTerm n c) (μ.wideDown d) (μ.wideDown d) (-1) := by
  have e₁ : ∀ s : Finset (Fin D.numCrossings), d ∈ symmDiff s {c} ↔ d ∈ s := fun s => by
    simp [Finset.mem_symmDiff, hd]
  have e₂ : ∀ s : Finset (Fin D.numCrossings), c ∈ symmDiff s {d} ↔ c ∈ s := fun s => by
    simp [Finset.mem_symmDiff, Ne.symm hd]
  have key : ∀ (v : μ.Chain) (s : Finset (Fin D.numCrossings)),
      (koszulSign s c : ℚ) • μ.neighbourMap n s c
          ((koszulSign (symmDiff s {c}) d : ℚ) • v (symmDiff (symmDiff s {c}) {d})) =
        -((koszulSign s d : ℚ) • ((koszulSign (symmDiff s {d}) c : ℚ) •
          μ.neighbourMap n (symmDiff s {d}) c (v (symmDiff (symmDiff s {d}) {c})))) := by
    intro v s
    have hsign : (koszulSign s c : ℚ) * koszulSign (symmDiff s {c}) d =
        -(koszulSign s d * koszulSign (symmDiff s {d}) c) := by
      rw [koszulSign_symmDiff, koszulSign_symmDiff]
      rcases lt_or_gt_of_ne hd with h | h
      · rw [if_pos h, if_neg h.asymm]; ring
      · rw [if_neg h.asymm, if_pos h]; ring
    rw [LinearMap.map_smul_of_tower, smul_smul, smul_smul, hsign]
    refine (@neg_smul ℚ (Finset (Fin μ.numRows) → μ.Ring) _ _ _ _ _).trans ?_
    rw [symmDiff_right_comm s {c} {d}]
    exact congrArg (fun g => -(_ • g)) (LinearMap.congr_fun
      (Marking.neighbourMap_congr μ n (e₂ s)).symm _)
  constructor <;> refine .of_apply fun v => funext fun s => ?_ <;> rw [neg_one_smul]
  · show μ.backTerm n c (μ.wideUp d v) s = -(μ.wideUp d (μ.backTerm n c v) s)
    simp only [backTerm_apply, wideUp_apply, e₁, e₂]
    by_cases hb : (c ∈ s ↔ D.isPositive c = true) <;> by_cases hs : d ∈ s
    · rw [if_pos hb, if_pos hs, if_pos hs, if_pos hb]
      exact key v s
    · rw [if_pos hb, if_neg hs, if_neg hs, map_zero, smul_zero, neg_zero]
    · rw [if_neg hb, if_pos hs, if_neg hb, smul_zero, neg_zero]
    · rw [if_neg hb, if_neg hs, neg_zero]
  · show μ.backTerm n c (μ.wideDown d v) s = -(μ.wideDown d (μ.backTerm n c v) s)
    simp only [backTerm_apply, wideDown_apply, e₁, e₂]
    by_cases hb : (c ∈ s ↔ D.isPositive c = true) <;> by_cases hs : d ∈ s
    · rw [if_pos hb, if_pos hs, if_pos hs, map_zero, smul_zero, neg_zero]
    · rw [if_pos hb, if_neg hs, if_neg hs, if_pos hb]
      exact key v s
    · rw [if_neg hb, if_pos hs, neg_zero]
    · rw [if_neg hb, if_neg hs, if_neg hb, smul_zero, neg_zero]

/-- The map against the edges anticommutes with the terms of the other crossings. -/
lemma skew_backTerm_crossingTerm {c d : Fin D.numCrossings} (hd : d ≠ c) :
    Skew (μ.backTerm n c) (μ.crossingTerm n d) (μ.crossingTerm n d) (-1) := by
  have hr : ∀ t u, PairMap.row c t ≠ (PairMap.row d u : Fin μ.numRows) :=
    fun t u e => hd (PairMap.row_inj.1 e).1.symm
  refine RespectsCrossing.skew_crossingTerm (ε := 1)
    ⟨fun k v => ((μ.skew_backTerm_scale n c (μ.cornerVariable d k)).apply v).trans (one_smul _ _),
      fun u => (μ.skew_backTerm_row n c fun t => hr t u).1,
      fun u => (μ.skew_backTerm_row n c fun t => hr t u).2,
      (μ.skew_backTerm_crossing n hd).1, (μ.skew_backTerm_crossing n hd).2⟩ (one_mul 1) rfl

/-- The map against the edges lowers the homological degree by one and raises the quantum degree
by two. -/
lemma backTerm_mem_part (c : Fin D.numCrossings) {p : ZMod 2} {i j : ℤ} {v : μ.Chain}
    (hv : v ∈ μ.part n p i j) : μ.backTerm n c v ∈ μ.part n p (i - 1) (j + 2) := by
  classical
  rw [mem_part_iff_hasTotalDegree] at hv ⊢
  intro s S
  rw [backTerm_apply]
  by_cases hb : (c ∈ s ↔ D.isPositive c = true)
  swap
  · simp [hb, hasTotalDegree_zero]
  rw [if_pos hb]
  have hheight : resolutionHeight D s = resolutionHeight D (symmDiff s {c}) - 1 ∧
      resolutionShift n D s = resolutionShift n D (symmDiff s {c}) + 1 := by
    constructor
    · by_cases hc : c ∈ s
      · rw [show symmDiff s {c} = s.erase c from by
          ext a; by_cases h : a = c <;> simp [Finset.mem_symmDiff, h, hc]]
        simp only [resolutionHeight]
        rw [← Finset.add_sum_erase s _ hc, hb.1 hc]
        simp
        ring
      · rw [show symmDiff s {c} = insert c s from by
          ext a; by_cases h : a = c <;> simp [Finset.mem_symmDiff, h, hc]]
        simp only [resolutionHeight]
        rw [Finset.sum_insert hc, Bool.eq_false_iff.2 fun h => hc (hb.2 h)]
        simp
    · simp only [resolutionShift]
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single c]
      · by_cases hc : c ∈ s
        · simp [Finset.mem_symmDiff, hc, hb.1 hc]
        · simp [Finset.mem_symmDiff, hc, Bool.eq_false_iff.2 fun h => hc (hb.2 h)]
      · intro a _ ha
        simp [Finset.mem_symmDiff, ha]
      · simp
  obtain ⟨hp, hd⟩ := Marking.neighbourMap_degree μ n s c
    (d := j - resolutionShift n D (symmDiff s {c})) (fun T hT => ((hv _ T).1 hT).1)
    (fun T => (hv _ T).2) S
  refine ⟨fun hne => ⟨hp fun e => hne (by simp only [Pi.smul_apply, e, smul_zero]), ?_⟩, ?_⟩
  · have hne' : v (symmDiff s {c}) ≠ 0 := fun e => hne (by
      simp only [e, map_zero, smul_zero, Pi.zero_apply])
    obtain ⟨T, hT⟩ := Function.ne_iff.1 hne'
    rw [hheight.1, ((hv _ T).1 hT).2]
  · rw [Pi.smul_apply, Algebra.smul_def]
    refine ((hasTotalDegree_C (koszulSign s c)).mul hd).congr ?_
    rw [hheight.2]
    exact (show ∀ x y z w : ℤ, 0 + (x - y + 1 + z - w) = x + 2 - (y + 1) + z - w by
      intros; ring) _ _ _ _

end LinkMarking

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ}

variable (L) in
/-- Multiplication by a polynomial is linear over the outside. -/
lemma isOutsideLinear_source_scale (P : L.marking.Ring) :
    L.source.IsOutsideLinear 0 0 (LinkMarking.scale L.marking P) :=
  L.isOutsideLinear_source (ε := 1) (δ := 1) (by simp) (by simp) (fun Q v => smul_comm P Q v)
    (fun r _ _ => ⟨L.skew_flip (one_mul 1) (L.marking.skew_smul_row P r).1,
      L.skew_flip (one_mul 1) (L.marking.skew_smul_row P r).2⟩)
    fun c _ => ⟨L.skew_flip (one_mul 1) (L.marking.skew_smul_crossing P c).1,
      L.skew_flip (one_mul 1) (L.marking.skew_smul_crossing P c).2⟩

variable (L) in
/-- Multiplication by a polynomial of degree `d` raises the quantum degree by `d`. -/
lemma isHomogeneous_source_scale {P : L.marking.Ring} {d : ℤ} (hP : HasTotalDegree P d) :
    L.source.IsHomogeneous n 0 0 d (LinkMarking.scale L.marking P) := fun p₀ i k v hv => by
  have hv' := (L.marking.mem_part_iff_hasTotalDegree n).1 hv
  refine (L.marking.mem_part_iff_hasTotalDegree n).2 fun s S => ⟨fun hne => ?_,
    (hP.mul (hv' s S).2).congr (by ring)⟩
  rw [add_zero, add_zero]
  exact (hv' s S).1 (right_ne_zero_of_mul hne)

/-- Multiplication by a homogeneous polynomial is a chain map relative to any outside. -/
theorem isChainMap_scale {P : L.marking.Ring} {d : ℤ} (hP : HasTotalDegree P d) :
    L.source.IsChainMap n 0 d (LinkMarking.scale L.marking P) := by
  refine ⟨L.isOutsideLinear_source_scale P, L.isHomogeneous_source_scale hP,
    LinearMap.ext fun v => funext fun s => ?_,
    0, isOutsideLinear_zero _ _ _, fun p₀ i j v _ s S a b h => absurd (by simp) h, ?_⟩
  · let w : L.marking.Chain := v
    show koszulDifferential (L.marking.first n s) (L.marking.second s) (P • w s) =
      (-1 : ℚ) ^ (0 : ℕ) • (P • L.marking.totalDifferential n w s)
    rw [pow_zero, one_smul]
    exact map_smul _ P (w s)
  · have e : L.marking.edgeDifferential n ∘ₗ LinkMarking.scale L.marking P =
        LinkMarking.scale L.marking P ∘ₗ L.marking.edgeDifferential n := ?_
    · refine (sub_eq_zero.2 e).trans (Eq.symm ?_)
      rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
      rfl
    refine LinearMap.ext fun v => funext fun s => ?_
    show L.marking.edgeDifferential n (P • v) s = P • L.marking.edgeDifferential n v s
    simp only [LinkMarking.edgeDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split
    · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.restrictScalars_apply, Pi.smul_apply, map_smul]
      exact smul_comm _ _ _
    · simp

/-- A polynomial multiple of a null map is null. -/
lemma IsNullHomotopic.scale_comp {p : ZMod 2} {q d : ℤ}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {P : L.marking'.Ring}
    (hf : L.IsNullHomotopic n p q f) (hP : HasTotalDegree P d) :
    L.IsNullHomotopic n p (q + d) (LinkMarking.scale L.marking' P ∘ₗ f) := by
  have h := IsChainMap.comp_isNullHomotopic (L := L) (L' := L.symm.source) rfl
    (isChainMap_scale (L := L.symm) (n := n) hP) hf
  rw [add_zero p] at h
  have hle : ∀ {α β : Type} (σ : α ≃. β), σ ≤ σ.trans (σ.symm.trans σ.symm.symm) :=
    fun σ a b hb => (PEquiv.mem_trans _ _ _ _).2
      ⟨b, hb, (PEquiv.mem_trans _ _ _ _).2 ⟨a, (PEquiv.mem_iff_mem _).2 hb, hb⟩⟩
  exact IsNullHomotopic.restrict (L := L.trans L.symm.source rfl) h (σ := L.crossings)
    (τ := L.marks) (α := L.arcs) (hσ := hle L.crossings) (hslot := L.slot_eq) (harc := L.arc_eq)
    (hle L.marks) (hle L.arcs)

variable (L n)

/-- The difference of the two marks of an arc inside acts as zero up to homotopy. -/
theorem isNullHomotopic_arc_sub {j : Fin L.marking.arcs.length} (hj : L.arcs j = none) :
    L.source.IsNullHomotopic n 0 2
      (LinkMarking.scale L.marking ((L.marking.arcs.get j).1 - (L.marking.arcs.get j).2)) := by
  classical
  let r : Fin L.marking.numRows := Fin.natAdd _ j
  have hdeg : ∀ (p₀ : ZMod 2) (i k : ℤ), Set.MapsTo (L.marking.rowUp r)
      (L.marking.part n p₀ i k) (L.marking.part n (p₀ + (0 + 1)) (i + 0) (k + (2 - (n + 1)))) := by
    intro p₀ i k v hv
    have h := (L.marking.mem_part_iff_hasTotalDegree n).1 hv
    refine (L.marking.mem_part_iff_hasTotalDegree n).2 fun s S => ?_
    rw [LinkMarking.rowUp_apply_apply]
    by_cases hS : r ∈ S
    swap
    · rw [if_neg hS]
      exact ⟨fun h0 => absurd rfl h0, hasTotalDegree_zero _⟩
    rw [if_pos hS]
    have he : symmDiff S {r} = S.erase r := by
      ext a
      by_cases ha : a = r <;> simp [Finset.mem_symmDiff, ha, hS]
    rw [he]
    refine ⟨fun hne => ?_, ?_⟩
    · obtain ⟨hp, hi⟩ := (h s _).1 (right_ne_zero_of_mul hne)
      refine ⟨?_, by rw [hi, add_zero]⟩
      rw [← Finset.card_erase_add_one hS, Nat.cast_add, hp]
      simp
    · have hsg : HasTotalDegree (koszulSign S r : L.marking.Ring) 0 := by
        rw [koszulSign]
        simpa using (hasTotalDegree_one.neg).pow ((S.filter (r < ·)).card)
      refine (hsg.mul (h s _).2).congr ?_
      rw [← Finset.add_sum_erase S _ hS,
        show L.marking.rowDegree n s r = 1 - (n : ℤ) from Fin.append_right _ _ j]
      ring
  have key : ∀ i, L.marking.rowTerm n i ∘ₗ L.marking.rowUp r +
      L.marking.rowUp r ∘ₗ L.marking.rowTerm n i =
        if i = r then
          LinkMarking.scale L.marking ((L.marking.arcs.get j).1 - (L.marking.arcs.get j).2)
        else 0 := by
    intro i
    split
    · next h =>
      subst h
      exact L.marking.rowTerm_rowUp_add n j
    · next h =>
      refine LinearMap.ext fun v => funext fun s => ?_
      show koszulTerm _ _ i (L.marking.rowUp r v s) +
        L.marking.rowUp r (L.marking.rowTerm n i v) s = 0
      rw [LinkMarking.rowUp_apply_eq_koszulTerm, LinkMarking.rowUp_apply_eq_koszulTerm]
      let a := Function.update (L.marking.first n s) r 1
      let b := Function.update (L.marking.second s) r 0
      have ei : koszulTerm a b i = koszulTerm (L.marking.first n s) (L.marking.second s) i :=
        LinearMap.ext fun f => funext fun S => by simp [a, b, koszulTerm, h]
      have er : koszulTerm a b r = koszulTerm (R := L.marking.Ring) (Pi.single r 1) 0 r :=
        LinearMap.ext fun f => funext fun S => by simp [a, b, koszulTerm]
      have := koszulTerm_anticomm a b h (v s)
      rw [ei, er] at this
      exact this
  have htot : LinkMarking.scale L.marking ((L.marking.arcs.get j).1 - (L.marking.arcs.get j).2) =
      L.marking.totalDifferential n ∘ₗ L.marking.rowUp r +
        L.marking.rowUp r ∘ₗ L.marking.totalDifferential n := by
    refine LinearMap.ext fun v => ?_
    rw [LinkMarking.totalDifferential_eq_sum]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single r]
    · exact (LinearMap.congr_fun ((key r).trans (if_pos rfl)) v).symm
    · exact fun i _ hi => LinearMap.congr_fun ((key i).trans (if_neg hi)) v
    · simp
  have hs : (-1 : ℚ) ^ (0 + 1 : ZMod 2).val = -1 := by rw [zero_add, ZMod.val_one, pow_one]
  have hs₀ : (-1 : ℚ) ^ (0 : ZMod 2).val = 1 := by rw [ZMod.val_zero, pow_zero]
  refine ⟨0, L.marking.rowUp r, DiagramMatching.isOutsideLinear_zero _ 0 1,
    DiagramMatching.isHomogeneous_zero _ 0 (-1) 2, ?_,
    L.isOutsideLinear_source (ε := -1) (δ := 1) hs hs₀
      (fun P v => ((L.marking.skew_smul_row P r).1.apply v).trans (one_smul _ _))
      (fun i i' hi => ?_)
      (fun c _ => ⟨(L.marking.skew_row_crossing r c).1,
        (L.marking.skew_row_crossing r c).2.1⟩), hdeg, ?_⟩
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero]
  · have hne : r ≠ i := by
      rcases hi with ⟨c, -, t, -, rfl, -⟩ | ⟨k, k', hk, rfl, -⟩
      · exact fun e => absurd (congrArg Fin.val e)
          (Nat.ne_of_gt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _)))
      · intro e
        obtain rfl := Fin.natAdd_injective _ _ e
        exact Option.not_mem_none _ (hj ▸ hk)
    exact ⟨(L.marking.skew_rows hne).1, (L.marking.skew_rows hne).2.1⟩
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, zero_add, zero_add]
    refine htot.trans
      (congrArg (fun g => L.marking.totalDifferential n ∘ₗ L.marking.rowUp r + g) ?_)
    exact (one_smul ℚ _).symm.trans (congrArg (fun a : ℚ => a • _) hs₀.symm)

/-- The difference of the two marks of one strand at a crossing inside acts as zero up to
homotopy. -/
theorem isNullHomotopic_cornerVariable_sub {c : Fin D.numCrossings} (hc : L.crossings c = none) :
    L.source.IsNullHomotopic n 0 2
      (LinkMarking.scale L.marking
        (L.marking.cornerVariable c 0 - L.marking.cornerVariable c 2)) := by
  have hs₀ : (-1 : ℚ) ^ (0 : ZMod 2).val = 1 := by rw [ZMod.val_zero, pow_zero]
  have hs₁ : (-1 : ℚ) ^ (1 : ZMod 2).val = -1 := by rw [ZMod.val_one, pow_one]
  have hedge : LinkMarking.scale L.marking
        (L.marking.cornerVariable c 0 - L.marking.cornerVariable c 2) =
      L.marking.edgeDifferential n ∘ₗ L.marking.backTerm n c +
        L.marking.backTerm n c ∘ₗ L.marking.edgeDifferential n := by
    refine LinearMap.ext fun v => ?_
    rw [LinkMarking.edgeDifferential_eq_sum]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single c]
    · exact (LinearMap.congr_fun (L.marking.crossingTerm_backTerm_add n c) v).symm
    · intro d _ hd
      rw [(L.marking.skew_backTerm_crossingTerm n hd).apply, neg_one_smul, add_neg_cancel]
    · simp
  have hdeg : ∀ (p₀ : ZMod 2) (i k : ℤ), Set.MapsTo (L.marking.backTerm n c)
      (L.marking.part n p₀ i k) (L.marking.part n (p₀ + 0) (i + -1) (k + 2)) := by
    intro p₀ i k v hv
    rw [add_zero, ← sub_eq_add_neg]
    exact L.marking.backTerm_mem_part n c hv
  refine ⟨L.marking.backTerm n c, 0, L.isOutsideLinear_source (ε := 1) (δ := -1) hs₀ hs₁
      (fun P v => ((L.marking.skew_backTerm_scale n c P).apply v).trans (one_smul _ _))
      (fun i i' hi => ?_) (fun d hd => ?_),
    hdeg, ?_, DiagramMatching.isOutsideLinear_zero _ _ 0,
    DiagramMatching.isHomogeneous_zero _ _ 0 _, ?_⟩
  · have hne : ∀ t, PairMap.row c t ≠ i := by
      rcases hi with ⟨d, d', u, hd, rfl, -⟩ | ⟨k, -, -, rfl, -⟩
      · intro t e
        obtain rfl := (PairMap.row_inj.1 e).1
        exact Option.not_mem_none _ (hc ▸ hd)
      · exact fun t e => absurd (congrArg Fin.val e)
          (Nat.ne_of_lt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _)))
    exact L.marking.skew_backTerm_row n c hne
  · exact L.marking.skew_backTerm_crossing n fun e => hd (e.symm ▸ hc)
  · exact (L.marking.totalDifferential_backTerm n c).trans
      ((one_smul ℚ _).symm.trans (congrArg (fun a : ℚ => a • _) hs₀.symm))
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero, add_zero]
    exact hedge

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
