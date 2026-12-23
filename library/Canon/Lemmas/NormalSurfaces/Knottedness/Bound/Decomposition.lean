/-
A decomposed weight splits a least surface into two classes of its curves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Flow
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.InwardFace
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Split
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierEquations

/-!
# Decompositions of the weight of a least surface

When the weight of a normal surface is the sum of two solutions of the matching equations, the
curves of each type can be named for one of them, in the numbers it has. Of two such classes of
curves that are two-sided, each signed like the surface, and have no component of negative linear
cost, one is of non-zero class and lighter than the surface. So the weight of a least surface is
indecomposable when labellings of least total defect name two-sided classes without components of
negative linear cost.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.false_of_classes`: no such two classes.
* `PatternedComplex.Carrier.exists_classes`, `PatternedComplex.Pattern.IsNormal.exists_classes`:
  a summand of the weight names a class.
* `PatternedComplex.Carrier.linearCost_blow_add`: the linear cost is linear in the weight.
* `PatternedComplex.Pattern.IsLabelling.labelDefect_eq_zero_of_ne`: no defect at changes of sign.
* `PatternedComplex.Pattern.IsLeastSurface.isIndecomposable_carrierWeight`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

namespace Carrier

/-- The linear cost is linear in the weight. -/
theorem linearCost_blow_add {R : C.Carrier} {w₁ w₂ : Point R.count → ℕ}
    (h₁ : R.SolvesMatching w₁) (h₂ : R.SolvesMatching w₂) (h : R.SolvesMatching (w₁ + w₂)) :
    (blow h₁).linearCost + (blow h₂).linearCost = (blow h).linearCost := by
  rw [Pattern.linearCost, Pattern.linearCost, Pattern.linearCost, eulerChar_blow_add h₁ h₂ h,
    crossings_blow_add h₁ h₂ h]
  push_cast
  ring

/-- The copies of a sum of two weights fall into two classes with their numbers between darts. -/
theorem exists_classes {R : C.Carrier} {x y z : Point R.count → ℕ} (hx : R.SolvesMatching x)
    (hy : R.SolvesMatching y) (hz : R.SolvesMatching z) (hyz : y + z = x)
    (hQ : IsArcSystem (blow hx).arc) :
    ∃ m : Point (blow hx).count → ℕ, (∀ p, m p ≤ 1) ∧
      ((blow hx).selfCarrier hQ).SolvesMatching m ∧
      (((blow hx).selfCarrier hQ).SolvesMatching fun p => 1 - m p) ∧
      ∀ d e, ((blow hx).selfCarrier hQ).pairWeight m d e = R.pairWeight y d e ∧
        ((blow hx).selfCarrier hQ).pairWeight (fun p => 1 - m p) d e = R.pairWeight z d e := by
  classical
  obtain ⟨ε, hεf, hεa⟩ := exists_alternating R.flipPoint_flipPoint_self R.flipPoint_ne_self
    R.isArcSystem.arc_arc
  let idx : (Σ p : Point R.count, Fin (x p)) → ℕ := fun a =>
    if ε a.1 = true then a.2.1 else x a.1 - 1 - a.2.1
  let m : Point (R.blownCount x) → ℕ := fun u =>
    let a := (R.copyPoint x).symm u
    if idx a < y a.1 then 1 else 0
  have hm1 : ∀ u, m u ≤ 1 := fun u => by
    simp only [m]
    split_ifs <;> omega
  have hmc : ∀ a, m (R.copyPoint x a) = if idx a < y a.1 then 1 else 0 := fun a => by
    simp only [m, Equiv.symm_apply_apply]
  have hrun : ∀ q, ∑ c : Fin (x q), m (R.copyPoint x ⟨q, c⟩) = y q := fun q => by
    simp only [hmc, Finset.sum_boole, Nat.cast_id]
    have hle : y q ≤ x q := (congrFun hyz q).le.trans' (Nat.le_add_right _ _)
    have hcard : (Finset.univ.filter fun c : Fin (x q) => c.1 < y q).card = y q :=
      (Fin.card_filter_val_lt).trans (min_eq_right hle)
    cases hε : ε q
    · refine (Finset.card_equiv Fin.revPerm fun c => ?_).trans hcard
      simp only [idx, hε, Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
        Fin.val_rev]
      have := c.2
      simp
      omega
    · refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun c _ => ?_)) hcard
      simp [idx, hε]
  have hrun' : ∀ q, ∑ c : Fin (x q), (1 - m (R.copyPoint x ⟨q, c⟩)) = z q := fun q => by
    have : ∑ c : Fin (x q), (1 - m (R.copyPoint x ⟨q, c⟩)) +
        ∑ c : Fin (x q), m (R.copyPoint x ⟨q, c⟩) = x q := by
      rw [← Finset.sum_add_distrib]
      simp [Nat.sub_add_cancel (hm1 _)]
    have := hrun q
    have : y q + z q = x q := congrFun hyz q
    omega
  have hpw : ∀ (w : Point (blow hx).count → ℕ) (v : Point R.count → ℕ),
      (∀ q, ∑ c : Fin (x q), w (R.copyPoint x ⟨q, c⟩) = v q) → ∀ d e,
      ((blow hx).selfCarrier hQ).pairWeight w d e = R.pairWeight v d e := by
    intro w v hwv d e
    simp only [pairWeight, ← hwv]
    show ∑ i : Fin ((blow hx).count d) with ((blow hx).arc ⟨d, i⟩).1 = e, w ⟨d, i⟩ = _
    rw [← Finset.sum_sigma (Finset.univ.filter fun i => (R.arc ⟨d, i⟩).1 = e)
      (fun i => (Finset.univ : Finset (Fin (x ⟨d, i⟩))))
      (fun a => w (R.copyPoint x ⟨⟨d, a.1⟩, a.2⟩))]
    refine (Finset.sum_equiv (finSigmaFinEquiv (n := fun i => x ⟨d, i⟩)) (fun a => ?_)
      fun a _ => rfl).symm
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    refine Iff.trans ?_ (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).symm
    show _ ↔ ((blow hx).arc (R.copyPoint x ⟨⟨d, a.1⟩, a.2⟩)).1 = e
    rw [blow_arc_copyPoint, copyPoint_fst]
  have hmw : ((blow hx).selfCarrier hQ).IsWeight m := by
    constructor
    · intro u
      obtain ⟨⟨q, c⟩, rfl⟩ := (R.copyPoint x).surjective u
      show m ((blow hx).arc (R.copyPoint x ⟨q, c⟩)) = _
      rw [blow_arc_copyPoint, hmc, hmc]
      have := c.2
      simp only [idx, hεa q (R.arc_ne q), hy.arc, hx.arc, Fin.val_cast, Fin.val_rev]
      cases ε q <;> simp
      · rw [show x q - 1 - c.1 = x q - (c.1 + 1) by omega]
      · rw [show x q - 1 - (x q - (c.1 + 1)) = c.1 by omega]
    · intro u
      obtain ⟨⟨q, c⟩, rfl⟩ := (R.copyPoint x).surjective u
      show m ((blow hx).flipPoint (R.copyPoint x ⟨q, c⟩)) = _
      rw [flipPoint_blow_copyPoint, hmc, hmc]
      have := c.2
      simp only [idx, hεf, hy.flip, hx.flip, Fin.val_cast, Fin.val_rev]
      cases ε q <;> simp
      · rw [show x q - 1 - c.1 = x q - (c.1 + 1) by omega]
      · rw [show x q - 1 - (x q - (c.1 + 1)) = c.1 by omega]
  refine ⟨m, hm1, ⟨hmw, fun d hd e => ?_⟩, ⟨⟨fun u => ?_, fun u => ?_⟩, fun d hd e => ?_⟩,
    fun d e => ⟨hpw m y hrun d e, hpw _ z hrun' d e⟩⟩
  · rw [hpw m y hrun, hpw m y hrun]
    exact hy.matching d hd e
  · exact congrArg (1 - ·) (hmw.arc u)
  · exact congrArg (1 - ·) (hmw.flip u)
  · exact ((hpw (fun p => 1 - m p) z hrun' d e).trans (hz.matching d hd e)).trans
      (hpw (fun p => 1 - m p) z hrun' _ _).symm

end Carrier

namespace Pattern

variable {P : C.Pattern} {hA : IsArcSystem P.arc}

/-- Fewer points on every dart and fewer in all are smaller weights. -/
theorem weights_lt_of_count_le {Q : C.Pattern} (h : ∀ d, Q.count d ≤ P.count d)
    (hlt : ∃ d, Q.count d < P.count d) : Q.weights < P.weights := by
  classical
  refine (weights_le_of_count_le h).lt_of_ne fun e => ?_
  obtain ⟨d, hd⟩ := hlt
  have : ∑ e, Q.count e = ∑ e, P.count e :=
    congrArg (fun w : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex w).2).2) e
  have := Finset.sum_lt_sum (fun e _ => h e) ⟨d, Finset.mem_univ _, hd⟩
  omega

/-- The signed numbers of a class of curves, each signed like its curve. -/
theorem signedCount_blow_class {m : Point P.count → ℕ} (hm : (P.selfCarrier hA).SolvesMatching m)
    (s : Point P.count → Bool) (d : Fin C.size) :
    (Carrier.blow hm).signedCount ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint m).symm) d =
      ∑ i : Fin (P.count d), (m ⟨d, i⟩ : ℤ) * sideSign (s ⟨d, i⟩) := by
  refine (Carrier.signedCount_blow hm _ d).trans (Finset.sum_congr rfl fun i _ => ?_)
  show ∑ _c : Fin (m ⟨d, i⟩), sideSign (s ⟨d, i⟩) = _
  simp

/-- **No two classes of curves of a least surface**: two-sided, each signed like the surface, with
no component of negative linear cost. -/
theorem IsLeastSurface.false_of_classes (h : P.IsLeastSurface) (hG : C.IsGoodStage)
    {s : Point P.count → Bool} (hn : ¬ C.IsNull (P.signedCount s))
    {m : Point P.count → ℕ} (hle : ∀ p, m p ≤ 1) (h₁ : ∃ p, m p = 1) (h₀ : ∃ p, m p = 0)
    (hm : (P.selfCarrier hA).SolvesMatching m)
    (hm' : (P.selfCarrier hA).SolvesMatching fun p => 1 - m p)
    (hσ : (Carrier.blow hm).IsCoorientation
      ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint m).symm))
    (hτ : (Carrier.blow hm').IsCoorientation
      ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint fun p => 1 - m p).symm))
    (hC : ∀ p, 0 ≤ (part ((Carrier.blow hm).isPartition_component p)).linearCost)
    (hC' : ∀ p, 0 ≤ (part ((Carrier.blow hm').isPartition_component p)).linearCost) : False := by
  classical
  have hone := P.solvesMatching_one hA
  -- each class has no negative linear cost, and they add up to that of the surface
  have hnon : ∀ {w : Point P.count → ℕ} (hw : (P.selfCarrier hA).SolvesMatching w),
      (∀ p, 0 ≤ (part ((Carrier.blow hw).isPartition_component p)).linearCost) →
      0 ≤ (Carrier.blow hw).linearCost := fun {w} hw hc => by
    have hk : (Carrier.blow hw).IsPartition fun _ => True :=
      ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    have := linearCost_part_nonneg hc hk
    have := linearCost_part_nonneg hc hk.compl
    have := linearCost_eq_add hk
    omega
  have hsum : m + (fun p => 1 - m p) = fun _ => 1 := funext fun p => by
    have := hle p
    simp only [Pi.add_apply]
    omega
  have hcost : (Carrier.blow hm).linearCost + (Carrier.blow hm').linearCost = P.linearCost := by
    have hcongr : ∀ {w} (hw : (P.selfCarrier hA).SolvesMatching w), w = (fun _ => 1) →
        (Carrier.blow hw).linearCost = (Carrier.blow hone).linearCost := by
      rintro w hw rfl
      rfl
    have hadd : (P.selfCarrier hA).SolvesMatching (m + fun p => 1 - m p) := hsum.symm ▸ hone
    have e := hcongr hadd hsum
    rw [P.blow_one hA] at e
    exact (Carrier.linearCost_blow_add hm hm' hadd).trans e
  have hcnt : ∀ {w : Point P.count → ℕ} (hw : (P.selfCarrier hA).SolvesMatching w),
      (∀ p, w p ≤ 1) → (∃ p, w p = 0) → (Carrier.blow hw).weights < P.weights := by
    intro w hw hw1 ⟨⟨d, i⟩, hi⟩
    refine weights_lt_of_count_le (fun e => ?_) ⟨d, ?_⟩
    · show ∑ j : Fin (P.count e), w ⟨e, j⟩ ≤ P.count e
      exact (Finset.sum_le_sum fun j _ => hw1 ⟨e, j⟩).trans_eq (by simp)
    · show ∑ j : Fin (P.count d), w ⟨d, j⟩ < P.count d
      exact (Finset.sum_lt_sum (fun j _ => hw1 ⟨d, j⟩)
        ⟨i, Finset.mem_univ _, hi ▸ one_pos⟩).trans_eq (by simp)
  have key : ∀ {w : Point P.count → ℕ} (hw : (P.selfCarrier hA).SolvesMatching w),
      (∀ p, w p ≤ 1) → (∃ p, w p = 0) →
      (Carrier.blow hw).IsCoorientation
        ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint w).symm) →
      (∀ p, 0 ≤ (part ((Carrier.blow hw).isPartition_component p)).linearCost) →
      (Carrier.blow hw).linearCost ≤ P.linearCost →
      C.IsNull ((Carrier.blow hw).signedCount
        ((fun a => s a.1) ∘ ((P.selfCarrier hA).copyPoint w).symm)) := by
    intro w hw hw1 hw0 hwσ hwC hwle
    by_contra hwn
    exact absurd (h.weights_le hG hwσ hwn (fun k hk => linearCost_part_nonneg hwC hk) hwle)
      (not_le.2 (hcnt hw hw1 hw0))
  have n₁ := key hm hle h₀ hσ hC (by have := hnon hm' hC'; omega)
  obtain ⟨p, hp⟩ := h₁
  have n₂ := key hm' (fun q => Nat.sub_le _ _) ⟨p, by rw [hp]⟩ hτ hC'
    (by have := hnon hm hC; omega)
  refine hn ?_
  rw [show P.signedCount s = _ + _ from funext fun d => ?_]
  · exact n₁.add n₂
  rw [Pi.add_apply]
  refine Eq.trans ?_ (congrArg₂ (· + ·) (signedCount_blow_class hm s d)
    (signedCount_blow_class hm' s d)).symm
  rw [signedCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hle ⟨d, i⟩
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' this, Nat.cast_one, one_mul]

/-- **A summand of the weight names a class of curves**, with as many between two darts. -/
theorem IsNormal.exists_classes (h : P.IsNormal) {y z : Point (carrier h).count → ℕ}
    (hy : (carrier h).SolvesMatching y) (hz : (carrier h).SolvesMatching z)
    (hyz : y + z = carrierWeight h) :
    ∃ m : Point P.count → ℕ, (∀ p, m p ≤ 1) ∧
      (P.selfCarrier h.isArcSystem).SolvesMatching m ∧
      ((P.selfCarrier h.isArcSystem).SolvesMatching fun p => 1 - m p) ∧
      ∀ d e, (P.selfCarrier h.isArcSystem).pairWeight m d e = (carrier h).pairWeight y d e ∧
        (P.selfCarrier h.isArcSystem).pairWeight (fun p => 1 - m p) d e =
          (carrier h).pairWeight z d e := by
  have key : ∀ (Q : C.Pattern) (hQ : IsArcSystem Q.arc),
      Q = Carrier.blow (solvesMatching_carrierWeight h) →
      ∃ m : Point Q.count → ℕ, (∀ p, m p ≤ 1) ∧ (Q.selfCarrier hQ).SolvesMatching m ∧
      ((Q.selfCarrier hQ).SolvesMatching fun p => 1 - m p) ∧
      ∀ d e, (Q.selfCarrier hQ).pairWeight m d e = (carrier h).pairWeight y d e ∧
        (Q.selfCarrier hQ).pairWeight (fun p => 1 - m p) d e = (carrier h).pairWeight z d e := by
    rintro Q hQ rfl
    exact Carrier.exists_classes _ hy hz hyz hQ
  exact key P h.isArcSystem h.blow_carrier.symm

/-- Weights with the same numbers between darts are zero together. -/
theorem exists_one_of_pairWeight {R : C.Carrier} {w : Point R.count → ℕ} {m : Point P.count → ℕ}
    (hle : ∀ p, m p ≤ 1) (hw : w ≠ 0)
    (he : ∀ d e, (P.selfCarrier hA).pairWeight m d e = R.pairWeight w d e) : ∃ p, m p = 1 := by
  by_contra hno
  refine hw (funext fun ⟨d, i⟩ => ?_)
  have := he d (R.arc ⟨d, i⟩).1
  have hz : (P.selfCarrier hA).pairWeight m d (R.arc ⟨d, i⟩).1 = 0 :=
    Finset.sum_eq_zero fun j _ =>
      Nat.lt_one_iff.1 (lt_of_le_of_ne (hle ⟨d, j⟩) fun e => hno ⟨_, e⟩)
  rw [hz] at this
  exact Finset.sum_eq_zero_iff.1 this.symm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)

variable {ℓ : Point P.count → Bool}

/-- A named point counts once at most. -/
theorem labelWeight_le_one (ℓ : Point P.count → Bool) (p : Point P.count) :
    P.labelWeight ℓ p ≤ 1 := by
  unfold labelWeight
  split_ifs <;> omega

/-- A labelling is a solution of the matching equations on the curves. -/
theorem IsLabelling.solvesMatching (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc) :
    (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ) where
  arc p := congrArg (fun b : Bool => if b then 1 else 0) (h.arc p)
  flip p := congrArg (fun b : Bool => if b then 1 else 0) (h.flip p)
  matching := h.matching

/-- The unnamed points are those named by the opposite labelling. -/
theorem labelWeight_not_eq (ℓ : Point P.count → Bool) :
    P.labelWeight (fun p => !ℓ p) = fun p => 1 - P.labelWeight ℓ p := by
  funext p
  unfold labelWeight
  cases hp : ℓ p <;> simp [hp]

/-- Labellings with the same numbers of every type have the same numbers between darts. -/
theorem IsNormal.pairWeight_eq_of_typeNumber (h : P.IsNormal) {ℓ ℓ' : Point P.count → Bool}
    (he : P.typeNumber ℓ' = P.typeNumber ℓ) (d e : Fin C.size) :
    (P.selfCarrier hA).pairWeight (P.labelWeight ℓ') d e =
      (P.selfCarrier hA).pairWeight (P.labelWeight ℓ) d e := by
  classical
  have key : ∀ k : Point P.count → Bool, (P.selfCarrier hA).pairWeight (P.labelWeight k) d e =
      ∑ T ∈ ((Finset.univ.filter fun i : Fin (P.count d) => (P.arc ⟨d, i⟩).1 = e).image
        fun i => P.curveType ⟨d, i⟩), P.typeNumber k d T := fun k => by
    show ∑ i : Fin (P.count d) with (P.arc ⟨d, i⟩).1 = e, P.labelWeight k ⟨d, i⟩ = _
    rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem
      (fun i : Fin (P.count d) => P.curveType ⟨d, i⟩) hi)]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [labelWeight, Finset.sum_boole, Finset.filter_filter, typeNumber, Nat.cast_id]
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    exact ⟨fun hi => ⟨hi.2, hi.1.2⟩, fun hi => ⟨⟨(h.fst_arc_eq hi.2 rfl).trans hj, hi.2⟩, hi.1⟩⟩
  rw [key, key, he]

/-- **Without signed faces there is no defect at changes of sign**: seen from one of the two
coorientations such a gap is inward. -/
theorem IsLabelling.labelDefect_eq_zero_of_ne (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    {s : Point P.count → Bool} (hs : P.IsCoorientation s) (hconn : P.IsConnected)
    (hK : ∀ t : Point P.count → Bool, (t = s ∨ t = fun p => !s p) → ∀ (ht : P.IsCoorientation t)
      x₀ (hx₀ : P.IsInwardGap t x₀),
        2 * ((lakeSegmentCount ht hx₀ : ℤ) - lakeStripCount ht hx₀) + markedSegmentCount ht hx₀ <
          4 * gapEuler ht hx₀)
    (hno : ∀ t : Point P.count → Bool, (t = s ∨ t = fun p => !s p) → ∀ p₀,
      ¬ IsSignedFace P.arc P.flipPoint P.gluePoint P.gluePoint_gluePoint (P.labelFlow t ℓ)
        (fun p => C.mark p.1 = true) p₀)
    {p q : Point P.count} (hk : C.kind p.1 = .glued) (hpq : P.gapBefore q = p.place)
    (hne : s q ≠ s p) : P.labelDefect ℓ p.place = 0 := by
  cases hp : s p
  · refine h.labelDefect_eq_zero_of_inward hA hs.not hconn
      (fun x₀ hx₀ => hK _ (Or.inr rfl) _ x₀ hx₀)
      (fun p₀ _ => hno _ (Or.inr rfl) p₀) (x := p.place) ⟨p, q, rfl, hpq, ?_, ?_⟩ hk
    · simp [hp]
    · cases hq : s q <;> simp_all
  · refine h.labelDefect_eq_zero_of_inward hA hs hconn (fun x₀ hx₀ => hK _ (Or.inl rfl) _ x₀ hx₀)
      (fun p₀ _ => hno _ (Or.inl rfl) p₀) (x := p.place) ⟨p, q, rfl, hpq, hp, ?_⟩ hk
    cases hq : s q <;> simp_all

/-- **The weight of a least normal surface is indecomposable**, when every labelling of least
total defect has no defect between sheets of opposite signs and no named component of negative
linear cost. -/
theorem IsLeastSurface.isIndecomposable_carrierWeight (h : P.IsLeastSurface) (hN : P.IsNormal)
    (hG : C.IsGoodStage) {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (hn : ¬ C.IsNull (P.signedCount s))
    (hzero : ∀ ℓ : Point P.count → Bool, P.IsLeastLabelling ℓ → ∀ p q : Point P.count,
      C.kind p.1 = .glued → P.gapBefore q = p.place → s q ≠ s p → P.labelDefect ℓ p.place = 0)
    (hC : ∀ (ℓ : Point P.count → Bool), P.IsLeastLabelling ℓ →
      ∀ (hℓ : (P.selfCarrier hN.isArcSystem).SolvesMatching (P.labelWeight ℓ))
        (p : Point (Carrier.blow hℓ).count),
        0 ≤ (part ((Carrier.blow hℓ).isPartition_component p)).linearCost) :
    (carrier hN).IsIndecomposable (carrierWeight hN) := by
  classical
  have hA := hN.isArcSystem
  have hx := solvesMatching_carrierWeight hN
  refine ⟨fun h0 => ?_, (Carrier.solvesAll_equations_iff _).2 hx, fun y hy hle => ?_⟩
  · obtain ⟨d, i⟩ : Nonempty (Σ d, Fin (P.count d)) := by
      by_contra hemp
      refine hn ?_
      rw [show P.signedCount s = 0 from funext fun d => Finset.sum_eq_zero fun i _ =>
        absurd ⟨(⟨d, i⟩ : Point P.count)⟩ hemp]
      exact isNull_zero
    have hcnt := congrArg (fun Q : C.Pattern => Q.count d) hN.blow_carrier
    simp only [Carrier.blow_count, Carrier.blownCount, h0, Pi.zero_apply,
      Finset.sum_const_zero] at hcnt
    exact absurd i.2 (by omega)
  by_contra hcon
  obtain ⟨hy0, hyx⟩ := not_or.1 hcon
  have hz := ((Carrier.solvesAll_equations_iff _).2 hx).sub hy hle
  have hy' := (Carrier.solvesAll_equations_iff y).1 hy
  have hz' := (Carrier.solvesAll_equations_iff _).1 hz
  have hsum : y + (carrierWeight hN - y) = carrierWeight hN :=
    funext fun p => Nat.add_sub_cancel' (hle p)
  -- name a summand, then take the least labelling of those numbers
  obtain ⟨m, hm1, hm, -, hpw⟩ := hN.exists_classes hy' hz' hsum
  have hm0 : P.labelWeight (fun p => decide (m p = 1)) = m := funext fun p => by
    have := hm1 p
    unfold labelWeight
    by_cases hp : m p = 1
    · simp [hp]
    · simp [hp]
      omega
  have hlab : P.IsLabelling fun p => decide (m p = 1) :=
    ⟨fun p => congrArg (fun n => decide (n = 1)) (hm.arc p),
      fun p => congrArg (fun n => decide (n = 1)) (hm.flip p), hm0.symm ▸ hm.matching⟩
  obtain ⟨ℓ, hℓ, htype⟩ := hlab.exists_isLeastLabelling
  have hℓm := hℓ.toIsLabelling.solvesMatching hA
  have hpw' : ∀ d e, (P.selfCarrier hA).pairWeight (P.labelWeight ℓ) d e =
      (carrier hN).pairWeight y d e := fun d e => by
    rw [hN.pairWeight_eq_of_typeNumber htype, hm0]
    exact (hpw d e).1
  have hrest : ∀ d e, (P.selfCarrier hA).pairWeight (fun p => 1 - P.labelWeight ℓ p) d e =
      (carrier hN).pairWeight (carrierWeight hN - y) d e := fun d e => by
    rw [← (hpw d e).2]
    have key : ∀ w : Point P.count → ℕ, (∀ p, w p ≤ 1) →
        (P.selfCarrier hA).pairWeight (fun p => 1 - w p) d e +
          (P.selfCarrier hA).pairWeight w d e =
        (P.selfCarrier hA).pairWeight (fun _ => 1) d e := fun w hw => by
      simp only [Carrier.pairWeight, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hw _)
    have := key m hm1
    have := key _ (labelWeight_le_one ℓ)
    have := hpw' d e
    have := (hpw d e).1
    omega
  have hbal : ∀ p q : Point P.count, C.kind p.1 = .glued → P.gapBefore q = p.place → s q ≠ s p →
      P.copiesOn (P.labelWeight ℓ) p.1 - P.copiesBelow (P.labelWeight ℓ) p.place -
        P.copiesBelow (P.labelWeight ℓ) (P.glueGap p.place) = 0 := fun p q hk hpq hne => by
    have e : P.copiesBelow (P.labelWeight ℓ) p.place +
        P.copiesBelow (P.labelWeight ℓ) (P.glueGap p.place) -
        P.copiesOn (P.labelWeight ℓ) p.1 = 0 := hzero ℓ hℓ p q hk hpq hne
    omega
  have hm' := hℓ.toIsLabelling.not.solvesMatching hA
  rw [labelWeight_not_eq] at hm'
  have hCnot : ∀ p, 0 ≤ (part ((Carrier.blow hm').isPartition_component p)).linearCost := by
    have key : ∀ (w : Point P.count → ℕ) (hw : (P.selfCarrier hA).SolvesMatching w),
        w = P.labelWeight (fun p => !ℓ p) →
        ∀ p, 0 ≤ (part ((Carrier.blow hw).isPartition_component p)).linearCost := by
      rintro w hw rfl
      exact hC _ hℓ.not hw
    exact key _ hm' (labelWeight_not_eq ℓ).symm
  obtain ⟨q, hq⟩ := exists_one_of_pairWeight (hA := hA) (fun p => Nat.sub_le _ _)
    (fun e => hyx (le_antisymm hle fun p => Nat.sub_eq_zero_iff_le.1 (congrFun e p))) hrest
  exact h.false_of_classes hG hn (labelWeight_le_one ℓ)
    (exists_one_of_pairWeight (labelWeight_le_one ℓ) hy0 hpw')
    ⟨q, by have := labelWeight_le_one ℓ q; omega⟩ hℓm hm'
    (isCoorientation_blow_of_balanced hs hℓm hbal)
    (isCoorientation_blow_of_balanced hs hm' fun p q hk hpq hne =>
      balanced_one_sub (labelWeight_le_one ℓ) (hbal p q hk hpq hne))
    (hC ℓ hℓ hℓm) hCnot

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
