import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Forget
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.MergeExclusion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Homogeneous
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Sliding

/-!
# The degrees of the exclusion of one mark

The two differentials of the cube of a marked link diagram have their parities and degrees, and
the homotopy and the inclusion that exclude one mark have theirs.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) (n : ℕ) {p : ZMod 2} {i j : ℤ}

/-- The differential of the factorizations changes the parity and raises the degree by `n + 1`. -/
lemma totalDifferential_mem_part {v : μ.Chain} (hv : v ∈ μ.part n p i j) :
    μ.totalDifferential n v ∈ μ.part n (p + 1) i (j + (n + 1)) := by
  refine (μ.mem_part_iff n).2 fun t => ?_
  obtain ⟨h₁, h₂⟩ := (μ.mem_part_iff n).1 hv t
  refine ⟨fun h => ?_, ?_⟩
  · show koszulDifferential _ _ (v t) = 0
    rw [h₁ h, map_zero]
  · show μ.plainChain (koszulDifferential (μ.first n t) (μ.second t) (v t)) ∈
      columnPart (μ.rowDegree n t) (-(t.card : ℤ)) (p + 1) (j + (n + 1) - resolutionShift n D t)
    rw [μ.plainChain_koszulDifferential, ← (columnProjection_of_mem
      (show μ.plainChain (v t) ∈ columnPart (μ.rowDegree n t) (-(t.card : ℤ)) p
        (j - resolutionShift n D t) from h₂)).trans (if_pos ⟨rfl, rfl⟩),
      koszulDifferential_columnProjection (fun r => (μ.hasDegree_plain_rows n t r).1)
        (fun r => (μ.hasDegree_plain_rows n t r).2),
      show j + (n + 1) - resolutionShift n D t = j - resolutionShift n D t + (n + 1) by ring]
    exact columnProjection_mem _ _ _

/-- The differential of the cube raises the homological degree by one and keeps the others. -/
lemma edgeDifferential_mem_part {v : μ.Chain} (hv : v ∈ μ.part n p i j) :
    μ.edgeDifferential n v ∈ μ.part n p (i + 1) j := by
  classical
  rw [edgeDifferential_eq_sum, LinearMap.sum_apply]
  refine μ.sum_mem_part n Finset.univ _ fun c _ => ?_
  rw [mem_part_iff_hasTotalDegree] at hv ⊢
  intro s S
  rw [crossingTerm_apply]
  by_cases hb : (c ∈ s ↔ D.isPositive c = false)
  swap
  · simp [hb, hasTotalDegree_zero]
  rw [if_pos hb]
  have hheight : resolutionHeight D s = resolutionHeight D (symmDiff s {c}) + 1 ∧
      resolutionShift n D s = resolutionShift n D (symmDiff s {c}) - 1 := by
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
        rw [Finset.sum_insert hc, Bool.eq_true_of_not_eq_false fun h => hc (hb.2 h)]
        simp
    · simp only [resolutionShift]
      rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single c]
      · by_cases hc : c ∈ s
        · simp [Finset.mem_symmDiff, hc, hb.1 hc]
        · simp [Finset.mem_symmDiff, hc, Bool.eq_true_of_not_eq_false fun h => hc (hb.2 h)]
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
    exact (show ∀ x y z w : ℤ, 0 + (x - y + 1 + z - w) = x - (y - 1) + z - w by
      intros; ring) _ _ _ _

namespace Refinement

variable {μ n} {ν : LinkMarking D} {R : μ.Refinement ν} {l : Fin ν.arcs.length}
  (e : R.ArcSection l)
  (hq : ∀ (u : ν.Ring) (d : ℤ), HasTotalDegree u d → HasTotalDegree (e.quot u) (d - 2))
include hq

/-- The homotopy changes the parity and lowers the degree by `n + 1`. -/
lemma excludeHomotopy_mem_part {v : ν.Chain} (hv : v ∈ ν.part n p i j) :
    excludeHomotopy e v ∈ ν.part n (p + 1) i (j - (n + 1)) := by
  have h := ν.rowUp_mem_part n (r := Fin.natAdd _ l) hv fun s _ => ν.rowDegree_arcRow n s l
  rw [mem_part_iff_hasTotalDegree] at h ⊢
  intro s S
  refine ⟨fun hne => (h s S).1 fun e0 => hne ?_, (hq _ _ (h s S).2).congr ?_⟩
  · show e.quot (ν.rowUp _ v s S) = 0
    rw [e0, map_zero]
  · ring

/-- The inclusion keeps parity and degrees. -/
lemma inclusion_mem_part {u : μ.Chain} (hu : u ∈ μ.part n p i j) :
    inclusion e n u ∈ ν.part n p i j := by
  have h₁ := R.lift_mem_part n hu
  have h₂ := excludeHomotopy_mem_part e hq (n := n) (ν.totalDifferential_mem_part n h₁)
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_sub_cancel_right] at h₂
  show R.lift u - excludeHomotopy e (ν.totalDifferential n (R.lift u)) ∈ _
  rw [sub_eq_add_neg, ← neg_one_smul ℚ (excludeHomotopy e _)]
  exact ν.add_mem_part n h₁ (ν.smul_mem_part n _ h₂)

end Refinement

end Canon.LinkHomology.KhovanovRozansky.LinkMarking

end
