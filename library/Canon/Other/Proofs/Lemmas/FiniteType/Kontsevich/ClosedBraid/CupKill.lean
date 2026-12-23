import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.ModelArcs
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.StageForm

/-!
# The cancellation at the cups and caps of a closed braid

The arcs of the returning and of the braided strand of a position meet at a cup, the arcs of the
strands that end at a position at a cap. Next to such a critical point, with only chords between
the strands of the outer positions nearer to it, the read-off value kills the operator of the two
strands and the sum of their operators to an outer strand.

## Main results

* `Canon.Kontsevich.ClosedBraid.bottom_kill`: the cancellation at a cup.
* `Canon.Kontsevich.ClosedBraid.top_kill`: the cancellation at a cap.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich.ClosedBraid

open FiniteType.CupTree (leftStrand rightStrand rightPerm rightPerm_leftStrand
  rightPerm_rightStrand)

variable {n k m : ℕ} {w : BraidWord n} {ε : ℝ}

/-- The image of a position is on the same circle, one turn later. -/
lemma circleOf_turnOf_perm (p : Fin n) :
    circleOf w ((BraidWord.track w).perm p) = circleOf w p ∧
      (turnOf w ((BraidWord.track w).perm p) : ℕ) =
        ((turnOf w p : ℕ) + 1) % turns w (circleOf w p) := by
  set σ := (BraidWord.track w).perm
  set c := circleOf w p
  have hmod : orbitEquiv w ⟨c, ⟨((turnOf w p : ℕ) + 1) % turns w c,
      Nat.mod_lt _ (turns_pos w c)⟩⟩ = σ p := by
    show (σ ^ (((turnOf w p : ℕ) + 1) % minimalPeriod σ (startPos w c))) (startPos w c) = σ p
    rw [← Equiv.Perm.iterate_eq_pow, iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow,
      pow_succ', Equiv.Perm.mul_apply, pow_turnOf]
  rw [← (orbitEquiv w).eq_symm_apply] at hmod
  exact ⟨(congrArg Sigma.fst hmod).symm,
    (congrArg (fun a : Σ c, Fin (turns w c) => (a.2 : ℕ)) hmod).symm⟩

/-- A returning strand continues as the braided strand of its position, and a braided strand as
the returning strand of the position at its top. -/
lemma next_leftArc_rightArc (p : Fin n) :
    (modelMesh w).next (leftArc w p) = rightArc w p ∧
      (modelMesh w).next (rightArc w p) = leftArc w ((BraidWord.track w).perm p) := by
  have hext : ∀ {a b : (modelMesh w).Arc}, a.1 = b.1 → (a.2 : ℕ) = b.2 → a = b := by
    rintro ⟨c, i⟩ ⟨d, j⟩ (rfl : c = d) h
    exact congrArg _ (Fin.ext h)
  constructor
  · obtain ⟨h₁, h₂⟩ := circleOf_turnOf_perm (w := w) ((BraidWord.track w).perm.symm p)
    rw [Equiv.apply_symm_apply] at h₁ h₂
    refine hext h₁.symm ?_
    show (2 * (turnOf w ((BraidWord.track w).perm.symm p) : ℕ) + 1 + 1) %
      (2 * turns w (circleOf w ((BraidWord.track w).perm.symm p))) = 2 * (turnOf w p : ℕ)
    rw [h₂, show ∀ t : ℕ, 2 * t + 1 + 1 = 2 * (t + 1) from fun t => by ring, Nat.mul_mod_mul_left]
  · refine hext (congrArg (circleOf w) (Equiv.symm_apply_apply _ p)).symm ?_
    show (2 * (turnOf w p : ℕ) + 1) % (2 * turns w (circleOf w p)) =
      2 * (turnOf w ((BraidWord.track w).perm.symm ((BraidWord.track w).perm p)) : ℕ) + 1
    rw [Equiv.symm_apply_apply, Nat.mod_eq_of_lt (by have := (turnOf w p).isLt; omega)]

/-- An arc of an outer place is neither of the arcs of a further position. -/
lemma strandArc_stagePlace_ne (hk : k < n) (σ : Equiv.Perm (Fin n)) (a : Fin (2 * k)) :
    strandArc w (rightPerm σ (stagePlace hk.le a)) ≠ leftArc w ⟨k, hk⟩ ∧
      strandArc w (rightPerm σ (stagePlace hk.le a)) ≠ rightArc w (σ ⟨k, hk⟩) := by
  have hL : leftStrand ⟨k, hk⟩ ∉ range (stagePlace hk.le) := fun h =>
    lt_irrefl k ((mem_range_stagePlace hk.le ⟨k, hk⟩).1.1 h)
  have hR : rightStrand ⟨k, hk⟩ ∉ range (stagePlace hk.le) := fun h =>
    lt_irrefl k ((mem_range_stagePlace hk.le ⟨k, hk⟩).2.1 h)
  constructor
  · rw [← strandArc_leftStrand, ← rightPerm_leftStrand σ]
    exact fun h => hL ⟨a, (rightPerm σ).injective ((strandArc w).injective h)⟩
  · rw [← strandArc_rightStrand, ← rightPerm_rightStrand σ]
    exact fun h => hR ⟨a, (rightPerm σ).injective ((strandArc w).injective h)⟩

set_option maxSynthPendingDepth 3 in
/-- The operators among the strands of the outer places avoid the arcs of a further position. -/
lemma adjoin_stage_le_avoiding (hk : k < n) (up : (modelMesh w).Arc → Prop) (c : ℂ)
    (σ : Equiv.Perm (Fin n)) {b : (modelMesh w).Arc}
    (hb : b = leftArc w ⟨k, hk⟩ ∨ b = rightArc w (σ ⟨k, hk⟩))
    (hb' : (modelMesh w).next b = leftArc w ⟨k, hk⟩ ∨
      (modelMesh w).next b = rightArc w (σ ⟨k, hk⟩)) :
    Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
        permFamily σ ((modelMesh w).scaledFamily up m (strandArc w) c)
          (stagePlace hk.le p.1) (stagePlace hk.le p.2)) ≤
      Mesh.avoiding up m b := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine Subalgebra.smul_mem _ ?_ c
  have hne : ∀ l, strandArc w (rightPerm σ (stagePlace hk.le l)) ≠ b ∧
      strandArc w (rightPerm σ (stagePlace hk.le l)) ≠ (modelMesh w).next b := fun l => by
    obtain ⟨h₁, h₂⟩ := strandArc_stagePlace_ne (w := w) hk σ l
    rcases hb with rfl | rfl <;> rcases hb' with h | h <;> rw [h] <;> tauto
  unfold Mesh.pairOp
  split_ifs
  · exact Algebra.subset_adjoin ⟨_, ⟨(hne i).1, (hne i).2, (hne j).1, (hne j).2⟩, rfl⟩
  · exact Algebra.subset_adjoin ⟨_, ⟨(hne j).1, (hne j).2, (hne i).1, (hne i).2⟩, rfl⟩
  · exact zero_mem _

set_option maxSynthPendingDepth 3 in
/-- At a cup, after a product of operators among the strands of the outer positions, the read-off
value kills the operator of the two strands of the position and the sum of their operators to an
outer strand. -/
theorem bottom_kill (hk : k < n) (c : ℂ)
    {u : ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator}
    (hu : u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
      (modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c
        (stagePlace hk.le p.1) (stagePlace hk.le p.2)))
    (Y : ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator) :
    ((modelMesh w).pairMap _ m).readOff (Y * (modelMesh w).scaledFamily
        ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c
          (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) * u) = 0 ∧
      ∀ a, ((modelMesh w).pairMap _ m).readOff (Y * ((modelMesh w).scaledFamily
          ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c
            (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
        (modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c
          (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) * u) = 0 := by
  set q : Fin n := ⟨k, hk⟩
  have hnext := (next_leftArc_rightArc (w := w) q).1
  have h1 : ∀ x, rightPerm (1 : Equiv.Perm (Fin n)) x = x := fun x => by simp [rightPerm]
  have hY : u ∈ Mesh.avoiding ((modelMesh w).GoesUp (modelCurves w ε)) m (leftArc w q) := by
    refine adjoin_stage_le_avoiding hk _ c 1 (.inl rfl) (.inr (by rw [hnext]; rfl)) ?_
    simpa [permFamily, h1] using hu
  have key := fun e => Mesh.readOff_junction (a := leftArc w q) (c := e) (X := Y) (Y := u)
    (iff_of_true (hnext ▸ goesUp_rightArc q) (not_goesUp_leftArc q))
    (fun h => absurd h (not_goesUp_leftArc q)) fun _ => hY
  simp only [Mesh.scaledFamily, strandArc_leftStrand, strandArc_rightStrand, ← smul_add,
    mul_smul_comm, smul_mul_assoc, map_smul, ← hnext]
  refine ⟨by rw [(key (leftArc w q)).2, smul_zero], fun a => ?_⟩
  have := strandArc_stagePlace_ne (w := w) hk 1 a
  rw [h1] at this
  rw [(key _).1 this.1 (hnext ▸ this.2), smul_zero]

set_option maxSynthPendingDepth 3 in
/-- At a cap, before a product of operators among the strands of the outer positions, the read-off
value kills the operator of the two strands that end at the position and the sum of their
operators to an outer strand. -/
theorem top_kill (hk : k < n) (c : ℂ)
    {u : ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator}
    (hu : u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
      permFamily (BraidGroup.toPerm (BraidGroup.ofWord w)) ((modelMesh w).scaledFamily
        ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c)
          (stagePlace hk.le p.1) (stagePlace hk.le p.2)))
    (Y : ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).Operator) :
    ((modelMesh w).pairMap _ m).readOff (u * permFamily (BraidGroup.toPerm (BraidGroup.ofWord w))
        ((modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c)
          (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) * Y) = 0 ∧
      ∀ a, ((modelMesh w).pairMap _ m).readOff (u *
        (permFamily (BraidGroup.toPerm (BraidGroup.ofWord w)) ((modelMesh w).scaledFamily
            ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c)
            (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
          permFamily (BraidGroup.toPerm (BraidGroup.ofWord w)) ((modelMesh w).scaledFamily
            ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c)
            (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) * Y) = 0 := by
  set q : Fin n := ⟨k, hk⟩
  set π := BraidGroup.toPerm (BraidGroup.ofWord w)
  have hnext : (modelMesh w).next (rightArc w (π q)) = leftArc w q := by
    rw [(next_leftArc_rightArc (π q)).2,
      show (BraidWord.track w).perm = π⁻¹ from rfl]
    simp
  have hX : u ∈ Mesh.avoiding ((modelMesh w).GoesUp (modelCurves w ε)) m (rightArc w (π q)) :=
    adjoin_stage_le_avoiding hk _ c π (.inr rfl) (.inl hnext) hu
  have key := fun e => Mesh.readOff_junction (a := rightArc w (π q)) (c := e) (X := u) (Y := Y)
    (iff_of_false (hnext ▸ not_goesUp_leftArc q) (not_not_intro (goesUp_rightArc (π q))))
    (fun _ => hX) fun h => absurd (goesUp_rightArc (π q)) h
  simp only [permFamily, Mesh.scaledFamily, rightPerm_leftStrand, rightPerm_rightStrand,
    strandArc_leftStrand, strandArc_rightStrand, ← smul_add, mul_smul_comm, smul_mul_assoc,
    map_smul, ← hnext]
  refine ⟨by rw [Mesh.pairOp_comm, (key (leftArc w q)).2, smul_zero], fun a => ?_⟩
  have := strandArc_stagePlace_ne (w := w) hk π a
  rw [add_comm, (key _).1 this.2 (hnext.symm ▸ this.1), smul_zero]

end Canon.Kontsevich.ClosedBraid
