/-
Frames of one chain.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FramePair

/-!
# Changes of frame

A graded basis changes a frame into a frame of the same chain and conjugates its pair, and two
frames of one chain differ by a graded basis up to higher positions.

## Main results

* `SkeinStructure.PlaneCurve.IsFrame.change`, `SkeinStructure.PlaneCurve.IsFramePair.change`.
* `SkeinStructure.PlaneCurve.IsFrame.exists_change`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J l : ℕ}
  {b b' : μ.cells → ChainWindow f l → ℂ}

/-- The members of the periodic extension of the chain of a frame. -/
theorem periodic_frameChain (hD : 0 < D) (u : ℕ) :
    periodic (chainBound f.natDegree l) f.natDegree D
        (fun v => (frameChain f μ D J l b).map (LinearMap.funLeft ℂ ℂ (Prod.mk v))) u =
      frameSpan f μ D J l b (u : ℤ) := by
  simp only [frameChain, map_funLeft_tupleSubspace, frameSpan]
  exact periodic_chainSpan hD (fun p => (cellResidue_bounds hD p).2) u

/-- Frames of one chain have the same members. -/
theorem frameSpan_eq_of_frameChain_eq (hD : 0 < D)
    (h : frameChain f μ D J l b' = frameChain f μ D J l b) (u : ℕ) :
    frameSpan f μ D J l b' (u : ℤ) = frameSpan f μ D J l b (u : ℤ) := by
  rw [← periodic_frameChain hD, ← periodic_frameChain hD, h]

/-- The member at a residue holds the frame vector there. -/
theorem mem_frameSpan_self (p : μ.cells) :
    b p ∈ frameSpan f μ D J l b (cellResidue D J p.1 : ℤ) :=
  mem_chainSpan p le_rfl

/-- Combinations of one degree lie in the member at their residue. -/
theorem comb_mem_frameSpan (hD : 0 < D) {v : ℕ} (hv : v < D) {w : μ.cells → ℂ}
    (hw : w ∈ gradePiece (frameDegree μ D J) (v : ZMod D)) :
    Fintype.linearCombination ℂ b w ∈ frameSpan f μ D J l b (v : ℤ) := by
  have h := pow_comb_mem_chainSpan (L := chainBound f.natDegree l) (n := f.natDegree) (D := D)
    (β := b) (r := fun p => (cellResidue D J p.1 : ℤ)) (T := (v : ℤ)) (q := 0) (a := w)
    fun p hp => by
      rw [not_ne_iff.1 fun h => hp ((mem_gradePiece_natCast_iff hD hv).1 hw p h)]
      simp
  simpa [frameSpan] using h

variable {B : Basis μ.cells ℂ (μ.cells → ℂ)}

/-- The combinations of the changed frame are those of the frame at the changed coordinates. -/
theorem comb_change (w : μ.cells → ℂ) :
    Fintype.linearCombination ℂ (fun p => Fintype.linearCombination ℂ b (B p)) w =
      Fintype.linearCombination ℂ b (B.equivFun.symm w) := by
  rw [Fintype.linearCombination_apply, Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul]

/-- A graded basis keeps the members. -/
theorem frameSpan_change (hD : 0 < D)
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) (u : ℤ) :
    frameSpan f μ D J l (fun p => Fintype.linearCombination ℂ b (B p)) u =
      frameSpan f μ D J l b u := by
  classical
  refine le_antisymm (chainSpan_le_iff.2 fun q p hq => ?_) (chainSpan_le_iff.2 fun q p hq => ?_)
  · refine pow_comb_mem_chainSpan fun p' hp' => ?_
    have h : frameDegree μ D J p' = frameDegree μ D J p :=
      not_ne_iff.1 fun h => hp' (mem_gradePiece_iff.1 (hB p) p' h)
    rw [frameDegree_eq hD p, frameDegree_eq_natCast_iff hD (cellResidue_lt hD _)] at h
    rwa [h]
  · have hsingle : B.equivFun.symm (B.equivFun (Pi.single p 1)) = Pi.single p 1 :=
      B.equivFun.symm_apply_apply _
    have hbp : b p = Fintype.linearCombination ℂ
        (fun p => Fintype.linearCombination ℂ b (B p)) (B.equivFun (Pi.single p 1)) := by
      rw [comb_change, hsingle, Fintype.linearCombination_apply_single, one_smul]
    rw [hbp]
    refine pow_comb_mem_chainSpan fun p' hp' => ?_
    rw [Basis.equivFun_apply] at hp'
    have h : frameDegree μ D J p' = frameDegree μ D J p :=
      not_ne_iff.1 fun h => hp' (repr_eq_zero_of_mem_gradePiece B hB
        (mem_gradePiece_iff.2 fun i hi => Pi.single_eq_of_ne (fun e => hi (by rw [e])) _) h)
    rw [frameDegree_eq hD p, frameDegree_eq_natCast_iff hD (cellResidue_lt hD _)] at h
    rwa [h]

/-- A graded basis keeps the chain. -/
theorem frameChain_change (hD : 0 < D)
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) :
    frameChain f μ D J l (fun p => Fintype.linearCombination ℂ b (B p)) =
      frameChain f μ D J l b :=
  congrArg tupleSubspace (funext fun _ => frameSpan_change hD hB _)

/-- **A graded change of a frame is a frame.** -/
theorem IsFrame.change (hb : IsFrame f μ D J l b) (hf : f.Monic) (hD : 0 < D)
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) :
    IsFrame f μ D J l fun p => Fintype.linearCombination ℂ b (B p) := by
  have hmem : ∀ p : μ.cells, Fintype.linearCombination ℂ b (B p) ∈
      frameSpan f μ D J l b (cellResidue D J p.1 : ℤ) := fun p =>
    comb_mem_frameSpan hD (cellResidue_lt hD _) (frameDegree_eq (J := J) hD p ▸ hB p)
  refine ⟨fun p => ?_, fun p q h1 h2 => hb.top_eq_zero_of_mem (hmem p) h1 ?_, ?_⟩
  · rw [frameSpan_change hD hB, Nat.cast_add]
    exact hb.mulX_mulY_mem hf (hmem p)
  · simpa using h2
  · rw [frameSpan_change hD hB]
    exact hb.index

/-- **A graded change of frame conjugates the pair.** -/
theorem IsFramePair.change {a : End ℂ (μ.cells → ℂ)} {η : Dual ℂ (μ.cells → ℂ)}
    (hp : IsFramePair f μ D J l b a η) (hD : 0 < D) (hn : 0 < f.natDegree)
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) :
    IsFramePair f μ D J l (fun p => Fintype.linearCombination ℂ b (B p))
      (B.equivFun.toLinearMap ∘ₗ a ∘ₗ B.equivFun.symm.toLinearMap)
      (η ∘ₗ B.equivFun.symm.toLinearMap) := by
  classical
  have hgr : ∀ {r : ZMod D} {w : μ.cells → ℂ}, w ∈ gradePiece (frameDegree μ D J) r →
      B.equivFun.symm w ∈ gradePiece (frameDegree μ D J) r := fun {r w} hw => by
    rw [Basis.equivFun_symm_apply]
    refine sum_mem fun p _ => ?_
    rcases eq_or_ne (w p) 0 with h0 | h0
    · simp [h0]
    · rw [← not_ne_iff.1 fun h => h0 (mem_gradePiece_iff.1 hw p h)]
      exact Submodule.smul_mem _ _ (hB p)
  refine ⟨fun r => ?_, fun p => ?_, fun p q h1 h2 => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine mem_gradePiece_iff.2 fun p hp' => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equivFun_apply]
    exact repr_eq_zero_of_mem_gradePiece B hB (hp.map_gradePiece r ⟨_, hgr hw, rfl⟩) hp'
  · rw [frameSpan_change hD hB, comb_change]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have hs : B.equivFun.symm (Pi.single p 1) = B p := by
      simp [Basis.equivFun_symm_apply, Pi.single_apply]
    rw [hs]
    exact hp.sub_mem_of_mem hD (cellResidue_lt hD _) (frameDegree_eq (J := J) hD p ▸ hB p)
  · have hs : B.equivFun.symm (Pi.single p 1) = B p := by
      simp [Basis.equivFun_symm_apply, Pi.single_apply]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, hp.covector_of_mem hD hn
      (cellResidue_lt hD _) (frameDegree_eq (J := J) hD p ▸ hB p), eq_topEntry hn h1 h2]

/-- **Two frames of one chain** differ by a graded basis up to higher positions. -/
theorem IsFrame.exists_change (hb' : IsFrame f μ D J l b') (hD : 0 < D)
    (hJ : J ≤ D) (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree)
    (h : ∀ u : ℕ, frameSpan f μ D J l b' (u : ℤ) = frameSpan f μ D J l b (u : ℤ)) :
    ∃ B : Basis μ.cells ℂ (μ.cells → ℂ),
      (∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) ∧
      ∀ p : μ.cells, b' p - Fintype.linearCombination ℂ b (B p) ∈
        frameSpan f μ D J l b ((cellResidue D J p.1 + 1 : ℕ) : ℤ) := by
  classical
  have hA : ∀ p : μ.cells, ∃ c : μ.cells → ℂ,
      c ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p) ∧
      b' p - Fintype.linearCombination ℂ b c ∈
        frameSpan f μ D J l b ((cellResidue D J p.1 + 1 : ℕ) : ℤ) := by
    intro p
    have hmem : b' p ∈ frameSpan f μ D J l b ((0 * D + cellResidue D J p.1 : ℕ) : ℤ) := by
      rw [Nat.zero_mul, Nat.zero_add, ← h]
      exact mem_frameSpan_self p
    obtain ⟨c, hc, hc'⟩ := exists_graded_sub_mem (fun p => cellResidue_bounds hD p) 0
      (cellResidue_lt hD _) hmem
    refine ⟨c, ?_, by simpa [frameSpan] using hc'⟩
    rw [frameDegree_eq hD p]
    exact (mem_gradePiece_natCast_iff hD (cellResidue_lt hD _)).2 fun p' hp' =>
      hc p' (by exact_mod_cast hp')
  choose A hA hA' using hA
  let T : (μ.cells → ℂ) →ₗ[ℂ] μ.cells → ℂ := Fintype.linearCombination ℂ A
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    funext p₀
    let w₀ : μ.cells → ℂ := fun p =>
      if cellResidue D J p.1 = cellResidue D J p₀.1 then w p else 0
    suffices h0 : w₀ = 0 by simpa [w₀] using congrFun h0 p₀
    have hv := cellResidue_lt (j := J) hD p₀.1
    have hw₀ : w₀ ∈ gradePiece (frameDegree μ D J) (cellResidue D J p₀.1 : ZMod D) :=
      (mem_gradePiece_natCast_iff hD hv).2 fun p hp => by simp [w₀, hp]
    refine hb'.eq_zero_of_comb_mem hD hJ hn hμ hv hw₀ ?_
    rw [h]
    have hT0 : T w₀ = 0 := funext fun p' => by
      simp only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      by_cases hp' : cellResidue D J p'.1 = cellResidue D J p₀.1
      · have hwp := congrFun hw p'
        simp only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at hwp
        refine Eq.trans ?_ hwp
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : cellResidue D J p.1 = cellResidue D J p₀.1
        · simp [w₀, hp]
        · rw [mem_gradePiece_iff.1 (hA p) p' fun e => hp ?_, mul_zero, mul_zero]
          rw [frameDegree_eq hD p, frameDegree_eq_natCast_iff hD (cellResidue_lt hD _)] at e
          rw [← e, hp']
      · refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : cellResidue D J p.1 = cellResidue D J p₀.1
        · rw [mem_gradePiece_iff.1 (hA p) p' fun e => hp' ?_, mul_zero]
          rw [frameDegree_eq hD p, frameDegree_eq_natCast_iff hD (cellResidue_lt hD _)] at e
          rw [e, hp]
        · simp [w₀, hp]
    have hsum : Fintype.linearCombination ℂ b' w₀ =
        (∑ p, w₀ p • (b' p - Fintype.linearCombination ℂ b (A p))) +
          Fintype.linearCombination ℂ b (T w₀) := by
      simp [T, Fintype.linearCombination_apply, Finset.sum_sub_distrib, smul_sub, map_sum]
    rw [hsum, hT0, map_zero, add_zero]
    refine sum_mem fun p _ => ?_
    by_cases hp : cellResidue D J p.1 = cellResidue D J p₀.1
    · exact Submodule.smul_mem _ _ (hp ▸ hA' p)
    · simp [w₀, hp]
  refine ⟨(Pi.basisFun ℂ μ.cells).map (LinearEquiv.ofInjectiveEndo T hT), fun p => ?_,
    fun p => ?_⟩ <;>
  · simp only [Basis.map_apply, Pi.basisFun_apply, LinearEquiv.coe_ofInjectiveEndo, T,
      Fintype.linearCombination_apply_single, one_smul]
    first | exact hA p | exact hA' p

end SkeinStructure.PlaneCurve

end
