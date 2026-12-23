/-
The flags of the pair of a frame and the good chains above its chain.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Climb
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Refine

/-!
# Flags and refinements

The level flags of the pair of a frame are in bijection, by refining the frame, with the good
chains at the neighbouring index above its chain; a flag is read off its chain componentwise.

## Main results

* `SkeinStructure.PlaneCurve.bijOn_refineFlag`.
* `SkeinStructure.PlaneCurve.mem_component_iff`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J J₁ l : ℕ} {σ : ℤ}
  {b : μ.cells → ChainWindow f l → ℂ} {B : Basis μ.cells ℂ (μ.cells → ℂ)}

/-- Combinations in the changed frame of coordinates in the basis. -/
theorem comb_change_repr (w : μ.cells → ℂ) :
    Fintype.linearCombination ℂ (fun p => Fintype.linearCombination ℂ b (B p)) (B.equivFun w) =
      Fintype.linearCombination ℂ b w := by
  rw [comb_change, B.equivFun.symm_apply_apply]

/-- The coordinates in a graded basis of a homogeneous vector have its degree. -/
theorem equivFun_mem_gradePiece
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) {r : ZMod D}
    {w : μ.cells → ℂ} (hw : w ∈ gradePiece (frameDegree μ D J) r) :
    B.equivFun w ∈ gradePiece (frameDegree μ D J) r :=
  mem_gradePiece_iff.2 fun p hp => by
    rw [Basis.equivFun_apply]
    exact repr_eq_zero_of_mem_gradePiece B hB hw hp

/-- **The refinement of a flag** is the chain of the changed frame at the moved positions. -/
theorem refineFlag_tupleSubspace (hD : 0 < D)
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) :
    refineFlag f μ D J l σ b
        (tupleSubspace fun q : μ.cells => levelSpan μ σ B (σ * content q.1)) =
      levelChain f μ D J l σ fun p => Fintype.linearCombination ℂ b (B p) := by
  refine congrArg tupleSubspace (funext fun u => ?_)
  simp only [map_funLeft_tupleSubspace]
  refine le_antisymm (iSup_le fun q => iSup_le fun p => iSup_le fun hu => ?_)
    (chainSpan_le_iff.2 fun q p hq => ?_)
  · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    rw [LinearMap.comp_apply, ← comb_change_repr]
    refine pow_comb_mem_chainSpan fun p' hp' => ?_
    rw [Basis.equivFun_apply] at hp'
    have hres : frameDegree μ D J p' = frameDegree μ D J p :=
      not_ne_iff.1 fun h => hp' (repr_eq_zero_of_mem_gradePiece B hB hw2 h)
    rw [frameDegree_eq hD p, frameDegree_eq_natCast_iff hD (cellResidue_lt hD _)] at hres
    have hlev := (mem_levelSpan_iff B).1 hw1 p' hp'
    rw [levelPosition, hres]
    linarith
  · refine Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem
      (by rw [levelPosition] at hq; linarith) ⟨B p, ⟨mem_levelSpan_self B le_rfl, hB p⟩, rfl⟩))

variable {a : End ℂ (μ.cells → ℂ)} {η : Dual ℂ (μ.cells → ℂ)}

/-- The leading part of `x y` on a changed frame. -/
theorem IsFramePair.sub_mem_change (hp : IsFramePair f μ D J l b a η) (hD : 0 < D)
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) (p : μ.cells) :
    mulX (chainBound f.natDegree l) f.natDegree (mulY f (chainBound f.natDegree l) f.natDegree
        (Fintype.linearCombination ℂ b (B p))) -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
        (Fintype.linearCombination ℂ (fun p => Fintype.linearCombination ℂ b (B p))
          (B.equivFun (a (B p)))) ∈
      frameSpan f μ D J l (fun p => Fintype.linearCombination ℂ b (B p))
        ((cellResidue D J p.1 + J + 1 : ℕ) : ℤ) := by
  rw [frameSpan_change hD hB, comb_change_repr]
  exact hp.sub_mem_of_mem hD (cellResidue_lt hD _) (frameDegree_eq (J := J) hD p ▸ hB p)

/-- The members above the next position lie above the next moved position. -/
theorem frameSpan_next_le (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) (hJJ : (J₁ : ℤ) = J - σ)
    {β : μ.cells → ChainWindow f l → ℂ} (p : μ.cells) :
    frameSpan f μ D J l β ((cellResidue D J p.1 + J + 1 : ℕ) : ℤ) ≤
      levelSpanAt f μ D J l σ β (levelPosition μ D J σ p + J₁ + 1) := by
  have hm : |content p.1 - 1| ≤ f.natDegree := by
    have h := abs_content_lt_card p.2
    rw [hμ, abs_lt] at h
    rw [abs_le]
    omega
  have hV : (D : ℤ) ∣ (((cellResidue D J p.1 + J : ℕ) : ℤ)) + J * (content p.1 - 1) := by
    obtain ⟨e, he⟩ := dvd_cellResidue_add (j := J) hD p.1
    exact ⟨e, by push_cast; linarith⟩
  refine le_trans (le_of_eq ?_) ((frameSpan_le_levelSpanAt hord hD hμ hm hV).trans
    (chainSpan_anti (le_of_eq ?_)))
  · push_cast
    rfl
  · simp only [levelPosition, hJJ]
    push_cast
    ring

/-- The pattern at the moved positions is the condition of the levels. -/
theorem pattern_iff (hb : IsFrame f μ D J l b) (hp : IsFramePair f μ D J l b a η) (hf : f.Monic)
    (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D) (hJ : J ≤ D) (hJJ : (J₁ : ℤ) = J - σ)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree)
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) (p : μ.cells) :
    (mulX (chainBound f.natDegree l) f.natDegree (mulY f (chainBound f.natDegree l) f.natDegree
        (Fintype.linearCombination ℂ b (B p))) -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
        (goodNext μ (fun q => Fintype.linearCombination ℂ b (B q)) p) ∈
      levelSpanAt f μ D J l σ (fun q => Fintype.linearCombination ℂ b (B q))
        (levelPosition μ D J σ p + J₁ + 1)) ↔
      a (B p) - goodNext μ B p ∈ levelSpan μ σ B (σ * (content p.1 - 1) + 1) := by
  set β := fun q => Fintype.linearCombination ℂ b (B q)
  set v := cellResidue D J p.1 + J with hv
  set T := levelSpanAt f μ D J l σ β (levelPosition μ D J σ p + J₁ + 1)
  set xq := mulX (chainBound f.natDegree l) f.natDegree ^ (v / D)
  have hgr : a (B p) - goodNext μ B p ∈ gradePiece (frameDegree μ D J) ((v % D : ℕ) : ZMod D) := by
    refine Submodule.sub_mem _ ?_ (goodNext_mem_gradePiece hD hB p)
    rw [ZMod.natCast_mod, hv, Nat.cast_add, ← frameDegree_eq hD p]
    exact hp.map_gradePiece _ ⟨_, hB p, rfl⟩
  have hw : xq (Fintype.linearCombination ℂ β (B.equivFun (a (B p) - goodNext μ B p))) =
      xq (Fintype.linearCombination ℂ β (B.equivFun (a (B p)))) - xq (goodNext μ β p) := by
    rw [map_sub, map_sub, map_sub, comb_change_repr (w := goodNext μ B p), map_goodNext]
  have hq : v / D ≤ 1 := by
    have : v / D < 2 := (Nat.div_lt_iff_lt_mul hD).2 (by
      have := cellResidue_lt (j := J) hD p.1
      omega)
    omega
  have htarget : levelPosition μ D J σ p + J₁ + 1 =
      ((v / D * D + v % D : ℕ) : ℤ) + (σ * (content p.1 - 1) + 1) := by
    rw [Nat.div_add_mod', hv]
    simp only [levelPosition, hJJ]
    push_cast
    ring
  have hiff := pow_comb_mem_levelSpanAt_iff (σ := σ) (hb.change hf hD hB) hD hJ hn hμ hq
    (Nat.mod_lt v hD) (equivFun_mem_gradePiece hB hgr) (σ * (content p.1 - 1) + 1)
  rw [← htarget, hw] at hiff
  have hdeep := frameSpan_next_le hord hD hμ hJJ p (hp.sub_mem_change hD hB p)
  rw [mem_levelSpan_iff]
  refine Iff.trans ?_ (hiff.trans ?_)
  · constructor
    · intro h
      simpa using Submodule.sub_mem _ h hdeep
    · intro h
      convert add_mem h hdeep using 1
      simp only [xq, v, β]
      abel
  · simp only [Basis.equivFun_apply]

/-- **Refining a flag gives a good chain** above the chain of the frame. -/
theorem mapsTo_refineFlag (hb : IsFrame f μ D J l b) (hp : IsFramePair f μ D J l b a η)
    (hf : f.Monic) (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D) (hJ : J ≤ D)
    (hJ₁ : J₁ ≤ D) (hJJ : (J₁ : ℤ) = J - σ) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) :
    MapsTo (refineFlag f μ D J l σ b)
      (levelFlags μ σ (fun c => gradePiece (frameDegree μ D J) (-(c : ZMod D) * J)) a η)
      {P | P ∈ goodChains f μ D J₁ l ∧ coarsen f μ D J l σ P = frameChain f μ D J l b} := by
  rintro _ ⟨B, hB, hlev, hη, rfl⟩
  replace hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p) := hB
  have hβ := hb.change hf hD hB
  rw [refineFlag_tupleSubspace hD hB]
  refine ⟨levelChain_mem_goodChains hβ hf hord hD hJ hJ₁ hJJ hn hμ (fun p => ?_)
    fun p h0 hc q h1 h2 => ?_, ?_⟩
  · exact (pattern_iff hb hp hf hord hD hJ hJJ hn hμ hB p).2 (hlev p)
  · have h := hp.covector_of_mem hD hn (cellResidue_lt hD p.1)
      (frameDegree_eq (J := J) hD p ▸ hB p)
    rw [hη p hc, if_pos h0] at h
    rw [eq_topEntry hn h1 h2]
    exact h.symm
  · rw [coarsen_levelChain hord hD hμ (hβ.ker_le hD hJ hn hμ), frameChain_change hD hB]

/-- **Every good chain above the chain of a frame refines a flag.** -/
theorem surjOn_refineFlag (hb : IsFrame f μ D J l b) (hp : IsFramePair f μ D J l b a η)
    (hf : f.Monic) (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D) (hJ : J ≤ D)
    (hJ₁ : J₁ ≤ D) (hJJ : (J₁ : ℤ) = J - σ) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) :
    SurjOn (refineFlag f μ D J l σ b)
      (levelFlags μ σ (fun c => gradePiece (frameDegree μ D J) (-(c : ZMod D) * J)) a η)
      {P | P ∈ goodChains f μ D J₁ l ∧ coarsen f μ D J l σ P = frameChain f μ D J l b} := by
  rintro P ⟨hP, hPc⟩
  obtain ⟨β, hβ, rfl, hc, hpat, hdiag⟩ :=
    exists_frame_levelChain hf hord hD hJ hJ₁ hJJ hn hμ hP
  obtain ⟨B, hB, hBmem⟩ := hβ.exists_change hD hJ hn hμ
    (frameSpan_eq_of_frameChain_eq hD (hc.symm.trans hPc))
  set β₀ := fun q => Fintype.linearCombination ℂ b (B q)
  have hdelta : ∀ p, β p - β₀ p ∈ levelSpanAt f μ D J l σ β₀ (levelPosition μ D J σ p + 1) := by
    intro p
    have hm : |content p.1| ≤ f.natDegree := by
      have h := abs_content_lt_card p.2
      rw [hμ] at h
      exact h.le
    refine frameSpan_le_levelSpanAt hord hD hμ hm (V := cellResidue D J p.1)
      (dvd_cellResidue_add hD _) ?_
    rw [frameSpan_change hD hB, ← Nat.cast_one, ← Nat.cast_add]
    exact hBmem p
  have hspan : ∀ u, levelSpanAt f μ D J l σ β u = levelSpanAt f μ D J l σ β₀ u :=
    chainSpan_congr hD hdelta
  have hlev : ∀ p, a (B p) - goodNext μ B p ∈ levelSpan μ σ B (σ * (content p.1 - 1) + 1) := by
    intro p
    refine (pattern_iff hb hp hf hord hD hJ hJJ hn hμ hB p).1 ?_
    set v := cellResidue D J p.1 + J
    have h1 := hpat p
    rw [hspan] at h1
    have h2 : mulX (chainBound f.natDegree l) f.natDegree
        (mulY f (chainBound f.natDegree l) f.natDegree (β p - β₀ p)) ∈
        frameSpan f μ D J l β₀ ((v + 1 : ℕ) : ℤ) := by
      have h2 := hb.mulX_mulY_mem hf (hBmem p)
      rw [← Nat.cast_add, show cellResidue D J p.1 + 1 + J = v + 1 by omega] at h2
      rwa [frameSpan_change hD hB]
    have h3 : (mulX (chainBound f.natDegree l) f.natDegree ^ (v / D))
        (goodNext μ β p - goodNext μ β₀ p) ∈ frameSpan f μ D J l β₀ ((v + 1 : ℕ) : ℤ) := by
      rw [frameSpan_change hD hB]
      unfold goodNext
      split
      · rename_i hnext
        refine chainSpan_anti (le_of_eq ?_)
          (map_pow_chainSpan_le (v / D) _ (Submodule.mem_map_of_mem (hBmem ⟨_, hnext⟩)))
        rw [show cellResidue D J (nextCell p.1) = v % D from cellResidue_nextCell hD p.1]
        exact_mod_cast (show v + 1 = v % D + 1 + v / D * D by
          have := Nat.mod_add_div' v D; omega)
      · simp
    have hdeep := frameSpan_next_le (β := β₀) hord hD hμ hJJ p
    have key := add_mem (Submodule.sub_mem _ h1 (hdeep h2)) (hdeep h3)
    simp only [map_sub] at key ⊢
    convert key using 1
    abel
  refine ⟨_, ⟨B, hB, hlev, fun p hc' => ?_, rfl⟩, ?_⟩
  · rw [hp.covector_of_mem hD hn (cellResidue_lt hD p.1) (frameDegree_eq (J := J) hD p ▸ hB p)]
    split
    · rename_i h0
      rw [← hdiag p h0 hc' (topEntry hn) (by simp only [topEntry]; omega)
        (by simp only [topEntry]; omega)]
      have := hb.top_eq_zero_of_mem (hBmem p) (q := topEntry hn)
        (by simp only [topEntry]; omega) (by rw [if_neg (by omega)]; simp only [topEntry]; omega)
      rw [Pi.sub_apply, sub_eq_zero] at this
      exact this.symm
    · exact (diagValue_eq_zero hD ‹_›).symm
  · rw [refineFlag_tupleSubspace hD hB]
    exact congrArg tupleSubspace (funext fun u => (hspan _).symm)

/-- **A component of a flag is read off its refinement.** -/
theorem mem_component_iff (hb : IsFrame f μ D J l b) (hf : f.Monic)
    (hord : KeepsOrder f.natDegree D J σ) (hσ : σ = 1 ∨ σ = -1) (hD : 0 < D)
    (hnD : f.natDegree ≤ D)
    (hJ : J ≤ D) (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree)
    {P : Submodule ℂ (μ.cells × μ.cells → ℂ)}
    (hP : P ∈ levelFlags μ σ
      (fun c => gradePiece (frameDegree μ D J) (-(c : ZMod D) * J)) a η)
    (p q : μ.cells) {ξ : μ.cells → ℂ}
    (hξ : ξ ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) :
    ξ ∈ P.map (LinearMap.funLeft ℂ ℂ (Prod.mk q)) ↔
      mulX (chainBound f.natDegree l) f.natDegree (Fintype.linearCombination ℂ b ξ) ∈
        periodic (chainBound f.natDegree l) f.natDegree D
          (fun u => (refineFlag f μ D J l σ b P).map (LinearMap.funLeft ℂ ℂ (Prod.mk u)))
          ((D : ℤ) + cellResidue D J p.1 + σ * content q.1).toNat := by
  obtain ⟨B, hB, -, -, rfl⟩ := hP
  replace hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p) := hB
  have hnn : 0 ≤ (D : ℤ) + cellResidue D J p.1 + σ * content q.1 := by
    have h := abs_content_lt_card q.2
    rw [hμ, abs_lt] at h
    have := (cellResidue_bounds (J := J) hD p).1
    rcases hσ with rfl | rfl <;> omega
  rw [refineFlag_tupleSubspace hD hB, periodic_levelChain hord hD hμ, Int.toNat_of_nonneg hnn,
    map_funLeft_tupleSubspace, mem_levelSpan_iff, ← comb_change_repr (B := B)]
  rw [frameDegree_eq hD p] at hξ
  have h := pow_comb_mem_levelSpanAt_iff (σ := σ) (hb.change hf hD hB) hD hJ hn hμ (q := 1) le_rfl
    (cellResidue_lt hD p.1) (equivFun_mem_gradePiece hB hξ) (σ * content q.1)
  rw [pow_one, one_mul, Nat.cast_add] at h
  simp only [Basis.equivFun_apply] at h ⊢
  exact h.symm

/-- **Flags and refinements.** Refining is a bijection from the level flags of the pair of a
frame to the good chains at the neighbouring index above its chain. -/
theorem bijOn_refineFlag (hb : IsFrame f μ D J l b) (hp : IsFramePair f μ D J l b a η)
    (hf : f.Monic) (hord : KeepsOrder f.natDegree D J σ) (hσ : σ = 1 ∨ σ = -1) (hD : 0 < D)
    (hnD : f.natDegree ≤ D) (hJ : J ≤ D) (hJ₁ : J₁ ≤ D) (hJJ : (J₁ : ℤ) = J - σ)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree) :
    BijOn (refineFlag f μ D J l σ b)
      (levelFlags μ σ (fun c => gradePiece (frameDegree μ D J) (-(c : ZMod D) * J)) a η)
      {P | P ∈ goodChains f μ D J₁ l ∧ coarsen f μ D J l σ P = frameChain f μ D J l b} := by
  refine ⟨mapsTo_refineFlag hb hp hf hord hD hJ hJ₁ hJJ hn hμ, ?_,
    surjOn_refineFlag hb hp hf hord hD hJ hJ₁ hJJ hn hμ⟩
  intro P hP P' hP' heq
  have hcomp : ∀ p q : μ.cells, ∀ ξ ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p),
      ξ ∈ P.map (LinearMap.funLeft ℂ ℂ (Prod.mk q)) ↔
        ξ ∈ P'.map (LinearMap.funLeft ℂ ℂ (Prod.mk q)) := fun p q ξ hξ => by
    rw [mem_component_iff hb hf hord hσ hD hnD hJ hn hμ hP p q hξ,
      mem_component_iff hb hf hord hσ hD hnD hJ hn hμ hP' p q hξ, heq]
  obtain ⟨B, hB, -, -, rfl⟩ := hP
  obtain ⟨B', hB', -, -, rfl⟩ := hP'
  simp only [map_funLeft_tupleSubspace] at hcomp
  refine congrArg tupleSubspace (funext fun q => le_antisymm ?_ ?_) <;>
    refine Submodule.span_le.2 ?_ <;> rintro _ ⟨p, hpq, rfl⟩
  · exact (hcomp p q (B p) (hB p)).1 (mem_levelSpan_self B hpq)
  · exact (hcomp p q (B' p) (hB' p)).2 (mem_levelSpan_self B' hpq)

end SkeinStructure.PlaneCurve

end
