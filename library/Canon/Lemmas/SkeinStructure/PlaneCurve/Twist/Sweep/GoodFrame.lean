/-
Good chains as chains of frames.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPairMap
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Stabiliser
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.ChangeFrame

/-!
# Good chains as chains of frames

A good chain is the chain of a frame which follows the pattern; so it is the chain of a frame whose
pair has a good basis in the degrees of the cells, and conversely.

## Main results

* `SkeinStructure.PlaneCurve.exists_frame_of_mem_goodChains`,
  `SkeinStructure.PlaneCurve.frameChain_mem_goodChains`.
* `SkeinStructure.PlaneCurve.goodChains_subset_coarseChains`.
* `SkeinStructure.PlaneCurve.frameChain_mem_goodChains_iff`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J l : ℕ}
  {b : μ.cells → ChainWindow f l → ℂ}

/-- The next cell has the residue moved by `j`. -/
theorem cellResidue_nextCell (hD : 0 < D) (p : ℕ × ℕ) :
    cellResidue D J (nextCell p) = (cellResidue D J p + J) % D := by
  refine cellResidue_eq (Nat.mod_lt _ hD) ?_
  have h1 := dvd_cellResidue_add (j := J) hD p
  have h2 := Nat.mod_add_div (cellResidue D J p + J) D
  rw [content_nextCell]
  obtain ⟨e, he⟩ := h1
  refine ⟨e - (((cellResidue D J p + J) / D : ℕ) : ℤ), ?_⟩
  have h3 : ((((cellResidue D J p + J) % D : ℕ) : ℤ)) +
      (D : ℤ) * (((cellResidue D J p + J) / D : ℕ) : ℤ) = cellResidue D J p + J := by
    exact_mod_cast h2
  linarith

/-- The image under the pattern lies in the degree moved by `J`. -/
theorem goodNext_mem_gradePiece (hD : 0 < D) {B : μ.cells → μ.cells → ℂ}
    (hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p)) (p : μ.cells) :
    goodNext μ B p ∈ gradePiece (frameDegree μ D J)
      (((cellResidue D J p.1 + J) % D : ℕ) : ZMod D) := by
  unfold goodNext
  split
  · rename_i h
    rw [← cellResidue_nextCell hD]
    exact frameDegree_eq (J := J) hD ⟨nextCell p.1, h⟩ ▸ hB ⟨nextCell p.1, h⟩
  · exact zero_mem _

/-- The product of a power of `x` with the image under the pattern lies at its position. -/
theorem pow_goodNext_mem (hD : 0 < D) (p : μ.cells) :
    (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
        (goodNext μ b p) ∈ frameSpan f μ D J l b ((cellResidue D J p.1 + J : ℕ) : ℤ) := by
  unfold goodNext
  split
  · rename_i h
    refine pow_mem_chainSpan _ _ ?_
    rw [cellResidue_nextCell hD]
    exact le_of_eq (by exact_mod_cast (Nat.div_add_mod' (cellResidue D J p.1 + J) D).symm)
  · simp

/-- **A good chain is the chain of a frame following the pattern.** -/
theorem exists_frame_of_mem_goodChains (hD : 0 < D)
    {P : Submodule ℂ (Fin D × ChainWindow f l → ℂ)} (hP : P ∈ goodChains f μ D J l) :
    ∃ b : μ.cells → ChainWindow f l → ℂ, IsFrame f μ D J l b ∧ P = frameChain f μ D J l b ∧
      (∀ p : μ.cells, mulX (chainBound f.natDegree l) f.natDegree
          (mulY f (chainBound f.natDegree l) f.natDegree (b p)) -
        (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
          (goodNext μ b p) ∈
        frameSpan f μ D J l b ((cellResidue D J p.1 + J + 1 : ℕ) : ℤ)) ∧
      ∀ p : μ.cells, cellResidue D J p.1 = 0 → ∀ q : ChainWindow f l,
        (q.1 : ℕ) + 1 = f.natDegree → (q.2 : ℕ) + 1 = f.natDegree → b p q = diagValue p.1 := by
  obtain ⟨F, rfl, -, -, htop, hindex, b, hb, hstep, hpat, hdiag⟩ := hP
  have hFv : ∀ v : Fin D, periodic (chainBound f.natDegree l) f.natDegree D F (v : ℕ) = F v := by
    intro v
    simp [periodic, hD, Nat.mod_eq_of_lt v.2, Nat.div_eq_of_lt v.2, Module.End.one_eq_id,
      Submodule.map_id]
  have hper : periodic (chainBound f.natDegree l) f.natDegree D F D =
      (periodic (chainBound f.natDegree l) f.natDegree D F 0).map
        (mulX (chainBound f.natDegree l) f.natDegree) := by
    rw [show periodic (chainBound f.natDegree l) f.natDegree D F 0 = F ⟨0, hD⟩ from hFv ⟨0, hD⟩,
      periodic, dif_pos hD]
    simp [Nat.div_self hD]
  have hE : ∀ u ≤ D, periodic (chainBound f.natDegree l) f.natDegree D F u =
      frameSpan f μ D J l b (u : ℤ) :=
    eq_chainSpan_of_periodic (s := fun p : μ.cells => cellResidue D J p.1)
      (fun p => cellResidue_lt hD _) hper fun u hu => (hstep u hu).1
  have hF : F = fun v : Fin D => frameSpan f μ D J l b (v : ℕ) :=
    funext fun v => (hFv v).symm.trans (hE v v.2.le)
  have hall : ∀ u : ℕ, periodic (chainBound f.natDegree l) f.natDegree D F u =
      frameSpan f μ D J l b (u : ℤ) := fun u => by
    rw [hF]
    exact periodic_chainSpan hD (fun p => (cellResidue_bounds hD p).2) u
  refine ⟨b, ⟨fun p => ?_, fun p q h1 h2 => ?_, ?_⟩, ?_, fun p => ?_, hdiag⟩
  · have h := hpat p
    rw [hall] at h
    have h' := add_mem (chainSpan_anti (Int.ofNat_le.2 (Nat.le_succ _)) h) (pow_goodNext_mem hD p)
    rwa [sub_add_cancel] at h'
  · refine htop ⟨cellResidue D J p.1, cellResidue_lt hD _⟩ _ ?_ q h1 h2
    rw [hF]
    exact mem_chainSpan p le_rfl
  · rw [← Nat.cast_zero, ← hall]
    exact hindex
  · rw [frameChain, hF]
  · have h := hpat p
    rwa [hall] at h

/-- **The chain of a frame following the pattern is good.** -/
theorem frameChain_mem_goodChains (hb : IsFrame f μ D J l b) (hf : f.Monic) (hD : 0 < D)
    (hJ : J ≤ D) (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree)
    (hpat : ∀ p : μ.cells, mulX (chainBound f.natDegree l) f.natDegree
          (mulY f (chainBound f.natDegree l) f.natDegree (b p)) -
        (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
          (goodNext μ b p) ∈
        frameSpan f μ D J l b ((cellResidue D J p.1 + J + 1 : ℕ) : ℤ))
    (hdiag : ∀ p : μ.cells, cellResidue D J p.1 = 0 → ∀ q : ChainWindow f l,
      (q.1 : ℕ) + 1 = f.natDegree → (q.2 : ℕ) + 1 = f.natDegree → b p q = diagValue p.1) :
    frameChain f μ D J l b ∈ goodChains f μ D J l := by
  classical
  set L := chainBound f.natDegree l
  set F : Fin D → Submodule ℂ (ChainWindow f l → ℂ) :=
    fun v => frameSpan f μ D J l b (v : ℕ)
  have hall : ∀ u : ℕ, periodic L f.natDegree D F u = frameSpan f μ D J l b (u : ℤ) :=
    periodic_chainSpan hD fun p => (cellResidue_bounds hD p).2
  have hker := hb.ker_le hD hJ hn hμ
  refine ⟨F, rfl, fun u _ => ?_, fun u _ => ?_, fun u v hv q h1 h2 => ?_, ?_, b, fun p => ?_,
    fun u hu => ⟨?_, ?_⟩, fun p => ?_, hdiag⟩
  · rw [hall, hall]
    exact chainSpan_anti (by omega)
  · rw [hall, hall]
    rintro _ ⟨v, hv, rfl⟩
    rw [Module.End.mul_apply, Nat.cast_add]
    exact hb.mulX_mulY_mem hf hv
  · refine hb.top_eq_zero_of_mem hv h1 ?_
    rcases Nat.eq_zero_or_pos (u : ℕ) with h | h <;> simp_all
  · rw [hall, Nat.cast_zero]
    exact hb.index
  · rw [hall]
    exact mem_frameSpan_self p
  · rw [hall, hall, frameSpan]
    refine le_antisymm (chainSpan_le_iff.2 fun q p hq => ?_) (sup_le ?_ (chainSpan_anti (by omega)))
    · rcases eq_or_lt_of_le hq with he | hlt
      · rcases q with _ | q
        · refine Submodule.mem_sup_left (Submodule.subset_span ⟨p, ?_, by simp⟩)
          simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_inj] at he
          exact he.symm
        · have : (D : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * D := le_mul_of_one_le_left (by omega) (by omega)
          have := (cellResidue_bounds (J := J) hD p).1
          omega
      · exact Submodule.mem_sup_right (pow_mem_chainSpan q p (by push_cast; omega))
    · rw [Submodule.span_le]
      rintro _ ⟨p, hp, rfl⟩
      exact mem_chainSpan p (by rw [show cellResidue D J p.1 = u from hp])
  · have hu0 : (u : ℤ) ≤ D := by exact_mod_cast hu.le
    have hu1 : ((u + 1 : ℕ) : ℤ) ≤ D := by exact_mod_cast Nat.succ_le_of_lt hu
    rw [hall, hall, frameSpan, frameSpan,
      finrank_chainSpan_eq_add_card (chainBound_pos _ _) ((Fintype.card_coe μ.cells).trans hμ)
        (fun p => cellResidue_bounds hD p) hker hu0,
      finrank_chainSpan_eq_add_card (chainBound_pos _ _) ((Fintype.card_coe μ.cells).trans hμ)
        (fun p => cellResidue_bounds hD p) hker hu1, add_assoc]
    congr 1
    have hcard : (Finset.univ.filter fun p : μ.cells => cellResidue D J p.1 = u).card =
        (μ.cells.filter fun p => cellResidue D J p = u).card := by
      rw [Finset.univ_eq_attach, Finset.filter_attach (fun p => cellResidue D J p = u),
        Finset.card_map, Finset.card_attach]
    rw [← hcard, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h h' => by
      push_cast at h
      omega)]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    push_cast
    omega
  · rw [hall]
    exact hpat p

/-- **Good chains are coarse chains.** -/
theorem goodChains_subset_coarseChains (hD : 0 < D) :
    goodChains f μ D J l ⊆ coarseChains f μ D J l := fun _ hP => by
  obtain ⟨b, hb, hPb, -, -⟩ := exists_frame_of_mem_goodChains hD hP
  exact ⟨b, hb, hPb⟩

variable {a : End ℂ (μ.cells → ℂ)} {η : Dual ℂ (μ.cells → ℂ)}

/-- The diagonal value of a cell of positive residue is zero. -/
theorem diagValue_eq_zero (hD : 0 < D) {p : ℕ × ℕ} (hp : cellResidue D J p ≠ 0) :
    diagValue p = 0 := by
  rw [diagValue, if_neg]
  intro h
  refine hp (cellResidue_eq hD ?_)
  simp [content, h]

/-- **The good chains among the chains of frames.** The chain of a frame is good exactly when the
pair has a good basis in the degrees of the cells. -/
theorem frameChain_mem_goodChains_iff (hb : IsFrame f μ D J l b)
    (hp : IsFramePair f μ D J l b a η) (hf : f.Monic) (hD : 0 < D) (hJ : J ≤ D)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree) :
    frameChain f μ D J l b ∈ goodChains f μ D J l ↔
      ∃ B, IsGoodBasis μ a η B ∧ ∀ p : μ.cells,
        B p ∈ gradePiece (frameDegree μ D J) (-(content p.1 : ZMod D) * J) := by
  classical
  constructor
  · intro h
    obtain ⟨b', hb', hchain, hpat, hdiag⟩ := exists_frame_of_mem_goodChains hD h
    have hspan := frameSpan_eq_of_frameChain_eq hD hchain.symm
    obtain ⟨B, hB, hBmem⟩ := hb'.exists_change hD hJ hn hμ hspan
    refine ⟨B, ⟨fun p => ?_, fun p => ?_⟩, hB⟩
    · set v := cellResidue D J p.1 + J with hv
      have hgr : a (B p) ∈ gradePiece (frameDegree μ D J) ((v % D : ℕ) : ZMod D) := by
        rw [ZMod.natCast_mod, hv, Nat.cast_add, ← frameDegree_eq hD p]
        exact hp.map_gradePiece _ ⟨_, hB p, rfl⟩
      refine sub_eq_zero.1 (hb.eq_zero_of_pow_comb_mem hD hJ hn hμ (q := v / D) ?_
        (Nat.mod_lt _ hD) (Submodule.sub_mem _ hgr (goodNext_mem_gradePiece hD hB p)) ?_)
      · have : v / D < 2 := (Nat.div_lt_iff_lt_mul hD).2 (by
          have := cellResidue_lt (j := J) hD p.1
          omega)
        omega
      rw [Nat.div_add_mod', map_sub, map_sub, map_goodNext]
      have h1 := hp.sub_mem_of_mem hD (cellResidue_lt hD p.1) (frameDegree_eq (J := J) hD p ▸ hB p)
      have h2 : mulX (chainBound f.natDegree l) f.natDegree
          (mulY f (chainBound f.natDegree l) f.natDegree
            (b' p - Fintype.linearCombination ℂ b (B p))) ∈
          frameSpan f μ D J l b ((v + 1 : ℕ) : ℤ) := by
        have h2 := hb.mulX_mulY_mem hf (hBmem p)
        rwa [← Nat.cast_add, show cellResidue D J p.1 + 1 + J = v + 1 by omega] at h2
      have h3 : (mulX (chainBound f.natDegree l) f.natDegree ^ (v / D))
          (goodNext μ b' p - goodNext μ (fun q => Fintype.linearCombination ℂ b (B q)) p) ∈
          frameSpan f μ D J l b ((v + 1 : ℕ) : ℤ) := by
        unfold goodNext
        split
        · rename_i hnext
          refine chainSpan_anti (le_of_eq ?_)
            (map_pow_chainSpan_le (v / D) _ (Submodule.mem_map_of_mem (hBmem ⟨_, hnext⟩)))
          have : cellResidue D J (nextCell p.1) = v % D := cellResidue_nextCell hD p.1
          rw [this]
          exact_mod_cast (show v + 1 = v % D + 1 + v / D * D by
            have := Nat.mod_add_div' v D; omega)
        · simp
      have h4 := hpat p
      rw [hspan] at h4
      have key := add_mem (Submodule.sub_mem _ h4 (add_mem h1 h2)) h3
      simp only [map_sub] at key ⊢
      convert key using 1
      abel
    · rw [hp.covector_of_mem hD hn (cellResidue_lt hD p.1) (frameDegree_eq (J := J) hD p ▸ hB p)]
      split
      · rename_i h0
        rw [← hdiag p h0 (topEntry hn) (by simp only [topEntry]; omega)
          (by simp only [topEntry]; omega)]
        have := hb.top_eq_zero_of_mem (hBmem p) (q := topEntry hn)
          (by simp only [topEntry]; omega) (by rw [if_neg (by omega)]; simp only [topEntry]; omega)
        rw [Pi.sub_apply, sub_eq_zero] at this
        exact this.symm
      · exact (diagValue_eq_zero hD ‹_›).symm
  · rintro ⟨B, ⟨hBa, hBη⟩, hB⟩
    replace hB : ∀ p, B p ∈ gradePiece (frameDegree μ D J) (frameDegree μ D J p) := hB
    rw [← frameChain_change hD hB]
    refine frameChain_mem_goodChains (hb.change hf hD hB) hf hD hJ hn hμ (fun p => ?_)
      fun p h0 q h1 h2 => ?_
    · rw [frameSpan_change hD hB, ← map_goodNext, ← hBa]
      exact hp.sub_mem_of_mem hD (cellResidue_lt hD p.1) (frameDegree_eq (J := J) hD p ▸ hB p)
    · have h := hp.covector_of_mem hD hn (cellResidue_lt hD p.1)
        (frameDegree_eq (J := J) hD p ▸ hB p)
      rw [hBη, if_pos h0] at h
      rw [eq_topEntry hn h1 h2]
      exact h.symm

end SkeinStructure.PlaneCurve

end
