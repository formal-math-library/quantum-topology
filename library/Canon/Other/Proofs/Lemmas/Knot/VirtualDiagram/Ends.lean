import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.BigonForm

/-!
# The ends at a move

Diagrams with the same crossings have the same faces and intersection numbers, and the two
neighbouring upper visits of a second move, with the lower ones, bound a bigon.
-/

noncomputable section

open Function

namespace Canon.PairedPoints

variable {P : Type*} {G G' : PairedPoints P} {τ : Equiv.Perm P}

namespace SameCrossings

variable (h : G.SameCrossings G')

include h

/-- Having the same crossings is symmetric. -/
lemma symm : G'.SameCrossings G :=
  ⟨h.mate_eq.symm, fun q hq => (h.over_eq q (by rwa [← h.mate_eq])).symm,
    fun q hq => (h.positive_eq q (by rwa [← h.mate_eq])).symm⟩

/-- The same crossings are turned round alike. -/
lemma flips_eq {q : P} (hq : G.mate q ≠ q) : G'.flips q = G.flips q := by
  rw [flips, flips, h.over_eq q hq, h.positive_eq q hq]

/-- Turning is the same. -/
lemma turn_eq (s : P × Bool) : G'.turn s = G.turn s := by
  by_cases hs : G.mate s.1 = s.1
  · simp [turn, h.mate_eq, hs]
  · simp [turn, h.mate_eq, hs, h.flips_eq hs]

/-- The faces are the same. -/
lemma face_eq : G'.face τ = G.face τ := Equiv.ext fun s => by simp [h.turn_eq]

/-- Flatness is the same. -/
lemma isFlat_iff {Γ : Type*} [Group Γ] {ℓ : P → Γ} : G'.IsFlat τ ℓ ↔ G.IsFlat τ ℓ := by
  simp only [IsFlat, h.face_eq]

/-- The cycles are the same. -/
lemma cycles_eq : G'.cycles τ = G.cycles τ := by
  ext c
  simp only [mem_cycles, netFlow_apply, h.mate_eq]

/-- The intersection numbers of cycles are the same. -/
lemma inter_eq {a b : P →₀ ℚ} (ha : a ∈ G.cycles τ) (hb : b ∈ G.cycles τ) :
    G'.inter τ a b = G.inter τ a b := by
  rw [inter_apply, inter_apply]
  refine finsum_congr fun q => ?_
  by_cases hq : G.mate q = q
  · rw [G.crossTerm_eq_zero τ ha hb hq,
      G'.crossTerm_eq_zero τ (h.cycles_eq.ge ha) (h.cycles_eq.ge hb) (by rw [h.mate_eq, hq])]
  · simp only [crossTerm, weight, turnFlow_apply, totalFlow_apply, h.mate_eq, h.flips_eq hq]

/-- Having the same crossings lifts to coverings. -/
lemma cover {Ω : Type*} : (G.cover Ω).SameCrossings (G'.cover Ω) :=
  ⟨funext fun x => Prod.ext (congrFun h.mate_eq x.1) rfl,
    fun x hx => h.over_eq x.1 fun e => hx (Prod.ext e rfl),
    fun x hx => h.positive_eq x.1 fun e => hx (Prod.ext e rfl)⟩

/-- Fitting is the same. -/
lemma fits_iff {Γ Ω A : Type*} [Group Γ] [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A]
    {ℓ : P → Γ} {Φ : Γ → Ω → A} {B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ} :
    G'.Fits τ ℓ Φ B ↔ G.Fits τ ℓ Φ B := by
  suffices key : ∀ {C D : PairedPoints P}, C.SameCrossings D → C.Fits τ ℓ Φ B → D.Fits τ ℓ Φ B from
    ⟨key h.symm, key h⟩
  intro C D hCD hC a ha b hb
  rw [hCD.cover.cycles_eq] at ha hb
  rw [hCD.cover.inter_eq ha hb]
  exact hC a ha b hb

/-- The rank of the form is the same. -/
lemma formRank_eq [Finite P] : G'.formRank τ = G.formRank τ := by
  refine le_antisymm ?_ ?_
  · exact formRank_le_of_inter_eq h.cycles_eq.le fun a ha b hb =>
      (h.inter_eq (h.cycles_eq.le ha) (h.cycles_eq.le hb)).symm
  · exact formRank_le_of_inter_eq h.cycles_eq.ge fun a ha b hb => h.inter_eq ha hb

/-- The complexity is the same. -/
lemma complexity_eq [Finite P] : G'.complexity τ = G.complexity τ := by
  have hp : G'.pieceSetoid τ = G.pieceSetoid τ := by
    simp only [pieceSetoid, h.mate_eq]
  rw [complexity, complexity, h.formRank_eq, numPieces, numPieces, hp]

end SameCrossings

namespace BigonData

variable [DecidableEq P] {t : P} (h : G.BigonData G' τ t)

include h

/-- A second move erases a bigon, whose sides are the edge between the upper visits and an edge
between the lower ones. -/
theorem exists_bigonFace {Γ : Type*} [Group Γ] :
    ∃ X Y m, G.IsBigonFace τ X Y ∧ G' = G.eraseBigon X Y ∧
      (m = G.mate t ∧ τ m = G.mate (τ t) ∨ m = G.mate (τ t) ∧ τ m = G.mate t) ∧
      ∀ ℓ : P → Γ, endLabel τ ℓ (G.turn X) = 1 ∧ endLabel τ ℓ (G.turn Y) = 1 ↔
        ℓ t = 1 ∧ ℓ m = 1 := by
  classical
  obtain ⟨hw, hv, hot, hou, hpos, hlow, hE⟩ := h
  have hut : τ t ≠ t := fun e => hpos (by rw [e])
  have hfu : G.flips (τ t) = G.positive t := by
    rw [flips, hou]; revert hpos; cases G.positive t <;> cases G.positive (τ t) <;> simp
  have hft : G.flips t = !G.positive t := by rw [flips, hot]; cases G.positive t <;> rfl
  have hvw : G.mate (τ t) ≠ G.mate t := fun e => hut (by simpa [G.mate_mate] using congrArg G.mate e)
  have hvt : G.mate (τ t) ≠ t := fun e => by
    have := G.over_mate (τ t) hv
    rw [e, hot, hou] at this
    exact Bool.noConfusion this
  have huw : τ t ≠ G.mate t := fun e => hvt (by rw [e, G.mate_mate])
  have herase : ∀ X Y : P × Bool, (∀ q, G.IsBigonPoint X Y q ↔
      q ∈ ({t, τ t, G.mate t, G.mate (τ t)} : Finset P)) → G' = G.eraseBigon X Y := by
    intro X Y hXY
    ext q : 2
    · rw [eraseBigon, keep_mate, hE.mate_eq q]
      by_cases hq : G.IsBigonPoint X Y q
      · rw [if_pos ((hXY q).1 hq), if_neg (not_not.2 hq)]
      · rw [if_neg (mt (hXY q).2 hq), if_pos hq]
    · rw [hE.over_eq]; rfl
    · rw [hE.positive_eq]; rfl
  -- the lower edge, with the end at which it leaves the crossing of the first upper visit
  obtain ⟨m, o, hm, he, hlab⟩ : ∃ m o,
      (m = G.mate t ∧ τ m = G.mate (τ t) ∨ m = G.mate (τ t) ∧ τ m = G.mate t) ∧
      edgeEnd τ (G.mate t, o) = (G.mate (τ t), !o) ∧
      ∀ ℓ : P → Γ, endLabel τ ℓ (G.mate t, o) = 1 ↔ ℓ m = 1 := by
    rcases hlow with e | e
    · exact ⟨_, true, Or.inl ⟨rfl, e⟩, by simp [e], fun ℓ => by simp [endLabel]⟩
    · exact ⟨_, false, Or.inr ⟨rfl, e⟩, by simp [← e],
        fun ℓ => by simp [endLabel, ← e]⟩
  have he' : edgeEnd τ (G.mate (τ t), !o) = (G.mate t, o) := by rw [← he, edgeEnd_edgeEnd]
  have hu : edgeEnd τ (τ t, false) = (t, true) := by simp
  have tu : G.turn (τ t, false) = (G.mate (τ t), G.positive t) := by
    simp [turn, hv, hfu]
  have tt : G.turn (t, true) = (G.mate t, G.positive t) := by
    simp [turn, hw, hft]
  have tw : ∀ b, G.turn (G.mate t, b) = (t, xor b (G.positive t)) := fun b => by
    simp [turn, G.mate_mate, G.flips_mate hw, hft, Ne.symm hw]
  have tv : ∀ b, G.turn (G.mate (τ t), b) = (τ t, xor b (!G.positive t)) := fun b => by
    simp [turn, G.mate_mate, G.flips_mate hv, hfu, Ne.symm hv]
  have hlabv : ∀ ℓ : P → Γ, endLabel τ ℓ (G.mate (τ t), !o) = 1 ↔ ℓ m = 1 := fun ℓ => by
    rw [← he, endLabel_edgeEnd, inv_eq_one, hlab]
  by_cases ho : G.positive t = o
  · subst ho
    refine ⟨(t, true), (G.mate (τ t), !G.positive t), m,
      ⟨hw, G.mate_ne_iff.2 hv, hvt, hvw, ?_, ?_⟩, herase _ _ fun q => ?_, hm, fun ℓ => ?_⟩
    · rw [tt, he]
    · rw [tv]; simp
    · simp only [IsBigonPoint, G.mate_mate, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rw [tt, tv, hlab]
      simp [endLabel, and_comm]
  · obtain rfl : o = !G.positive t := by revert ho; cases o <;> cases G.positive t <;> simp
    refine ⟨(G.mate t, !G.positive t), (τ t, false), m,
      ⟨G.mate_ne_iff.2 hw, hv, huw, by rwa [G.mate_mate], ?_, ?_⟩,
      herase _ _ fun q => ?_, hm, fun ℓ => ?_⟩
    · rw [tw]; simp
    · rw [tu]
      simpa using he'
    · simp only [IsBigonPoint, G.mate_mate, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rw [tw, tu]
      have := hlabv ℓ
      rw [Bool.not_not] at this
      rw [this]
      simp [endLabel]

end BigonData

end Canon.PairedPoints
