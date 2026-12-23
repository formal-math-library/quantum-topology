import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Refinement

/-!
# Operators inside commute with adding marks outside

A row whose entries have no added mark, and the changes of resolution at a crossing next to which
no mark is added, commute with the lift of chains to a marking with more marks.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.LinkMarking.Refinement

variable {D : LinkDiagram} {μ ν : LinkMarking D} (R : μ.Refinement ν) (n : ℕ)

/-- The sum of the entries of a row commutes with the lift. -/
lemma lift_koszulTerm (r : Fin μ.numRows)
    (h₁ : ∀ t, ν.first n t (R.row r) = rename R.mark (μ.first n t r))
    (h₂ : ∀ t, ν.second t (R.row r) = rename R.mark (μ.second t r)) (u : μ.Chain)
    (t : Finset (Fin D.numCrossings)) :
    R.lift (fun t => koszulTerm (μ.first n t) (μ.second t) r (u t)) t =
      koszulTerm (ν.first n t) (ν.second t) (R.row r) (R.lift u t) := by
  funext T
  by_cases hT : ↑T ⊆ Set.range R.row
  · obtain ⟨S, rfl⟩ := R.exists_map_row_eq hT
    rw [R.lift_map]
    show rename R.mark (koszulSign S r * (if r ∈ S then _ else _) * _) =
      koszulSign (S.map R.row) (R.row r) * (if R.row r ∈ S.map R.row then _ else _) *
        R.lift u t (symmDiff (S.map R.row) {R.row r})
    rw [R.koszulSign_map_row, ← R.map_symmDiff_row, R.lift_map, map_mul, map_mul]
    erw [h₁ t, h₂ t]
    by_cases h : r ∈ S <;> simp [h, koszulSign, map_pow]
  · rw [R.lift_apply_of_not_subset _ _ hT]
    show _ = _ * _ * R.lift u t (symmDiff T {R.row r})
    rw [R.lift_apply_of_not_subset, mul_zero]
    refine fun h' => hT fun x hx => ?_
    by_cases hx' : x = R.row r
    · exact ⟨r, hx'.symm⟩
    · exact h' (Finset.mem_coe.2 (Finset.mem_symmDiff.2 (Or.inl ⟨hx, by simpa using hx'⟩)))

/-- The change of a crossing next to which no mark is added commutes with the lift. -/
lemma lift_neighbourMap (c : Fin D.numCrossings)
    (hc : ∀ k, ν.cornerVariable c k = rename R.mark (μ.cornerVariable c k)) (u : μ.Chain)
    (e : Finset (Fin D.numCrossings) → Finset (Fin D.numCrossings))
    (t : Finset (Fin D.numCrossings)) :
    R.lift (fun t => μ.neighbourMap n t c (u (e t))) t =
      ν.neighbourMap n t c (R.lift u (e t)) := by
  classical
  let U := if c ∈ t then
      chiZero n (ν.cornerVariable c 0) (ν.cornerVariable c 1) (ν.cornerVariable c 2)
        (ν.cornerVariable c 3)
    else chiOne n (ν.cornerVariable c 0) (ν.cornerVariable c 1) (ν.cornerVariable c 2)
        (ν.cornerVariable c 3)
  have hU : ∀ q, U q = ((if c ∈ t then
      chiZero n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)
    else chiOne n (μ.cornerVariable c 0) (μ.cornerVariable c 1) (μ.cornerVariable c 2)
        (μ.cornerVariable c 3)) q).map (rename R.mark : μ.Ring →ₐ[_] _).toRingHom := fun q => by
    simp only [U]
    by_cases h' : c ∈ t
    all_goals
      ext i j : 1
      simp only [Matrix.map_apply]
      first | erw [if_pos h', if_pos h'] | erw [if_neg h', if_neg h']
      fin_cases q <;> fin_cases i <;> fin_cases j <;>
        simp [chiZero, chiOne, map_crossCoeff, hc]
  funext T
  by_cases hT : ↑T ⊆ Set.range R.row
  · obtain ⟨S, rfl⟩ := R.exists_map_row_eq hT
    rw [R.lift_map]
    refine Eq.trans ?_ ((PairMap.map_map_embedding (rename R.mark : μ.Ring →ₐ[_] _).toRingHom
      (Function.Embedding.refl _) (fun _ _ => rfl) c hU (u (e t)) S).trans ?_)
    · exact congrArg (fun X => rename R.mark (μ.neighbourMap n t c (u (e t)) X))
        Finset.map_refl.symm
    · refine Eq.trans ?_ (PairMap.map_map_embedding (RingHom.id ν.Ring) R.row
        (fun d q => R.row_castAdd _) c (U := U) (U' := U) (fun q => by simp [Matrix.map_id])
        (R.lift u (e t)) S).symm
      refine congrArg (fun w => PairMap.map c U w S) (funext fun T => ?_)
      simp only [Finset.map_refl, RingHom.id_apply]
      exact (R.lift_map u (e t) T).symm
  · rw [R.lift_apply_of_not_subset _ _ hT]
    show _ = PairMap.map c U (R.lift u (e t)) T
    erw [PairMap.map_apply]
    refine (Finset.sum_eq_zero fun T' _ => ?_).symm
    refine (congrArg _ (R.lift_apply_of_not_subset _ _ ?_)).trans (mul_zero _)
    refine fun h' => hT fun x hx => ?_
    by_cases hx' : ∃ q, PairMap.row c q = x
    · obtain ⟨q, rfl⟩ := hx'
      exact ⟨_, R.row_castAdd _⟩
    · refine h' (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, ?_⟩)))
      refine fun hm => hx' ?_
      obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hm
      exact ⟨q, hq⟩

end Canon.LinkHomology.KhovanovRozansky.LinkMarking.Refinement

end
