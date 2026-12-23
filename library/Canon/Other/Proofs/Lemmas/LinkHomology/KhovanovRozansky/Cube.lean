import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ChainMap

/-!
# The cube is a complex of factorizations

The cube differential commutes with the differentials of the factorizations and squares to zero,
so it induces the differential of the complex of the spaces `H(Γ)`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D : LinkDiagram} {n : ℕ}

/-- The condition that an edge at `c` ends at the resolution `s`. -/
abbrev EndsAt (s : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) : Prop :=
  c ∈ s ↔ D.isPositive c = false

lemma linkCubeDifferential_apply (f : CubeChain D) (s : Finset (Fin D.numCrossings)) :
    linkCubeDifferential n D f s = ∑ c, if EndsAt s c then
      ((-1 : ℚ) ^ (s.filter fun b => c < b).card) • edgeMap n D c (f (symmDiff s {c})) else 0 := by
  simp only [linkCubeDifferential, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  split <;> simp

theorem factorizationDifferential_linkCubeDifferential (f : CubeChain D) :
    factorizationDifferential n D (linkCubeDifferential n D f) =
      linkCubeDifferential n D (factorizationDifferential n D f) := by
  funext s
  rw [factorizationDifferential, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    linkCubeDifferential_apply, linkCubeDifferential_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split
  · next h =>
    rw [map_smul, edgeMap_resolutionDifferential c s h]
    rfl
  · exact map_zero _

lemma card_filter_symmDiff (s : Finset (Fin D.numCrossings)) {b c : Fin D.numCrossings}
    (h : b < c) : ((-1 : ℚ)) ^ ((symmDiff s {c}).filter fun a => b < a).card =
      -((-1 : ℚ)) ^ (s.filter fun a => b < a).card := by
  by_cases hc : c ∈ s
  · have : s.filter (b < ·) = insert c ((symmDiff s {c}).filter (b < ·)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases ha : a = c <;> simp [ha, hc, h]
    rw [this, Finset.card_insert_of_notMem (by simp [Finset.mem_symmDiff, hc]), pow_succ]
    ring
  · have : (symmDiff s {c}).filter (b < ·) = insert c (s.filter (b < ·)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases ha : a = c <;> simp [ha, hc, h]
    rw [this, Finset.card_insert_of_notMem (by simp [hc]), pow_succ]
    ring

lemma filter_symmDiff_of_not_lt (s : Finset (Fin D.numCrossings)) {b c : Fin D.numCrossings}
    (h : ¬ c < b) : (symmDiff s {b}).filter (fun a => c < a) = s.filter (c < ·) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases ha : a = b <;> simp [ha, h]

theorem linkCubeDifferential_sq (f : CubeChain D) :
    linkCubeDifferential n D (linkCubeDifferential n D f) = 0 := by
  funext s
  set T : Fin D.numCrossings × Fin D.numCrossings → ResolutionChain D := fun p =>
    if EndsAt s p.1 ∧ EndsAt (symmDiff s {p.1}) p.2 then
      (((-1 : ℚ) ^ (s.filter fun a => p.1 < a).card) *
        (-1) ^ ((symmDiff s {p.1}).filter fun a => p.2 < a).card) •
        edgeMap n D p.1 (edgeMap n D p.2 (f (symmDiff (symmDiff s {p.1}) {p.2})))
    else 0 with hT
  have hsum : linkCubeDifferential n D (linkCubeDifferential n D f) s = ∑ p, T p := by
    rw [linkCubeDifferential_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [linkCubeDifferential_apply]
    by_cases h : EndsAt s c
    · rw [if_pos h, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : EndsAt (symmDiff s {c}) b
      · rw [if_pos hb, hT]
        dsimp only
        rw [if_pos ⟨h, hb⟩, map_smul, smul_smul]
      · rw [if_neg hb, hT]
        dsimp only
        rw [if_neg fun h' => hb h'.2, map_zero, smul_zero]
    · rw [if_neg h, Finset.sum_eq_zero]
      exact fun b _ => if_neg fun h' => h h'.1
  have hne : ∀ c, ¬ (EndsAt s c ∧ EndsAt (symmDiff s {c}) c) := fun c ⟨h, h'⟩ => by
    by_cases hc : c ∈ s
    · exact (show c ∉ symmDiff s {c} by simp [Finset.mem_symmDiff, hc]) (h'.2 (h.1 hc))
    · exact hc (h.2 (h'.1 (by simp [Finset.mem_symmDiff, hc])))
  have hends : ∀ c b, b ≠ c → (EndsAt (symmDiff s {c}) b ↔ EndsAt s b) := fun c b hbc => by
    simp [EndsAt, Finset.mem_symmDiff, hbc]
  rw [hsum, Pi.zero_apply]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun ⟨c, b⟩ _ => ?_)
    (fun ⟨c, b⟩ _ hp e => ?_) (fun p _ => Finset.mem_univ _) fun p _ => rfl
  · by_cases hcb : b = c
    · simp [hT, hcb, if_neg (hne c)]
    by_cases h : EndsAt s c ∧ EndsAt s b
    · simp only [hT, hends c b hcb, hends b c (Ne.symm hcb)]
      rw [if_pos h, if_pos h.symm]
      have hcomm : ∀ g, edgeMap n D b (edgeMap n D c g) = edgeMap n D c (edgeMap n D b g) :=
        fun g => crossingMap_comm hcb _ _ g
      rw [hcomm, symmDiff_right_comm s {b} {c}, ← add_smul]
      rcases lt_or_gt_of_ne hcb with hlt | hlt
      · rw [card_filter_symmDiff s hlt, filter_symmDiff_of_not_lt s (asymm hlt)]
        convert zero_smul ℚ _
        ring
      · rw [card_filter_symmDiff s hlt, filter_symmDiff_of_not_lt s (asymm hlt)]
        convert zero_smul ℚ _
        ring
    · have h' : ¬ (EndsAt s b ∧ EndsAt s c) := fun h' => h h'.symm
      simp only [hT, hends c b hcb, hends b c (Ne.symm hcb), if_neg h, if_neg h', add_zero]
  · have hcb : c = b := (congrArg Prod.fst e).symm
    exact hp (if_neg (hcb ▸ hne c))

end Canon.LinkHomology.KhovanovRozansky
