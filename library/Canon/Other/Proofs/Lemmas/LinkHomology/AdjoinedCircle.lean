import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# Tensoring with a label on one more circle, coefficient by coefficient

At a generator whose circles are those of a state and one more, tensoring with a label on that
circle takes the coefficient at the generator of that state with the same labels, if the label is
the given one.
-/

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] {D : UnorientedDiagram} {S E F : Finset (Fin D.numCrossings)}
  {σ : MarkedPoint D} {ℓ : KhovanovLabel}

theorem adjoinCircle_apply {z g' : KhovanovGenerator D} (w : KhovanovGenerator D → R)
    (hE : z.state ∩ S = E) (hF : g'.state ∩ S = F) (hsd : g'.state \ S = z.state \ S)
    (hlab : ∀ q, markedCircle q g'.state ≠ markedCircle σ g'.state →
      g'.label (markedCircle q g'.state) = z.label (markedCircle q z.state))
    (hcover : ∀ q, ∃ q', markedCircle q' g'.state ≠ markedCircle σ g'.state ∧
      markedCircle q' z.state = markedCircle q z.state) :
    adjoinCircle R D S E F σ ℓ w g' =
      if g'.label (markedCircle σ g'.state) = ℓ then w z else 0 := by
  classical
  refine (Finset.sum_eq_single z (fun g _ hg => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · show (if _ then (1 : R) else 0) * w g = 0
    rw [if_neg, zero_mul]
    rintro ⟨h₁, -, h₃, -, h₅⟩
    refine hg ?_
    have hs : g.state = z.state := eq_of_inter_sdiff h₁ h₃.symm hE hsd.symm
    obtain ⟨B, l⟩ := g
    obtain ⟨U, m⟩ := z
    obtain rfl : B = U := hs
    refine generator_ext rfl fun q => ?_
    obtain ⟨q', hq', hU⟩ := hcover q
    exact ((congrArg l hU).symm.trans (h₅ q' hq').symm).trans
      ((hlab q' hq').trans (congrArg m hU))
  · show (if _ then (1 : R) else 0) * w z = _
    by_cases hl : g'.label (markedCircle σ g'.state) = ℓ
    · rw [if_pos ⟨hE, hF, hsd, hl, hlab⟩, if_pos hl, one_mul]
    · rw [if_neg hl, if_neg fun h => hl h.2.2.2.1, zero_mul]

theorem adjoinCircle_apply_eq_zero {g' : KhovanovGenerator D} (w : KhovanovGenerator D → R)
    (h : ∀ g, g.state ∩ S = E → g'.state ∩ S = F → g'.state \ S = g.state \ S → w g = 0) :
    adjoinCircle R D S E F σ ℓ w g' = 0 :=
  Finset.sum_eq_zero fun g _ => by
    show (if _ then (1 : R) else 0) * w g = 0
    split_ifs with h'
    · rw [h g h'.1 h'.2.1 h'.2.2.1, mul_zero]
    · exact zero_mul _

end Canon.LinkHomology
