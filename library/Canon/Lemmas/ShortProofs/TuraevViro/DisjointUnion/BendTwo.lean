/-
Bending the incoming side of a cobordism with corners to the outgoing one.
-/
import Canon.Bordism.Bend
import Canon.Bordism.TwoSum

/-!
# Bending a cobordism with corners

A cobordism with corners between surfaces from `M` to `N` is, with the side over `M` read as
outgoing, one between the bent surfaces from the empty manifold to `N ⊔ M̄`: the manifold, its
orientation and the collars of the faces stay, and the two side collars are one.

## Main definitions

* `ShortProofs.TuraevViro.bendTwo W`: the bent cobordism.

## Main results

* `ShortProofs.TuraevViro.outCollar_bendTwo_inl`, `outCollar_bendTwo_inr`: its side.
* `ShortProofs.TuraevViro.equiv_bendTwo`: equivalent cobordisms bend to equivalent ones.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open BordismB Function

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The collar of the outgoing side of a bent cobordism: the collar over `N` and the one over
`M`. -/
def bendSide (W : TwoBordism S T) :
    EuclideanHalfSpace 1 × (cylinder (N.sum M.reverse)).carrier → W.carrier :=
  Manifold.elimCollar W.outCollar W.inCollar ∘ Prod.map id (cylinderSumDiffeomorph N M.reverse)

/-- The cobordism `W` from `S` to `T` as one from `S.bendIn` to `T.bendIn`: the same manifold
with the two sides made one outgoing side. -/
def bendTwo (W : TwoBordism S T) : TwoBordism S.bendIn T.bendIn where
  carrier := W.carrier
  orientation := W.orientation
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar
  inCollar := fun p => (IsEmpty.false (α := (ClosedOrientedManifold.empty m).carrier)
    ((cylinderDiffeomorph _ p.2).2)).elim
  outCollar := bendSide W
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  preserves_sourceCollar := W.preserves_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  reverses_targetCollar := W.reverses_targetCollar
  isLocalDiffeomorph_inCollar := fun p => isEmptyElim ((cylinderDiffeomorph _ p.2).2)
  injective_inCollar := fun p => isEmptyElim ((cylinderDiffeomorph _ p.2).2)
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_collar_comp (cylinderSumDiffeomorph N M.reverse)
      (Manifold.isLocalDiffeomorph_elimCollar (M' := (cylinder M.reverse).carrier)
        W.isLocalDiffeomorph_outCollar W.isLocalDiffeomorph_inCollar)
  injective_outCollar :=
    injective_collar_comp (cylinderSumDiffeomorph N M.reverse).toEquiv
      (Manifold.injective_elimCollar W.injective_outCollar W.injective_inCollar
        W.disjoint_range_inCollar_outCollar.symm)
  disjoint_range_sourceCollar_targetCollar := W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, -⟩
    exact isEmptyElim ((cylinderDiffeomorph _ p.2).2)
  exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x _ _ => isEmptyElim x⟩
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := W.exists_sourceCollar_inCollar
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    rcases y with y | y
    · exact h s t y (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _))
    · exact h' s t y (lt_of_lt_of_le hs (min_le_right _ _)) (lt_of_lt_of_le ht (min_le_right _ _))
  exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x _ _ => isEmptyElim x⟩
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := W.exists_targetCollar_inCollar
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    rcases y with y | y
    · exact h s t y (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _))
    · exact h' s t y (lt_of_lt_of_le hs (min_le_right _ _)) (lt_of_lt_of_le ht (min_le_right _ _))
  boundary_eq := by
    have ho : bendSide W '' {p | p.1.1 0 = 0} =
        W.outCollar '' {p | p.1.1 0 = 0} ∪ W.inCollar '' {p | p.1.1 0 = 0} :=
      (image_collar_comp (c := Manifold.elimCollar W.outCollar W.inCollar)
        (cylinderSumDiffeomorph N M.reverse).toEquiv).trans
        (Manifold.image_elimCollar W.outCollar W.inCollar {t | t.1 0 = 0})
    rw [W.boundary_eq, ho]
    refine congrArg (fun s : Set W.carrier => (W.sourceCollar '' {p | p.1.1 0 = 0} ∪
      W.targetCollar '' {p | p.1.1 0 = 0}) ∪ s) ?_
    rw [Set.union_comm]
    refine (Set.empty_union _).symm.trans (congrArg (fun s => s ∪ _) ?_)
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨p, -⟩
    exact isEmptyElim ((cylinderDiffeomorph _ p.2).2)

/-- The outgoing side of the bent cobordism over `N`. -/
theorem outCollar_bendTwo_inl (W : TwoBordism S T) (t : EuclideanHalfSpace 1)
    (u : Set.Icc (0 : ℝ) 1) (y : N.carrier) :
    (bendTwo W).outCollar (t, (cylinderDiffeomorph (N.sum M.reverse)).symm (u, Sum.inl y)) =
      W.outCollar (t, (cylinderDiffeomorph N).symm (u, y)) :=
  rfl

/-- The outgoing side of the bent cobordism over `M`. -/
theorem outCollar_bendTwo_inr (W : TwoBordism S T) (t : EuclideanHalfSpace 1)
    (u : Set.Icc (0 : ℝ) 1) (y : M.carrier) :
    (bendTwo W).outCollar (t, (cylinderDiffeomorph (N.sum M.reverse)).symm (u, Sum.inr y)) =
      W.inCollar (t, (cylinderDiffeomorph M).symm (u, y)) :=
  rfl

/-- Equivalent cobordisms bend to equivalent cobordisms. -/
theorem equiv_bendTwo {W W' : TwoBordism S T} (h : W.Equiv W') :
    (bendTwo W).Equiv (bendTwo W') := by
  obtain ⟨ψ, hψ, ε, hε, hs, ht, hi, ho⟩ := h
  refine ⟨ψ, hψ, ε, hε, hs, ht, fun p => isEmptyElim ((cylinderDiffeomorph _ p.2).2), ?_⟩
  rintro ⟨t, y⟩ hy
  show ψ (Manifold.elimCollar W.outCollar W.inCollar (t, cylinderSumDiffeomorph N M.reverse y)) =
    Manifold.elimCollar W'.outCollar W'.inCollar (t, cylinderSumDiffeomorph N M.reverse y)
  generalize cylinderSumDiffeomorph N M.reverse y = z
  rcases z with z | z
  exacts [ho (t, z) hy, hi (t, z) hy]

end ShortProofs.TuraevViro
