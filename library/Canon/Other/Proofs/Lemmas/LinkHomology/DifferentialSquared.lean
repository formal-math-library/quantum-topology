import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle

/-!
# The differential of the Khovanov bracket squares to zero

For a planar diagram the squares of the cube of resolutions commute and the signs make them
anticommute, for every value of the two deformation parameters.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {D : UnorientedDiagram} {R : Type*} [CommRing R] (h t : R)

/-- The two edges leaving a state towards the opposite corner of a square carry opposite signs. -/
theorem edgeSign_insert {n : ℕ} (B : Finset (Fin n)) {a b : Fin n} (hab : a < b) (hb : b ∉ B) :
    ((-1) ^ (B.filter fun c => a < c).card * (-1) ^ ((insert a B).filter fun c => b < c).card : R) =
      -((-1) ^ (B.filter fun c => b < c).card *
        (-1) ^ ((insert b B).filter fun c => a < c).card) := by
  rw [Finset.filter_insert, if_neg (not_lt.2 hab.le), Finset.filter_insert, if_pos hab,
    Finset.card_insert_of_notMem (by simp [hb]), pow_succ]
  ring

open scoped Classical in
/-- The composite of two cube edges, summed over the middle generators. -/
theorem sum_edgeCoeff_mul_edgeCoeff (hD : D.IsPlanar) (g g'' : KhovanovGenerator D)
    {a b : Fin D.numCrossings} (ha : a ∉ g.state) (hb : b ∉ insert a g.state)
    (hg : g''.state = insert b (insert a g.state)) :
    ∑ g' : KhovanovGenerator D,
        (if g'.state = insert a g.state then edgeCoeff h t a g g' * edgeCoeff h t b g' g'' else 0) =
        (saddleMatrix h t (D.circleSetoid g.state) (D.circleSetoid (insert a g.state))
            (.inl (a, 0)) (.inl (a, 2)) *
          saddleMatrix h t (D.circleSetoid (insert a g.state)) (D.circleSetoid g''.state)
            (.inl (b, 0)) (.inl (b, 2)))
          (labellingEquiv g.state g.label) (labellingEquiv g''.state g''.label) := by
  classical
  rw [← (equivSigma D).symm.sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single (insert a g.state)]
  · rw [Matrix.mul_apply, ← (labellingEquiv (insert a g.state)).sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨B, lB⟩ := g
    obtain ⟨B'', lB''⟩ := g''
    obtain rfl : B'' = insert b (insert a B) := hg
    simp only [equivSigma, Equiv.coe_fn_symm_mk, if_true]
    rw [edgeCoeff_eq_saddleMatrix h t (hD.isSaddle ha),
      edgeCoeff_eq_saddleMatrix h t (hD.isSaddle hb)]
  · intro B _ hB
    exact Finset.sum_eq_zero fun l _ => if_neg hB
  · simp

/-- The differential of the Khovanov bracket of a planar diagram squares to zero, over every
commutative ring and for all parameters `h` and `t`. -/
theorem bracketDifferential_comp_self (hD : D.IsPlanar) :
    (bracketDifferential R D h t).comp (bracketDifferential R D h t) = 0 := by
  classical
  rw [bracketDifferential, ← Matrix.mulVecLin_mul,
    show Matrix.of (fun g' g => differentialCoeff h t g g') *
      Matrix.of (fun g' g => differentialCoeff h t g g') = 0 from ?_, Matrix.mulVecLin_zero]
  ext g'' g
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, differentialCoeff,
    Finset.sum_mul, Finset.mul_sum]
  let F : Fin D.numCrossings × Fin D.numCrossings → R := fun p =>
    if p.1 ∉ g.state ∧ p.2 ∉ insert p.1 g.state ∧ g''.state = insert p.2 (insert p.1 g.state) then
      (-1) ^ (g.state.filter fun c => p.1 < c).card *
        (-1) ^ ((insert p.1 g.state).filter fun c => p.2 < c).card *
        ∑ g' : KhovanovGenerator D, (if g'.state = insert p.1 g.state then
          edgeCoeff h t p.1 g g' * edgeCoeff h t p.2 g' g'' else 0)
    else 0
  refine (?_ : _ = ∑ p, F p).trans ?_
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [F]
    split_ifs with hp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ => ?_
      by_cases hg' : g'.state = insert a g.state
      · simp [hg', hp.1, hp.2.1, hp.2.2]
        ring
      · simp [hg']
    · refine Finset.sum_eq_zero fun g' _ => ?_
      by_cases hg' : a ∉ g.state ∧ g'.state = insert a g.state
      · rw [hg'.2]
        simp only [hg']
        rw [if_neg fun h' => hp ⟨hg'.1, h'⟩, zero_mul]
      · simp [hg']
  have hanti : ∀ a b, a < b → F (a, b) + F (b, a) = 0 := by
    intro a b hab
    simp only [F]
    have hiff : (b ∉ g.state ∧ a ∉ insert b g.state ∧ g''.state = insert a (insert b g.state)) ↔
        (a ∉ g.state ∧ b ∉ insert a g.state ∧ g''.state = insert b (insert a g.state)) := by
      simp only [Finset.mem_insert, not_or, Finset.insert_comm a b]
      tauto
    by_cases hp : a ∉ g.state ∧ b ∉ insert a g.state ∧ g''.state = insert b (insert a g.state)
    · obtain ⟨hb', ha', hg'⟩ := hiff.2 hp
      rw [if_pos hp, if_pos (hiff.2 hp),
        sum_edgeCoeff_mul_edgeCoeff h t hD g g'' hp.1 hp.2.1 hp.2.2,
        sum_edgeCoeff_mul_edgeCoeff h t hD g g'' hb' ha' hg', edgeSign_insert g.state hab hb']
      have hsq := saddleMatrix_square h t (hD.isSaddle hp.1) (hp.2.2 ▸ hD.isSaddle hp.2.1)
        (hD.isSaddle hb') (hg' ▸ hD.isSaddle ha')
      have key : ∀ u v v' : R, v = v' → -u * v + u * v' = 0 := by rintro u v _ rfl; ring
      refine key _ _ _ ?_
      convert congrFun (congrFun hsq (labellingEquiv g.state g.label))
        (labellingEquiv g''.state g''.label)
    · rw [if_neg hp, if_neg (hiff.not.2 hp), add_zero]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp heq => hp ?_)
    (fun p _ => Finset.mem_univ _) (fun p _ => Prod.swap_swap p)
  · obtain ⟨a, b⟩ := p
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact hanti a b hab
    · simp [F]
    · rw [add_comm]; exact hanti b a hab
  · obtain ⟨a, b⟩ := p
    obtain rfl : b = a := congrArg Prod.fst heq
    simp [F]

end Canon.LinkHomology
