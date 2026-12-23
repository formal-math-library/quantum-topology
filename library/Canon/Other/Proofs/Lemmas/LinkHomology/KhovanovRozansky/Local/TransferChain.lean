import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferInner
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferLift
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.InnerDifferential

/-!
# Extensions keep the equations of chain maps and of null-homotopies

Where no mark is added inside, the differentials inside commute with the lift, so an extension to
more marks outside satisfies the equations that the map it extends satisfies.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

variable {D D' : LinkDiagram} {L M : DiagramMatching D D'} (R : L.Refinement M) {n : ℕ}
  {p h : ZMod 2}

lemma cornerVariable_mark {c : Fin D.numCrossings} (hc : L.crossings c = none) (k : Fin 4) :
    M.marking.cornerVariable c k = rename R.left.mark (L.marking.cornerVariable c k) :=
  R.slotVariable_mark c _ hc

lemma first_row_of_mem_innerRows {r : Fin L.marking.numRows} (hr : r ∈ L.innerRows)
    (t : Finset (Fin D.numCrossings)) :
    M.marking.first n t (R.left.row r) = rename R.left.mark (L.marking.first n t r) ∧
      M.marking.second t (R.left.row r) = rename R.left.mark (L.marking.second t r) := by
  rw [L.mem_innerRows] at hr
  induction r using Fin.addCases with
  | left r =>
    obtain ⟨⟨c, u⟩, rfl⟩ := finProdFinEquiv.surjective r
    have hc : L.crossings c = none := Option.eq_none_iff_forall_not_mem.2 fun c' hc' =>
      hr _ (.inl ⟨c, c', u, hc', rfl, rfl⟩)
    have e : (finProdFinEquiv.symm (finProdFinEquiv (c, u))).1 = c := by simp
    refine ⟨((congrArg (M.marking.first n t) (R.left.row_castAdd _)).trans
        (Fin.append_left _ _ _)).trans (Eq.trans ?_
          (congrArg (rename R.left.mark) (Fin.append_left _ _ _).symm)),
      ((congrArg (M.marking.second t) (R.left.row_castAdd _)).trans
        (Fin.append_left _ _ _)).trans (Eq.trans ?_
          (congrArg (rename R.left.mark) (Fin.append_left _ _ _).symm))⟩
    · exact (Marking.map_crossingFirst (rename R.left.mark : L.marking.Ring →ₐ[_] _).toRingHom n
        (fun k => (R.cornerVariable_mark (by rw [e]; exact hc) k).symm) _).symm
    · exact (Marking.map_crossingSecond (rename R.left.mark : L.marking.Ring →ₐ[_] _).toRingHom
        (fun k => (R.cornerVariable_mark (by rw [e]; exact hc) k).symm) _).symm
  | right j =>
    have hj : L.arcs j = none := Option.eq_none_iff_forall_not_mem.2 fun j' hj' =>
      hr _ (.inr ⟨j, j', hj', rfl, rfl⟩)
    refine ⟨((congrArg (M.marking.first n t) (R.left.row_natAdd _)).trans
        (Fin.append_right _ _ _)).trans (Eq.trans ?_
          (congrArg (rename R.left.mark) (Fin.append_right _ _ _).symm)),
      ((congrArg (M.marking.second t) (R.left.row_natAdd _)).trans
        (Fin.append_right _ _ _)).trans (Eq.trans ?_
          (congrArg (rename R.left.mark) (Fin.append_right _ _ _).symm))⟩
    · rw [R.arcs_get_mark j hj]
      exact (map_arcPolynomial (rename R.left.mark : L.marking.Ring →ₐ[_] _).toRingHom n _ _).symm
    · rw [R.arcs_get_mark j hj, map_sub]
      rfl

lemma innerRows_map : M.innerRows = L.innerRows.map R.left.row := by
  ext x
  rw [M.mem_innerRows, Finset.mem_map]
  refine ⟨fun hx => ?_, ?_⟩
  · have hmem : x ∈ Set.range R.left.row := by
      induction x using Fin.addCases with
      | left a => exact ⟨_, R.left.row_castAdd a⟩
      | right j =>
        by_contra hxr
        obtain ⟨j', -, hj⟩ := R.exists_arc_mem j fun ⟨i, hi⟩ =>
          hxr ⟨_, (R.left.row_natAdd i).trans (by rw [hi])⟩
        exact hx _ (.inr ⟨j, j', hj, rfl, rfl⟩)
    obtain ⟨r, rfl⟩ := hmem
    exact ⟨r, L.mem_innerRows.2 fun r' hr => hx _ (R.rowsMatch_row hr), rfl⟩
  · rintro ⟨r, hr, rfl⟩ x' hx'
    rcases R.rowsMatch_cases hx' with ⟨r₁, r₁', h₁, e, -⟩ | ⟨h₁, -⟩
    · exact L.mem_innerRows.1 hr r₁' (R.left.row.injective e ▸ h₁)
    · exact h₁ ⟨r, rfl⟩

lemma innerTotal_lift (u : L.marking.Chain) :
    M.innerTotal n (R.left.lift u) = R.left.lift (L.innerTotal n u) := by
  rw [innerTotal, innerTotal, R.innerRows_map, Finset.sum_map, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r hr => funext fun t => ?_
  exact (R.left.lift_koszulTerm n r (fun t => (R.first_row_of_mem_innerRows (n := n) hr t).1)
    (fun t => (R.first_row_of_mem_innerRows (n := n) hr t).2) u t).symm

lemma innerEdge_lift (u : L.marking.Chain) :
    M.innerEdge n (R.left.lift u) = R.left.lift (L.innerEdge n u) := by
  rw [innerEdge, innerEdge, show M.innerCrossings = L.innerCrossings by
      ext c; rw [M.mem_innerCrossings, L.mem_innerCrossings, R.crossings_eq],
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c hc => funext fun t => ?_
  have key := R.left.lift_neighbourMap n c
    (R.cornerVariable_mark (L.mem_innerCrossings.1 hc)) u (fun s => symmDiff s {c}) t
  funext T
  by_cases hT : ↑T ⊆ Set.range R.left.row
  · obtain ⟨S, rfl⟩ := R.left.exists_map_row_eq hT
    have key' := congrFun key (S.map R.left.row)
    rw [R.left.lift_map] at key'
    rw [R.left.lift_map]
    simp only [LinkMarking.crossingTerm, LinearMap.pi_apply]
    by_cases ht : c ∈ t ↔ D.isPositive c = false
    · rw [if_pos ht, if_pos ht]
      exact (congrArg _ key'.symm).trans
        (map_rat_smul (rename R.left.mark : L.marking.Ring →ₐ[_] _).toRingHom.toAddMonoidHom
          _ _).symm
    · rw [if_neg ht, if_neg ht]
      exact (map_zero _).symm
  · have key' := congrFun key T
    rw [R.left.lift_apply_of_not_subset _ _ hT] at key'
    rw [R.left.lift_apply_of_not_subset _ _ hT]
    simp only [LinkMarking.crossingTerm, LinearMap.pi_apply]
    by_cases ht : c ∈ t ↔ D.isPositive c = false
    · rw [if_pos ht]
      exact (congrArg ((Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) t c : ℚ) • ·)
        key'.symm).trans (smul_zero _)
    · rw [if_neg ht]
      rfl

lemma innerTotal'_lift (w : L.marking'.Chain) :
    M.innerTotal' n (R.right.lift w) = R.right.lift (L.innerTotal' n w) :=
  R.symm.innerTotal_lift (n := n) w

lemma innerEdge'_lift (w : L.marking'.Chain) :
    M.innerEdge' n (R.right.lift w) = R.right.lift (L.innerEdge' n w) :=
  R.symm.innerEdge_lift (n := n) w

variable {R} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- An extension commutes up to sign with the factorizations if the map extended does. -/
theorem Extends.totalDifferential_comp (hg : M.IsOutsideLinear p h g)
    (hf : L.IsOutsideLinear p h f) (he : R.Extends g f)
    (hT : L.marking'.totalDifferential n ∘ₗ f =
      (-1 : ℚ) ^ p.val • f ∘ₗ L.marking.totalDifferential n) :
    M.marking'.totalDifferential n ∘ₗ g =
      (-1 : ℚ) ^ p.val • g ∘ₗ M.marking.totalDifferential n := by
  have hl := LinearMap.congr_fun (he.comp_lift hg hf)
  simp only [LinearMap.comp_apply] at hl
  have hin := hf.totalDifferential_comp_iff.1 hT
  refine hg.totalDifferential_comp_iff.2 fun v hv => ?_
  refine sub_eq_zero.1 (R.eq_of_eq_on_lift
    (a := M.innerTotal' n ∘ₗ g - (-1 : ℚ) ^ p.val • g ∘ₗ M.innerTotal n) (b := 0)
    (fun x => (M.marks x).elim 0 fun x' =>
      DistribSMul.toLinearMap ℚ M.marking'.Chain (X x' : M.marking'.Ring))
    (fun x x' hx v _ => ?_) (fun x x' hx v _ => ?_) (fun u hu => ?_) hv)
  · rw [show M.marks x = some x' from hx]
    exact (hg.inner_comm n).1.1 x x' hx v
  · rw [show M.marks x = some x' from hx]
    exact (map_zero (DistribSMul.toLinearMap ℚ M.marking'.Chain (X x' : M.marking'.Ring))).symm
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, hl, R.innerTotal_lift]
    rw [R.innerTotal'_lift, hin u hu, map_smul, sub_self]

/-- Extensions of a map and of its homotopy satisfy the equation of a chain map if they do. -/
theorem Extends.edgeDifferential_comp {K : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {K' : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} (hg : M.IsOutsideLinear p 0 g)
    (hK' : M.IsOutsideLinear (p + 1) 1 K') (hf : L.IsOutsideLinear p 0 f)
    (hK : L.IsOutsideLinear (p + 1) 1 K) (he : R.Extends g f) (heK : R.Extends K' K)
    (hE : L.marking'.edgeDifferential n ∘ₗ f - f ∘ₗ L.marking.edgeDifferential n =
      L.marking'.totalDifferential n ∘ₗ K +
        (-1 : ℚ) ^ p.val • K ∘ₗ L.marking.totalDifferential n) :
    M.marking'.edgeDifferential n ∘ₗ g - g ∘ₗ M.marking.edgeDifferential n =
      M.marking'.totalDifferential n ∘ₗ K' +
        (-1 : ℚ) ^ p.val • K' ∘ₗ M.marking.totalDifferential n := by
  have hl := LinearMap.congr_fun (he.comp_lift hg hf)
  have hlK := LinearMap.congr_fun (heK.comp_lift hK' hK)
  simp only [LinearMap.comp_apply] at hl hlK
  have hin := (hf.edgeDifferential_comp_iff hK).1 hE
  refine (hg.edgeDifferential_comp_iff hK').2 fun v hv => ?_
  have l₁ : M.IsOutsideLinear p 1 (M.innerEdge' n ∘ₗ g - g ∘ₗ M.innerEdge n) := by
    simpa using (hg.inner_comm n).2
  have l₂ : M.IsOutsideLinear p 1
      (M.innerTotal' n ∘ₗ K' + (-1 : ℚ) ^ p.val • K' ∘ₗ M.innerTotal n) := by
    have := (hK'.inner_comm n).1
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero] at this
    convert this using 1
    exact LinearMap.ext fun w => by simp [neg_one_pow_val_succ]
  refine R.eq_of_eq_on_lift (a := M.innerEdge' n ∘ₗ g - g ∘ₗ M.innerEdge n)
    (b := M.innerTotal' n ∘ₗ K' + (-1 : ℚ) ^ p.val • K' ∘ₗ M.innerTotal n)
    (fun x => (M.marks x).elim 0 fun x' =>
      DistribSMul.toLinearMap ℚ M.marking'.Chain (X x' : M.marking'.Ring))
    (fun x x' hx v _ => ?_) (fun x x' hx v _ => ?_) (fun u hu => ?_) hv
  · rw [show M.marks x = some x' from hx]
    exact l₁.1 x x' hx v
  · rw [show M.marks x = some x' from hx]
    exact l₂.1 x x' hx v
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hl, hlK, R.innerTotal_lift, R.innerEdge_lift]
    rw [R.innerEdge'_lift, R.innerTotal'_lift, ← map_sub, hin u hu, map_add, map_smul]

/-- Extensions of a map and of its homotopies satisfy the equation of a null-homotopic map if
they do. -/
theorem Extends.nullHomotopy {H K : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {H' K' : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} (hg : M.IsOutsideLinear p 0 g)
    (hH' : M.IsOutsideLinear p 1 H') (hK' : M.IsOutsideLinear (p + 1) 0 K')
    (hf : L.IsOutsideLinear p 0 f) (hH : L.IsOutsideLinear p 1 H)
    (hK : L.IsOutsideLinear (p + 1) 0 K) (he : R.Extends g f) (heH : R.Extends H' H)
    (heK : R.Extends K' K)
    (hE : f = L.marking'.edgeDifferential n ∘ₗ H + H ∘ₗ L.marking.edgeDifferential n +
      (L.marking'.totalDifferential n ∘ₗ K +
        (-1 : ℚ) ^ p.val • K ∘ₗ L.marking.totalDifferential n)) :
    g = M.marking'.edgeDifferential n ∘ₗ H' + H' ∘ₗ M.marking.edgeDifferential n +
      (M.marking'.totalDifferential n ∘ₗ K' +
        (-1 : ℚ) ^ p.val • K' ∘ₗ M.marking.totalDifferential n) := by
  have hlH := LinearMap.congr_fun (heH.comp_lift hH' hH)
  have hlK := LinearMap.congr_fun (heK.comp_lift hK' hK)
  simp only [LinearMap.comp_apply] at hlH hlK
  have hin := (hf.nullHomotopy_iff hH hK).1 hE
  refine (hg.nullHomotopy_iff hH' hK').2 fun v hv => ?_
  have l₁ : M.IsOutsideLinear p 0 (M.innerEdge' n ∘ₗ H' + H' ∘ₗ M.innerEdge n) := by
    have := (hH'.inner_comm n).2
    rw [show (1 : ZMod 2) + 1 = 0 from by decide] at this
    convert this using 1
    exact LinearMap.ext fun w => by simp [ZMod.val_one]
  have l₂ : M.IsOutsideLinear p 0
      (M.innerTotal' n ∘ₗ K' + (-1 : ℚ) ^ p.val • K' ∘ₗ M.innerTotal n) := by
    have := (hK'.inner_comm n).1
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero] at this
    convert this using 1
    exact LinearMap.ext fun w => by simp [neg_one_pow_val_succ]
  refine R.eq_of_eq_on_lift (a := g) (b := M.innerEdge' n ∘ₗ H' + H' ∘ₗ M.innerEdge n +
      (M.innerTotal' n ∘ₗ K' + (-1 : ℚ) ^ p.val • K' ∘ₗ M.innerTotal n))
    (fun x => (M.marks x).elim 0 fun x' =>
      DistribSMul.toLinearMap ℚ M.marking'.Chain (X x' : M.marking'.Ring))
    (fun x x' hx v _ => ?_) (fun x x' hx v _ => ?_) (fun u hu => ?_) hv
  · rw [show M.marks x = some x' from hx]
    exact hg.1 x x' hx v
  · rw [show M.marks x = some x' from hx]
    exact (l₁.add l₂).1 x x' hx v
  · simp only [LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, he u hu, hlH, hlK, R.innerTotal_lift, R.innerEdge_lift]
    rw [R.innerEdge'_lift, R.innerTotal'_lift, hin u hu, map_add, map_add, map_add, map_smul]

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

end
