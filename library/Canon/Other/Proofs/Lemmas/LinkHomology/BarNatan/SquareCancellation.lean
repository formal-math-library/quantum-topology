import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleBlocks

/-!
# Cancelling a circle in a square

Four blocks that differ at two crossings, the circle at one corner of the square split off by the
edge into it and merged by the edge out of it, retract by deformation onto the opposite corner.
-/

namespace Canon

open BarNatan CategoryTheory BarNatan.UndottedCob

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b}

/-- The four local states that extend `β` at two crossings: the first bit puts `d` in, the second
`c`. -/
def squareState (β : Finset (Fin D.numCrossings)) (c d : Fin D.numCrossings) :
    Bool × Bool → Finset (Fin D.numCrossings) :=
  fun a => bif a.1 then (bif a.2 then insert d (insert c β) else insert d β)
    else (bif a.2 then insert c β else β)

variable {O : Type} [Fintype O] [LinearOrder O] {o : O ↪ Fin D.numCrossings}
  {β : Finset (Fin D.numCrossings)} {c d : Fin D.numCrossings} {k : Type*} [CommRing k]

/-- At the corner with `c` alone a circle stands, split off at `c` and merged at `d`, both at the
place `x`. -/
structure IsCircleSquare (hD : D.IsPlanar) (M₀ : LocalMatch D D o o (insert c β) β Unit)
    (M₁ : LocalMatch D D o o (insert c β) (insert d (insert c β)) Unit) (x : D.Place) : Prop where
  outer_left : ∀ i, o i ≠ c
  outer_right : ∀ i, o i ≠ d
  ne : c ≠ d
  notMem_left : c ∉ β
  notMem_right : d ∉ β
  circle_eq : M₀.circles.symm (.inr ()) = M₁.circles.symm (.inr ())
  edge_left : ∀ B (h : D.joinState o β B ⋖ D.joinState o (insert c β) B),
    (stateSaddle hD h).comp (M₀.relabel hD hD B) =
      Cobordism.splitAt _ (stateAtom hD (D.joinState o β B) x)
  edge_right : ∀ B (h : D.joinState o (insert c β) B ⋖ D.joinState o (insert d (insert c β)) B),
    stateSaddle hD h = (M₁.relabel hD hD B).comp
      (Cobordism.mergeAt _ (stateAtom hD (D.joinState o (insert d (insert c β)) B) x))

namespace IsCircleSquare

variable {hD : D.IsPlanar} {M₀ : LocalMatch D D o o (insert c β) β Unit}
  {M₁ : LocalMatch D D o o (insert c β) (insert d (insert c β)) Unit} {x : D.Place}
  (h : IsCircleSquare hD M₀ M₁ x)

include h

theorem notMem_squareState (a : Bool × Bool) (i : O) : o i ∉ squareState β c d a := by
  rcases a with ⟨_ | _, _ | _⟩ <;>
    simp [squareState, h.outer_left i, h.outer_right i, M₀.outer' i]

theorem mem_squareState (a : Bool × Bool) :
    (c ∈ squareState β c d a ↔ a.2 = true) ∧ (d ∈ squareState β c d a ↔ a.1 = true) := by
  rcases a with ⟨_ | _, _ | _⟩ <;>
    simp [squareState, h.ne, h.ne.symm, h.notMem_left, h.notMem_right]

theorem blockEntry_eq_zero_of_not_le {a a' : Bool × Bool} (ha : ¬a ≤ a') :
    blockEntry o k hD (squareState β c d a) (squareState β c d a') = 0 := by
  have key := h.mem_squareState
  refine blockEntry_eq_zero hD (h.notMem_squareState a) (h.notMem_squareState a')
    (fun e => ha ?_) fun e => ha ?_
  · exact ⟨fun h₁ => (key a').2.1 (e ▸ (key a).2.2 h₁), fun h₁ => (key a').1.1 (e ▸ (key a).1.2 h₁)⟩
  · exact ⟨fun h₁ => (key a').2.1 (e.le ((key a).2.2 h₁)),
      fun h₁ => (key a').1.1 (e.le ((key a).1.2 h₁))⟩

theorem blockEntry_corners :
    blockEntry o k hD (squareState β c d (false, false)) (squareState β c d (true, true)) = 0 := by
  have hc : c ∈ insert d (insert c β) := by simp
  refine blockEntry_eq_zero hD (h.notMem_squareState _) (h.notMem_squareState _)
    (fun e => h.notMem_left ((show β = insert d (insert c β) from e) ▸ hc)) fun e => ?_
  refine (show β ⋖ insert d (insert c β) from e).2 (c := insert c β)
    (Finset.ssubset_insert h.notMem_left) (Finset.ssubset_insert ?_)
  simp [h.ne.symm, h.notMem_right]

theorem blockEntry_comp_capBlock :
    blockEntry o k hD β (insert c β) ≫
      M₀.capBlock k hD (β.filter fun l => l < c).card = 𝟙 _ := by
  rw [M₀.blockEntry_eq_split h.outer_left h.notMem_left h.edge_left]
  exact M₀.split_comp_capBlock _ _

theorem cupBlock_comp_blockEntry :
    M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card ≫
      blockEntry o k hD (insert c β) (insert d (insert c β)) = 𝟙 _ := by
  rw [M₁.blockEntry_eq_merge h.outer_right (by simp [h.ne.symm, h.notMem_right]) h.edge_right]
  exact M₁.cupBlock_comp_merge _ _

/-- The four-tube relation at the corner with the circle. -/
theorem circle_resolution :
    M₀.capBlock k hD (β.filter fun l => l < c).card ≫ blockEntry o k hD β (insert c β) +
        blockEntry o k hD (insert c β) (insert d (insert c β)) ≫
          M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card -
        M₀.capBlock k hD (β.filter fun l => l < c).card ≫ blockEntry o k hD β (insert c β) ≫
          blockEntry o k hD (insert c β) (insert d (insert c β)) ≫
            M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card = 𝟙 _ := by
  rw [M₀.blockEntry_eq_split h.outer_left h.notMem_left h.edge_left,
    M₁.blockEntry_eq_merge h.outer_right (by simp [h.ne.symm, h.notMem_right]) h.edge_right]
  simp only [LocalMatch.capBlock, LocalMatch.cupBlock, Mat_.diagonal_comp_diagonal,
    Mat_.diagonal_add, Mat_.diagonal_sub]
  refine (congrArg Mat_.diagonal (funext fun B => ?_)).trans (Mat_.diagonal_id _)
  obtain ⟨Q, x', e₁, e₂⟩ := M₀.exists_iso_of_same_circle (k := k) M₁ h.circle_eq hD B
    (stateAtom hD (D.joinState o β B) x)
  have key := congrArg (fun F => (M₁.iso hD hD B).hom ≫ F ≫ (M₁.iso hD hD B).inv)
    (BarNatan.UndottedCob.circle_resolution (k := k)
      (stateSmoothing hD (D.joinState o (insert d (insert c β)) B)) x'
      (stateAtom hD (D.joinState o (insert d (insert c β)) B) x))
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc, Category.id_comp, Iso.hom_inv_id] at key
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, neg_one_pow_mul_self,
    one_smul, Category.assoc, e₂, reassoc_of% e₁, Iso.inv_hom_id_assoc]
  exact key

/-- The four blocks retract onto the corner opposite the circle. -/
theorem exists_retraction (V : Limits.Bicone fun a => blockStates o k hD (squareState β c d a))
    (dd : V.pt ⟶ V.pt) (ht : ∑ a, V.π a ≫ V.ι a = 𝟙 V.pt) (hdd : dd ≫ dd = 0)
    (hentry : ∀ a a', V.entry dd a a' =
      blockEntry o k hD (squareState β c d a) (squareState β c d a')) :
    ∃ T : DeformationRetraction dd
        (blockEntry o k hD (squareState β c d (true, false)) (squareState β c d (true, false))),
      T.f = V.π (true, false) - V.π (false, true) ≫
          M₀.capBlock k hD (β.filter fun l => l < c).card ≫
            blockEntry o k hD (squareState β c d (false, false))
              (squareState β c d (true, false)) ∧
      T.g = V.ι (true, false) - blockEntry o k hD (squareState β c d (true, false))
            (squareState β c d (true, true)) ≫
          M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card ≫ V.ι (false, true) ∧
      T.h = V.π (false, true) ≫ M₀.capBlock k hD (β.filter fun l => l < c).card ≫
            V.ι (false, false) +
          V.π (true, true) ≫ M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card ≫
            V.ι (false, true) := by
  let ε := M₀.capBlock k hD (β.filter fun l => l < c).card
  let η := M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card
  let T := DeformationRetraction.ofSquare V dd ht hdd
    (fun a a' ha => (hentry a a').trans (h.blockEntry_eq_zero_of_not_le ha))
    ((hentry _ _).trans h.blockEntry_corners) ε η
    (by rw [hentry, hentry]; exact M₀.capBlock_anticomm hD _)
    (by rw [hentry, hentry]; exact M₁.cupBlock_anticomm hD _)
    (by rw [hentry]; exact h.blockEntry_comp_capBlock)
    (by rw [hentry]; exact h.cupBlock_comp_blockEntry)
    (LocalMatch.cupBlock_comp_capBlock M₀ M₁ h.circle_eq hD _ _
      fun B => stateAtom hD (D.joinState o β B) x)
    (by rw [hentry, hentry]; exact h.circle_resolution)
  refine ⟨⟨T.f, T.g, T.h, T.comm_f.trans (congrArg (T.f ≫ ·) (hentry _ _)),
    (congrArg (· ≫ T.g) (hentry _ _).symm).trans T.comm_g, T.g_f, T.homotopy, T.g_h, T.h_f,
    T.h_h⟩, ?_, ?_, rfl⟩
  · show V.π (true, false) - V.π (false, true) ≫ ε ≫ V.entry dd (false, false) (true, false) = _
    rw [hentry]
  · show V.ι (true, false) -
      V.entry dd (true, false) (true, true) ≫ η ≫ V.ι (false, true) = _
    rw [hentry]

end IsCircleSquare

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {β : Finset (Fin D.numCrossings)} {c d : Fin D.numCrossings}
  {σ' : Finset (Fin D'.numCrossings)} {k : Type*} [CommRing k]

/-- A code whose cube is one such square retracts by deformation onto a code whose cube is the
corner opposite the circle. -/
theorem exists_retraction_of_square {hD : D.IsPlanar} (hD' : D'.IsPlanar)
    {M₀ : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram o o
        (insert c β) β
      Unit}
    {M₁ : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram o o
        (insert c β)
      (insert d (insert c β)) Unit}
    {x : D.Place} (h : IsCircleSquare hD M₀ M₁ x)
    (hsplit : Function.Bijective fun z : (_ : Bool × Bool) × Finset O =>
      D.joinState o (squareState β c d z.1) z.2)
    (hwhole : Function.Bijective fun z : (_ : Unit) × Finset O => D'.joinState o' σ' z.2)
    (hdeg : (β.card : ℤ) + 1 - D.numNegative = σ'.card - D'.numNegative)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
        (insert d β) σ'
      Empty) :
    ∃ T : DeformationRetraction (edgeMatrix k hD) (edgeMatrix k hD'),
      T.f = ((stateSplitting k hD hsplit).π (true, false) -
          (stateSplitting k hD hsplit).π (false, true) ≫
            M₀.capBlock k hD (β.filter fun l => l < c).card ≫
              blockEntry o k hD (squareState β c d (false, false))
                  (squareState β c d (true, false))) ≫
          (matchedBlockIso k hD hD' N hwhole).hom ∧
      T.g = (matchedBlockIso k hD hD' N hwhole).inv ≫
          ((stateSplitting k hD hsplit).ι (true, false) -
            blockEntry o k hD (squareState β c d (true, false)) (squareState β c d (true, true)) ≫
              M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card ≫
                (stateSplitting k hD hsplit).ι (false, true)) ∧
      Mat_.SupportedIn D.stateDegree D'.stateDegree 0 T.f ∧
      Mat_.SupportedIn D'.stateDegree D.stateDegree 0 T.g ∧
      Mat_.SupportedIn D.stateDegree D.stateDegree (-1) T.h := by
  let V := stateSplitting (loc := squareState β c d) k hD hsplit
  obtain ⟨T, hTf, hTg, hTh⟩ := h.exists_retraction V (edgeMatrix k hD)
    (stateSplitting_total hD hsplit) (edgeMatrix_comp_self hD)
    (stateSplitting_entry hD hsplit)
  let dY : Finset O → ℤ := fun B => D'.stateDegree (D'.joinState o' σ' B)
  let dV : Bool × Bool → Finset O → ℤ :=
    fun a B => D.stateDegree (D.joinState o (squareState β c d a) B)
  have hdegj : ∀ B, dV (true, false) B = dY B ∧ dV (false, false) B = dY B - 1 ∧
      dV (false, true) B = dY B ∧ dV (true, true) B = dY B + 1 := fun B => by
    simp only [dV, dY, stateDegree, card_joinState (h.notMem_squareState _),
      card_joinState N.outer']
    simp [squareState, h.notMem_left, h.notMem_right, h.ne.symm]
    omega
  have hπ : ∀ a, Mat_.SupportedIn D.stateDegree (dV a) 0 (V.π a) :=
    supportedIn_stateSplitting_π hD hsplit D.stateDegree
  have hι : ∀ a, Mat_.SupportedIn (dV a) D.stateDegree 0 (V.ι a) :=
    supportedIn_stateSplitting_ι hD hsplit D.stateDegree
  have hε : Mat_.SupportedIn (dV (false, true)) (dV (false, false)) (-1)
      (M₀.capBlock k hD (β.filter fun l => l < c).card) :=
    Mat_.supportedIn_diagonal _ fun B => by linarith [hdegj B]
  have hη : Mat_.SupportedIn (dV (true, true)) (dV (false, true)) (-1)
      (M₁.cupBlock k hD ((insert c β).filter fun l => l < d).card) :=
    Mat_.supportedIn_diagonal _ fun B => by linarith [hdegj B]
  have hu : Mat_.SupportedIn (dV (false, false)) (dV (true, false)) 1
      (blockEntry o k hD (squareState β c d (false, false)) (squareState β c d (true, false))) :=
    supportedIn_blockEntry hD _ _ _
  have hv : Mat_.SupportedIn (dV (true, false)) (dV (true, true)) 1
      (blockEntry o k hD (squareState β c d (true, false)) (squareState β c d (true, true))) :=
    supportedIn_blockEntry hD _ _ _
  have hdV : dV (true, false) = dY := funext fun B => (hdegj B).1
  obtain ⟨h₁, h₂, h₃⟩ := supportedIn_matchedRetraction (τ := squareState β c d (true, false))
    hD' N hwhole T
    (by
      rw [hTf, show (fun B => D'.stateDegree (D'.joinState o' σ' B)) = dV (true, false) from
        hdV.symm]
      exact (hπ _).sub ((hπ (false, true)).comp (hε.comp hu (k := 0) (by norm_num)) (add_zero 0)))
    (by
      rw [hTg, show (fun B => D'.stateDegree (D'.joinState o' σ' B)) = dV (true, false) from
        hdV.symm]
      exact (hι _).sub (hv.comp (hη.comp (hι _) (k := -1) (by norm_num)) (by norm_num)))
    (by
      rw [hTh]
      exact ((hπ _).comp (hε.comp (hι _) (k := -1) (by norm_num)) (by norm_num)).add
        ((hπ _).comp (hη.comp (hι _) (k := -1) (by norm_num)) (by norm_num)))
  refine ⟨matchedRetraction hD' N hwhole T, ?_, ?_, h₁, h₂, h₃⟩
  · exact congrArg (· ≫ (matchedBlockIso k hD hD' N hwhole).hom) hTf
  · exact congrArg ((matchedBlockIso k hD hD' N hwhole).inv ≫ ·) hTg

end VirtualTangleDiagram

end Canon
