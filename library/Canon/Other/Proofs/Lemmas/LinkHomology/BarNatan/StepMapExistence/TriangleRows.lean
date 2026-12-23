import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleInvariance

/-!
# The inclusion of the middle state of a triangle

After cancelling the square the middle state is included by itself and by the saddle into the
state with a small circle followed by the birth of that circle. A place on the small circle lies
in both ends of the saddle on the path of a place off it.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.IsTriangleMove

open BarNatan CategoryTheory Triangle

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool} {k : Type*} [CommRing k]
  (hm : IsTriangleMove ε o o' v base v' base' F ρ)

include hm

/-- The inclusion of the middle state: itself, and the saddle with a disc on the small circle. -/
theorem squareInclusion_comp_eq (hD : D.IsPlanar) (h2 : (base 2 : ℕ) % 2 = 0)
    {N : Mat_ (UndottedCob k b)}
    (ι : (layerStates o k hD (triangleState v base false)).pt ⟶ N) :
    hm.squareInclusion hD k ≫ ι =
      Mat_.diagonal
          (fun B => 𝟙 (⟨stateSmoothing hD
            (D.joinState o (triangleState v base false (true, false)) B)⟩ : UndottedCob k b)) ≫
          (layerStates o k hD (triangleState v base false)).ι (true, false) ≫ ι +
        Mat_.diagonal (fun B => localSaddle k hD (hm.not_mem _ _) (hm.covBys_even h2).2.1.1 B ≫
            UndottedCob.cup k _ ≫
              ((hm.isCuts.1.localMatch (hm.not_mem _ _) (hm.not_mem _ _)).iso hD hD B).inv) ≫
          (layerStates o k hD (triangleState v base false)).ι (false, true) ≫ ι := by
  obtain ⟨-, ⟨c₂, d₂⟩, -, eM, eC⟩ := hm.covBys_even h2
  have hone : Odd ((({v 0} : Finset _).filter fun l => l < v 1).card +
      (({v 1} : Finset _).filter fun l => l < v 0).card) := by
    have hne : (v 0 : ℕ) ≠ v 1 := fun e => by simpa using v.injective (Fin.ext e)
    simp only [Nat.odd_iff, Finset.filter_singleton, Fin.lt_def]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
  rw [squareInclusion, Preadditive.sub_comp,
    blockEntry_covBy hD (hm.not_mem _ _) (hm.not_mem _ _) c₂ d₂, LocalMatch.cupBlock,
    ← Category.assoc, Mat_.diagonal_comp_diagonal, Category.assoc, sub_eq_add_neg,
    ← Preadditive.neg_comp]
  refine congrArg₂ (· + ·) ?_ (congrArg (fun G => G ≫ _ ≫ ι) ?_)
  · rw [show Mat_.diagonal (fun B => 𝟙 (⟨stateSmoothing hD
        (D.joinState o (triangleState v base false (true, false)) B)⟩ : UndottedCob k b)) = 𝟙 _
      from Mat_.diagonal_id _]
    exact (Category.id_comp _).symm
  · refine (neg_eq_iff_add_eq_zero.2 ((Mat_.diagonal_add _ _).trans
      ((congrArg Mat_.diagonal (funext fun B => ?_)).trans Mat_.diagonal_zero)))
    simp only [eM, eC, Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add]
    have hodd : Odd (B.card + (({v 1} : Finset _).filter fun l => l < v 0).card +
        (B.card + (({v 0} : Finset _).filter fun l => l < v 1).card)) := by
      rw [Nat.odd_iff] at hone ⊢
      omega
    rw [Odd.neg_one_pow hodd, neg_one_smul]
    exact neg_add_cancel _

omit hm [Fintype O] [LinearOrder O] in
theorem readsState_small : ReadsState v base (triangleState v base false (false, true))
    fun _ => false := by
  have h := readsState_triangleState (v := v) (base := base) false (false, true)
  rwa [show corners false (false, true) = fun _ => false by decide] at h

omit [LinearOrder O] in
/-- The first two slots on the triangle after the first lie on the small circle with it. -/
theorem small_corner :
    D.localSetoid o (triangleState v base false (false, true)) (cornerPlace ε v base (0, 0))
        (cornerPlace ε v base (0, 1)) ∧
      D.localSetoid o (triangleState v base false (false, true)) (cornerPlace ε v base (0, 0))
        (cornerPlace ε v base (1, 0)) := by
  have h₁ : D.localSetoid o (triangleState v base false (false, true))
      (cornerPlace ε v base (0, 0)) (cornerPlace ε v base (0, 1)) :=
    .rel _ _ (Or.inr (hm.slide.frame.localPartner_cornerPlace readsState_small (0, 0)))
  exact ⟨h₁, .trans _ _ _ h₁
    (.rel _ _ (Or.inl (hm.slide.frame.edge_side (0, 1) (by simp [IsOut]))))⟩

omit [LinearOrder O] in
/-- A place on the small circle is on the paths of a place off it in the middle state and in a
state cut by that circle, if in the model each inner slot leads to one outer slot in both. -/
theorem exists_off_small_of {q : Bool × Bool}
    (hc : IsCut o (triangleState v base false (false, true)) (triangleState v base false q)
      (cornerPlace ε v base (0, 0)) (toExit ε v base (corners false q)))
    (key : ∀ s : Slot, ¬IsOut s → ∃ r : Slot, IsOut r ∧
      Joined (corners false (true, false)) (exit (corners false (true, false)) s) r ∧
      Joined (corners false q) (exit (corners false q) s) r)
    (x : D.Place) :
    ∃ x', ¬D.localSetoid o (triangleState v base false (false, true))
        (cornerPlace ε v base (0, 0)) x' ∧
      D.localSetoid o (triangleState v base false (true, false)) x x' ∧
      D.localSetoid o (triangleState v base false q) x x' := by
  by_cases hx : D.localSetoid o (triangleState v base false (false, true))
      (cornerPlace ε v base (0, 0)) x
  swap
  · exact ⟨x, hx, .refl _, .refl _⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, ¬IsOut s ∧ cornerPlace ε v base s = x := by
    have hne := hc.not_rel x
    by_cases hx' : ∃ s, cornerPlace ε v base s = x
    · obtain ⟨s, rfl⟩ := hx'
      refine ⟨s, fun hs => hne ?_, rfl⟩
      rwa [toExit_cornerPlace, exit_of_isOut _ hs]
    · exact absurd hx (by rwa [toExit_of_forall_ne _ (not_exists.1 hx')] at hne)
  obtain ⟨r, hr, h₁, h₂⟩ := key s hs
  refine ⟨cornerPlace ε v base r, ?_, ?_, ?_⟩
  · have hne := hc.not_rel (cornerPlace ε v base r)
    rwa [toExit_cornerPlace, exit_of_isOut _ hr] at hne
  all_goals
    have hf := hm.slide.frame
  exacts [.trans _ _ _ (hf.local_exit (readsState_triangleState _ _) s)
      (hf.local_of_joined (readsState_triangleState _ _) h₁),
    .trans _ _ _ (hf.local_exit (readsState_triangleState _ _) s)
      (hf.local_of_joined (readsState_triangleState _ _) h₂)]

/-- A place on the small circle is on the paths of a place off it in both ends of the saddle. -/
theorem exists_off_small (x : D.Place) :
    ∃ x', ¬D.localSetoid o (triangleState v base false (false, true))
        (cornerPlace ε v base (0, 0)) x' ∧
      D.localSetoid o (triangleState v base false (true, false)) x x' ∧
      D.localSetoid o (triangleState v base false (true, true)) x x' :=
  hm.exists_off_small_of hm.isCuts.1 (by decide) x

end Canon.UnorientedVirtualTangleDiagram.IsTriangleMove
