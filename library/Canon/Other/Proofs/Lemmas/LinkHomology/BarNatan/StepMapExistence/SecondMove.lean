import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosedMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BigonChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BigonInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CutMatch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.HomogeneousMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.BlockEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.CapSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.Matrices
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SaddleDisc
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.ReidemeisterTwo

/-!
# The formal maps of a second Reidemeister move exist

The bracket of a diagram with a bigon retracts onto the block in which the strands pass straight
through, and the identifying points make that block the bracket of the diagram without the bigon.
The inclusion so obtained has the entries of Bar-Natan's map, and the retraction splits it.
-/

noncomputable section

namespace Canon.LinkHomology.ReidemeisterTwoData

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory Sum

variable (k : Type*) [CommRing k] {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')
  (hD : (ofLinkDiagram D).IsPlanar) (hD' : (ofLinkDiagram D').IsPlanar)

/-- The two block maps out of the bracket with the bigon have the entries of the retraction. -/
private theorem blocks_eq_retractEntry
    {o : Fin (ofLinkDiagram D).numCrossings ↪ Fin (ofLinkDiagram D').numCrossings}
    {γ : Bool × Bool → Finset (Fin (ofLinkDiagram D').numCrossings)}
    (hb : Function.Bijective fun x : (_ : Bool × Bool) × Finset
        (Fin (ofLinkDiagram D).numCrossings) =>
      (ofLinkDiagram D').toUnorientedVirtualTangleDiagram.joinState o (γ x.1) x.2)
    (hγ : (o : _ → _) = M.old ∧ γ = squareState ∅ M.crossingA M.crossingB)
    (hwhole : ∀ B, blockSign (Function.Embedding.refl (Fin (ofLinkDiagram D).numCrossings))
      (∅ : Finset (Fin D.numCrossings)) B = 0)
    (hsign : ∀ a B, blockSign o (γ a) B = 0)
    (F : FollowsBlock M.identify (Function.Embedding.refl _) o ∅ (γ (true, false)))
    {φ₀ : (ofLinkDiagram D').Place → (ofLinkDiagram D').Place}
    (h₀ : IsCut o (γ (false, true)) (γ (false, false)) (inl (M.crossingA, M.s)) φ₀)
    (hσ : ∀ i, o i ∉ γ (false, true)) (hτ : ∀ i, o i ∉ γ (false, false))
    (hcov₀ : ∀ B, extendedState o (γ (false, false)) B ⋖ extendedState o (γ (true, false)) B)
    (B' : Finset (Fin D'.numCrossings)) (B : Finset (Fin (ofLinkDiagram D).numCrossings)) :
    let V := stateSplitting (loc := γ) k hD' hb
    let W := wholeBlockIso k hD
      (bijective_joinState_refl (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
    (V.π (true, false) ≫ Mat_.diagonal (fun B => (F.iso k hD hD' B).inv) ≫ W.hom -
      V.π (false, true) ≫ Mat_.diagonal
          (fun B => ((h₀.localMatch hσ hτ).iso (k := k) hD' hD' B).hom ≫
          UndottedCob.cap k _ ≫ UndottedCob.ofCobordism (stateSaddle hD' (hcov₀ B))
            (isUndotted_stateSaddle hD' (hcov₀ B)) ≫ (F.iso k hD hD' B).inv) ≫ W.hom)
      B' (extendedState (D := D) (Function.Embedding.refl _) ∅ B) =
      M.retractEntry k hD hD' B' (extendedState (D := D) (Function.Embedding.refl _) ∅ B) := by
  classical
  intro V W
  let S₀ := extendedState (D := D) (Function.Embedding.refl (Fin (ofLinkDiagram D).numCrossings)) ∅
  let S := fun a => extendedState (D := D') o (γ a)
  let M₀ := h₀.localMatch hσ hτ
  let h₁ := bijective_joinState_refl (ofLinkDiagram D).toUnorientedVirtualTangleDiagram
  let f₁ := fun B => (F.iso k hD hD' B).inv
  let f₂ := fun B => (M₀.iso (k := k) hD' hD' B).hom ≫ UndottedCob.cap k _ ≫
    UndottedCob.ofCobordism (stateSaddle hD' (hcov₀ B)) (isUndotted_stateSaddle hD' (hcov₀ B)) ≫
      (F.iso k hD hD' B).inv
  have e₁ : (V.π (true, false) ≫ Mat_.diagonal f₁ ≫ W.hom) (S (true, false) B) (S₀ B) = f₁ B :=
    π_comp_diagonal_comp_ι_apply (loc := γ) (a := (true, false)) (loc₀ := fun _ => ∅) hb h₁ f₁ B
      (hsign _ B) (hwhole B)
  have e₂ : (V.π (false, true) ≫ Mat_.diagonal f₂ ≫ W.hom) (S (false, true) B) (S₀ B) = f₂ B :=
    π_comp_diagonal_comp_ι_apply (loc := γ) (a := (false, true)) (loc₀ := fun _ => ∅) hb h₁ f₂ B
      (hsign _ B) (hwhole B)
  have z₁ : ∀ X, X ≠ S (true, false) B →
      (V.π (true, false) ≫ Mat_.diagonal f₁ ≫ W.hom) X (S₀ B) = 0 := fun X hX =>
    π_comp_diagonal_comp_ι_apply_of_ne (loc := γ) (a := (true, false)) (loc₀ := fun _ => ∅)
      hb h₁ f₁ B hX
  have z₂ : ∀ X, X ≠ S (false, true) B →
      (V.π (false, true) ≫ Mat_.diagonal f₂ ≫ W.hom) X (S₀ B) = 0 := fun X hX =>
    π_comp_diagonal_comp_ι_apply_of_ne (loc := γ) (a := (false, true)) (loc₀ := fun _ => ∅)
      hb h₁ f₂ B hX
  have hS₀ : ∀ B, S₀ B = B := fun B => joinState_refl _ B
  have hS : ∀ B, S (true, false) B = M.liftState B := fun B => by
    show B.map o ∪ γ (true, false) = _
    rw [Finset.map_eq_image, hγ.1, hγ.2]
    rfl
  have hS' : ∀ B, S (false, true) B = insert M.crossingA (B.image M.old) := fun B => by
    show B.map o ∪ γ (false, true) = _
    rw [Finset.map_eq_image, hγ.1, hγ.2]
    exact Finset.union_singleton ..
  show (V.π (true, false) ≫ _ ≫ W.hom) B' (S₀ B) - (V.π (false, true) ≫ _ ≫ W.hom) B' (S₀ B) = _
  have hst : insert M.crossingB ((S₀ B).image M.old) = S (true, false) B :=
    (congrArg (fun X => insert M.crossingB (X.image M.old)) (hS₀ B)).trans
      ((M.liftState_eq B).symm.trans (hS B).symm)
  have hsm : insert M.crossingA ((S₀ B).image M.old) = S (false, true) B := by
    rw [hS₀, hS']
  suffices ∀ E₁ E₂, E₁ = S (true, false) B → E₂ = S (false, true) B →
      (V.π (true, false) ≫ Mat_.diagonal (fun B => (F.iso k hD hD' B).inv) ≫ W.hom)
          B' (S₀ B) -
        (V.π (false, true) ≫ Mat_.diagonal (fun B => (M₀.iso (k := k) hD' hD' B).hom ≫
          UndottedCob.cap k _ ≫ UndottedCob.ofCobordism (stateSaddle hD' (hcov₀ B))
            (isUndotted_stateSaddle hD' (hcov₀ B)) ≫ (F.iso k hD hD' B).inv) ≫ W.hom)
          B' (S₀ B) =
        if B' = E₁ then pointSurface k hD' hD B' (S₀ B) fun q p => q = M.identify p
        else if B' = E₂ then -pointSurface k hD' hD B' (S₀ B) fun q p =>
          markedCircle (M.identify p) E₁ = markedCircle q E₁ ∧
            markedCircle q B' ≠ markedCircle (.inl (M.crossingA, M.s)) B'
        else 0 from (this _ _ hst hsm).trans (by unfold retractEntry; congr)
  rintro E₁ E₂ rfl rfl
  have hne : S (true, false) B ≠ S (false, true) B := fun e => by
    have hc : M.crossingA ∈ S (false, true) B := (hS' B).symm ▸ Finset.mem_insert_self _ _
    rw [← e, hS] at hc
    exact M.crossingA_not_mem_liftState B hc
  by_cases h1 : B' = S (true, false) B
  · subst h1
    refine Eq.trans ?_ (if_pos rfl).symm
    refine (congrArg₂ (· - ·) e₁ (z₂ _ hne)).trans ((sub_zero _).trans ?_)
    exact relabelIso_inv_eq_pointSurface k hD hD' _ (F.circleEquiv_closedCircleOf hD hD' B)
      (Cobordism.matching_eq_of_isEmpty _ _)
  refine Eq.trans ?_ (if_neg h1).symm
  by_cases h2 : B' = S (false, true) B
  · subst h2
    refine Eq.trans ?_ (if_pos rfl).symm
    refine (congrArg₂ (· - ·) (z₁ _ h1) e₂).trans
      ((zero_sub _).trans (congrArg Neg.neg ?_))
    refine cap_comp_saddle_comp_relabel k hD hD' (hcov₀ B) (F.circleEquiv hD hD' B)
      (F.circleEquiv_closedCircleOf hD hD' B) (Cobordism.matching_eq_of_isEmpty _ _)
      (M₀.circleEquiv hD' hD' B) (M₀.matching_eq hD' hD' B) (inl (M.crossingA, M.s))
      (fun q hq => h₀.circleEquiv_of_ne hσ hτ hD' B hq) fun q => ?_
    obtain ⟨q', hq', hA'⟩ := M.exists_not_inner q
    have hA : M.crossingA ∈ S (false, true) B := (hS' B).symm ▸ Finset.mem_insert_self _ _
    have hB' : M.crossingB ∉ S (false, true) B := fun h =>
      (Finset.mem_insert.1 (hS' B ▸ h)).elim M.crossingA_ne_crossingB.symm fun h =>
        (Finset.mem_image.1 h).elim fun x hx => M.old_ne_crossingB x hx.2
    have ha : M.crossingA ∉ S (true, false) B :=
      (hS B).symm ▸ M.crossingA_not_mem_liftState B
    exact ⟨q', fun e => hq' ((M.markedCircle_small hA hB').1 e), hA' _ ha,
      hA' _ fun h => ha ((hcov₀ B).le h)⟩
  refine Eq.trans ?_ (if_neg h2).symm
  exact (congrArg₂ (· - ·) (z₁ _ h1) (z₂ _ h2)).trans (sub_zero _)

/-- The bracket of the diagram with the bigon retracts onto that of the diagram without it, with
the entries of Bar-Natan's map as inclusion, by matrices of degree zero. -/
theorem exists_retraction :
    ∃ R : DeformationRetraction (edgeMatrix k hD') (edgeMatrix k hD),
      (IsDegreeZero k hD hD' R.g ∧ IsHomogeneousMatrix 0 R.g) ∧
      (IsDegreeZero k hD' hD R.f ∧ IsHomogeneousMatrix 0 R.f) ∧
        (∀ B' B, R.f B' B = M.retractEntry k hD hD' B' B) ∧
          ∀ B B', R.g B B' = M.formalEntry k hD hD' B B' := by
  classical
  let P := ofLinkDiagram D'
  let c : Fin P.numCrossings := M.crossingA
  let d : Fin P.numCrossings := M.crossingB
  have hk : P.IsBigon c d M.s M.t := toLinkDiagram_isBigon_iff.1 M.isBigon
  have he : P.IsErasure {c, d} (ofLinkDiagram D).toUnorientedVirtualTangleDiagram M.old :=
    (toLinkDiagram_isErasure_iff (D := P) (D' := ofLinkDiagram D)).1 M.isErasure
  have hcd : c ≠ d := hk.1
  let o := he.embedding
  let γ := squareState (D := P.toUnorientedVirtualTangleDiagram) ∅ c d
  have hout : ∀ a i, o i ∉ γ a := fun a i => he.embedding_not_mem
    (by rcases a with ⟨_ | _, _ | _⟩ <;> simp [γ, squareState, Finset.insert_subset_iff]) i
  have hoc : ∀ i, o i ≠ c := M.old_ne_crossingA
  have hod : ∀ i, o i ≠ d := M.old_ne_crossingB
  have hs : (M.s : ℕ) % 2 = 0 := M.s_even
  have ht : (M.t : ℕ) % 2 = 0 := M.t_even
  obtain ⟨φ₀, h₀⟩ := hk.exists_isCut he (σ := γ (false, true)) (τ := γ (false, false))
    (by simp [γ, squareState, hs]) (by simp [γ, squareState, ht, hcd.symm])
    (by simp [γ, squareState])
  obtain ⟨φ₁, h₁⟩ := hk.exists_isCut he (σ := γ (false, true)) (τ := γ (true, true))
    (by simp [γ, squareState, hs]) (by simp [γ, squareState, ht, hcd.symm])
    (by simp [γ, squareState])
  let V := stateSplitting (loc := γ) k hD' (he.bijective_joinState_square hcd)
  obtain ⟨T, hTf, hTg, -⟩ := exists_retraction_of_isCut (γ := γ) rfl hcd (Finset.notMem_empty c)
    (Finset.notMem_empty d) hout hoc hod h₀ h₁ V (edgeMatrix k hD')
    (stateSplitting_total hD' _) (edgeMatrix_comp_self hD') (stateSplitting_entry hD' _)
  have hsign : ∀ a B, blockSign o (γ a) B = 0 := fun a B => by
    have hold : ∀ i, o i < c := M.old_lt_crossingA
    have hlt : c < d := M.crossingA_lt_crossingB
    have h1 : ((B ×ˢ B).filter fun x => x.1 < x.2 ∧ o x.2 < o x.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ h => (lt_asymm (show (x.1 : ℕ) < x.2 from h.1) h.2)
    have h2 : ((B ×ˢ γ a).filter fun x => x.2 < o x.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x hx h => by
        have hm := (Finset.mem_product.1 hx).2
        have hm' : x.2 = c ∨ x.2 = d := by
          rcases a with ⟨_ | _, _ | _⟩ <;> simp [γ, squareState] at hm ⊢ <;> tauto
        rcases hm' with e | e <;> rw [e] at h
        exacts [lt_asymm h (hold _), lt_asymm h ((hold _).trans hlt)]
    simp [blockSign, h1, h2]
  let o₀ := Function.Embedding.refl (Fin (ofLinkDiagram D).numCrossings)
  let S₀ := extendedState (D := D) o₀ ∅
  let S := fun a => extendedState (D := D') o (γ a)
  have hS₀ : ∀ B, S₀ B = B := fun B => by
    show B.map o₀ ∪ ∅ = B
    exact (Finset.union_empty _).trans Finset.map_refl
  have hS : ∀ B, S (true, false) B = M.liftState B := fun B => by
    show B.map o ∪ insert d ∅ = _
    exact congrArg₂ (· ∪ ·) (Finset.map_eq_image _ _) rfl
  have hS' : ∀ B, S (false, true) B = insert M.crossingA (B.image M.old) := fun B => by
    show B.map o ∪ insert c ∅ = _
    rw [Finset.map_eq_image]
    exact Finset.union_singleton ..
  let F : FollowsBlock M.identify o₀ o ∅ (γ (true, false)) :=
    ⟨fun _ => Finset.notMem_empty _, hout _,
      fun B => by
        show CirclesAgree M.identify (S₀ B) (S (true, false) B)
        rw [hS₀ B, hS B]
        exact M.circlesAgree_identify B,
      fun q => (M.exists_identify q).imp fun p hp B => by
        show markedCircle q (S (true, false) B) = markedCircle _ (S (true, false) B)
        rw [hS B]
        exact hp _ (M.crossingA_not_mem_liftState B) (M.crossingB_mem_liftState B)⟩
  let W := wholeBlockIso k hD
      (bijective_joinState_refl (ofLinkDiagram D).toUnorientedVirtualTangleDiagram)
  let R := (T.trans (DeformationRetraction.ofIso (F.blockIso k hD hD').symm
    (DeformationRetraction.ofIso (F.blockIso k hD hD')
      (F.blockEntry_comp_blockIso k hD hD')).comm_g)).trans
    (DeformationRetraction.ofIso W (blockEntry_comp_wholeBlockIso hD _))
  obtain ⟨-, hdeg⟩ := exists_circleSquare_of_isBigon (D' := ofLinkDiagram D) hD' hk hs he
    M.isPositive_eq
  let deg := (ofLinkDiagram D).stateDegree
  let deg' := (ofLinkDiagram D').stateDegree
  let dV : Bool × Bool → Finset (Fin D.numCrossings) → ℤ := fun a B => deg' (S a B)
  have hdegS : ∀ B, deg (S₀ B) = dV (true, false) B ∧ dV (false, false) B = dV (true, false) B - 1 ∧
      dV (false, true) B = dV (true, false) B ∧ dV (true, true) B = dV (true, false) B + 1 :=
    fun B => by
      simp only [deg, deg', dV, S, S₀, stateDegree, extendedState,
        card_joinState F.outer, card_joinState (hout _)]
      simp only [Finset.card_empty] at hdeg
      simp [γ, squareState, hcd.symm]
      omega
  have hι : ∀ a, Mat_.SupportedIn (dV a) deg' 0 (V.ι a) :=
    supportedIn_stateSplitting_ι hD' _ deg'
  have hπ : ∀ a, Mat_.SupportedIn deg' (dV a) 0 (V.π a) :=
    supportedIn_stateSplitting_π hD' _ deg'
  have hΦ : IsDegreeZero k hD hD' R.g := by
    have h1 : Mat_.SupportedIn deg (fun B => deg (S₀ B)) 0 W.inv :=
      supportedIn_stateSplitting_π (loc := fun _ : Unit => ∅) hD _ deg ()
    have h2 : Mat_.SupportedIn (fun B => deg (S₀ B)) (dV (true, false)) 0
        (F.blockIso k hD hD').hom :=
      Mat_.supportedIn_diagonal _ fun B => ((hdegS B).1.symm.trans (add_zero _).symm)
    refine h1.comp (h2.comp ?_ (add_zero 0)) (add_zero 0)
    rw [hTg]
    exact (hι _).sub ((supportedIn_blockEntry hD' _ _ _).comp
      ((Mat_.supportedIn_diagonal (deg := dV (true, true)) (deg' := dV (false, true)) (n := -1)
        _ fun B => by linarith [hdegS B]).comp (hι _) (k := -1) (by norm_num)) (by norm_num))
  have hΨ : IsDegreeZero k hD' hD R.f := by
    have h1 : Mat_.SupportedIn (fun B => deg (S₀ B)) deg 0 W.hom :=
      supportedIn_stateSplitting_ι (loc := fun _ : Unit => ∅) hD _ deg ()
    have h2 : Mat_.SupportedIn (dV (true, false)) (fun B => deg (S₀ B)) 0
        (F.blockIso k hD hD').inv :=
      Mat_.supportedIn_diagonal _ fun B => ((hdegS B).1.trans (add_zero _).symm)
    have h0 : Mat_.SupportedIn deg' (dV (true, false)) 0 T.f := by
      rw [hTf]
      exact (hπ _).sub ((hπ (false, true)).comp
        ((Mat_.supportedIn_diagonal (deg := dV (false, true)) (deg' := dV (false, false)) (n := -1)
          _ fun B => by linarith [hdegS B]).comp (supportedIn_blockEntry hD' _ _ _) (k := 0)
            (by norm_num)) (add_zero 0))
    exact (h0.comp h2 (add_zero 0)).comp h1 (add_zero 0)
  have hV := isHomogeneousMatrix_stateSplitting (k := k) (loc := γ) hD'
    (he.bijective_joinState_square hcd)
  have hW := isHomogeneousMatrix_stateSplitting (k := k) (o := o₀)
    (loc := fun _ : Unit => (∅ : Finset (Fin (ofLinkDiagram D).numCrossings))) hD
    (bijective_joinState_refl (ofLinkDiagram D).toUnorientedVirtualTangleDiagram) ()
  have hF : IsHomogeneousMatrix 0 (F.blockIso k hD hD').hom ∧
      IsHomogeneousMatrix 0 (F.blockIso k hD hD').inv :=
    ⟨diagonal_mem_homDegree fun B => (relabelIso_mem_homDegree _ _).1,
      diagonal_mem_homDegree fun B => (relabelIso_mem_homDegree _ _).2⟩
  have hΦ' : IsHomogeneousMatrix 0 R.g := by
    refine hW.1.comp_eq (hF.1.comp_eq ?_ (add_zero 0)) (add_zero 0)
    rw [hTg]
    exact (hV _).2.sub ((isHomogeneousMatrix_blockEntry hD' _ _).comp_eq
      ((LocalMatch.isHomogeneousMatrix_cupBlock _ hD' _).comp_eq (hV _).2 (add_zero 1)))
  have hΨ' : IsHomogeneousMatrix 0 R.f := by
    refine IsHomogeneousMatrix.comp_eq (d := 0) (e := 0) (IsHomogeneousMatrix.comp_eq (d := 0)
      (e := 0) ?_ hF.2 (add_zero 0)) hW.2 (add_zero 0)
    rw [hTf]
    exact (hV _).1.sub ((hV _).1.comp_eq
      ((LocalMatch.isHomogeneousMatrix_capBlock _ hD' _).comp_eq
        (isHomogeneousMatrix_blockEntry hD' _ _) (add_neg_cancel 1)) (add_zero 0))
  -- the entries of the inclusion
  have hins : γ (true, true) = insert c (γ (true, false)) := Finset.insert_comm d c ∅
  have hcov : ∀ B, S (true, false) B ⋖ S (true, true) B := fun B => by
    show S (true, false) B ⋖ extendedState o (γ (true, true)) B
    rw [hins]
    show _ ⋖ P.joinState o (insert c (γ (true, false))) B
    rw [joinState_insert_local]
    exact Finset.covBy_insert ((mem_joinState_of_local hoc).not.2 (by simp [γ, squareState, hcd]))
  have hedge : blockEntry o k hD' (γ (true, false)) (γ (true, true)) =
      Mat_.diagonal (X := fun B => (⟨stateSmoothing hD' (S (true, false) B)⟩ : UndottedCob k 0))
        (Y := fun B => ⟨stateSmoothing hD' (S (true, true) B)⟩)
        fun B => ((-1) ^ B.card : k) • UndottedCob.ofCobordism (stateSaddle hD' (hcov B))
          (isUndotted_stateSaddle hD' (hcov B)) := by
    suffices ∀ τ, τ = insert c (γ (true, false)) →
        ∀ h : ∀ B, S (true, false) B ⋖ P.joinState o τ B,
          blockEntry o k hD' (γ (true, false)) τ =
            Mat_.diagonal
                (X := fun B => (⟨stateSmoothing hD' (S (true, false) B)⟩ : UndottedCob k 0))
              (Y := fun B => ⟨stateSmoothing hD' (P.joinState o τ B)⟩)
              fun B => ((-1) ^ B.card : k) • UndottedCob.ofCobordism (stateSaddle hD' (h B))
                (isUndotted_stateSaddle hD' (h B)) from this _ hins hcov
    rintro τ rfl h
    rw [blockEntry_local hD' (hout _) hoc (by simp [γ, squareState, hcd]) h,
      show (γ (true, false)).filter (fun l => l < c) = ∅ from
        Finset.filter_eq_empty_iff.2 fun x hx => by
          simp [γ, squareState] at hx
          exact hx ▸ (lt_asymm M.crossingA_lt_crossingB)]
    rfl
  let M₁ := h₁.localMatch (hout (false, true)) (hout (true, true))
  let disc := fun B => UndottedCob.ofCobordism (stateSaddle hD' (hcov B))
      (isUndotted_stateSaddle hD' (hcov B)) ≫ UndottedCob.cup k _ ≫
        (M₁.iso (k := k) hD' hD' B).inv
  have hg : (F.blockIso k hD hD').hom ≫ T.g =
      Mat_.diagonal (fun B => (F.iso k hD hD' B).hom) ≫ V.ι (true, false) +
        Mat_.diagonal (fun B => (F.iso k hD hD' B).hom ≫ disc B) ≫ V.ι (false, true) := by
    rw [hTg, hedge, show ((γ (false, true)).filter fun l => l < d).card = 1 from by
      show (({c} : Finset _).filter fun l => l < d).card = 1
      rw [Finset.filter_true_of_mem fun x hx =>
        (Finset.mem_singleton.1 hx).symm ▸ (M.crossingA_lt_crossingB : c < d)]
      exact Finset.card_singleton c]
    show Mat_.diagonal (fun B => (F.iso k hD hD' B).hom) ≫ _ = _
    simp only [LocalMatch.cupBlock, Preadditive.comp_sub, ← Category.assoc,
      Mat_.diagonal_comp_diagonal]
    rw [sub_eq_add_neg, ← Preadditive.neg_comp]
    refine congrArg (fun G => _ + G ≫ V.ι (false, true)) ?_
    refine neg_eq_iff_eq_neg.2 ?_
    rw [show -Mat_.diagonal (fun B => (F.iso k hD hD' B).hom ≫ disc B) =
      Mat_.diagonal (fun B => -((F.iso k hD hD' B).hom ≫ disc B)) from
      neg_eq_of_add_eq_zero_right ((Mat_.diagonal_add _ _).trans
        ((congrArg Mat_.diagonal (funext fun B => add_neg_cancel _)).trans Mat_.diagonal_zero))]
    refine congrArg Mat_.diagonal (funext fun B => ?_)
    simp only [disc, M₁, Linear.comp_smul, Category.assoc]
    have gen : ∀ {A B C E : UndottedCob k 0} (f : A ⟶ B) (s : B ⟶ C) (r : C ⟶ E) (n : ℕ),
        (-1 : k) ^ (n + 1) • (f ≫ ((-1 : k) ^ n • s) ≫ r) = -(f ≫ s ≫ r) := fun f s r n => by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add,
        Odd.neg_one_pow ⟨n, by omega⟩, neg_one_smul]
    exact gen _ _ _ _
  have hwhole : ∀ B, blockSign o₀ (∅ : Finset (Fin D.numCrossings)) B = 0 := fun B => by
    have h1 : ((B ×ˢ B).filter fun x => x.1 < x.2 ∧ o₀ x.2 < o₀ x.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm h.1 h.2
    have h2 : ((B ×ˢ (∅ : Finset (Fin D.numCrossings))).filter fun x => x.2 < o₀ x.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x hx =>
        absurd (Finset.mem_product.1 hx).2 (Finset.notMem_empty _)
    exact congrArg₂ (· + ·) (congrArg Finset.card h1) (congrArg Finset.card h2)
  have hentry : ∀ B B', R.g B B' = M.formalEntry k hD hD' B B' := by
    intro B B'
    obtain ⟨B, rfl⟩ : ∃ B₀, S₀ B₀ = B := ⟨B, hS₀ B⟩
    refine Eq.trans
        ((π_comp_apply (loc := fun _ : Unit => ∅) (a := ()) _ ((F.blockIso k hD hD').hom ≫ T.g)
      B B' (hwhole B)).trans ((congrFun (congrFun hg B) B').trans (Mat_.add_apply _ _ _ _))) ?_
    have hne : S (true, false) B ≠ S (false, true) B := fun e => by
      have hc : M.crossingA ∈ S (false, true) B := (hS' B).symm ▸ Finset.mem_insert_self _ _
      rw [← e, hS] at hc
      exact M.crossingA_not_mem_liftState B hc
    have hstraight : insert M.crossingB ((S₀ B).image M.old) = S (true, false) B := by
      exact (congrArg (fun X => insert M.crossingB (X.image M.old)) (hS₀ B)).trans
        ((M.liftState_eq B).symm.trans (hS B).symm)
    have hsmall : insert M.crossingA ((S₀ B).image M.old) = S (false, true) B := by
      rw [hS₀, hS']
    suffices ∀ E₁ E₂, E₁ = S (true, false) B → E₂ = S (false, true) B →
        (Mat_.diagonal (fun B => (F.iso k hD hD' B).hom) ≫ V.ι (true, false)) B B' +
            (Mat_.diagonal (fun B => (F.iso k hD hD' B).hom ≫ disc B) ≫ V.ι (false, true)) B B' =
          if B' = E₁ then pointSurface k hD hD' (S₀ B) B' fun p q => q = M.identify p
          else if B' = E₂ then pointSurface k hD hD' (S₀ B) B' fun p q =>
              markedCircle (M.identify p) E₁ = markedCircle q E₁ ∧
                markedCircle q B' ≠ markedCircle (.inl (M.crossingA, M.s)) B'
          else 0 from (this _ _ hstraight hsmall).trans
              (by unfold ReidemeisterTwoData.formalEntry; congr)
    rintro E₁ E₂ rfl rfl
    by_cases h1 : B' = S (true, false) B
    · subst h1
      refine Eq.trans ?_ (if_pos rfl).symm
      refine (congrArg₂ (· + ·) (diagonal_comp_ι_apply _ _ B (hsign _ B))
        (diagonal_comp_ι_apply_of_ne _ _ B hne)).trans ((add_zero _).trans ?_)
      exact F.iso_hom_eq_pointSurface k hD hD' B
    refine Eq.trans ?_ (if_neg h1).symm
    by_cases h2 : B' = S (false, true) B
    · subst h2
      refine Eq.trans ?_ (if_pos rfl).symm
      refine (congrArg₂ (· + ·) (diagonal_comp_ι_apply_of_ne _ _ B h1)
        (diagonal_comp_ι_apply _ _ B (hsign _ B))).trans ((zero_add _).trans ?_)
      refine Eq.trans ?_ (relabel_comp_saddle_comp_cup k hD hD' (hcov B)
        (F.circleEquiv hD hD' B) (F.circleEquiv_closedCircleOf hD hD' B)
        (Cobordism.matching_eq_of_isEmpty _ _) (M₁.circleEquiv hD' hD' B)
        (M₁.matching_eq hD' hD' B) (inl (M.crossingA, M.s))
        (fun q hq => h₁.circleEquiv_of_ne (hout _) (hout _) hD' B hq) ?_)
      · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
      · intro q
        obtain ⟨q', hq', hB⟩ := M.exists_not_inner_of_mem q
        have hA : M.crossingA ∈ S (false, true) B := (hS' B).symm ▸ Finset.mem_insert_self _ _
        have hB' : M.crossingB ∉ S (false, true) B := fun h =>
          (Finset.mem_insert.1 (hS' B ▸ h)).elim M.crossingA_ne_crossingB.symm fun h =>
            (Finset.mem_image.1 h).elim fun x hx => M.old_ne_crossingB x hx.2
        have hb : M.crossingB ∈ S (true, false) B := (hS B).symm ▸ M.crossingB_mem_liftState B
        exact ⟨q', fun e => hq' ((M.markedCircle_small hA hB').1 e), hB _ hb,
          hB _ ((hcov B).le hb)⟩
    refine Eq.trans ?_ (if_neg h2).symm
    exact (congrArg₂ (· + ·) (diagonal_comp_ι_apply_of_ne _ _ B h1)
      (diagonal_comp_ι_apply_of_ne _ _ B h2)).trans (add_zero _)
  have hins₀ : γ (true, false) = insert d (γ (false, false)) := rfl
  have hcov₀ : ∀ B, S (false, false) B ⋖ S (true, false) B := fun B => by
    show S (false, false) B ⋖ extendedState o (γ (true, false)) B
    rw [hins₀]
    show _ ⋖ P.joinState o (insert d (γ (false, false))) B
    rw [joinState_insert_local]
    exact Finset.covBy_insert ((mem_joinState_of_local hod).not.2 (Finset.notMem_empty _))
  have hedge₀ : blockEntry o k hD' (γ (false, false)) (γ (true, false)) =
      Mat_.diagonal (X := fun B => (⟨stateSmoothing hD' (S (false, false) B)⟩ : UndottedCob k 0))
        (Y := fun B => ⟨stateSmoothing hD' (S (true, false) B)⟩)
        fun B => ((-1) ^ B.card : k) • UndottedCob.ofCobordism (stateSaddle hD' (hcov₀ B))
          (isUndotted_stateSaddle hD' (hcov₀ B)) :=
    blockEntry_local hD' (hout _) hod (Finset.notMem_empty _) hcov₀
  let M₀ := h₀.localMatch (hout (false, true)) (hout (false, false))
  have hf : T.f ≫ (F.blockIso k hD hD').inv =
      V.π (true, false) ≫ Mat_.diagonal (fun B => (F.iso k hD hD' B).inv) -
        V.π (false, true) ≫ Mat_.diagonal (fun B => (M₀.iso (k := k) hD' hD' B).hom ≫
          UndottedCob.cap k _ ≫ UndottedCob.ofCobordism (stateSaddle hD' (hcov₀ B))
            (isUndotted_stateSaddle hD' (hcov₀ B)) ≫ (F.iso k hD hD' B).inv) := by
    rw [hTf, hedge₀, show ((γ (false, false)).filter fun l => l < c).card = 0 from rfl,
      Preadditive.sub_comp]
    refine congrArg (_ - ·) ?_
    rw [Category.assoc]
    refine congrArg (V.π (false, true) ≫ ·) ?_
    show (Mat_.diagonal _ ≫ Mat_.diagonal _) ≫ Mat_.diagonal (fun B => (F.iso k hD hD' B).inv) = _
    rw [Mat_.diagonal_comp_diagonal, Mat_.diagonal_comp_diagonal]
    refine congrArg Mat_.diagonal (funext fun B => ?_)
    have gen : ∀ {A B C E G : UndottedCob k 0} (f : A ⟶ B) (g : B ⟶ C) (s : C ⟶ E) (r : E ⟶ G)
        (n : ℕ), (((-1 : k) ^ (n + 0) • (f ≫ g)) ≫ ((-1 : k) ^ n • s)) ≫ r = f ≫ g ≫ s ≫ r :=
      fun f g s r n => by
        rw [add_zero, Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add,
          Even.neg_one_pow ⟨n, rfl⟩, one_smul, Category.assoc, Category.assoc]
    exact gen _ _ _ _ _
  have hretr : ∀ B' B, R.f B' B = M.retractEntry k hD hD' B' B := fun B' B => by
    obtain ⟨B, rfl⟩ : ∃ B₀, S₀ B₀ = B := ⟨B, hS₀ B⟩
    refine (congrFun (congrFun ((congrArg (· ≫ W.hom) hf).trans ((Preadditive.sub_comp _ _ _).trans
      (congrArg₂ (· - ·) (Category.assoc _ _ _) (Category.assoc _ _ _)))) B') (S₀ B)).trans ?_
    exact M.blocks_eq_retractEntry k hD hD' (he.bijective_joinState_square hcd) ⟨rfl, rfl⟩
        hwhole hsign F h₀
      (hout _) (hout _) hcov₀ B' B
  exact ⟨R, ⟨hΦ, hΦ'⟩, ⟨hΨ, hΨ'⟩, hretr, hentry⟩

/-- Bar-Natan's maps `F` and `G` of a second move exist, both of degree zero. -/
theorem exists_isFormalMoveMap :
    (∃ φ, (ReidemeisterMove.two M).IsFormalMoveMap k hD hD' φ ∧ IsHomogeneousMap 0 φ) ∧
      ∃ φ, (ReidemeisterMove.two M).IsFormalInverseMoveMap k hD hD' φ ∧
        IsHomogeneousMap 0 φ := by
  obtain ⟨R, ⟨hg, hgh⟩, ⟨hf, hfh⟩, hretr, hentry⟩ := M.exists_retraction k hD hD'
  obtain ⟨φ, hφ⟩ := exists_hom_of_matrix hg R.comm_g
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hf R.comm_f
  refine ⟨⟨φ, fun r B B' => (hφ r B B').trans (hentry _ _), fun r B B' => ?_⟩, ψ,
    fun r B' B => (hψ r B' B).trans (hretr _ _), fun r B B' => ?_⟩
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hφ r B B')).mpr (hgh _ _)
  · exact (congrArg (· ∈ UndottedCob.homDegree k 0 _ _) (hψ r B B')).mpr (hfh _ _)

end Canon.LinkHomology.ReidemeisterTwoData

namespace Canon.LinkHomology.ReidemeisterMove

open BarNatan UnorientedVirtualTangleDiagram VirtualTangleDiagram CategoryTheory

/-- Bar-Natan's `G` splits his `F`, entry by entry: `GF = I`. -/
theorem IsFormalInverseMoveMap.split_two {k : Type*} [CommRing k] {D D' : LinkDiagram}
    {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {M : ReidemeisterTwoData D D'}
    {ψ : (ofLinkDiagram D').bracket k hD' ⟶ (ofLinkDiagram D).bracket k hD}
    (h : (two M).IsFormalInverseMoveMap k hD hD' ψ) (r : ℤ) (B B₁ : (ofLinkDiagram D).Layer r) :
    ∑ A, M.formalEntry k hD hD' (layerState B) (layerState A) ≫
        chainEntry k hD' hD ψ r A B₁ = chainEntry k hD hD (𝟙 _) r B B₁ := by
  obtain ⟨R, ⟨hg, -⟩, -, hretr, hentry⟩ := M.exists_retraction k hD hD'
  refine (Finset.sum_congr rfl fun A _ => congrArg₂ (· ≫ ·) (hentry _ _).symm
    ((h r A B₁).trans (hretr _ _).symm)).trans ?_
  exact (sum_layer_comp R.f hg B (layerState B₁)).trans
    ((congrFun (congrFun R.g_f _) _).trans (chainEntry_id B B₁).symm)

end Canon.LinkHomology.ReidemeisterMove
