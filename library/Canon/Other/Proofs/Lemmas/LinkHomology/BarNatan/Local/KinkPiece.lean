import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KinkInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.BigonPiece

/-!
# The piece of a first move

A piece whose one crossing is a kink is homotopy equivalent to the piece without crossings by
maps of which one is a renamed cylinder beside a disc on the loop: a birth into the smoothing with
the loop, or a cap out of it, by the parity of the kink.

## Main results

* `Canon.VirtualTangleDiagram.exists_kinkPiece_equiv_odd`;
* `Canon.VirtualTangleDiagram.exists_kinkPiece_equiv_even`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UndottedCob UnorientedVirtualTangleDiagram Sum

variable {n : ℕ} {P₁ P₀ : VirtualTangleDiagram n} {R : Type} [CommRing R]
  {z : Fin P₁.numCrossings} {s : Fin 4} {e : Fin P₀.numCrossings → Fin P₁.numCrossings}
  [IsEmpty (Fin P₀.numCrossings)]

/-- Where the smoothing of a kink cuts off the loop, it is the only circle, and the ends are
matched as without the kink. -/
theorem loopState_circles (h₁ : P₁.IsPlanar) (h₀ : P₀.IsPlanar) (hk : P₁.IsKink z s)
    (he : P₁.IsErasure {z} P₀.toUnorientedVirtualTangleDiagram e)
    [IsEmpty (stateSmoothing h₀ (∅ : Finset (Fin P₀.numCrossings))).Circle]
    {σ : Finset (Fin P₁.numCrossings)} (hsub : σ ⊆ {z}) (hσ : z ∈ σ ↔ (s : ℕ) % 2 = 1) :
    Subsingleton (stateSmoothing h₁ σ).Circle ∧
      (stateSmoothing h₁ σ).matching =
        (stateSmoothing h₀ (∅ : Finset (Fin P₀.numCrossings))).matching := by
  let τ : Finset (Fin P₁.numCrossings) := if (s : ℕ) % 2 = 0 then {z} else ∅
  have hτ : z ∈ τ ↔ (s : ℕ) % 2 = 0 := by
    by_cases h : (s : ℕ) % 2 = 0 <;> simp [τ, h]
  have hτsub : τ ⊆ {z} := by
    by_cases h : (s : ℕ) % 2 = 0 <;> simp [τ, h]
  let o := he.embedding
  let M := (hk.isCut he hσ hτ).localMatch (he.embedding_not_mem hsub) (he.embedding_not_mem hτsub)
  let N := hk.straightMatch he hτsub hτ
  have hj : P₁.joinState o σ (∅ : Finset (Fin P₀.numCrossings)) = σ := by
    simp [UnorientedVirtualTangleDiagram.joinState]
  have h0 : P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset (Fin P₀.numCrossings)) = ∅ :=
    Subsingleton.elim _ _
  constructor
  · have : IsEmpty (stateSmoothing h₁
        (P₁.joinState o τ (∅ : Finset (Fin P₀.numCrossings)))).Circle :=
      (N.circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).isEmpty_congr.2 (by rwa [h0])
    have key : Subsingleton (stateSmoothing h₁
        (P₁.joinState o σ (∅ : Finset (Fin P₀.numCrossings)))).Circle :=
      ((M.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).trans
        (Equiv.emptySum _ _)).subsingleton
    rwa [hj] at key
  · have hM := M.matching_eq h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))
    have hN := N.matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))
    rw [h0] at hN
    exact (congrArg (fun S => (stateSmoothing h₁ S).matching) hj).symm.trans
      (hM.symm.trans hN.symm)

/-- A kink at an odd slot: an equivalence whose map from the piece without crossings gives birth
to the loop and is split exactly. -/
theorem exists_kinkPiece_equiv_odd (h₁ : P₁.IsPlanar) (h₀ : P₀.IsPlanar) (hk : P₁.IsKink z s)
    (hs : (s : ℕ) % 2 = 1) (he : P₁.IsErasure {z} P₀.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, P₀.isPositive x = P₁.isPositive (e x))
    [IsEmpty (stateSmoothing h₀ (∅ : Finset (Fin P₀.numCrossings))).Circle] :
    ∃ E : HomotopyEquiv (P₀.bracket R h₀) (P₁.bracket R h₁),
      IsHomogeneousMap 1 E.hom ∧ IsHomogeneousMap (-1) E.inv ∧ E.hom ≫ E.inv = 𝟙 _ ∧
      ∀ r (i : P₀.Layer r) (j : P₁.Layer r),
        (j.1 ≠ {z} → E.hom.f r i j = 0) ∧
        (j.1 = {z} → ∀ g : (stateSmoothing h₀ i.1).Circle → (stateSmoothing h₁ j.1).Circle,
          ∃ (f : Cobordism (stateSmoothing h₀ i.1) (stateSmoothing h₁ j.1)) (hf : f.IsUndotted),
            f.components = (Cobordism.idComponents (stateSmoothing h₀ i.1)).map (ComponentData.map
                (atomMap (S := stateSmoothing h₀ i.1) (T := stateSmoothing h₁ j.1) id g id)) +
              (Finset.univ : Finset (stateSmoothing h₁ j.1).Circle).val.map
                (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
            (E.hom.f r i j : (⟨stateSmoothing h₀ i.1⟩ : UndottedCob R n) ⟶
              ⟨stateSmoothing h₁ j.1⟩) = ofCobordism f hf) := by
  have hc : ∀ i, he.embedding i ≠ z := fun i => isEmptyElim i
  have hn := numNegative_of_isErasure he hsign
  rw [Finset.filter_singleton, isPositive_of_isKink hk] at hn
  simp [hs] at hn
  have hcut := hk.isCut he (σ := insert z ∅) (τ := ∅) (by simp [hs]) (by simp [hs])
  let M := hcut.localMatch (he.embedding_not_mem (by simp)) (he.embedding_not_mem (by simp))
  let N := hk.straightMatch he (τ := ∅) (by simp) (by simp [hs])
  obtain ⟨E, hE, hE', hinv, hid⟩ := exists_homotopyEquiv_of_split (k := R) h₁ h₀ hc
    (Finset.notMem_empty z) he.bijective_joinState (bijective_joinState_refl _) (by simp; omega)
    M N (.inl (z, s)) fun B h =>
      hcut.stateSaddle_comp_relabel h₁ _ _ (Finset.covBy_insert (Finset.notMem_empty z)) h
  refine ⟨E.symm, hE', hE, hid, fun r i j => ?_⟩
  have key := hinv r i j
  obtain ⟨S, hS⟩ := i
  obtain ⟨S', hS'⟩ := j
  dsimp only at key ⊢
  obtain rfl : S = P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _) :=
    Subsingleton.elim _ _
  have hK : (matchedBlockIso R h₁ h₀ N (bijective_joinState_refl _)).inv
      (P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _)) ∅ =
      (N.iso₀ (k := R) h₁ h₀ ∅).inv := by
    refine (Mat_.comp_diagonal (fun B => (N.iso₀ (k := R) h₁ h₀ B).inv)
      ((stateSplitting (loc := fun _ : Unit => ∅) R h₀ (bijective_joinState_refl _)).π ())
          _ ∅).trans ?_
    refine (congrArg (· ≫ _) (?_ : _ = 𝟙 _)).trans (Category.id_comp _)
    refine (dif_pos rfl).trans ?_
    simp [negOnePowIso, blockSign]
    exact (Category.id_comp _).trans (one_smul _ _)
  have hval := ((Mat_.comp_apply _ _ _ _).symm.trans key.symm).symm
  rw [Fintype.sum_subsingleton _ (∅ : Finset (Fin P₀.numCrossings))] at hval
  erw [hK, Mat_.diagonal_comp] at hval
  have hstate : P₁.joinState he.embedding (insert z ∅)
      (∅ : Finset (Fin P₀.numCrossings)) = {z} := by
    simp [UnorientedVirtualTangleDiagram.joinState]
  refine ⟨fun h => ?_, fun h g => ?_⟩
  · refine hval.trans ?_
    rw [show (stateSplitting (loc := fun a => bif a then insert z ∅ else ∅) R h₁
      he.bijective_joinState).ι true (∅ : Finset (Fin P₀.numCrossings)) S' = 0 from
        dif_neg fun e' => h (e'.symm.trans hstate)]
    exact (congrArg (_ ≫ ·) Limits.comp_zero).trans Limits.comp_zero
  · obtain rfl : S' = P₁.joinState he.embedding (insert z ∅) (∅ : Finset (Fin P₀.numCrossings)) :=
      h.trans hstate.symm
    have hι : (stateSplitting (loc := fun a => bif a then insert z ∅ else ∅) R h₁
        he.bijective_joinState).ι true (∅ : Finset (Fin P₀.numCrossings))
          (P₁.joinState he.embedding (insert z ∅) ∅) = 𝟙 _ := by
      refine (dif_pos rfl).trans ?_
      refine (Category.comp_id _).trans ?_
      show ((-1 : R) ^ blockSign he.embedding (insert z ∅) (∅ : Finset _)) • 𝟙 _ = _
      rw [show blockSign he.embedding (insert z ∅) (∅ : Finset (Fin P₀.numCrossings)) = 0 by
        simp [blockSign], pow_zero]
      exact one_smul R _
    have hone := (loopState_circles h₁ h₀ hk he (σ := {z}) subset_rfl (by simp [hs])).1
    rw [← hstate] at hone
    have h0 : IsEmpty (stateSmoothing h₀
        (P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _))).Circle := by
      rwa [show P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _) = ∅ from
        Subsingleton.elim _ _]
    let S₀ := Cobordism.relabel (N.circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
      (N.matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
    let V := Cobordism.relabel
      (S := (stateSmoothing h₁ (P₁.joinState he.embedding ∅
        (∅ : Finset (Fin P₀.numCrossings)))).addCircles Unit)
      (M.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm
      (M.matching_eq h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm
    have hu : ((S₀.comp (Cobordism.id _)).comp (Cobordism.cupOn _ Unit)).comp V |>.IsUndotted :=
      (((isUndotted_relabel _ _).comp (Cobordism.isUndotted_id _)).comp
        (Cobordism.isUndotted_cupOn _ Unit)).comp (isUndotted_relabel _ _)
    refine ⟨_, hu, ?_, ?_⟩
    · refine (Cobordism.relabel_comp_cupOn_relabel_components _ _ _ _ _).trans ?_
      congr 1
      · rw [Cobordism.id_components,
          Cobordism.idComponents_map (N.circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
            (N.matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm, Multiset.map_map]
        refine Multiset.map_congr rfl fun p _ => ?_
        rw [Function.comp_apply, ComponentData.map_map]
        congr 1
        funext x
        rcases x with x | x | x
        · exact (h0.false x).elim
        · exact (h0.false x).elim
        · rfl
      · rw [show (Finset.univ : Finset (stateSmoothing h₁ (P₁.joinState he.embedding (insert z ∅)
            (∅ : Finset (Fin P₀.numCrossings)))).Circle) = (Finset.univ : Finset Unit).map
              (Function.Embedding.inr.trans
                (M.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm.toEmbedding) from
          (Finset.eq_univ_of_forall fun X =>
            Finset.mem_map.2 ⟨(), Finset.mem_univ _, Subsingleton.elim _ _⟩).symm]
        rw [Finset.map_val]
        refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
        exact Multiset.map_congr rfl fun u _ => rfl
    · refine hval.trans ((congrArg (fun u => _ ≫ (_ ≫ _) ≫ u) hι).trans ?_)
      refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
      refine (congrArg (_ ≫ ·) (ofCobordism_comp _ V (Cobordism.isUndotted_cupOn _ Unit)
        (isUndotted_relabel _ _))).trans ?_
      refine (ofCobordism_comp S₀ _ (isUndotted_relabel _ _) _).trans ?_
      exact Subtype.ext (congrArg (localClass _) (by
        rw [Cobordism.comp_id]; exact (Cobordism.assoc _ _ _).symm))

/-- A kink at an even slot: an equivalence whose map to the piece without crossings caps the
loop. -/
theorem exists_kinkPiece_equiv_even (h₁ : P₁.IsPlanar) (h₀ : P₀.IsPlanar) (hk : P₁.IsKink z s)
    (hs : (s : ℕ) % 2 = 0) (he : P₁.IsErasure {z} P₀.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, P₀.isPositive x = P₁.isPositive (e x))
    [IsEmpty (stateSmoothing h₀ (∅ : Finset (Fin P₀.numCrossings))).Circle] :
    ∃ E : HomotopyEquiv (P₀.bracket R h₀) (P₁.bracket R h₁),
      IsHomogeneousMap (-1) E.hom ∧ IsHomogeneousMap 1 E.inv ∧
      ∀ r (i : P₁.Layer r) (j : P₀.Layer r),
        (i.1 ≠ ∅ → E.inv.f r i j = 0) ∧
        (i.1 = ∅ → ∀ g : (stateSmoothing h₀ j.1).Circle → (stateSmoothing h₁ i.1).Circle,
          ∃ (f : Cobordism (stateSmoothing h₁ i.1) (stateSmoothing h₀ j.1)) (hf : f.IsUndotted),
            f.flip.components =
              (Cobordism.idComponents (stateSmoothing h₀ j.1)).map (ComponentData.map
                (atomMap (S := stateSmoothing h₀ j.1) (T := stateSmoothing h₁ i.1) id g id)) +
              (Finset.univ : Finset (stateSmoothing h₁ i.1).Circle).val.map
                (fun X => ⟨{inr (inl X)}, 1, 0⟩) ∧
            (E.inv.f r i j : (⟨stateSmoothing h₁ i.1⟩ : UndottedCob R n) ⟶
              ⟨stateSmoothing h₀ j.1⟩) = ofCobordism f hf) := by
  have hc : ∀ i, he.embedding i ≠ z := fun i => isEmptyElim i
  have hn := numNegative_of_isErasure he hsign
  rw [Finset.filter_singleton, isPositive_of_isKink hk] at hn
  simp [hs] at hn
  have hcut := hk.isCut he (σ := ∅) (τ := insert z ∅) (by simp [hs]) (by simp [hs])
  let M := hcut.localMatch (he.embedding_not_mem (by simp)) (he.embedding_not_mem (by simp))
  let N := hk.straightMatch he (τ := insert z ∅) (by simp) (by simp [hs])
  obtain ⟨E, hE, hE', hhom⟩ := exists_homotopyEquiv_of_merge (k := R) h₁ h₀ hc
    (Finset.notMem_empty z) he.bijective_joinState (bijective_joinState_refl _) (by simp; omega)
    M N (.inl (z, s)) fun B h =>
      hcut.stateSaddle_eq_mergeAt h₁ _ _ (Finset.covBy_insert (Finset.notMem_empty z)) h
  refine ⟨E.symm, hE', hE, fun r i j => ?_⟩
  have key := hhom r i j
  obtain ⟨S, hS⟩ := i
  obtain ⟨S', hS'⟩ := j
  dsimp only at key ⊢
  obtain rfl : S' = P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _) :=
    Subsingleton.elim _ _
  have hK : (matchedBlockIso R h₁ h₀ N (bijective_joinState_refl _)).hom ∅
      (P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _)) =
      (N.iso₀ (k := R) h₁ h₀ ∅).hom := by
    refine (Mat_.diagonal_comp (fun B => (N.iso₀ (k := R) h₁ h₀ B).hom)
      ((stateSplitting (loc := fun _ : Unit => ∅) R h₀ (bijective_joinState_refl _)).ι ())
          ∅ _).trans ?_
    refine (congrArg (_ ≫ ·) (?_ : _ = 𝟙 _)).trans (Category.comp_id _)
    refine (dif_pos rfl).trans ?_
    simp [negOnePowIso, blockSign]
    exact one_smul R _
  have hval := ((Mat_.comp_apply _ _ _ _).symm.trans key.symm).symm
  rw [Fintype.sum_subsingleton _ (∅ : Finset (Fin P₀.numCrossings))] at hval
  erw [hK, Mat_.comp_diagonal] at hval
  have hstate : P₁.joinState he.embedding ∅ (∅ : Finset (Fin P₀.numCrossings)) = ∅ := by
    simp [UnorientedVirtualTangleDiagram.joinState]
  refine ⟨fun h => ?_, fun h g => ?_⟩
  · refine hval.trans ?_
    rw [show (stateSplitting (loc := fun a => bif a then insert z ∅ else ∅) R h₁
      he.bijective_joinState).π false S (∅ : Finset (Fin P₀.numCrossings)) = 0 from
        dif_neg fun e' => h (e'.symm.trans hstate)]
    exact (congrArg (· ≫ _) Limits.zero_comp).trans Limits.zero_comp
  · obtain rfl : S = P₁.joinState he.embedding ∅ (∅ : Finset (Fin P₀.numCrossings)) :=
      h.trans hstate.symm
    have hπ : (stateSplitting (loc := fun a => bif a then insert z ∅ else ∅) R h₁
        he.bijective_joinState).π false (P₁.joinState he.embedding ∅ ∅)
          (∅ : Finset (Fin P₀.numCrossings)) = 𝟙 _ := by
      refine (dif_pos rfl).trans ?_
      simp [negOnePowIso, blockSign]
      exact (Category.id_comp _).trans (one_smul R _)
    have hone := (loopState_circles h₁ h₀ hk he (σ := ∅) (by simp) (by simp [hs])).1
    rw [← hstate] at hone
    have h0 : IsEmpty (stateSmoothing h₀
        (P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _))).Circle := by
      rwa [show P₀.joinState (Function.Embedding.refl _) ∅ (∅ : Finset _) = ∅ from
        Subsingleton.elim _ _]
    let V := Cobordism.relabel
      (T := (stateSmoothing h₁ (P₁.joinState he.embedding (insert z ∅)
        (∅ : Finset (Fin P₀.numCrossings)))).addCircles Unit)
      (M.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings)))
      (M.matching_eq h₁ h₁ (∅ : Finset (Fin P₀.numCrossings)))
    let S₀ := Cobordism.relabel (N.circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings)))
      (N.matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings)))
    have hu : (V.comp ((Cobordism.capOff _ Unit).comp S₀)).IsUndotted :=
      (isUndotted_relabel _ _).comp
        ((Cobordism.isUndotted_capOff _ Unit).comp (isUndotted_relabel _ _))
    refine ⟨_, hu, ?_, ?_⟩
    · let S₁ := Cobordism.relabel (N.circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
        (N.matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
      let V₁ := Cobordism.relabel
        (S := (stateSmoothing h₁ (P₁.joinState he.embedding (insert z ∅)
          (∅ : Finset (Fin P₀.numCrossings)))).addCircles Unit)
        (M.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm
        (M.matching_eq h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm
      rw [show (V.comp ((Cobordism.capOff _ Unit).comp S₀)).flip =
          (((S₁.comp (Cobordism.id _)).comp (Cobordism.cupOn _ Unit)).comp V₁) by
        rw [Cobordism.flip_comp, Cobordism.flip_comp, Cobordism.comp_id,
          show S₀.flip = S₁ from Cobordism.flip_relabel _ _,
          show V.flip = V₁ from Cobordism.flip_relabel _ _]]
      refine (Cobordism.relabel_comp_cupOn_relabel_components _ _ _ _ _).trans ?_
      congr 1
      · rw [Cobordism.id_components,
          Cobordism.idComponents_map (N.circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
            (N.matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm, Multiset.map_map]
        refine Multiset.map_congr rfl fun p _ => ?_
        rw [Function.comp_apply, ComponentData.map_map]
        congr 1
        funext x
        rcases x with x | x | x
        · exact (h0.false x).elim
        · exact (h0.false x).elim
        · rfl
      · rw [show (Finset.univ : Finset (stateSmoothing h₁ (P₁.joinState he.embedding ∅
            (∅ : Finset (Fin P₀.numCrossings)))).Circle) = (Finset.univ : Finset Unit).map
              (Function.Embedding.inr.trans
                (M.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm.toEmbedding) from
          (Finset.eq_univ_of_forall fun X =>
            Finset.mem_map.2 ⟨(), Finset.mem_univ _, Subsingleton.elim _ _⟩).symm]
        rw [Finset.map_val]
        refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
        exact Multiset.map_congr rfl fun u _ => rfl
    · refine hval.trans ((congrArg (fun u => (u ≫ _ ≫ _) ≫ _) hπ).trans ?_)
      refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (ofCobordism_comp _ S₀ (Cobordism.isUndotted_capOff _ Unit)
        (isUndotted_relabel _ _))).trans ?_
      exact ofCobordism_comp V _ (isUndotted_relabel _ _) _

end Canon.VirtualTangleDiagram

end
