import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Bigon
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutSurfaces

/-!
# The piece of a second move

A piece whose two crossings form a removable bigon is homotopy equivalent in degree zero to the
piece without crossings by the cylinders into the straight smoothing and the saddle, beside a
disc, into the smoothing with the small circle, both with the sign `+`.

## Main results

* `Canon.VirtualTangleDiagram.exists_bigonPiece_equiv`.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

/-- Giving birth after a cobordism puts discs beside it. -/
theorem comp_cupOn_eq_withDiscs {n : ℕ} {S T : Smoothing n} (g : Cobordism S T) (C : Type)
    [Fintype C] [DecidableEq C] : g.comp (cupOn T C) = withDiscs g C := by
  rw [← flip_flip (g.comp (cupOn T C)), flip_comp, flip_flip, sideBySide_id_comp]

/-- A renamed cobordism followed by births and a renaming: the renamed cobordism and a disc on
each new circle. -/
theorem relabel_comp_cupOn_relabel_components {n : ℕ} {S S' T U : Smoothing n} {C : Type}
    [Fintype C] [DecidableEq C] (ε : S.Circle ≃ S'.Circle) (hm : S'.matching = S.matching)
    (f : Cobordism S' T) (ψ : (T.addCircles C).Circle ≃ U.Circle)
    (hm' : U.matching = (T.addCircles C).matching) :
    ((((relabel ε hm).comp f).comp (cupOn T C)).comp (relabel ψ hm')).components =
      f.components.map (ComponentData.map
          (atomMap (S := S) (T := U) ε.symm (ψ ∘ Sum.inl) id)) +
        (Finset.univ : Finset C).val.map fun c => ⟨{Sum.inr (Sum.inl (ψ (Sum.inr c)))}, 1, 0⟩ := by
  rw [ArcCode.comp_relabel_components, comp_cupOn_eq_withDiscs, withDiscs_components,
    relabel_comp_components, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext x
    rcases x with x | x | x <;> rfl

end Canon.BarNatan.Cobordism

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UndottedCob UnorientedVirtualTangleDiagram

variable {n : ℕ} {P₁ P₀ : VirtualTangleDiagram n} {R : Type} [CommRing R]
  {c d : Fin P₁.numCrossings} {s t : Fin 4} {e : Fin P₀.numCrossings → Fin P₁.numCrossings}

/-- The straight smoothing of a bigon has no circle if the piece without it has none. -/
theorem isEmpty_straightCircle (h₁ : P₁.IsPlanar) (h₀ : P₀.IsPlanar) (hk : P₁.IsBigon c d s t)
    (hs : (s : ℕ) % 2 = 0) (he : P₁.IsErasure {c, d} P₀.toUnorientedVirtualTangleDiagram e)
    [IsEmpty (Fin P₀.numCrossings)]
    [IsEmpty (stateSmoothing h₀ (∅ : Finset (Fin P₀.numCrossings))).Circle] :
    IsEmpty (stateSmoothing h₁ {d}).Circle := by
  have ht : (t : ℕ) % 2 = 0 := hk.2.2.2 ▸ hs
  have key := ((hk.straightMatch he (τ := insert d ∅) (by simp) (by simp [hs, hk.1])
    (by simp [ht])).circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).isEmpty_congr.2 (by
      rwa [show UnorientedVirtualTangleDiagram.joinState P₀.toUnorientedVirtualTangleDiagram
        (Function.Embedding.refl _) ∅ (∅ : Finset _) = ∅ from Subsingleton.elim _ _])
  simpa [UnorientedVirtualTangleDiagram.joinState] using key

/-- The corner of a bigon with the small circle has one circle if the opposite corner has none. -/
theorem subsingleton_cornerCircle (h₁ : P₁.IsPlanar) (hk : P₁.IsBigon c d s t)
    (hs : (s : ℕ) % 2 = 0) (he : P₁.IsErasure {c, d} P₀.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, P₀.isPositive x = P₁.isPositive (e x)) [IsEmpty (Fin P₀.numCrossings)]
    [IsEmpty (stateSmoothing h₁ (insert d {c})).Circle] :
    Subsingleton (stateSmoothing h₁ {c}).Circle := by
  obtain ⟨⟨-, M₁, -⟩, -⟩ := exists_circleSquare_of_isBigon h₁ hk hs he hsign
  let j := fun σ : Finset (Fin P₁.numCrossings) =>
    P₁.joinState he.embedding σ (∅ : Finset (Fin P₀.numCrossings))
  have : IsEmpty (stateSmoothing h₁ (j (insert d (insert c ∅)))).Circle := by
    simpa [j, UnorientedVirtualTangleDiagram.joinState] using
      ‹IsEmpty (stateSmoothing h₁ (insert d {c})).Circle›
  have key : Subsingleton (stateSmoothing h₁ (j (insert c ∅))).Circle :=
    ((M₁.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).trans
      (Equiv.emptySum _ _)).subsingleton
  simpa [j, UnorientedVirtualTangleDiagram.joinState] using key

/-- The straight smoothing of a bigon matches the ends as the piece without it. -/
theorem straight_matching_eq (h₁ : P₁.IsPlanar) (h₀ : P₀.IsPlanar) (hk : P₁.IsBigon c d s t)
    (hs : (s : ℕ) % 2 = 0) (he : P₁.IsErasure {c, d} P₀.toUnorientedVirtualTangleDiagram e)
    [IsEmpty (Fin P₀.numCrossings)] :
    (stateSmoothing h₁ {d}).matching =
      (stateSmoothing h₀ (∅ : Finset (Fin P₀.numCrossings))).matching := by
  have ht : (t : ℕ) % 2 = 0 := hk.2.2.2 ▸ hs
  have key := (hk.straightMatch he (τ := insert d ∅) (by simp) (by simp [hs, hk.1])
    (by simp [ht])).matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))
  simpa [UnorientedVirtualTangleDiagram.joinState] using key.symm

/-- The corner of a bigon with the small circle matches the ends as the opposite corner. -/
theorem corner_matching_eq (h₁ : P₁.IsPlanar) (hk : P₁.IsBigon c d s t)
    (hs : (s : ℕ) % 2 = 0) (he : P₁.IsErasure {c, d} P₀.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, P₀.isPositive x = P₁.isPositive (e x)) [IsEmpty (Fin P₀.numCrossings)] :
    (stateSmoothing h₁ {c}).matching = (stateSmoothing h₁ (insert d {c})).matching := by
  obtain ⟨⟨-, M₁, -⟩, -⟩ := exists_circleSquare_of_isBigon h₁ hk hs he hsign
  have key := M₁.matching_eq h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))
  simpa [UnorientedVirtualTangleDiagram.joinState] using key.symm

/-- Removing a bigon from a piece with these crossings only, as a degree zero equivalence with
known entries. -/
theorem exists_bigonPiece_equiv (h₁ : P₁.IsPlanar) (h₀ : P₀.IsPlanar)
    (hk : P₁.IsBigon c d s t) (hs : (s : ℕ) % 2 = 0)
    (he : P₁.IsErasure {c, d} P₀.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, P₀.isPositive x = P₁.isPositive (e x)) [IsEmpty (Fin P₀.numCrossings)]
    [IsEmpty (stateSmoothing h₀ (∅ : Finset (Fin P₀.numCrossings))).Circle] :
    ∃ E : HomotopyEquiv (P₀.bracket R h₀) (P₁.bracket R h₁),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      ∀ r (i : P₀.Layer r) (j : P₁.Layer r),
        (j.1 = {d} → ∀ θ hm, (E.hom.f r i j : (⟨stateSmoothing h₀ i.1⟩ : UndottedCob R n) ⟶
            ⟨stateSmoothing h₁ j.1⟩) =
          ofCobordism (Cobordism.relabel θ hm) (isUndotted_relabel θ hm)) ∧
        (j.1 ≠ {d} → j.1 ≠ {c} → E.hom.f r i j = 0) ∧
        (j.1 = {c} → ∀ B B₂, B = {d} → B₂ = insert d {c} → IsEmpty (stateSmoothing h₁ B₂).Circle →
          ∀ (θ : (stateSmoothing h₀ i.1).Circle ≃ (stateSmoothing h₁ B).Circle)
            (g : (stateSmoothing h₁ B₂).Circle → (stateSmoothing h₁ j.1).Circle),
          ∃ (f : Cobordism (stateSmoothing h₀ i.1) (stateSmoothing h₁ j.1)) (hf : f.IsUndotted),
            f.components = (sweepComponents h₁ B B₂).map (ComponentData.map
                (atomMap (S := stateSmoothing h₀ i.1) (T := stateSmoothing h₁ j.1) θ.symm g id)) +
              (Finset.univ : Finset (stateSmoothing h₁ j.1).Circle).val.map
                (fun X => ⟨{Sum.inr (Sum.inl X)}, 1, 0⟩) ∧
            (E.hom.f r i j : (⟨stateSmoothing h₀ i.1⟩ : UndottedCob R n) ⟶
              ⟨stateSmoothing h₁ j.1⟩) = ofCobordism f hf) := by
  obtain ⟨M₁, E, hE, hE', hentry⟩ :=
    exists_homotopyEquiv_of_isBigon (k := R) h₁ h₀ hk hs he hsign
  refine ⟨E.symm, hE', hE, fun r i j => ?_⟩
  have key := hentry r i j
  obtain ⟨S, hS⟩ := i
  obtain ⟨S', hS'⟩ := j
  dsimp only at key ⊢
  obtain rfl : S = UnorientedVirtualTangleDiagram.joinState
      P₀.toUnorientedVirtualTangleDiagram (Function.Embedding.refl _) ∅ (∅ : Finset _) :=
    Subsingleton.elim _ _
  have ht : (t : ℕ) % 2 = 0 := hk.2.2.2 ▸ hs
  let o := he.embedding
  let N := hk.straightMatch he (τ := insert d ∅) (by simp) (by simp [hs, hk.1]) (by simp [ht])
  have hK : (matchedBlockIso R h₁ h₀ N (bijective_joinState_refl _)).inv
      (UnorientedVirtualTangleDiagram.joinState
        P₀.toUnorientedVirtualTangleDiagram (Function.Embedding.refl _) ∅ (∅ : Finset _)) ∅ =
      (N.iso₀ (k := R) h₁ h₀ ∅).inv := by
    refine (Mat_.comp_diagonal (fun B => (N.iso₀ (k := R) h₁ h₀ B).inv)
      ((stateSplitting (loc := fun _ : Unit => ∅) R h₀ (bijective_joinState_refl _)).π ())
          _ ∅).trans ?_
    refine (congrArg (· ≫ _) (?_ : _ = 𝟙 _)).trans (Category.id_comp _)
    refine (dif_pos rfl).trans ?_
    simp [negOnePowIso, blockSign]
    exact (Category.id_comp _).trans (one_smul _ _)
  have hsum := (Mat_.comp_apply _ _ _ _).symm.trans key.symm
  rw [Fintype.sum_subsingleton _ (∅ : Finset (Fin P₀.numCrossings))] at hsum
  have hval := hsum.symm
  have hsub : ∀ {M M' : Mat_ (UndottedCob R n)} (f g : M ⟶ M') a b,
      (f - g) a b = f a b - g a b := fun _ _ _ _ => rfl
  erw [hK, hsub, Mat_.comp_apply] at hval
  rw [Fintype.sum_subsingleton _ (∅ : Finset (Fin P₀.numCrossings))] at hval
  erw [Mat_.diagonal_comp] at hval
  have hstate : ∀ a, UnorientedVirtualTangleDiagram.joinState P₁.toUnorientedVirtualTangleDiagram o
      (squareState ∅ c d a) (∅ : Finset _) = squareState ∅ c d a := fun a => by
    simp [UnorientedVirtualTangleDiagram.joinState]
  have hd : squareState (D := P₁.toUnorientedVirtualTangleDiagram) ∅ c d (true, false) = {d} := rfl
  have hc : squareState (D := P₁.toUnorientedVirtualTangleDiagram) ∅ c d (false, true) = {c} := rfl
  have hdc : ({d} : Finset (Fin P₁.numCrossings)) ≠ {c} := by simpa using Ne.symm hk.1
  have hι0 : ∀ a, S' ≠ squareState ∅ c d a →
      (stateSplitting (loc := squareState ∅ c d) R h₁ (he.bijective_joinState_square hk.1)).ι a
        (∅ : Finset (Fin P₀.numCrossings)) S' = 0 := fun a ha =>
    dif_neg fun e => ha (e.symm.trans (hstate a))
  have hfin : ∀ {X Y Z W V : UndottedCob R n} (u : X ⟶ Y) (b : Y ⟶ Z) (q : Z ⟶ W) (a : Y ⟶ V)
      (z : W ⟶ V), z = 0 → u ≫ (a - b ≫ q ≫ z) = u ≫ a := fun u b q a z hz => by simp [hz]
  refine ⟨fun h θ hm => ?_, fun h h' => ?_, fun h B B₂ hB hB₂ hempty θ g => ?_⟩
  · obtain rfl : S' = UnorientedVirtualTangleDiagram.joinState P₁.toUnorientedVirtualTangleDiagram o
        (squareState ∅ c d (true, false)) (∅ : Finset _) := by rw [hstate, hd, h]
    refine hval.trans ?_
    have h1 : (stateSplitting (loc := squareState ∅ c d) R h₁
        (he.bijective_joinState_square hk.1)).ι (true, false) (∅ : Finset (Fin P₀.numCrossings))
          (P₁.joinState o (squareState ∅ c d (true, false)) ∅) = 𝟙 _ := by
      refine (dif_pos rfl).trans ?_
      simp [negOnePowIso, blockSign]
      exact one_smul R _
    refine (hfin _ _ _ _ _ (hι0 (false, true) (h.trans_ne (hdc.trans_eq hc.symm)))).trans ?_
    refine ((congrArg (_ ≫ ·) h1).trans (Category.comp_id _)).trans ?_
    have : IsEmpty (stateSmoothing h₀ (UnorientedVirtualTangleDiagram.joinState
        P₀.toUnorientedVirtualTangleDiagram (Function.Embedding.refl _) ∅
            (∅ : Finset _))).Circle := by
      rwa [show UnorientedVirtualTangleDiagram.joinState P₀.toUnorientedVirtualTangleDiagram
        (Function.Embedding.refl _) ∅ (∅ : Finset _) = ∅ from Subsingleton.elim _ _]
    refine Subtype.ext (congrArg (localClass _) ?_)
    congr 1
    ext x
    exact (this.false x).elim
  · refine hval.trans ?_
    refine (hfin _ _ _ _ _ (hι0 (false, true) fun e => h' (e.trans hc))).trans ?_
    exact (congrArg (_ ≫ ·) (hι0 (true, false) fun e => h (e.trans hd))).trans Limits.comp_zero
  · obtain rfl : S' = UnorientedVirtualTangleDiagram.joinState P₁.toUnorientedVirtualTangleDiagram o
        (squareState ∅ c d (false, true)) (∅ : Finset _) := by rw [hstate, hc, h]
    rw [hι0 (true, false) (h.trans_ne (hdc.symm.trans_eq hd.symm))] at hval
    have hd₂ : squareState (D := P₁.toUnorientedVirtualTangleDiagram) ∅ c d (true, true) =
      insert d {c} := rfl
    obtain rfl : B = UnorientedVirtualTangleDiagram.joinState P₁.toUnorientedVirtualTangleDiagram o
        (squareState ∅ c d (true, false)) (∅ : Finset _) := by rw [hstate, hd, hB]
    obtain rfl : B₂ = UnorientedVirtualTangleDiagram.joinState P₁.toUnorientedVirtualTangleDiagram o
        (squareState ∅ c d (true, true)) (∅ : Finset _) := by rw [hstate, hd₂, hB₂]
    have hcov : P₁.joinState o (squareState ∅ c d (true, false)) ∅ ⋖
        P₁.joinState o (squareState ∅ c d (true, true)) ∅ := by
      rw [hstate, hstate, hd, hd₂, Finset.pair_comm]
      exact Finset.covBy_insert (by simp [hk.1])
    have hb : blockEntry o R h₁ (squareState ∅ c d (true, false)) (squareState ∅ c d (true, true))
        (∅ : Finset _) (∅ : Finset _) = ((-1) ^ (({d} : Finset _).filter fun l => l < c).card : R) •
          ofCobordism (stateSaddle h₁ hcov) (isUndotted_stateSaddle h₁ hcov) := by
      refine (congrArg (_ • ·) (edgeEntry_eq h₁ hcov (a := c) ?_)).trans ?_
      · rw [hstate, hstate, hd, hd₂]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, hx'⟩ => hx.resolve_left hx', fun hx => ⟨.inr hx, hx ▸ hk.1⟩⟩
      · refine (smul_smul _ _ _).trans ?_
        rw [← pow_add]
        congr 2
        simp [blockSign, hd]
    have hι1 : (stateSplitting (loc := squareState ∅ c d) R h₁
        (he.bijective_joinState_square hk.1)).ι (false, true) (∅ : Finset (Fin P₀.numCrossings))
          (P₁.joinState o (squareState ∅ c d (false, true)) ∅) = 𝟙 _ := by
      refine (dif_pos rfl).trans ?_
      simp [negOnePowIso, blockSign]
      exact one_smul R _
    have hsgn : ∀ {X Y Z W V : UndottedCob R n} (u : X ⟶ Y) (b : Y ⟶ Z) (q : Z ⟶ W)
        (z : W ⟶ V) (a m : ℕ), a + m = 1 →
          u ≫ (0 - (((-1) ^ a : R) • b) ≫ (((-1) ^ m : R) • q) ≫ z) = u ≫ b ≫ q ≫ z := by
      intro X Y Z W V u b q z a m ham
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add]
      simp [show m + a = 1 by omega]
    have : IsEmpty (stateSmoothing h₀ (UnorientedVirtualTangleDiagram.joinState
        P₀.toUnorientedVirtualTangleDiagram (Function.Embedding.refl _) ∅
            (∅ : Finset _))).Circle := by
      rwa [show UnorientedVirtualTangleDiagram.joinState P₀.toUnorientedVirtualTangleDiagram
        (Function.Embedding.refl _) ∅ (∅ : Finset _) = ∅ from Subsingleton.elim _ _]
    let S₀ := Cobordism.relabel (N.circleEquiv₀ h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
      (N.matching_eq h₁ h₀ (∅ : Finset (Fin P₀.numCrossings))).symm
    let V := Cobordism.relabel
      (S := (stateSmoothing h₁ (P₁.joinState o (squareState ∅ c d (true, true)) ∅)).addCircles Unit)
      (M₁.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm
      (M₁.matching_eq h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm
    have hu : ((S₀.comp (stateSaddle h₁ hcov)).comp (Cobordism.cupOn _ Unit)).comp V
        |>.IsUndotted :=
      (((isUndotted_relabel _ _).comp (isUndotted_stateSaddle h₁ hcov)).comp
        (Cobordism.isUndotted_cupOn _ Unit)).comp (isUndotted_relabel _ _)
    refine ⟨_, hu, ?_, ?_⟩
    · refine (Cobordism.relabel_comp_cupOn_relabel_components _ _ _ _ _).trans ?_
      congr 1
      · refine Multiset.map_congr rfl fun p _ => ?_
        congr 1
        funext x
        rcases x with x | x | x
        · exact congrArg Sum.inl ((this.false ((N.circleEquiv₀ h₁ h₀ ∅) x)).elim)
        · exact hempty.elim x
        · rfl
      · rw [show (Finset.univ : Finset (stateSmoothing h₁ (P₁.joinState o
            (squareState ∅ c d (false, true)) ∅)).Circle) =
          (Finset.univ : Finset Unit).map (Function.Embedding.inr.trans
            (M₁.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings))).symm.toEmbedding) from
          (Finset.eq_univ_of_forall fun X => ?_).symm]
        · rw [Finset.map_val]
          refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
          exact Multiset.map_congr rfl fun u _ => rfl
        · rcases hx : M₁.circleEquiv h₁ h₁ (∅ : Finset (Fin P₀.numCrossings)) X with x | u
          · exact hempty.elim x
          · exact Finset.mem_map.2 ⟨u, Finset.mem_univ _, (Equiv.symm_apply_eq _).2 hx.symm⟩
    · refine (hval.trans ((congrArg₂ (fun A B => _ ≫ (0 - A ≫ _ ≫ B)) hb hι1).trans
        (hsgn _ _ _ _ _ _ ?_))).trans ?_
      · have := hk.1
        rcases lt_or_gt_of_ne this with hl | hl <;>
          simp [Finset.filter_singleton, hl, not_lt_of_gt hl]
      · refine (congrArg (fun z => _ ≫ _ ≫ z) (Category.comp_id _)).trans ?_
        refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
        refine (congrArg (fun z => _ ≫ z ≫ _)
          (ofCobordism_comp _ _ (isUndotted_stateSaddle h₁ hcov)
              (Cobordism.isUndotted_cupOn _ Unit))).trans ?_
        refine (congrArg (_ ≫ ·) (ofCobordism_comp _ V _ (isUndotted_relabel _ _))).trans ?_
        refine (ofCobordism_comp S₀ _ (isUndotted_relabel _ _) _).trans ?_
        exact Subtype.ext (congrArg (localClass _) ((Cobordism.assoc _ _ _).symm.trans
          (congrArg (Cobordism.comp · V) (Cobordism.assoc _ _ _).symm)))

end Canon.VirtualTangleDiagram

end
