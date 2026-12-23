import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateBlocks

/-!
# Maps between blocks of matched states

A family of maps between the states of two blocks that commutes with every edge of the outer cube
commutes with the matrices of the two blocks, and anticommutes with them after the signs of the
number of outer crossings smoothed to `1`.
-/

namespace Canon

open BarNatan CategoryTheory

namespace BarNatan.UndottedCob

variable {k : Type*} [CommRing k] {n : ℕ} {S T : Smoothing n}

theorem isUndotted_addCircles {g : Cobordism S T} (hg : g.IsUndotted) (C : Type) [Fintype C]
    [DecidableEq C] : (g.addCircles C).IsUndotted := by
  intro p hp
  rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exacts [hg q hq, Cobordism.isUndotted_id _ q hq]

end BarNatan.UndottedCob

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {σ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)}
  {k : Type*} [CommRing k]

omit [Fintype O] in
theorem joinState_covBy_insert (hσ : ∀ i, o i ∉ σ) {B : Finset O} {i : O} (hi : i ∉ B) :
    D.joinState o σ B ⋖ D.joinState o σ (insert i B) :=
  (covBy_joinState_iff hσ).2 (Finset.covBy_insert hi)

/-- The edge from a state of a block that adds one outer crossing. -/
noncomputable def outerSaddle (hD : D.IsPlanar) (hσ : ∀ i, o i ∉ σ) (B : Finset O) {i : O}
    (hi : i ∉ B) :
    (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b) ⟶
      ⟨stateSmoothing hD (D.joinState o σ (insert i B))⟩ :=
  UndottedCob.ofCobordism (stateSaddle hD (joinState_covBy_insert hσ hi))
    (isUndotted_stateSaddle hD _)

/-- A place keeps to one component of the surface between two states. -/
theorem sameComponent_stateSaddle (hD : D.IsPlanar) {S S' : Finset (Fin D.numCrossings)}
    (h : S ⋖ S') (x : D.Place) :
    SameComponent (stateSaddle hD h).components
      (Sum.map id Sum.inr (stateAtom hD S x) : Atom (stateSmoothing hD S) (stateSmoothing hD S'))
      (Sum.inr (stateAtom hD S' x)) :=
  ⟨_, (mem_sweepComponents hD).2 ⟨Sum.map id Sum.inr (stateAtom hD S x), rfl⟩, by simp,
    by simp [atomPiece_stateAtom_source, atomPiece_stateAtom_target]⟩

variable {hD : D.IsPlanar} {hD' : D'.IsPlanar} {hσ : ∀ i, o i ∉ σ} {hσ' : ∀ i, o' i ∉ σ'}
  {φ : ∀ B, (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b) ⟶
    ⟨stateSmoothing hD' (D'.joinState o' σ' B)⟩}

theorem blockEntry_eq_outerSaddle (hD : D.IsPlanar) (hσ : ∀ i, o i ∉ σ) {B : Finset O} {i : O}
    (hi : i ∉ B) :
    (blockEntry o k hD σ σ B (insert i B) :
      (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b) ⟶
        ⟨stateSmoothing hD (D.joinState o σ (insert i B))⟩) =
      ((-1) ^ (B.filter fun j => j < i).card : k) • outerSaddle hD hσ B hi :=
  blockEntry_insert hD hσ hi _

/-- A family that commutes with the outer edges commutes with the matrices of the blocks. -/
theorem blockEntry_comp_diagonal (hσ : ∀ i, o i ∉ σ) (hσ' : ∀ i, o' i ∉ σ')
    (hφ : ∀ B i (hi : i ∉ B), outerSaddle hD hσ B hi ≫ φ (insert i B) =
      φ B ≫ outerSaddle hD' hσ' B hi) :
    blockEntry o k hD σ σ ≫ Mat_.diagonal φ = Mat_.diagonal φ ≫ blockEntry o' k hD' σ' σ' := by
  refine Mat_.hom_ext _ _ fun B B' => ?_
  refine (Mat_.comp_diagonal φ _ B B').trans
    (Eq.trans ?_ (Mat_.diagonal_comp φ _ B B').symm)
  by_cases h : B ⋖ B'
  · obtain ⟨i, hi, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    rw [blockEntry_eq_outerSaddle hD hσ hi, blockEntry_eq_outerSaddle hD' hσ' hi,
      Linear.smul_comp, Linear.comp_smul, hφ B i hi]
  · rw [blockEntry_of_not_covBy hD hσ h, blockEntry_of_not_covBy hD' hσ' h, Limits.zero_comp,
      Limits.comp_zero]

/-- With the signs of the outer states, such a family anticommutes with the matrices. -/
theorem blockEntry_anticomm (hσ : ∀ i, o i ∉ σ) (hσ' : ∀ i, o' i ∉ σ')
    (hφ : ∀ B i (hi : i ∉ B), outerSaddle hD hσ B hi ≫ φ (insert i B) =
      φ B ≫ outerSaddle hD' hσ' B hi) (m : ℕ) :
    blockEntry o k hD σ σ ≫ Mat_.diagonal (fun B => ((-1) ^ (B.card + m) : k) • φ B) +
      Mat_.diagonal (fun B => ((-1) ^ (B.card + m) : k) • φ B) ≫ blockEntry o' k hD' σ' σ' =
        0 := by
  refine Mat_.hom_ext _ _ fun B B' => ?_
  refine (Mat_.add_apply _ _ B B').trans ?_
  rw [Mat_.comp_diagonal, Mat_.diagonal_comp]
  show _ = (0 : (blockStates o k hD σ).X B ⟶ (blockStates o' k hD' σ').X B')
  by_cases h : B ⋖ B'
  · obtain ⟨i, hi, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    rw [blockEntry_eq_outerSaddle hD hσ hi, blockEntry_eq_outerSaddle hD' hσ' hi,
      Finset.card_insert_of_notMem hi, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul,
      Linear.smul_comp, hφ B i hi, smul_smul, smul_smul, ← add_smul, add_right_comm B.card 1 m,
      pow_succ]
    ring_nf
    simp
  · rw [blockEntry_of_not_covBy hD hσ h, blockEntry_of_not_covBy hD' hσ' h, Limits.zero_comp,
      Limits.comp_zero, add_zero]

namespace LocalMatch

variable {E : Type} [Fintype E] [DecidableEq E] (M : LocalMatch D D' o o' σ σ' E)

/-- The isomorphism between matched states. -/
noncomputable def iso (hD : D.IsPlanar) (hD' : D'.IsPlanar) (B : Finset O) :
    (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b) ≅
      ⟨(stateSmoothing hD' (D'.joinState o' σ' B)).addCircles E⟩ :=
  UndottedCob.relabelIso (M.circleEquiv hD hD' B) (M.matching_eq hD hD' B)

/-- Outer edges of matched states correspond. -/
theorem outerSaddle_comp_iso (hD : D.IsPlanar) (hD' : D'.IsPlanar) {B : Finset O} {i : O}
    (hi : i ∉ B) :
    outerSaddle hD M.outer B hi ≫ (M.iso (k := k) hD hD' (insert i B)).hom =
      (M.iso hD hD' B).hom ≫ UndottedCob.ofCobordism
        ((stateSaddle hD' (joinState_covBy_insert M.outer' hi)).addCircles E)
        (UndottedCob.isUndotted_addCircles (isUndotted_stateSaddle hD' _) E) := by
  refine (UndottedCob.ofCobordism_comp (stateSaddle hD (joinState_covBy_insert M.outer hi))
    (M.relabel hD hD' (insert i B)) (isUndotted_stateSaddle hD _)
    (UndottedCob.isUndotted_relabel _ _)).trans ?_
  refine Eq.trans ?_ (UndottedCob.ofCobordism_comp (M.relabel hD hD' B)
    ((stateSaddle hD' (joinState_covBy_insert M.outer' hi)).addCircles E)
    (UndottedCob.isUndotted_relabel _ _) _).symm
  exact Subtype.ext (congrArg (localClass (localRelations k))
    (M.relabel_comp_stateSaddle hD hD' (joinState_covBy_insert M.outer hi)
      (joinState_covBy_insert M.outer' hi)).symm)

omit [Fintype E] [DecidableEq E] in
variable (M₀ : LocalMatch D D' o o' σ σ' Empty) in
/-- The isomorphism between matched states without further circles. -/
noncomputable def iso₀ (hD : D.IsPlanar) (hD' : D'.IsPlanar) (B : Finset O) :
    (⟨stateSmoothing hD (D.joinState o σ B)⟩ : UndottedCob k b) ≅
      ⟨stateSmoothing hD' (D'.joinState o' σ' B)⟩ :=
  UndottedCob.relabelIso ((M₀.circleEquiv hD hD' B).trans (Equiv.sumEmpty _ _))
    (M₀.matching_eq hD hD' B)

omit [Fintype E] [DecidableEq E] in
/-- Surfaces between states matched without further circles that correspond piece by piece give
commuting edges. -/
theorem comp_iso₀_of_map (M₀ : LocalMatch D D' o o' σ σ' Empty) {τ : Finset (Fin D.numCrossings)}
    {τ' : Finset (Fin D'.numCrossings)} (M₁ : LocalMatch D D' o o' τ τ' Empty) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) {B B' : Finset O} (hB : D.joinState o σ B ⋖ D.joinState o τ B')
    (hB' : D'.joinState o' σ' B ⋖ D'.joinState o' τ' B')
    (hmap : (sweepComponents hD (D.joinState o σ B) (D.joinState o τ B')).map
        (ComponentData.map (atomMap
          (S := (stateSmoothing hD' (D'.joinState o' σ' B)).addCircles Empty)
          (T := (stateSmoothing hD' (D'.joinState o' τ' B')).addCircles Empty)
          (M₀.circleEquiv hD hD' B) (M₁.circleEquiv hD hD' B') id)) =
      (sweepComponents hD' (D'.joinState o' σ' B) (D'.joinState o' τ' B')).map
          (ComponentData.map (atomMap Sum.inl Sum.inl id)) +
        (Cobordism.idComponents (Smoothing.ofCircles Empty)).map
          (ComponentData.map (atomMap Sum.inr Sum.inr Fin.elim0))) :
    UndottedCob.ofCobordism (stateSaddle hD hB) (isUndotted_stateSaddle hD hB) ≫
        (M₁.iso₀ (k := k) hD hD' B').hom =
      (M₀.iso₀ hD hD' B).hom ≫
        UndottedCob.ofCobordism (stateSaddle hD' hB') (isUndotted_stateSaddle hD' hB') := by
  have h := congrArg (Multiset.map (ComponentData.map (atomMap
      (S := stateSmoothing hD' (D'.joinState o' σ' B))
      (T := stateSmoothing hD' (D'.joinState o' τ' B'))
      (Equiv.sumEmpty _ Empty) (Equiv.sumEmpty _ Empty) id))) hmap
  have h0 : Cobordism.idComponents (Smoothing.ofCircles Empty) = 0 := by
    simp [Cobordism.idComponents]
  rw [h0, Multiset.map_zero, add_zero, Multiset.map_map, Multiset.map_map] at h
  refine (UndottedCob.ofCobordism_comp _ _ _ (UndottedCob.isUndotted_relabel _ _)).trans ?_
  refine Eq.trans ?_ (UndottedCob.ofCobordism_comp _ _
    (UndottedCob.isUndotted_relabel _ _) _).symm
  refine Subtype.ext (congrArg (localClass (localRelations k)) (Cobordism.relabel_comp_eq _
    (M₀.matching_eq hD hD' B) _ (M₁.matching_eq hD hD' B')
    (stateSaddle hD hB) (stateSaddle hD' hB') ?_).symm)
  show sweepComponents hD' _ _ = _
  refine Eq.trans (Eq.trans ?_ h.symm) (Multiset.map_congr rfl fun p _ => ?_)
  · conv_lhs => rw [← Multiset.map_id' (sweepComponents hD' _ _)]
    exact Multiset.map_congr rfl fun p _ => by
      rw [Function.comp_apply, ComponentData.map_map]
      refine (ComponentData.map_id p).symm.trans ?_
      congr 1
      funext a
      rcases a with c | c | j <;> rfl
  · rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with c | c | j <;> rfl

omit [Fintype E] [DecidableEq E] in
/-- Outer edges of states matched without further circles correspond. -/
theorem outerSaddle_comp_iso₀ (M₀ : LocalMatch D D' o o' σ σ' Empty) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (B : Finset O) (i : O) (hi : i ∉ B) :
    outerSaddle hD M₀.outer B hi ≫ (M₀.iso₀ (k := k) hD hD' (insert i B)).hom =
      (M₀.iso₀ hD hD' B).hom ≫ outerSaddle hD' M₀.outer' B hi :=
  comp_iso₀_of_map M₀ M₀ hD hD' (joinState_covBy_insert M₀.outer hi)
    (joinState_covBy_insert M₀.outer' hi)
    ((isEdge_self M₀).map_sweepComponents M₀ M₀ hD hD' B (insert i B))

end LocalMatch

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {τ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)} {k : Type*} [CommRing k]

variable (k) in
/-- A block matched with the whole cube of a second code, as all states of that code. -/
noncomputable def matchedBlockIso (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o
        o' τ σ' Empty)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2) :
    blockStates o k hD τ ≅ allStates k hD' :=
  Mat_.diagonalIso (fun B => N.iso₀ (k := k) hD hD' B) ≪≫ wholeBlockIso k hD' hwhole

/-- A deformation retraction onto a block matched with the whole cube of a second code, as one
onto all states of that code. -/
noncomputable def matchedRetraction {hD : D.IsPlanar} (hD' : D'.IsPlanar)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o
        o' τ σ' Empty)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2)
    (T : DeformationRetraction (edgeMatrix k hD) (blockEntry o k hD τ τ)) :
    DeformationRetraction (edgeMatrix k hD) (edgeMatrix k hD') :=
  T.trans <| DeformationRetraction.ofIso (matchedBlockIso k hD hD' N hwhole) <| by
    refine Eq.trans ?_ (Category.assoc (Mat_.diagonal fun B => (N.iso₀ (k := k) hD hD' B).hom)
      (wholeBlockIso k hD' hwhole).hom (edgeMatrix k hD')).symm
    rw [← blockEntry_comp_wholeBlockIso, ← Category.assoc,
      ← blockEntry_comp_diagonal N.outer N.outer' (N.outerSaddle_comp_iso₀ hD hD'), Category.assoc]
    rfl

/-- The matrices of that retraction respect the degrees. -/
theorem supportedIn_matchedRetraction {hD : D.IsPlanar} (hD' : D'.IsPlanar)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o
        o' τ σ' Empty)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2)
    (T : DeformationRetraction (edgeMatrix k hD) (blockEntry o k hD τ τ))
    (hf : Mat_.SupportedIn D.stateDegree (fun B => D'.stateDegree (D'.joinState o' σ' B)) 0 T.f)
    (hg : Mat_.SupportedIn (fun B => D'.stateDegree (D'.joinState o' σ' B)) D.stateDegree 0 T.g)
    (hh : Mat_.SupportedIn D.stateDegree D.stateDegree (-1) T.h) :
    Mat_.SupportedIn D.stateDegree D'.stateDegree 0 (matchedRetraction hD' N hwhole T).f ∧
      Mat_.SupportedIn D'.stateDegree D.stateDegree 0 (matchedRetraction hD' N hwhole T).g ∧
      Mat_.SupportedIn D.stateDegree D.stateDegree (-1) (matchedRetraction hD' N hwhole T).h := by
  let deg : Finset O → ℤ := fun B => D'.stateDegree (D'.joinState o' σ' B)
  let e := Mat_.diagonalIso fun B => N.iso₀ (k := k) hD hD' B
  have he : Mat_.SupportedIn (M := blockStates o k hD τ) (N := blockStates o' k hD' σ') deg deg 0
      e.hom :=
    Mat_.supportedIn_diagonal _ fun B => (add_zero (deg B)).symm
  have he' : Mat_.SupportedIn (M := blockStates o' k hD' σ') (N := blockStates o k hD τ) deg deg 0
      e.inv :=
    Mat_.supportedIn_diagonal _ fun B => (add_zero (deg B)).symm
  have hι : Mat_.SupportedIn deg D'.stateDegree 0 (wholeBlockIso k hD' hwhole).hom :=
    supportedIn_stateSplitting_ι (loc := fun _ : Unit => σ') hD' hwhole D'.stateDegree ()
  have hπ : Mat_.SupportedIn D'.stateDegree deg 0 (wholeBlockIso k hD' hwhole).inv :=
    supportedIn_stateSplitting_π (loc := fun _ : Unit => σ') hD' hwhole D'.stateDegree ()
  refine ⟨hf.comp (he.comp hι (add_zero 0)) (add_zero 0),
    (hπ.comp he' (add_zero 0)).comp hg (add_zero 0), hh.add ?_⟩
  simp only [DeformationRetraction.ofIso_h, Limits.zero_comp, Limits.comp_zero]
  exact Mat_.supportedIn_zero

end VirtualTangleDiagram

end Canon
