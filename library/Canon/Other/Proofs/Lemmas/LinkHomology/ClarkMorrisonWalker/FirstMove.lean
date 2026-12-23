import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseComposite
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.KinkEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveScalars

/-!
# The maps of first moves

If at each state a comparison makes of the formal entry of a first move a unit times the surface
of the move, these units are one, since both kinds of entries commute with the old edges and only
zero kills an edge followed by a formal entry, whose retraction splits it. So the move has exactly
one map, which is that unit times the lift of the formal one, of degree zero and with a homotopy
inverse of degree zero.

## Main results

* `ClarkMorrisonWalker.FormalComparison.exists_moveMap_one_of_kinkEntries`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram} (M : ReidemeisterOneData D D')

namespace KinkPoints

variable (R)

/-- The oriented resolution of the kink is the one that the formal map hits. -/
theorem kinkState_eq_ite (B : Finset (Fin D.numCrossings)) :
    kinkState M B =
      if (M.s : ℕ) % 2 = 0 then B.image M.old else insert M.crossing (B.image M.old) := by
  rw [kinkState, isPositive_crossing M]
  by_cases hs : (M.s : ℕ) % 2 = 0 <;> simp [hs]

/-- The height is kept. -/
theorem stateHeight_kinkState (B : Finset (Fin D.numCrossings)) :
    stateHeight D' (kinkState M B) = stateHeight D B := by
  have hn : D'.numNegative = D.numNegative + if (M.s : ℕ) % 2 = 0 then 0 else 1 := M.numSigns.2
  rw [stateHeight, stateHeight, card_kinkState, hn, isPositive_crossing M]
  by_cases hs : (M.s : ℕ) % 2 = 0 <;> simp [hs]

theorem formalEntry_eq_zero_of_ne {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} (h : B' ≠ kinkState M B) :
    M.formalEntry R hD hD' B B' = 0 := by
  rw [kinkState_eq_ite] at h
  by_cases hs : (M.s : ℕ) % 2 = 0
  · exact M.formalEntry_of_even_ne R hD hD' hs B (by rwa [if_pos hs] at h)
  · exact M.formalEntry_of_odd_ne R hD hD' hs B (by rwa [if_neg hs] at h)

variable {R}

/-- The seams of a map of a first move are the vertical ones. -/
theorem eq_kinkMate {B : Finset (Fin D.numCrossings)}
    {mate : StateMark D B ⊕ StateMark D' (kinkState M B) →
      StateMark D B ⊕ StateMark D' (kinkState M B)}
    (hm : IsSeamPairing (S := disorientedSmoothing D B)
      (T := disorientedSmoothing D' (kinkState M B)) mate)
    (hv : IsVerticalOn M.old Set.univ mate) : mate = kinkMate M B := by
  have hl : ∀ m, mate (inl m) = inr (markEquiv M B m) := fun m => by
    obtain ⟨m', hm', hc, ht⟩ := hv m trivial
    exact hm'.trans (congrArg inr (Prod.ext (Subtype.ext hc) ht : m' = markEquiv M B m))
  funext x
  rcases x with m | m
  · exact hl m
  · obtain ⟨n, rfl⟩ := (markEquiv M B).surjective m
    rw [← hl n]
    refine (hm.1 (inl n)).trans ?_
    rw [hl n]
    exact congrArg inl ((markEquiv M B).symm_apply_apply n).symm

/-- The entries of a map of a first move are the surfaces of the move and zero elsewhere. -/
theorem mapEntry_of_isDisorientedMoveMap {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.one M).IsDisorientedMoveMap φ) (B : Finset (Fin D.numCrossings)) :
    mapEntry φ B (kinkState M B) = kinkHom M B R ω ∧
      ∀ B', B' ≠ kinkState M B → mapEntry φ B B' = 0 := by
  refine ⟨?_, fun B' hne => ?_⟩
  · have hx := hφ.2 B (kinkState M B)
    rw [IsKinkEntry] at hx
    obtain ⟨mate, hm, hv, hx⟩ := if_pos (c := kinkState M B = _) rfl ▸ hx
    obtain rfl := eq_kinkMate M hm hv
    exact hx
  · have hx := hφ.2 B B'
    rw [IsKinkEntry] at hx
    rw [if_neg (by exact hne)] at hx
    exact hx

end KinkPoints

namespace FormalComparison

open KinkPoints

variable {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive] [G.Linear R]
  [BarNatan.IsValueFaithful G]
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  (κ : FormalComparison G hD) (κ' : FormalComparison G hD')
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

omit [G.Additive] [Functor.Linear R G] in
/-- Only zero kills an edge followed by the formal entry of a first move. -/
theorem eq_zero_of_smul_edgeEntry_comp_formalEntry {B C : Finset (Fin D.numCrossings)}
    (hBC : B ⋖ C) {c : R}
    (hc : G.map (c • (edgeMatrix R hD B C ≫ M.formalEntry R hD hD' C (kinkState M C))) = 0) :
    c = 0 := by
  obtain ⟨T, -, -, -, hT⟩ := M.exists_retraction R hD hD'
  have hone : M.formalEntry R hD hD' C (kinkState M C) ≫ T.f (kinkState M C) C = 𝟙 _ := by
    have h₁ := congrFun (congrFun T.g_f C) C
    erw [Mat_.comp_apply, Mat_.id_apply_self, Finset.sum_eq_single (kinkState M C)
      (fun B' _ hne => (congrArg (· ≫ _) ((hT C B').trans
        (formalEntry_eq_zero_of_ne R M hne))).trans Limits.zero_comp)
      (fun hn => absurd (Finset.mem_univ _) hn), hT] at h₁
    exact h₁
  refine eq_zero_of_smul_edgeEntry R (hD := hD) hBC
    (BarNatan.IsValueFaithful.localValue_eq_zero (G := G) _ ?_)
  have := congrArg (· ≫ G.map (T.f (kinkState M C) C)) hc
  rw [← G.map_comp, Linear.smul_comp, Category.assoc, hone, Category.comp_id,
    Limits.zero_comp] at this
  exact this

/-- A first move has exactly one map, of degree zero and with a homotopy inverse of degree zero,
and it is a unit times the lift of the formal one, if at each state the formal entry is made a
unit times the surface of the move. -/
theorem exists_moveMap_one_of_kinkEntries (hω : (ω : R) ^ 2 = -1)
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (n : ℤ) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R n X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω n _ _)
    (hentry : ∀ B, ∃ u : Rˣ, κ.entry κ' (M.formalEntry R hD hD' B (kinkState M B)) =
      (u : R) • kinkHom M B R ω) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.one M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.one M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      (∀ φ' : disorientedComplex D h ⟶ disorientedComplex D' h',
        (ReidemeisterMove.one M).IsDisorientedMoveMap φ' → φ' = φ) ∧
      ∃ (v : Rˣ) (φ₀ : _), (ReidemeisterMove.one M).IsFormalMoveMap R hD hD' φ₀ ∧
        φ = κ.lift (κ'.scale v) φ₀ := by
  obtain ⟨⟨φ₀, hφ₀, hdeg⟩, ψ₀, hψ₀, hdeg'⟩ :=
    (ReidemeisterMove.one M).exists_isFormalMoveMap R hD hD'
  have hlift : ∀ (κ₁ : FormalComparison G hD') B,
      mapEntry (κ.lift κ₁ (h := h) (h' := h') φ₀) B (kinkState M B) =
        κ.entry κ₁ (M.formalEntry R hD hD' B (kinkState M B)) := fun κ₁ B =>
    (dif_pos (stateHeight_kinkState M B)).trans ((κ.lift_f_apply κ₁ φ₀ _ _ _).trans
      (congrArg (κ.entry κ₁) (hφ₀ _ ⟨B, rfl⟩ ⟨_, stateHeight_kinkState M B⟩)))
  have hzero : ∀ (κ₁ : FormalComparison G hD') B B', B' ≠ kinkState M B →
      mapEntry (κ.lift κ₁ (h := h) (h' := h') φ₀) B B' = 0 := fun κ₁ B B' hne => by
    by_cases hr : stateHeight D' B' = stateHeight D B
    · refine (dif_pos hr).trans ((κ.lift_f_apply κ₁ φ₀ _ _ _).trans ?_)
      exact (congrArg (κ.entry κ₁) ((hφ₀ _ ⟨B, rfl⟩ ⟨B', hr⟩).trans
        (formalEntry_eq_zero_of_ne R M hne))).trans (κ.entry_zero κ₁)
    · exact mapEntry_eq_zero _ hr
  choose u hu using hentry
  -- the units at the ends of an edge agree
  have hstep : ∀ B a, a ∉ B → u (insert a B) = u B := fun B a ha => by
    have hsum := sum_mapEntry_comp_edgeMap (κ.lift κ' (h := h) (h' := h') φ₀) B
      (kinkState M (insert a B))
    rw [Finset.sum_eq_single (kinkState M B)
        (fun B' _ hne => by rw [hzero κ' B B' hne, Limits.zero_comp])
        (fun hn => absurd (Finset.mem_univ _) hn),
      Finset.sum_eq_single (insert a B)
        (fun A _ hne => by
          rw [hzero κ' A _ fun e => hne (Finset.Subset.antisymm
            ((kinkState_subset_iff M _ _).1 e.ge) ((kinkState_subset_iff M _ _).1 e.le)),
            Limits.comp_zero])
        (fun hn => absurd (Finset.mem_univ _) hn), hlift, hlift, hu, hu, Linear.smul_comp,
      kinkHom_comp_edgeMap, ← Linear.comp_smul, ← sub_eq_zero, ← Preadditive.comp_sub,
      ← sub_smul, Linear.comp_smul] at hsum
    refine (Units.ext (sub_eq_zero.1 ?_)).symm
    refine eq_zero_of_smul_edgeEntry_comp_formalEntry M (G := G) (hD' := hD')
      (Finset.covBy_insert ha)
      (κ.map_smul_eq_zero_of_smul_entry κ' ?_)
    rw [κ.entry_comp κ κ', κ.entry_edgeMatrix, hu, Linear.comp_smul, smul_smul, mul_comm,
      ← smul_smul, hsum, smul_zero]
  have hconst : ∀ B, u B = u ∅ := fun B => by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih => rw [hstep B a ha, ih]
  let v : Rˣ := (u ∅)⁻¹
  have hentries : ∀ B, mapEntry (κ.lift (κ'.scale v) (h := h) (h' := h') φ₀) B (kinkState M B) =
      kinkHom M B R ω := fun B => by
    rw [hlift, κ.entry_scale κ', hu, hconst, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
  have hmove : (ReidemeisterMove.one M).IsDisorientedMoveMap
      (κ.lift (κ'.scale v) (h := h) (h' := h') φ₀) := by
    refine ⟨hω, fun B B' => ?_⟩
    by_cases e : B' = kinkState M B
    · subst e
      rw [hentries]
      exact isKinkEntry_kinkState M B R ω
    · rw [IsKinkEntry, if_neg (by exact e)]
      exact hzero _ B B' e
  obtain ⟨H₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp (m := .one M) hφ₀ hψ₀
  obtain ⟨H₂⟩ :=
    ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_inverse_comp_one (M := M) hφ₀ hψ₀
  obtain ⟨ψ, hψ, K₁, K₂⟩ := κ.exists_homotopy_inverse (κ'.scale v) (h := h) (h' := h')
    ⟨φ₀, ψ₀, H₁, H₂⟩
  refine ⟨_, hmove, κ.isHomogeneous_lift_of_isHomogeneousMap _ hG (by rwa [add_zero]),
    ⟨ψ, ⟨_, hmove, K₁, K₂⟩, hψ ▸
      (κ'.scale v).isHomogeneous_lift_of_isHomogeneousMap κ hG (by rwa [add_zero])⟩,
    fun φ' hφ' => hom_ext_mapEntry fun B B' => ?_, v, φ₀, hφ₀, rfl⟩
  obtain ⟨hk, hk₀⟩ := mapEntry_of_isDisorientedMoveMap M hφ' B
  by_cases e : B' = kinkState M B
  · subst e
    exact hk.trans (hentries B).symm
  · exact (hk₀ B' e).trans (hzero _ B B' e).symm

end FormalComparison

end Canon.ClarkMorrisonWalker

end
