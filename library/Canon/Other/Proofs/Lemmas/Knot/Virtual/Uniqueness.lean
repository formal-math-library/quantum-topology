import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Knot.Virtual.BigonDestabilisation
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CellularUnique
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GeneralPosition
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Destabilisation
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isomorphism
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationBigon
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationFirst
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationKink
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationSecond
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationThird
import Canon.Other.Proofs.Lemmas.Knot.Virtual.StableInvariance
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.BigonFaces
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Reduction

/-!
# Irreducible representatives of stable classes are unique

The diagrams of two irreducible pairs in one stable class are joined by moves of paired points
along which the complexity does not exceed that of the higher one. Each of these moves is
realised by an isotopy in the surface of that pair: its projection stays cellular, so two faces
never agree at a bigon to be erased, and the edges of a bigon to be added share a face.

## Main results

* `Canon.LinkInThickenedSurface.IsIrreducible.isCellular`;
* `Canon.LinkInThickenedSurface.isIsomorphic_of_isIrreducible`.
-/

noncomputable section

open Set Function Relation

namespace Canon

/-- A Gauss diagram is realised by paired points on circles that have room to spare. -/
theorem GaussDiagram.exists_realises_roundCircles (G : GaussDiagram) {N : ℕ}
    (hN : 2 * G.numArrows + 1 < N) : ∃ (A : PairedPoints (Fin G.numCircles × ZMod N))
      (f : Fin G.numArrows × Bool → Fin G.numCircles × ZMod N),
        A.Realises (roundCircles G.numCircles N) G f := by
  have : NeZero N := ⟨by omega⟩
  have horb : G.numCircles = numCircleOrbits (roundCircles G.numCircles N) :=
    (numCircleOrbits_roundCircles _ N).symm
  obtain ⟨f, hf, -⟩ := exists_extension (X := Fin G.numArrows × Bool)
    (roundCircles_injOn G.numCircles N)
    (by rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]; omega)
    G.next (((Nat.le_add_right _ _).trans G.numCircles_eq_numCircleOrbits.ge).trans horb.le)
    (Y := Empty) (f := Empty.elim) (e := Empty.elim) (h := Equiv.refl _)
    ⟨fun a => a.elim, fun a => a.elim⟩ ⟨fun a => a.elim, fun a => a.elim⟩
  exact (PairedPoints.exists_of_follows hf horb).imp fun A hA => ⟨f, hA⟩

namespace LinkInThickenedSurface

/-- A regular projection of an irreducible pair is cellular. -/
theorem IsIrreducible.isCellular {L : LinkInThickenedSurface} (hL : L.IsIrreducible)
    {G : GaussDiagram} (hG : G.IsGaussDiagramOf L.link) : L.link.IsCellular := by
  by_contra h
  obtain ⟨L', hL', -⟩ := exists_isDestabilisation_of_not_isCellular L G hG h
  exact hL L L' (.refl L) hL'

/-- A move of the diagram of a cellular link, read forwards, is realised by an isotopy. -/
theorem exists_isIsotopic_of_virtualStep {S : ClosedOrientedManifold 2} {M : SurfaceLink S}
    {G H : GaussDiagram} (hG : G.IsGaussDiagramOf M) (hc : M.IsCellular) (h : G.VirtualStep H) :
    ∃ M', M.IsIsotopic M' ∧ H.IsGaussDiagramOf M' := by
  rcases h with h | h | h | h
  · exact ⟨M, .refl _, hG.of_isIso h.symm⟩
  · exact hG.exists_isotopic_of_firstMove hc h
  · exact hG.exists_isotopic_of_secondMove hc h
  · exact hG.exists_isotopic_of_thirdMove hc h

open PairedPoints in
/-- A step of paired points that does not raise the complexity of the diagram of an irreducible
pair keeps the complexity and is realised by an isotopy. -/
theorem exists_isIsotopic_of_adjacent {P : Type} [Finite P] [DecidableEq P] {τ : Equiv.Perm P}
    {C D : PairedPoints P} {G : GaussDiagram} {f} {K : LinkInThickenedSurface}
    (hK : K.IsIrreducible) (hG : G.IsGaussDiagramOf K.link) (hf : C.Realises τ G f)
    (hstep : C.Adjacent D τ) (hle : D.complexity τ ≤ C.complexity τ) :
    D.complexity τ = C.complexity τ ∧ ∃ (M : SurfaceLink K.surface) (H : GaussDiagram)
      (f' : Fin H.numArrows × Bool → P), K.link.IsIsotopic M ∧ H.IsGaussDiagramOf M ∧
        D.Realises τ H f' := by
  have hc : K.link.IsCellular := hK.isCellular hG
  obtain ⟨H, f', hf'⟩ := exists_realises τ D
  rcases hstep with hstep | hstep
  · refine ⟨?_, ?_⟩
    · rcases hstep with h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨q, h⟩ | ⟨x, y, z, oT, oM, oB, h⟩
      · exact h.complexity_eq
      · exact h.complexity_eq
      · obtain ⟨X, Y, m, hb, he, -, -⟩ := h.exists_bigonFace (Γ := PUnit.{1})
        have hne : ¬ (C.face τ).SameCycle (C.turn (X.1, !X.2)) (C.turn (Y.1, !Y.2)) := fun e => by
          obtain ⟨L₁, L₂, h₁, h₂⟩ :=
            exists_isDestabilisation_of_bigon_sameFace hG hc hf h hb he e
          exact hK L₁ L₂ h₁ h₂
        rw [he]
        exact hb.complexity_erase_eq hne
      · exact h.complexity_eq
      · exact h.complexity_eq
    · obtain ⟨M, hM, hHM⟩ := exists_isIsotopic_of_virtualStep hG hc (hstep.virtualStep hf hf')
      exact ⟨M, H, f', hM, hHM, hf'⟩
  · rcases hstep with h | ⟨t, h⟩ | ⟨t, h⟩ | ⟨q, h⟩ | ⟨x, y, z, oT, oM, oB, h⟩
    · exact ⟨h.complexity_eq.symm, K.link, G, f, .refl _, hG, hf.of_sameCrossings h.symm⟩
    · obtain ⟨M, hM, hHM⟩ := hG.exists_isotopic_of_addKink (hf'.isFirstMove_of_kink h hf)
      exact ⟨h.complexity_eq.symm, M, H, f', hM, hHM, hf'⟩
    · obtain ⟨X, Y, m, hb, he, -, -⟩ := h.exists_bigonFace (Γ := PUnit.{1})
      have hne : ¬ (D.face τ).SameCycle (D.turn (X.1, !X.2)) (D.turn (Y.1, !Y.2)) := fun e =>
        ((he ▸ hb.complexity_erase_lt e).trans_le hle).false
      obtain ⟨M, hM, hHM⟩ := SurfaceLink.exists_isotopic_of_addBigon hG hf hf' h hb he
        (he ▸ hb.sameCycle_erase hne)
      exact ⟨(he ▸ hb.complexity_erase_eq hne).symm, M, H, f', hM, hHM, hf'⟩
    · obtain ⟨g, hg⟩ := hf'.exists_of_slideData h
      exact ⟨h.complexity_eq.symm, K.link, H, f', .refl _, hG.of_isIso (hg.isIso hf), hf'⟩
    · obtain ⟨M, hM, hHM⟩ := exists_isIsotopic_of_virtualStep hG hc (Step.virtualStep
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, h.symm⟩)))) hf hf')
      exact ⟨h.complexity_eq.symm, M, H, f', hM, hHM, hf'⟩

open PairedPoints in
/-- An irreducible pair is isomorphic to any other one whose diagram is reached from its own with
no greater complexity. -/
theorem isIsomorphic_of_reaches {P : Type} [Finite P] [DecidableEq P] {τ : Equiv.Perm P}
    {A B : PairedPoints P} {G G' : GaussDiagram} {f f'} {K K' : LinkInThickenedSurface}
    (hK : K.IsIrreducible) (hK' : K'.IsIrreducible) (hG : G.IsGaussDiagramOf K.link)
    (hG' : G'.IsGaussDiagramOf K'.link) (hA : A.Realises τ G f) (hB : B.Realises τ G' f')
    (hle : B.complexity τ ≤ A.complexity τ) (h : Reaches τ A B) : K.IsIsomorphic K' := by
  have hp := exists_path_complexity_le_max h
  rw [max_eq_left hle] at hp
  suffices key : ∀ C, ReflTransGen (fun C D => C.Adjacent D τ ∧
      C.complexity τ ≤ A.complexity τ ∧ D.complexity τ ≤ A.complexity τ) A C →
      C.complexity τ = A.complexity τ ∧
        ∃ (N : LinkInThickenedSurface) (H : GaussDiagram) (g : _),
        K.IsIsomorphic N ∧ H.IsGaussDiagramOf N.link ∧ C.Realises τ H g by
    obtain ⟨-, N, H, g, hN, hH, hg⟩ := key B hp
    exact hN.trans (isIsomorphic_of_isCellular N K' H G' hH hG' (hg.isIso hB)
      ((hK.of_isIsomorphic hN).isCellular hH) (hK'.isCellular hG'))
  intro C hp
  induction hp with
  | refl => exact ⟨rfl, K, G, f, .refl K, hG, hA⟩
  | @tail C D _ hs ih =>
    obtain ⟨hcC, N, H, g, hN, hH, hg⟩ := ih
    obtain ⟨hcD, M, H', g', hM, hH', hg'⟩ := exists_isIsotopic_of_adjacent
      (hK.of_isIsomorphic hN) hH hg hs.1 (hs.2.2.trans hcC.ge)
    exact ⟨hcD.trans hcC, N.replaceLink M hM, H', g',
      hN.trans (N.isIsomorphic_replaceLink hM), hH', hg'⟩

open PairedPoints in
/-- Two irreducible pairs in one stable class are isomorphic. -/
theorem isIsomorphic_of_isIrreducible
    {L L' : LinkInThickenedSurface} (hL : L.IsIrreducible) (hL' : L'.IsIrreducible)
    (h : L.IsStablyEquivalent L') : L.IsIsomorphic L' := by
  obtain ⟨M, G, hM, hG⟩ := L.link.exists_isIsotopic_isGaussDiagramOf
  obtain ⟨M', G', hM', hG'⟩ := L'.link.exists_isIsotopic_isGaussDiagramOf
  have hv := h.isVirtuallyEquivalent hM hM' hG hG'
  have h₁ := L.isIsomorphic_replaceLink hM
  have h₂ := L'.isIsomorphic_replaceLink hM'
  obtain ⟨m, hm⟩ := hv.exists_boundedPath
  set N := 2 * max m G.numArrows + 2
  have : NeZero N := ⟨by omega⟩
  obtain ⟨A, f, hA⟩ := G.exists_realises_roundCircles (N := N) (by omega)
  obtain ⟨B, f', hAB, hB'⟩ := exists_reaches_of_boundedPath (roundCircles_injOn G.numCircles N)
    (by omega) hm hA
  refine h₁.trans (IsIsomorphic.trans ?_ h₂.symm)
  rcases le_total (B.complexity (roundCircles G.numCircles N))
      (A.complexity (roundCircles G.numCircles N)) with hle | hle
  · exact isIsomorphic_of_reaches (hL.of_isIsomorphic h₁)
      (hL'.of_isIsomorphic h₂) hG hG' hA hB' hle hAB
  · refine (isIsomorphic_of_reaches (hL'.of_isIsomorphic h₂)
      (hL.of_isIsomorphic h₁) hG' hG hB' hA hle ?_).symm
    exact ReflTransGen.mono (fun _ _ e => e.symm) _ _ (reflTransGen_swap.2 hAB)

/-- Every stable class has an irreducible representative. -/
theorem exists_isIrreducible (L : LinkInThickenedSurface) :
    ∃ L', L.IsStablyEquivalent L' ∧ L'.IsIrreducible := by
  induction hn : L.descent using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  by_cases hL : L.IsIrreducible
  · exact ⟨L, .refl L, hL⟩
  · simp only [IsIrreducible, not_forall, not_not] at hL
    obtain ⟨L₁, L₂, h₁, h₂⟩ := hL
    obtain ⟨L', hL', hirr⟩ := ih _ (hn ▸ h₁.descent_eq ▸ h₂.descent_lt) L₂ rfl
    exact ⟨L', .trans _ _ _ (.rel _ _ (Or.inr (Or.inl h₁)))
      (.trans _ _ _ (.rel _ _ (Or.inr (Or.inr h₂))) hL'), hirr⟩

end LinkInThickenedSurface

end Canon
