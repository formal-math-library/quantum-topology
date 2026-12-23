import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Renumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.SlidDots

/-!
# Renumberings are of the flat kind

An equivalence of degree zero relative to a matching of all pieces carries every dot over the disc
to a dot and has an inverse of the same sort. So over crossingless pieces of one arc with circles it
is of the flat kind of either side.

## Main results

* `DiscCut.IsRenumberingMap.exists_isFlatMap`.
-/

noncomputable section

open CategoryTheory MvPolynomial Opposite

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

namespace DiscCut

open TotalClasses Marking

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' : LinkDiagram}
  {C : DiscCut A D} {C' : DiscCut A D'} {n : ℕ} {h : C.SharesPieces C'}
  [IsEmpty (Fin C.disc.numCrossings)] [IsEmpty (Fin C'.disc.numCrossings)]

/-- **A renumbering is of the flat kind of either side**, of degree zero, over crossingless pieces
of one arc with circles. -/
theorem IsRenumberingMap.exists_isFlatMap {φ : GradedMap n D D'} (hφ : IsRenumberingMap h φ)
    (hn : 1 ≤ n) (side : Bool) (hone : numArcs C.disc.isInward = 1) :
    ∃ f, IsFlatMap hn side 0 h f ∧ (replacement h).Induces n 0 f φ := by
  obtain ⟨hp, M, hle, hall, f, hf, hind⟩ := hφ
  have hl := C.filling.lift_mono C'.filling h.isInward_tangle_eq (funext fun o => o.elim0) hle
  have hT := isTotal_replacementWith (h := h) hall
  let L₁ := replacementWith h M
  let I := innerTangle h
  have hpure := isPure_of_replacementWith hle hall hf
  have hfc : (replacement h).IsChainMap n 0 0 f :=
    (isHomotopyEquivalence_of_replacementWith hle hf).1
  obtain ⟨hf₁, g, hg₁, hgf, hfg⟩ := hf
  -- the inverse is a multiple of the renaming back, so pure
  have hT' : L₁.symm.IsTotal :=
    ⟨hT.crossings_symm, hT.crossings, hT.marks_symm, hT.marks, hT.arcs_symm, hT.arcs⟩
  have hgpure : I.target.IsPure I.source g := by
    obtain ⟨a, -, rfl⟩ := hT'.exists_eq_smul_renameChains (n := n) (f := g)
      ⟨hg₁, f, hf₁, hfg, hgf⟩
    refine TangleEmbedding.IsPure.smul ?_ a
    exact InnerTangle.isPure_of_le I.symm (σ := L₁.symm.crossings) (τ := L₁.symm.marks)
      (α := L₁.symm.arcs) (hσ := L₁.symm.isPositive_eq) (hslot := L₁.symm.slot_eq)
      (harc := L₁.symm.arc_eq) (PEquiv.symm_le_symm hl.1) (PEquiv.symm_le_symm hl.2.1)
      (PEquiv.symm_le_symm hl.2.2) (fun x => Option.isSome_iff_ne_none.1 (hT'.crossings x))
      (fun x => Option.isSome_iff_ne_none.1 (hT'.marks x))
      (fun x => Option.isSome_iff_ne_none.1 (hT'.arcs x))
      (hT'.isHomotopyEquivalence_renameChains n).1.1
      ⟨_, (LinkMarking.renameChains_baseChain hT'.relabelling).trans
        I.source.extend_vacuum.symm⟩
  have hgc : (replacement h).symm.IsChainMap n 0 0 g :=
    hg₁.restrict (L := L₁.symm) (hσ := PEquiv.symm_le_symm hl.1)
      (hslot := (replacement h).symm.slot_eq) (harc := (replacement h).symm.arc_eq)
      (PEquiv.symm_le_symm hl.2.1) (PEquiv.symm_le_symm hl.2.2)
  have hhg : I.totalClass hfc ≫ I.symm.totalClass hgc =
      dot (⟨_, minimal C.disc⟩ : TotalClasses _ n) 1 := by
    refine I.totalClass_comp_symm hfc hgc (add_zero 0) hpure
      (by rw [add_zero]; exact hasTotalDegree_one) ?_
    have t := hgf.restrict (L := L₁.source) (σ := (replacement h).source.crossings)
      (τ := (replacement h).source.marks) (α := (replacement h).source.arcs)
      (hσ := PEquiv.trans_le_trans hl.1 (PEquiv.symm_le_symm hl.1))
      (hslot := (replacement h).source.slot_eq) (harc := (replacement h).source.arc_eq)
      (PEquiv.trans_le_trans hl.2.1 (PEquiv.symm_le_symm hl.2.1))
      (PEquiv.trans_le_trans hl.2.2 (PEquiv.symm_le_symm hl.2.2))
    rw [add_zero, map_one, show LinkMarking.scale (replacement h).marking 1 = LinearMap.id from
      LinearMap.ext fun v => one_smul _ v]
    exact t
  have hgh : I.symm.totalClass hgc ≫ I.totalClass hfc =
      dot (⟨_, minimal C'.disc⟩ : TotalClasses _ n) 1 := by
    refine I.symm.totalClass_comp_symm hgc hfc (add_zero 0) hgpure
      (by rw [add_zero]; exact hasTotalDegree_one) ?_
    have t := hfg.restrict (L := L₁.symm.source) (σ := (replacement h).symm.source.crossings)
      (τ := (replacement h).symm.source.marks) (α := (replacement h).symm.source.arcs)
      (hσ := PEquiv.trans_le_trans (PEquiv.symm_le_symm hl.1) hl.1)
      (hslot := (replacement h).symm.source.slot_eq) (harc := (replacement h).symm.source.arc_eq)
      (PEquiv.trans_le_trans (PEquiv.symm_le_symm hl.2.1) hl.2.1)
      (PEquiv.trans_le_trans (PEquiv.symm_le_symm hl.2.2) hl.2.2)
    rw [add_zero, map_one, show LinkMarking.scale (replacement h).symm.marking 1 = LinearMap.id
      from LinearMap.ext fun v => one_smul _ v]
    exact t
  have hto : DotsGoToDots (I.totalClass hfc) := by
    rintro (i | j)
    · rcases InnerTangle.eq_none_or_exists_mem_symm hl.2.1
        ((I.marks_eq_none_iff _).2 ⟨i, rfl⟩) with h₀ | ⟨y, hy, hy'⟩
      · exact absurd h₀ (Option.isSome_iff_ne_none.1 (hT.marks _))
      · obtain ⟨i', rfl⟩ := (I.marks_symm_eq_none_iff y).1 hy'
        exact ⟨.inl i', I.dot_comp_totalClass_of_mem hfc (hf₁.1.1 _ _ hy)⟩
    · exact ⟨.inr j, I.dot_comp_totalClass_of_mem hfc (hf₁.1.1 _ _ (hl.2.1 _ _ (I.boundary_mem j)))⟩
  have hfrom : DotsComeFromDots (I.totalClass hfc) := by
    rintro (i | j)
    · rcases InnerTangle.eq_none_or_exists_mem_symm (PEquiv.symm_le_symm hl.2.1)
        ((I.marks_symm_eq_none_iff _).2 ⟨i, rfl⟩) with h₀ | ⟨y, hy, hy'⟩
      · exact absurd h₀ (Option.isSome_iff_ne_none.1 (hT.marks_symm _))
      · obtain ⟨i', rfl⟩ := (I.marks_eq_none_iff y).1 hy'
        exact ⟨.inl i', I.dot_comp_totalClass_of_mem hfc
          (hf₁.1.1 _ _ ((PEquiv.mem_iff_mem _).1 hy))⟩
    · exact ⟨.inr j, I.dot_comp_totalClass_of_mem hfc (hf₁.1.1 _ _ (hl.2.1 _ _ (I.boundary_mem j)))⟩
  have hhom : IsHomogeneousClass ((0 : ℕ) : ZMod 2) (((n : ℤ) - 1) * (0 : ℕ))
      (I.totalClass hfc) := by
    rw [Nat.cast_zero, Nat.cast_zero, mul_zero]
    exact ⟨_, I.isTotalMorphism_component hfc, rfl⟩
  have hhom' : IsHomogeneousClass ((0 : ℕ) : ZMod 2) (((n : ℤ) - 1) * (0 : ℕ))
      (I.symm.totalClass hgc) := by
    rw [Nat.cast_zero, Nat.cast_zero, mul_zero]
    exact ⟨_, I.symm.isTotalMorphism_component hgc, rfl⟩
  have key : ∀ p, p = 0 → ∀ hc : (replacement h).IsChainMap n p 0 f,
      IsFlatClass hn side 0 (I.totalClass hc) := by
    rintro p rfl hc
    have := isFlatClass_of_reversible (hn := hn) (side := side) hone h.2 (Nat.zero_le 1) hhom hhom'
      one_ne_zero one_ne_zero (P := 1) (P' := 1) (by simp) (by simp) hhg hgh
      (by cases side <;> simpa using ‹_›)
    simpa using this
  exact ⟨f, ⟨⟨hp.symm ▸ hfc, hpure⟩, key _ hp _⟩, hind⟩

end DiscCut

end Canon.LinkHomology.KhovanovRozansky

end
