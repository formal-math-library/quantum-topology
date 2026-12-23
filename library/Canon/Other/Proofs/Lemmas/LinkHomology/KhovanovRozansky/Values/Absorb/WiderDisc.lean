import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.RimScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.SaddleReturn

/-!
# Maps of a small disc that are not null over a larger one

A map that is null over a larger disc stays null there after composition with any map back. So
where the composite is, up to homotopy, one that is not null over the larger disc, neither is the
map. A saddle there and back is `π_{n-1}` in two ends, which is not null over a larger disc where
every strand reaches the rim and the tangle has non-null scalars.

## Main results

* `DiagramMatching.not_isNullHomotopic_restrict_of_comp`;
* `DiagramMatching.not_isNullHomotopic_restrict_of_comp'`;
* `DiagramMatching.HasPair.not_isNullHomotopic_restrict`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

open MvPolynomial

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ} {p p' : ZMod 2} {q q' : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain}
  {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}

/-- A map is not null over a larger disc if a map back after it is, up to homotopy, one that is
not null there. -/
theorem not_isNullHomotopic_restrict_of_comp (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)
    (hg : L.symm.IsChainMap n p' q' g) {h : L.marking.Chain →ₗ[ℚ] L.marking.Chain}
    (hcomp : L.source.IsNullHomotopic n (p + p') (q + q') (g ∘ₗ f - h))
    (hh : ¬ (L.restrict σ τ α hσ hslot harc).source.IsNullHomotopic n (p + p') (q + q') h) :
    ¬ (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n p q f := fun hnull => by
  let M := L.restrict σ τ α hσ hslot harc
  have hg' : M.symm.IsChainMap n p' q' g :=
    hg.restrict (L := L.symm) (hσ := PEquiv.symm_le_symm hσ) (hslot := M.symm.slot_eq)
      (harc := M.symm.arc_eq) (PEquiv.symm_le_symm hτ) (PEquiv.symm_le_symm hα)
  have t₁ : M.source.IsNullHomotopic n (p + p') (q + q') (g ∘ₗ f) :=
    hg'.comp_isNullHomotopic (L := M) (L' := M.symm) rfl hnull
  have t₂ : M.source.IsNullHomotopic n (p + p') (q + q') (g ∘ₗ f - h) :=
    hcomp.restrict (L := L.source) (hσ := PEquiv.trans_le_trans hσ (PEquiv.symm_le_symm hσ))
      (hslot := M.source.slot_eq) (harc := M.source.arc_eq)
      (PEquiv.trans_le_trans hτ (PEquiv.symm_le_symm hτ))
      (PEquiv.trans_le_trans hα (PEquiv.symm_le_symm hα))
  exact hh (Eq.mp (congrArg (M.source.IsNullHomotopic n _ _) (sub_sub_cancel _ h)) (t₁.sub t₂))

/-- A map is not null over a larger disc if after a map back it is, up to homotopy, one that is
not null there. -/
theorem not_isNullHomotopic_restrict_of_comp' (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)
    (hg : L.symm.IsChainMap n p' q' g) {h : L.marking'.Chain →ₗ[ℚ] L.marking'.Chain}
    (hcomp : L.symm.source.IsNullHomotopic n (p' + p) (q' + q) (f ∘ₗ g - h))
    (hh : ¬ (L.restrict σ τ α hσ hslot harc).symm.source.IsNullHomotopic n (p' + p) (q' + q) h) :
    ¬ (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n p q f := fun hnull => by
  let M := L.restrict σ τ α hσ hslot harc
  have hg' : M.symm.IsChainMap n p' q' g :=
    hg.restrict (L := L.symm) (hσ := PEquiv.symm_le_symm hσ) (hslot := M.symm.slot_eq)
      (harc := M.symm.arc_eq) (PEquiv.symm_le_symm hτ) (PEquiv.symm_le_symm hα)
  have t₁ : M.symm.source.IsNullHomotopic n (p' + p) (q' + q) (f ∘ₗ g) :=
    hnull.comp (L := M.symm) (L' := M) rfl hg'
  have t₂ : M.symm.source.IsNullHomotopic n (p' + p) (q' + q) (f ∘ₗ g - h) :=
    hcomp.restrict (L := L.symm.source)
      (hσ := PEquiv.trans_le_trans (PEquiv.symm_le_symm hσ) hσ)
      (hslot := M.symm.source.slot_eq) (harc := M.symm.source.arc_eq)
      (PEquiv.trans_le_trans (PEquiv.symm_le_symm hτ) hτ)
      (PEquiv.trans_le_trans (PEquiv.symm_le_symm hα) hα)
  exact hh (Eq.mp (congrArg (M.symm.source.IsNullHomotopic n _ _) (sub_sub_cancel _ h))
    (t₁.sub t₂))

/-- **A saddle is not null over a larger disc** all of whose strands reach the rim, without free
circle and with non-null scalars of degree `n - 1`. -/
theorem HasPair.not_isNullHomotopic_restrict {j : Fin 2 → Fin L.marking.arcs.length}
    {x : Fin 4 → L.marking.InternalMark} (h : L.HasPair j x)
    {j' : Fin 2 → Fin L.marking'.arcs.length} {z : Fin 4 → L.marking'.InternalMark}
    (h' : L.symm.HasPair j' z) (hz : ∀ i, z (Equiv.swap 1 3 i) ∈ L.marks (x i)) (hn : 0 < n)
    (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs) {b : ℕ} {T T' : VirtualTangleDiagram b}
    {ν : Marking T} {ν' : Marking T'} (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν')
    [IsEmpty (Fin T.numFreeCircles)]
    (hrim : ∀ z, ∃ o, generatedSetoid T.edge T.opposite z (Sum.inr o))
    (hT : HasNonNullScalars n T) (hx : ∀ i, x i ∈ Set.range J.source.mark)
    (hf : L.IsChainMap n 1 ((n : ℤ) - 1) f) (hfne : ¬ L.IsNullHomotopic n 1 ((n : ℤ) - 1) f)
    (hg : L.symm.IsChainMap n 1 ((n : ℤ) - 1) g)
    (hgne : ¬ L.symm.IsNullHomotopic n 1 ((n : ℤ) - 1) g) :
    ¬ (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n 1 ((n : ℤ) - 1) f := by
  obtain ⟨r, hr, hcomp⟩ := h.exists_comp_eq_scale h' hz hn hf hfne hg hgne
  have e₁ : (1 : ZMod 2) + 1 = 0 := by decide
  have e₂ : ((n : ℤ) - 1) + ((n : ℤ) - 1) = 2 * ((n : ℤ) - 1) := by ring
  refine not_isNullHomotopic_restrict_of_comp hτ hα hg (by rw [e₁, e₂]; exact hcomp) ?_
  rw [e₁, e₂]
  intro hnull
  obtain ⟨m, hm⟩ := hx 3
  obtain ⟨m', hm'⟩ := hx 1
  refine J.not_isNullHomotopic_scale_arcPolynomial n hn hrim hT m m' ?_
  rw [hm, hm']
  refine Eq.mp (congrArg ((L.restrict σ τ α hσ hslot harc).source.IsNullHomotopic n 0 _) ?_)
    (hnull.smul r⁻¹)
  refine LinearMap.ext fun (v : L.marking.Chain) => ?_
  show r⁻¹ • (r • arcPolynomial (n - 1) (X (x 3)) (X (x 1)) : L.marking.Ring) • v =
    (arcPolynomial (n - 1) (X (x 3)) (X (x 1)) : L.marking.Ring) • v
  rw [smul_assoc, smul_smul, inv_mul_cancel₀ hr, one_smul]

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
