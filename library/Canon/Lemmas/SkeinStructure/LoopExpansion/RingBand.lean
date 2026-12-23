import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.PairingJoin
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Product
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingStep
import Canon.Lemmas.StrandChord.ClosureExpChord
import Canon.Lemmas.StrandChord.BraidRep

/-!
# Diagrams on strands beside a colour, and bands

The chord diagrams on strands are diagrams on these strands, and diagrams beside a colour.

## Main definitions

* `SkeinStructure.LoopExpansion.besideColourHom T`: the diagrams on strands beside a colour.
* `SkeinStructure.LoopExpansion.besideColourSeries`: the same for series of chord diagrams.

## Main statements

* `SkeinStructure.LoopExpansion.component_exp_smul_band`: the terms of the exponential of the
  chord of a band.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace GradedCompletion StrandChord StrandChord.CompletedChordAlgebra

variable (k : Type*) [Field k] [CharZero k] (T : Type) [DecidableEq T]

/-- Strands alone are strands or plain colours. -/
instance strandsFact : Fact (∀ t : T, (fun _ : T => SiteKind.interval) t = SiteKind.interval ∨
    (fun _ : T => SiteKind.interval) t = SiteKind.asterisk) :=
  ⟨fun _ => Or.inl rfl⟩

/-- The diagrams on strands as diagrams beside a colour. -/
def besideColourHom : TangleSpace k (fun _ : T => SiteKind.interval) →ₐ[k]
    TangleSpace k (besideColour T) :=
  AlgHom.ofLinearMap
    (embedSites k (fun _ : T => SiteKind.interval) (besideColour T) Beads.isPartialInv_some
      besideColour_some)
    ((embedSites_of k _ (besideColour T) Beads.isPartialInv_some besideColour_some _).trans
      (of_iso (k := k) (TangleDiagram.iso_embedSites_empty _ Beads.isPartialInv_some)))
    (embedSites_mul k _ (besideColour T) Beads.isPartialInv_some besideColour_some)

omit [CharZero k] [DecidableEq T] in
/-- The degree is kept. -/
theorem besideColourHom_mem_degreePart {d : ℕ} {x : TangleSpace k (fun _ : T => SiteKind.interval)}
    (hx : x ∈ degreePart k (fun _ : T => SiteKind.interval) d) :
    besideColourHom k T x ∈ degreePart k (besideColour T) d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    exact Submodule.subset_span ⟨D.embedSites Beads.isPartialInv_some, hD,
      embedSites_of k _ (besideColour T) Beads.isPartialInv_some besideColour_some D⟩
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | smul r a _ ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

omit [CharZero k] [DecidableEq T] in
/-- Diagrams on strands have no legs at the colour. -/
theorem legFree_besideColourHom (x : TangleSpace k (fun _ : T => SiteKind.interval)) :
    legFree (besideColour T) none (Or.inl (besideColour_none T)) (besideColourHom k T x) =
      besideColourHom k T x :=
  legFree_embedSites_of_eq_none k _ (besideColour T) Beads.isPartialInv_some besideColour_some
    (Or.inl (besideColour_none T)) rfl x

variable [Algebra ℚ k] [Fintype T] (b : T → Option (Fin 1))

omit [CharZero k] in
/-- The terms of the exponential of a multiple of the chord of a band. -/
theorem component_exp_smul_band (c : k) (n : ℕ) :
    component (ChordAlgebra.degreePart k T) n
        (pull k b (GradedCompletion.exp (c • ofDiagram k (Diagram.chord (0 : Fin 1) 0)))) =
      (algebraMap ℚ k (n.factorial : ℚ)⁻¹ * c ^ n) •
        ChordAlgebra.pull k b (ChordAlgebra.of k (Fin 1) (Diagram.chord 0 0) ^ n) := by
  have h := component_exp_smul_sum_ofDiagram_chord (R := k) ({0} : Finset (Fin 1)) c n
  rw [Finset.sum_singleton, Finset.sum_singleton] at h
  rw [CompletedChordAlgebra.pull, component_map, h, smul_pow, map_smul, map_smul, smul_smul]

variable {k T}

/-- A series of chord diagrams on the strands as a series beside the colour. -/
def besideColourSeries :
    CompletedChordAlgebra k T →ₐ[k] GradedCompletion (degreePart k (besideColour T)) :=
  GradedCompletion.map ((besideColourHom k T).comp (strandClassHom k T)) fun _ _ hx =>
    besideColourHom_mem_degreePart k T (strandClass_mem_degreePart k _ (fun _ => Or.inl rfl) hx)

omit [CharZero k] [Algebra ℚ k] [Fintype T] in
/-- The terms of a series of chord diagrams beside the colour. -/
theorem component_besideColourSeries (x : CompletedChordAlgebra k T) (d : ℕ) :
    component (degreePart k (besideColour T)) d (besideColourSeries x) =
      besideColourHom k T (strandClassHom k T (component (ChordAlgebra.degreePart k T) d x)) :=
  component_map _ _ d x

end SkeinStructure.LoopExpansion

end
