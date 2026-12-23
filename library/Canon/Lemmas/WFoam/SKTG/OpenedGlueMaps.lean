import Canon.Lemmas.WFoam.SKTG.OpenedUnary

/-!
# The operations with two inputs on the diagrams with the closed components cut open

The operations with two inputs on each pair of kinds of knotted graphs act by bilinear maps of
the arrow diagrams with the closed components cut open, as soon as this holds for each
operation and each pair of graphs that it fits.

## Main results

* `WFoamB.SKTG.exists_openedGlue`: the maps for all operations and kinds.
-/

namespace WFoamB

open Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf ChordRel ChordSpace

variable {K : Type*} [Field K]

/-- A bilinear map acts as the operation `j` on the diagrams on the graphs `g` and `f`: on chord
diagrams, on Gauss diagrams with the boxes `X` when the values below a degree are images of
chord diagrams, and on arrow diagrams without closed components of which one has no arrows. -/
def ActsAs₂ (X : BoxValues K) (B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K) (j : Op₂)
    (g f : Diagram Unit) : Prop :=
  (∀ a b, IsChordDiagram a → IsChordDiagram b → SameEdges g a → SameEdges f b →
    B (openedAlphaMap K (ChordSpace.of K a)) (openedAlphaMap K (ChordSpace.of K b)) =
      openedAlphaMap K (ChordSpace.of K (glue j a b))) ∧
  (∀ a b : Diagram Bool, a.Valid → b.Valid → a.WenFree → b.WenFree → SameEdges g a →
    SameEdges f b → ∀ m, (∀ l < m, openedValue K X a l ∈ LinearMap.range (openedAlphaMap K) ∧
      openedValue K X b l ∈ LinearMap.range (openedAlphaMap K)) →
    openedValue K X (glue j a b) m =
      ∑ t ∈ Finset.antidiagonal m, B (openedValue K X a t.1) (openedValue K X b t.2)) ∧
  ∀ a b, IsChordDiagram a → IsChordDiagram b → SameEdges g a → SameEdges f b →
    g.loops = [] → f.loops = [] → (a.chords = [] ∨ b.chords = []) →
    B (toOpened K (ArrowSpace.of K true (toFoam a)))
        (toOpened K (ArrowSpace.of K true (toFoam b))) =
      toOpened K (ArrowSpace.of K true (openLoops (toFoam (glue j a b))))

variable [CharZero K]

/-- **The maps for all operations with two inputs**, given one for each operation and pair of
graphs that it fits. -/
theorem exists_openedGlue (W : ℕ → Series K 2) (C : Series K 1)
    (hglue : ∀ (j : Op₂) (g f : Diagram Unit), IsChordDiagram g → IsChordDiagram f →
      g.chords = [] → f.chords = [] → Fits j g f →
      ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K, ActsAs₂ (BoxValues.standard W C) B j g f) :
    ∃ B : Sym₂ → Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      (∀ (j : Sym₂) (p q : ℕ), ∀ x ∈ ChordSpace K j.1.2.1 p, ∀ y ∈ ChordSpace K j.1.2.2 q,
        openedAlphaMap K (ChordSpace.bin K j.1.1 x y) =
          B j (openedAlphaMap K x) (openedAlphaMap K y)) ∧
      (∀ (j : Sym₂) (a b : Diagram Bool), IsDiagram a → IsDiagram b →
        skeletonOf a = j.1.2.1.1 → skeletonOf b = j.1.2.2.1 → ∀ m,
        (∀ l < m, openedValue K (BoxValues.standard W C) a l ∈
            (LinearMap.range (openedAlphaMap K) : Set (Opened K)) ∧
          openedValue K (BoxValues.standard W C) b l ∈
            (LinearMap.range (openedAlphaMap K) : Set (Opened K))) →
        openedValue K (BoxValues.standard W C) (glue j.1.1 a b) m =
          ∑ t ∈ Finset.antidiagonal m, B j (openedValue K (BoxValues.standard W C) a t.1)
            (openedValue K (BoxValues.standard W C) b t.2)) ∧
      ∀ j : Sym₂, ∃ g f : Diagram Unit, (Quot.mk _ g : Skeleton) = j.1.2.1.1 ∧
        (Quot.mk _ f : Skeleton) = j.1.2.2.1 ∧
        ActsAs₂ (BoxValues.standard W C) (B j) j.1.1 g f := by
  have hrep : ∀ s : SKTG.Kind, ∃ g : Diagram Unit, IsChordDiagram g ∧ g.chords = [] ∧
      g.skeleton = g ∧ (Quot.mk _ g : Skeleton) = s.1 := fun s => by
    obtain ⟨g, hg, e⟩ := exists_on_kind s
    exact ⟨g.skeleton, isChordDiagram_skeleton hg, rfl, skeleton_skeleton g, e⟩
  choose g hg hgc hgg hgs using hrep
  have hex : ∀ j : Sym₂, ∃ B : Opened K →ₗ[K] Opened K →ₗ[K] Opened K,
      ActsAs₂ (BoxValues.standard W C) B j.1.1 (g j.1.2.1) (g j.1.2.2) := fun j =>
    hglue _ _ _ (hg _) (hg _) (hgc _) (hgc _) (fits_of_applies j.2
      ((congrArg (Quot.mk _) (hgg _)).trans (hgs _))
      ((congrArg (Quot.mk _) (hgg _)).trans (hgs _)))
  choose B hB using hex
  refine ⟨B, fun j p q x hx y hy => ?_, fun j a b ha hb hsa hsb m hm => ?_,
    fun j => ⟨_, _, hgs _, hgs _, hB j⟩⟩
  · induction hx using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | smul c u _ hu => simp only [map_smul, LinearMap.smul_apply, hu]
    | mem u hu =>
      induction hy using Submodule.span_induction with
      | zero => simp
      | add v w _ _ hv hw => simp only [map_add, hv, hw]
      | smul c v _ hv => simp only [map_smul, hv]
      | mem v hv =>
        obtain ⟨a, ⟨ha, hea⟩, -, rfl⟩ := hu
        obtain ⟨b, ⟨hb, heb⟩, -, rfl⟩ := hv
        rw [ChordSpace.bin_of K j.1.1 ha hb, chordBinary,
          if_pos (fits_of_applies j.2 hea heb), ← ChordSpace.of]
        exact ((hB j).1 a b ha hb (sameEdges_of_skeleton_eq ((hgs _).trans hea.symm))
          (sameEdges_of_skeleton_eq ((hgs _).trans heb.symm))).symm
  · have hw : ∀ {d : Diagram Bool} {s : SKTG.Kind}, IsDiagram d → skeletonOf d = s.1 →
        d.WenFree ∧ SameEdges (g s) d := fun {d s} hd hs => by
      refine ⟨(of_skeleton_isChordSkeleton hd.1 (hs ▸ exists_on_kind s)).2.1,
        sameEdges_of_skeleton_eq ((hgs s).trans ?_)⟩
      rw [← hs]
      unfold skeletonOf
      rw [proper_eq hd.1]
    exact (hB j).2.1 a b ha.1 hb.1 (hw ha hsa).1 (hw hb hsb).1 (hw ha hsa).2 (hw hb hsb).2 m hm

end SKTG

end WFoamB
