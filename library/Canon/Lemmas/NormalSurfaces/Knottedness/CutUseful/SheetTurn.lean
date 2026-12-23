/-
The lakes at a vertex of a sheet follow each other round it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedKey
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SheetHalf
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SheetVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# Turning round a vertex of a sheet

Turning from a dart of a sheet across an edge inside it leads along the chain of edges that
leaves the sheet at the vertex, so every lake dart at the vertex is reached from the sheet by
turning.

## Main results

* `PatternedComplex.HasSheetVertices.sameCycle_turn`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {S : Finset (Fin C.size)}

/-- The darts that a chain reaches are left by sheet darts in one turn cycle. -/
private theorem exists_sameCycle_of_endSetoid (hS : C.IsLakeSheet S) (hb : C.HasSteadyBridges)
    {u : Fin C.size} (hu : u ∈ S) {x : Fin C.size} (hx : C.endSetoid (C.rot u) x) :
    ∃ v ∈ S, C.rot v = x ∧ C.turn.SameCycle u v := by
  have hlake : ∀ v ∈ S, C.kind v ≠ .glued := fun v hv => by
    rw [hS.kind_eq v hv]
    decide
  have hstep : ∀ v ∈ S, C.kind (C.flip v) = .glued →
      C.turn v ∈ S ∧ C.rot (C.turn v) = C.flip (C.glue (C.rot v)) := fun v hv hf => by
    have hm := hb.boundaryMate_eq_flip_glue_flip (hlake v hv) hf
    have hg : C.kind (C.rot v) = .glued := by
      rwa [← C.next_flip, next_apply, C.kind_next]
    have h1 : C.turn v = C.rot (C.glue (C.flip v)) := by
      rw [turn_apply, hm, C.next_flip]
    refine ⟨?_, ?_⟩
    · rw [turn_apply, hm, hS.pushable.next_mem, hS.pushable.flip_glue_mem, C.flip_flip]
      exact hv
    · have h2 := next_inv_glue hg
      rw [Perm.inv_eq_iff_eq] at h2
      have h3 : C.next (C.flip v) = C.rot v := C.next_flip v
      have h4 : C.next (C.glue (C.rot v)) = C.glue (C.flip v) := by
        rw [← h3]
        exact C.next_glue_next _ hf
      rw [h1, ← h4, next_apply, C.rot_rot_rot]
  have key : ∀ a b, C.endSetoid a b →
      ((∃ v ∈ S, C.rot v = a ∧ C.turn.SameCycle u v) ↔
        ∃ v ∈ S, C.rot v = b ∧ C.turn.SameCycle u v) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨hk, rfl⟩ := hab
      constructor
      · rintro ⟨v, hv, rfl, huv⟩
        obtain ⟨h1, h2⟩ := hstep v hv (by rwa [← C.next_flip, next_apply, C.kind_next] at hk)
        exact ⟨C.turn v, h1, h2, huv.trans ⟨1, by rw [zpow_one]⟩⟩
      · rintro ⟨v, hv, hva, huv⟩
        -- the dart turned from
        have hp : C.next⁻¹ v ∈ S := by
          rw [← hS.pushable.next_mem]
          rwa [show C.next (C.next⁻¹ v) = v from C.next.apply_symm_apply v]
        have hid : C.next (C.flip (C.rot v)) = C.flip (C.next⁻¹ v) := by
          rw [C.next_flip, next_inv_apply, C.flip_flip, eq_comm, Perm.inv_eq_iff_eq, C.rot_rot_rot]
        have hfp : C.kind (C.flip (C.next⁻¹ v)) = .glued := by
          rw [← hid, next_apply, C.kind_next, hva, C.flip_flip, C.kind_glue, hk]
        set w := C.turn⁻¹ v with hw
        have hwv : C.turn w = v := C.turn.apply_symm_apply v
        have hwm : w = C.boundaryMate (C.next⁻¹ v) := by
          rw [hw, Perm.inv_eq_iff_eq, turn_apply, boundaryMate_boundaryMate]
          exact (C.next.apply_symm_apply v).symm
        have hm := hb.boundaryMate_eq_flip_glue_flip (hlake _ hp) hfp
        have hwS : w ∈ S := by
          rw [hwm, hm, hS.pushable.flip_glue_mem, C.flip_flip]
          exact hp
        have hwf : C.kind (C.flip w) = .glued := by
          rw [hwm, hm, C.flip_flip, C.kind_glue, hfp]
        have h2 := (hstep w hwS hwf).2
        rw [hwv, hva] at h2
        refine ⟨w, hwS, (C.glue.injective (C.flip.injective h2)).symm,
          huv.trans (Perm.SameCycle.symm ⟨1, ?_⟩)⟩
        rw [zpow_one, hwv]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ hx).1 ⟨u, hu, rfl, Perm.SameCycle.refl _ _⟩

/-- **Lake darts at a vertex of the sheet are turned to from it.** -/
theorem HasSheetVertices.sameCycle_turn (hv : C.HasSheetVertices S) (hS : C.IsLakeSheet S)
    (hb : C.HasSteadyBridges) {d e : Fin C.size} (hd : C.kind d = .lake) (he : e ∈ S)
    (hde : C.vertexSetoid d e) : C.turn.SameCycle d e := by
  have hde' : C.vertexSetoid e d := Setoid.symm' _ hde
  by_cases hdS : d ∈ S
  · obtain ⟨v, -, hvd, hev⟩ := exists_sameCycle_of_endSetoid hS hb he
      (hv.sheet e he d hdS hde')
    obtain rfl : v = d := C.rot.injective hvd
    exact hev.symm
  by_cases hfS : C.flip d ∈ S
  · obtain ⟨v, -, hvd, hev⟩ := exists_sameCycle_of_endSetoid hS hb he
      (hv.beside e he d hfS hde')
    obtain rfl : v = C.rot d := C.rot.injective hvd
    refine Perm.SameCycle.trans ⟨1, ?_⟩ hev.symm
    rw [zpow_one, turn_apply, boundaryMate_eq_flip (by rw [hd]; decide)
      (by rw [hS.kind_eq _ hfS]; decide), C.next_flip]
  · obtain ⟨v, hvS, hvd, hev⟩ := exists_sameCycle_of_endSetoid hS hb he
      (hv.off e he d hdS hfS hde')
    refine Perm.SameCycle.symm (hev.trans ⟨1, ?_⟩)
    have hf : C.kind (C.flip v) ≠ .glued := by
      rw [← C.kind_next (C.flip v), ← next_apply, C.next_flip, hvd, hd]
      decide
    rw [zpow_one, turn_apply, boundaryMate_eq_flip (by rw [hS.kind_eq v hvS]; decide) hf,
      C.next_flip, hvd]

end NormalSurfaces.Knottedness.PatternedComplex
