/-
Moves of marked codes and chains of their reductions.
-/
import Canon.Lemmas.Reidemeister.Weighted.MarkedTriangle

/-!
# Chains of marked codes

Labelled moves through marked codes with planar rest join the reductions by weighted moves.

## Main results

* `Reidemeister.Markers.joined_of_labelledMove`, `Reidemeister.Markers.joined_of_labelledChain`.
-/

namespace Reidemeister

namespace Markers

variable {Λ : Type*} [DecidableEq Λ] {μ : Markers Λ}

/-- **A move of marked codes** joins the reductions. -/
theorem joined_of_labelledMove {X Y : LabelledCode Λ} (h : LabelledMove X Y) (hX : μ.Marks X)
    (hY : μ.Marks Y) : μ.Joined X Y := by
  cases h with
  | relabel G hG lab hlab e hG' hlab' =>
    refine joined_of_isRemoval_nil (f := e) ⟨List.nodup_nil,
      ⟨e.injective, fun p => ?_, fun c => ?_, rfl⟩, fun c => ?_, fun q => ?_⟩ hX hY
    · simp
    · simp
    · exact iff_of_false (by simp) fun hc => hc (e.symm c) (e.apply_symm_apply c)
    · simp
  | kink G₀ hG₀ G hG lab hlab f x u hu hemb hf hlab₀ =>
    refine joined_of_kink (f := f) (x := x) (u := u) ⟨List.nodup_singleton x, ?_, fun c => ?_,
      fun q => rfl⟩ hX hY hu
    · simpa using hemb
    · rw [List.mem_singleton]
      exact hf c
  | bigon G₀ hG₀ G hG lab hlab f x y par hs hu hl hemb hf hlab₀ =>
    refine joined_of_bigon (f := f) (x := x) (y := y) (par := par) ⟨?_, ?_, fun c => ?_,
      fun q => rfl⟩ hX hY hs hu hl
    · simpa using fun e : x = y => hs (congrArg G.sgn e)
    · simpa using hemb
    · simpa using hf c
  | triangle G hG lab hlab x y z dT dM dB htri hG' hlab' =>
    exact joined_triangleFlip htri hX

/-- Every marked code is joined to itself. -/
theorem Joined.refl {X : LabelledCode Λ} (hX : μ.Marks X) : μ.Joined X X :=
  ⟨Iff.rfl, fun _ _ h h' => h.reducedChain hX h'⟩

/-- Joined codes are joined in either direction. -/
theorem Joined.symm {X Y : LabelledCode Λ} (h : μ.Joined X Y) : μ.Joined Y X :=
  ⟨h.1.symm, fun _ _ hY hX => Relation.EqvGen.symm _ _ (h.2 _ _ hX hY)⟩

/-- Joined codes compose, through a marked code with planar rest. -/
theorem Joined.trans {X Y Z : LabelledCode Λ} (hY : μ.Marks Y) (hR : μ.HasPlanarRest Y)
    (h : μ.Joined X Y) (h' : μ.Joined Y Z) : μ.Joined X Z := by
  refine ⟨h.1.trans h'.1, fun X' Z' hX' hZ' => ?_⟩
  obtain ⟨l, -, hl, -⟩ := id hX'
  obtain ⟨l', hl'⟩ := h.1.1 ⟨l, hl⟩
  obtain ⟨Y', hY'⟩ := exists_reduced hY hR hl'
  exact (h.2 _ _ hX' hY').trans _ _ _ (h'.2 _ _ hY' hZ')

/-- **A chain of moves through marked codes with planar rest** joins the reductions. -/
theorem joined_of_labelledChain {X Y : LabelledCode Λ}
    (h : LabelledChain (fun Z => μ.Marks Z ∧ μ.HasPlanarRest Z) X Y) (hX : μ.Marks X)
    (hR : μ.HasPlanarRest X) : μ.Joined X Y := by
  suffices key : ((μ.Marks X ∧ μ.HasPlanarRest X) ↔ (μ.Marks Y ∧ μ.HasPlanarRest Y)) ∧
      (μ.Marks X → μ.HasPlanarRest X → μ.Joined X Y) from key.2 hX hR
  clear hX hR
  induction h with
  | rel X Y h =>
    exact ⟨iff_of_true h.1 h.2.1, fun hX _ => joined_of_labelledMove h.2.2 hX h.2.1.1⟩
  | refl X => exact ⟨Iff.rfl, fun hX _ => Joined.refl hX⟩
  | symm X Y _ ih =>
    refine ⟨ih.1.symm, fun hY hRY => ?_⟩
    obtain ⟨hX, hRX⟩ := ih.1.2 ⟨hY, hRY⟩
    exact (ih.2 hX hRX).symm
  | trans X Y Z _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hX hRX => ?_⟩
    obtain ⟨hY, hRY⟩ := ih.1.1 ⟨hX, hRX⟩
    exact (ih.2 hX hRX).trans hY hRY (ih'.2 hY hRY)

end Markers

end Reidemeister
