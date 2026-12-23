import Canon.Lemmas.StatementNotions.PLBlobs.Polytopes
import Canon.Lemmas.StatementNotions.PLFields.Functions
import Canon.Lemmas.StatementNotions.PLManifold.Interval

/-!
# Functions on manifolds with blobs

## Main results

* `PLBlob.isCut_functions`: a function splits along every blob.
* `PLBlob.exists_blob_not_surjective`: half of the interval is a blob.
-/

open Function

namespace PLBlob

variable {n k : ℕ} {T : Type} [Inhabited T]

/-- Functions split along every gluing decomposition. -/
theorem exists_splits_functions {M W : Manifold k} (h : GluingSequence M W)
    (w : (functions n T).Field W) : ∃ m, (functions n T).Splits h w m := by
  induction h with
  | homeo e => exact ⟨⟨w.1 ∘ e, w.2⟩, rfl⟩
  | glue g h ih =>
    obtain ⟨z, hz⟩ := ih w
    exact ⟨⟨z.1 ∘ g.proj, z.2⟩, z, hz, rfl⟩

/-- A function splits along every blob. -/
theorem isCut_functions {X : Manifold (k + 1)} {Q : Finset (Blob X)} {b : Blob X}
    (hQ : ∀ c ∈ Q, c = b) (x : (functions n T).Field X) : (functions n T).IsCut Q x := by
  obtain ⟨M, h, hb⟩ := b.isPart_map
  obtain ⟨m, hm⟩ := exists_splits_functions h x
  exact ⟨M, h, m, hm, fun c hc => hQ c hc ▸ hb⟩

/-- The lower half of the interval is a blob. -/
theorem exists_blob_not_surjective : ∃ b : Blob interval, ¬Surjective b.map := by
  obtain ⟨p, q, -, -, h⟩ := interval.exists_isCover_halves
  obtain ⟨b, e, hb⟩ := Blob.exists_of_isPart (p := interval.lowerHalf) ⟨.refl _⟩
    (h.isDecomposition.isPart true)
  refine ⟨b, fun h => ?_⟩
  obtain ⟨y, hy⟩ := h (interval.mk 1 (by simp))
  have h1 : interval.coord (interval.lowerHalf (e y)) ≤ 2⁻¹ := interval.range_lowerHalf.le ⟨_, rfl⟩
  rw [show interval.lowerHalf (e y) = b.map y from congrFun hb y, hy, interval.coord_mk] at h1
  norm_num at h1

end PLBlob
