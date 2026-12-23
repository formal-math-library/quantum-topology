import Canon.Lemmas.StatementNotions.PLBlobs.Polytopes
import Canon.Lemmas.StatementNotions.PLBlobs.Push
import Canon.Lemmas.StatementNotions.PLManifold.Interval

/-!
# The reflection of the interval moves blobs

## Main results

* `PLBlob.exists_push_ne`: a homeomorphism takes a blob of the interval to another one.
-/

namespace PLBlob

/-- The reflection of the interval takes its lower half to another blob. -/
theorem exists_push_ne : ∃ (e : interval.Homeo interval) (b : Blob interval),
    b.push (GluingSequence.homeo e).isPart_proj ≠ b := by
  let r := interval.affine (-1) 1 (by norm_num) (by norm_num)
  have hr (t) : r (r t) = t := interval.ext (by simp [r])
  have hPL : IsPL r := interval.isPL_affine _ _
  obtain ⟨_, _, -, -, hc⟩ := interval.exists_isCover_halves
  obtain ⟨b, g, hb⟩ := Blob.exists_of_isPart (p := interval.lowerHalf) ⟨.refl _⟩
    (hc.isDecomposition.isPart true)
  refine ⟨⟨⟨⟨r, r, hr, hr⟩, hPL.continuous, hPL.continuous⟩, hPL, hPL⟩, b, fun h => ?_⟩
  obtain ⟨k, hk⟩ := (Blob.push_eq_iff _).1 h
  let y := g.symm (interval.mk 0 (by simp))
  have h0 : interval.coord (b.map (k y)) = interval.coord (r (b.map y)) :=
    congrArg interval.coord (congrFun hk y)
  rw [← hb, Function.comp_apply, Function.comp_apply, g.apply_symm_apply, interval.coord_affine,
    interval.coord_lowerHalf, interval.coord_lowerHalf, interval.coord_mk] at h0
  linarith [(interval.coord_mem (g (k y))).2]

end PLBlob
