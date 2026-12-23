/-
Cylinders glued from two adjacent ones.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.Lemmas.StatementNotions.PLCollar.Examples
import Canon.StatementNotions.PLUnion

/-!
# Gluing cylinders

## Main results

* `PLBlob.Manifold.exists_gluedAlong_cylinder`: a cylinder is glued from two adjacent ones.
-/

open Set

namespace PLBlob

/-- **A cylinder is glued from two adjacent ones** along the common end. -/
theorem Manifold.exists_gluedAlong_cylinder {k : ℕ} (Y : Manifold k) {a b c : ℝ} (hab : a < b)
    (hbc : b < c) : ∃ G : GluedAlong (Y.cylinder (.mk hab)) (Y.cylinder (.mk hbc)) Y
      (Y.cylinder (.mk (hab.trans hbc))), Manifold.incl _ ∘ G.left.incl = Y.cylinderEnd _ ∧
        Manifold.incl _ ∘ G.right.incl = Y.cylinderStart _ := by
  obtain ⟨p, hp⟩ := Y.exists_endPart (.mk hab) (m := ⟨b, right_mem_Icc.2 hab.le⟩) (.inr rfl)
  obtain ⟨p', hp'⟩ := Y.exists_endPart (.mk hbc) (m := ⟨b, left_mem_Icc.2 hbc.le⟩) (.inl rfl)
  obtain ⟨e, e', he, he', h⟩ := Y.exists_isCover_cylinder hab hbc
  obtain rfl : p.incl = e := (Manifold.incl_injective _).comp_left (hp.trans he.symm)
  obtain rfl : p'.incl = e' := (Manifold.incl_injective _).comp_left (hp'.trans he'.symm)
  exact ⟨⟨p, p', _, _, h.isPL_left, h.isPL_right, h.injective_left, h.injective_right, h.mem_or_mem,
    h.eq_iff⟩, he, he'⟩

end PLBlob
