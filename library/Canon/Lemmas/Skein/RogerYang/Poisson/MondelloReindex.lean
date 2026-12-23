/-
Mondello's bracket depends only on the sides of the triangulation.
-/
import Canon.Teichmuller.MondelloBracket

/-!
# Renaming faces in Mondello's bracket

The next corner, the generalized angles and the bracket of Mondello of an ideal triangulation only
read which edge each side is.  So two triangulations with the same sides, up to renaming the
faces, have the same bracket; the surfaces need not be the same.

## Main statements

* `Skein.RogerYang.Poisson.cornerSucc_reindex`: the next corner.
* `Skein.RogerYang.Poisson.generalizedAngle_reindex`: the generalized angles.
* `Skein.RogerYang.Poisson.mondelloBracket_reindex`: the bracket.
-/

open Function Teichmuller

noncomputable section

namespace Skein.RogerYang.Poisson

variable {S S' F F' E : Type*} [TopologicalSpace S] [TopologicalSpace S']
  {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S' F' E} {ε : F' ≃ F}

/-- **The next corner commutes with a renaming of the faces.** -/
theorem cornerSucc_reindex (hside : ∀ f k, T'.side f k = T.side (ε f) k) :
    Semiconj (Prod.map ε id) (cornerSucc T') (cornerSucc T) := by
  intro p
  have hiff : ∀ q, Surface.CornerGlued T'.side q p ↔
      Surface.CornerGlued T.side (Prod.map ε id q) (Prod.map ε id p) := fun q => by
    simp [Surface.CornerGlued, hside, Prod.ext_iff]
  by_cases h : ∃ q, Surface.CornerGlued T.side q (Prod.map ε id p)
  · have h' : ∃ q, Surface.CornerGlued T'.side q p := by
      obtain ⟨q, hq⟩ := h
      exact ⟨(ε.symm q.1, q.2), (hiff _).2 (by simpa using hq)⟩
    rw [cornerSucc, cornerSucc, dif_pos h, dif_pos h']
    obtain ⟨a1, a2⟩ := (hiff _).1 h'.choose_spec
    obtain ⟨b1, b2⟩ := h.choose_spec
    rcases T.side_le_two (Prod.map ε id h'.choose) h.choose
      ((Prod.map ε id p).1, (Prod.map ε id p).2 + 2) (a2.trans b2.symm) b2 with e | e | e
    · exact e
    · exact absurd e b1
    · exact absurd e a1
  · rw [cornerSucc, cornerSucc, dif_neg h, dif_neg fun ⟨q, hq⟩ => h ⟨_, (hiff q).1 hq⟩]

/-- **The generalized angles after a renaming of the faces.** -/
theorem generalizedAngle_reindex (hside : ∀ f k, T'.side f k = T.side (ε f) k) (y : E → ℝ)
    (p q : F' × Fin 3) :
    generalizedAngle T' y p q = generalizedAngle T y (Prod.map ε id p) (Prod.map ε id q) := by
  have hit := fun m => ((cornerSucc_reindex hside).iterate_right m).eq p
  have hiff : ∀ m, (cornerSucc T)^[m] (Prod.map ε id p) = Prod.map ε id q ↔
      (cornerSucc T')^[m] p = q := fun m => by
    rw [← hit, (ε.injective.prodMap injective_id).eq_iff]
  classical
  by_cases h : ∃ m, (cornerSucc T')^[m] p = q
  · have h' : ∃ m, (cornerSucc T)^[m] (Prod.map ε id p) = Prod.map ε id q :=
      h.imp fun m => (hiff m).2
    rw [generalizedAngle, generalizedAngle, dif_pos h, dif_pos h',
      Nat.find_congr' (hq := h') fun {m} => (hiff m).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hit]
    simp [cornerLength, hside]
  · rw [generalizedAngle, generalizedAngle, dif_neg h,
      dif_neg fun ⟨m, hm⟩ => h ⟨m, (hiff m).1 hm⟩]

/-- **Mondello's bracket depends only on the sides, up to a renaming of the faces.** -/
theorem mondelloBracket_reindex [Fintype F] [Fintype F'] [Fintype E] [DecidableEq E]
    (hside : ∀ f k, T'.side f k = T.side (ε f) k) (y : E → ℝ) (f g : (E → ℝ) → ℂ) :
    mondelloBracket T' y f g = mondelloBracket T y f g := by
  unfold mondelloBracket
  congr 1
  refine Fintype.sum_equiv (ε.prodCongr (Equiv.refl _)) _ _ fun p => ?_
  refine Fintype.sum_equiv (ε.prodCongr (Equiv.refl _)) _ _ fun q => ?_
  rw [generalizedAngle_reindex hside, generalizedAngle_reindex hside, hside, hside]
  rfl

end Skein.RogerYang.Poisson
