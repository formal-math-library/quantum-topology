/-
A 2–3 move does not change the triangulated space.
-/
import Canon.Lemmas.RefinedNotions.TetrahedralMoves.Exchange
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Edges

/-!
# The spaces of a 2–3 move

Two ideal triangulations that differ by a 2–3 move triangulate homeomorphic spaces.  The
homeomorphism keeps the coordinates of the points in all tetrahedra that are not exchanged.

## Main results

* `RefinedNotions.TetrahedralMoves.exists_homeomorph_of_twoThreeMove`
-/

open Set Equiv TuraevViro TuraevViro.GluedTetrahedra ComparisonTheorems.IdealTriangulation

namespace RefinedNotions.TetrahedralMoves

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- The vertex `v` of the bipyramid is ideal. -/
def IsIdealName (v : Fin 5) : Prop :=
  ∃ k a, m.newLabel k a = v ∧ T'.ideal (m.newTet k) a

theorem ideal_oldTet_iff (j : Fin 2) (a : Fin 4) :
    T.ideal (m.oldTet j) a ↔ IsIdealName m (m.oldLabel j a) := by
  refine ⟨fun h => ?_, fun ⟨k, b, hb, h⟩ => (m.ideal_bipyramid j a k b hb).1 h⟩
  obtain ⟨k, hk⟩ : ∃ k, m.oldLabel j a ≠ missedNew k := by
    generalize m.oldLabel j a = v
    revert v
    decide
  have := m.newLabel_newVertex hk
  exact ⟨k, _, this, (m.ideal_bipyramid j a k _ this).2 h⟩

theorem ideal_newTet_iff (k : Fin 3) (a : Fin 4) :
    T'.ideal (m.newTet k) a ↔ IsIdealName m (m.newLabel k a) := by
  refine ⟨fun h => ⟨k, a, rfl, h⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, m.newLabel k a ≠ missedOld j := by
    generalize m.newLabel k a = v
    revert v
    decide
  have := m.oldLabel_oldVertex hj
  exact (m.ideal_bipyramid j _ k a this.symm).2 ((ideal_oldTet_iff m j _).2 (this.symm ▸ h))

/-- The two tetrahedra `T₄`, `T₀` fill the bipyramid from the equatorial triangle. -/
theorem isFilling_oldTet :
    IsFilling T (IsIdealName m) {1, 2, 3} m.oldTet missedOld m.oldLabel where
  tet_injective := m.oldTet_injective
  miss_injective := by decide
  miss_notMem := by decide
  exists_miss := by decide
  lab_injective := m.oldLabel_injective
  lab_ne := m.oldLabel_ne
  ideal_iff := ideal_oldTet_iff m
  glue i j a h := by
    obtain rfl : j = i.rev := by
      have := h ▸ m.oldLabel_ne i a
      clear h
      revert i j
      decide
    exact m.neighbourSide_pole (h.symm ▸ isPole_missedOld _)

/-- The three tetrahedra `T₁`, `T₂`, `T₃` fill the bipyramid from the new edge. -/
theorem isFilling_newTet :
    IsFilling T' (IsIdealName m) {0, 4} m.newTet missedNew m.newLabel where
  tet_injective := m.newTet_injective
  miss_injective := missedNew_injective
  miss_notMem := by decide
  exists_miss := by decide
  lab_injective := m.newLabel_injective
  lab_ne := m.newLabel_ne
  ideal_iff := ideal_newTet_iff m
  glue k l a h := m.glue_new k l (fun e => m.newLabel_ne k a (e ▸ h)) a h

/-- Corresponding sides, read from the new triangulation to the old one. -/
theorem corresponds_symm {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Perm (Fin 4)}
    (h : m.SideCorr x x' φ) :
    Corresponds missedNew m.newLabel m.oldTet missedOld m.oldLabel
      (fun t => (m.keep.symm t).1) x' x φ⁻¹ := by
  obtain ⟨hx, rfl, rfl⟩ | ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := h
  · exact .inl ⟨(m.keep _).2, by simp, inv_one⟩
  · refine .inr ⟨k, j, h3, h4, h1, h2, by rw [← h5, Perm.inv_def, symm_apply_apply], fun v hv => ?_⟩
    obtain ⟨w, rfl⟩ := φ.surjective v
    rw [Perm.inv_def, symm_apply_apply]
    exact (h6 w fun e => hv (e ▸ h5)).symm

/-- **A 2–3 move keeps the triangulated space**: there is a homeomorphism that keeps the barycentric
coordinates of all points in the tetrahedra that are not exchanged. -/
theorem exists_homeomorph_of_twoThreeMove :
    ∃ e : M ≃ₜ M', ∀ t x p, HasCoordinates T t.1 x p → HasCoordinates T' (m.keep t).1 x (e p) := by
  have F := isFilling_oldTet m
  have F' := isFilling_newTet m
  have hAB : ∀ v : Fin 5, v ∈ ({0, 4} : Finset (Fin 5)) ↔ v ∉ ({1, 2, 3} : Finset (Fin 5)) := by
    decide
  have hBA : ∀ v : Fin 5, v ∈ ({1, 2, 3} : Finset (Fin 5)) ↔ v ∉ ({0, 4} : Finset (Fin 5)) := by
    decide
  obtain ⟨f, hf, hf1, hf2⟩ := F.exists_map F' hAB ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    (by decide) (keep := fun t => (m.keep t).1) m.ideal_keep fun x => by
      by_cases h : ∀ j, x.1 = m.oldTet j → ¬IsPole (m.oldLabel j x.2)
      · obtain ⟨x', φ, hx⟩ := m.exists_sideCorr h
        obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hx
        obtain ⟨hn, hg⟩ := m.glue_outer x x' φ hx y' ψ hy
        exact .inr ⟨x', φ, ψ, hx, hn ▸ hy, hg⟩
      · push Not at h
        obtain ⟨j, hj, hp⟩ := h
        exact .inl ⟨j, j.rev, hj, by
          have := m.oldLabel_ne j x.2
          generalize m.oldLabel j x.2 = v at hp this
          clear hj
          revert j v
          unfold IsPole
          decide⟩
  obtain ⟨f', hf', hf1', hf2'⟩ := F'.exists_map F hBA ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (by decide) (keep := fun t => (m.keep.symm t).1) (fun t a => by
      rw [← m.ideal_keep, apply_symm_apply]) fun x' => by
      obtain ⟨k, l, -, h⟩ | ⟨x, φ, hx⟩ := m.inner_or_sideCorr x'
      · exact .inl ⟨k, l, h⟩
      · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hx
        obtain ⟨hn, hg⟩ := m.glue_outer x x' φ hx y' ψ hy
        exact .inr ⟨x, φ⁻¹, ψ⁻¹, corresponds_symm m hx, hn ▸ corresponds_symm m hy, by
          rw [hg]
          group⟩
  exact ⟨⟨⟨f, f', F.leftInverse F' hAB _ _ (by decide) (by decide) hf1 hf2 hf1' hf2',
    F'.leftInverse F hBA _ _ (by decide) (by decide) (keep := m.keep.symm) hf1' hf2' hf1 hf2⟩,
      hf, hf'⟩, hf1⟩

end RefinedNotions.TetrahedralMoves
