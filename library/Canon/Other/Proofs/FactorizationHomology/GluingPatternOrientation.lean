import Canon.Other.Proofs.FactorizationHomology.GluingPatternSurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCharts
import Canon.Other.Proofs.Manifold.SurfaceOrientation

/-!
# The orientation of the surface of a gluing pattern and the push off its marking

The disc and the bands carry the orientation of the plane. Pushing the surface up to the right of
the legs misses the disc at the marked interval.
-/

open Set Topology Complex

noncomputable section

namespace Canon

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- The orientation of `Σ(P)`: the disc and the bands have the orientation of the plane.

-/
def orientation : SurfaceOrientation P.Surface where
  charts := insert P.discChart (range P.bandChart)
  exists_chart x _ := by
    rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
    · exact ⟨P.discChart, mem_insert _ _,
        (planeChart_source (isOpen_gluingDisc n) P.isOpenEmbedding_discMap).symm ▸ mem_range_self z⟩
    · exact ⟨P.bandChart i, mem_insert_of_mem _ (mem_range_self i),
        (planeChart_source isOpen_handleBand (P.isOpenEmbedding_band i)).symm ▸ mem_range_self w⟩
  compatible := P.compatible_charts

/-- A point of the disc pushed up to the right of the legs. -/
def pushUp (z : gluingDisc n) : gluingDisc n :=
  ⟨z + (max 0 ((z : ℂ).re - 4 * n) : ℝ) * I, by
    rcases z.2 with hz | hz
    · exact Or.inl (by simpa using add_pos_of_pos_of_nonneg hz (le_max_left _ _))
    · obtain ⟨k, ⟨h₁, h₂⟩, h₃, h₄⟩ := mem_iUnion.1 hz
      have hk : ((k : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast k.2
      rw [max_eq_left (by linarith)]
      exact Or.inr (mem_iUnion.2 ⟨k, by simpa [mem_reProdIm] using ⟨⟨h₁, h₂⟩, h₃, h₄⟩⟩)⟩

/-- The map of the surface to itself which pushes it up to the right of the legs, leaving the legs
and the bands fixed, so that it misses the marked disc: at real part `x` the push is by
`max 0 (x - 4 n)` upwards. -/
def pushOffMarking : C(P.Surface, P.Surface) where
  toFun := Quot.lift (Sum.elim (fun z => P.discMap (pushUp z)) fun p => P.bandMap p) <| by
    rintro _ _ ⟨i, w, z, rfl, rfl, h⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (P.bandMap_eq_discMap_iff.2 h).trans (congrArg P.discMap (Subtype.ext ?_))
    have := P.re_le_of_bandMap_eq_discMap (P.bandMap_eq_discMap_iff.2 h)
    simp [pushUp]
    linarith
  continuous_toFun := continuous_quot_lift _ <| continuous_sum_dom.2
    ⟨P.discMap.continuous.comp (Continuous.subtype_mk (by fun_prop) _), P.bandMap.continuous⟩

end GluingPattern

end Canon

end
