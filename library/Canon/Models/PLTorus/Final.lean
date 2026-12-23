import Canon.Models.PLTorus.Header
import Canon.Models.PLTorus.PolygonSphere
import Canon.Models.PLTorus.CircleAngle
import Canon.Models.PLTorus.StaircaseComplex
import Canon.Models.PLTorus.MarginalHomeo
import Canon.Models.PLTorus.StaircaseOrientation
import Canon.Models.PLTorus.CyclesVanishing
import Canon.Models.PLTorus.WindingCoordinates
import Canon.Models.PLTorus.LawOnTorus

open FirstHomology Geometry Geometry.SimplicialComplex LagrangianTorusModel

noncomputable section

namespace PLTorusModel

/-- The meridian class is not zero. -/
theorem meridian_ne_zero : meridian ≠ 0 := fun h => by
  have h1 := torusH1Form_meridian_longitude
  rw [h, map_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The meridian line is neither `⊥` nor `⊤`. -/
theorem meridianLine_ne : meridianLine ≠ ⊥ ∧ meridianLine ≠ ⊤ := by
  refine ⟨fun h => meridian_ne_zero ?_, fun h => ?_⟩
  · have hm : meridian ∈ meridianLine := Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at hm
    exact hm
  · have hl : longitude ∈ meridianLine := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hl
    have h1 := torusH1Form_meridian_longitude
    rw [← hr, map_smul, smul_eq_mul, torusH1Form_isAlt meridian, mul_zero] at h1
    exact zero_ne_one h1

/-- The map on `H₁` of a homeomorphism is onto. -/
theorem realH1MapHomeomorph_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Function.Surjective (realH1MapHomeomorph e) := by
  intro y
  refine ⟨realH1MapHomeomorph e.symm y, ?_⟩
  have h := realH1MapHomeomorph_trans e.symm e
  rw [Homeomorph.symm_trans_self, realH1MapHomeomorph_refl] at h
  exact (LinearMap.congr_fun h y).symm

end PLTorusModel
