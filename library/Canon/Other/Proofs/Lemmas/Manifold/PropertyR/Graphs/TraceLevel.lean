import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Coordinate
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.PulledLevel

/-!
# The trace as a regular level on a good level

The collar coordinate of the surgery sphere, pulled back to a good level and extended along rays,
is a function on a cone whose zero set in the sphere is the trace there. Transversality makes it
regular, and it is closed away from the points of the knot.

## Main definitions

* `Canon.PropertyR.SurgerySphere.GoodLevel.traceLevel`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

local instance traceLevel_nonempty : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

namespace Canon.PropertyR.SurgerySphere

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {K : Knot} (S : SurgerySphere K)

namespace GoodLevel

variable {S} (L : S.GoodLevel)

/-- The cone over the part of the level in the collar of the surgery sphere. -/
def traceDom : Set (EuclideanSpace ℝ (Fin 3)) := pulledDom L.collar S.collarDomain

/-- The coordinate, pulled back to the cone. -/
def traceFun : EuclideanSpace ℝ (Fin 3) → ℝ := pulledFun L.collar S.coordinate

theorem traceFun_coe (y : Sphere2) : L.traceFun y.1 = S.coordinate (L.collar (y, 0)) :=
  pulledFun_coe y

/-- The trace in the level is the zero set. -/
theorem mem_pointZeros_iff (y : Sphere2) :
    L.collar (y, 0) ∈ S.planar ↔ y.1 ∈ L.traceDom ∧ L.traceFun y.1 = 0 := by
  rw [S.mem_planar_iff_coordinate, traceDom, coe_mem_pulledDom_iff, traceFun_coe]

theorem isOpen_traceDom : IsOpen L.traceDom :=
  isOpen_pulledDom L.collar_isOpenEmbedding.continuous S.isOpen_collarDomain

theorem contDiffOn_traceFun : ContDiffOn ℝ ∞ L.traceFun L.traceDom :=
  contDiffOn_pulledFun L.collar_isLocalDiffeomorph fun _ hx => S.contMDiffAt_coordinate hx

/-- Transversality: the coordinate is regular on the level. -/
theorem fderiv_traceFun_ne {y : Sphere2} (hy : y.1 ∈ L.traceDom) (h0 : L.traceFun y.1 = 0) :
    fderiv ℝ L.traceFun y.1 ≠ 0 := by
  have hside : ∀ z, L.side (L.collar (z, 0)) = 0 := fun z =>
    (L.side_eq_zero_iff _).2 (mem_range_self z)
  exact fderiv_pulledFun_ne L.collar_isLocalDiffeomorph L.collar_isOpenEmbedding.continuous
    S.isOpen_collarDomain (fun _ hx => S.contMDiffAt_coordinate hx)
    ((coe_mem_pulledDom_iff y).1 hy) ((L.contMDiff_side _).mdifferentiableAt (by simp)) hside
    (L.transverse _ ((L.mem_pointZeros_iff y).2 ⟨hy, h0⟩) (hside y))

/-- The trace as a punctured level, the points of the knot on the level left out. -/
def traceLevel {ι : Type*} [Fintype ι] (centre : ι → Sphere2) (z : ι → Circle)
    (hz : ∀ p ∈ L.points, ∃ i, z i = p)
    (hcentre : ∀ i, L.collar (centre i, 0) = S.tube (z i, 0)) : PuncturedLevel ι where
  centre := centre
  dom := L.traceDom
  level := L.traceFun
  isOpen_dom := L.isOpen_traceDom
  smul_mem _ hv _ hs := smul_mem_pulledDom hv hs
  level_smul _ hv _ hs := pulledFun_smul hv hs
  contDiffOn := L.contDiffOn_traceFun
  regular _ := L.fderiv_traceFun_ne
  centre_notMem i h := ((L.mem_pointZeros_iff _).2 h).1 ⟨z i, (hcentre i).symm⟩
  isClosed_union := by
    have hcl := S.isClosed_planar_union.preimage
      (L.collar_isOpenEmbedding.continuous.comp (Continuous.prodMk_left (0 : ℝ)) :
        Continuous fun y : Sphere2 => L.collar (y, 0))
    convert hcl using 1
    ext y
    simp only [mem_union, mem_ofPred_eq, ← L.mem_pointZeros_iff, mem_preimage, mem_range]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨z i, (hcentre i).symm⟩
    · rintro ⟨p, hp⟩
      obtain ⟨i, hi⟩ := hz p ((L.tube_mem_iff p 0 (by simp)).1
        ((L.side_eq_zero_iff _).2 ⟨y, hp.symm⟩))
      refine ⟨i, congrArg Prod.fst (L.collar_isOpenEmbedding.injective
        (a₁ := (centre i, (0 : ℝ))) (a₂ := (y, (0 : ℝ))) ?_)⟩
      rw [hcentre, hi]
      exact hp

end GoodLevel

end Canon.PropertyR.SurgerySphere

end
