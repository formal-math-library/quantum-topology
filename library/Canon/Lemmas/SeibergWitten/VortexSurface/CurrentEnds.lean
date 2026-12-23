/-
The ends of the curve of a rigid current in tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitAction

/-!
# The ends of the curve of a current

Near a puncture the height of a holomorphic curve in a symplectisation is a multiple of the
coordinate of the end, up to a constant and a function that tends to zero. The curve of a rigid
current is a graph over a holomorphic curve, and tends to it at the punctures.

## Main results

* `EmbeddedContact.Ends.exists_tendsto_height`: the height at an end.
* `SeibergWitten.VortexSurface.exists_hasTubeEnd`: the ends of the curve of a current.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold Manifold3 Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The height at an end** is a multiple of its coordinate, up to a constant and a function that
tends to zero. -/
theorem exists_tendsto_height (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) {u : Parametrisation M} (hu : u.IsCurve α J) {p : u.Domain}
    {σ : ℤˣ} {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) {m : ℕ}
    (he : u.IsEnd α p σ (range γ) m) :
    ∃ a, Tendsto (fun z => (u.map z).1 - m * T * (endCoordinate u p σ z).re) (𝓝[≠] p) (𝓝 a) := by
  have : T2Space u.Domain := hu.2.1
  have : IsManifold 𝓘(ℂ) ω u.Domain := hu.2.2.2.1
  obtain ⟨Ψ, w, t₀, c, s₀, δ, hδ, -, -, -, hw, h⟩ :=
    exists_endCylinder_of_isReebOrbit hα hn hJ hu.2.2.2.2.1 hu.2.2.2.2.2.1 he hγ rfl
  let G (z : u.Domain) : ℝ × ℝ :=
    ((σ : ℤ) * (endCoordinate u p σ z).re, (σ : ℤ) * (endCoordinate u p σ z).im - t₀)
  have hG : Tendsto G (𝓝[≠] p) (comap Prod.fst atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p σ)
  have hw0 : Tendsto (fun z => (w (G z)).1) (𝓝[≠] p) (𝓝 0) :=
    ((continuous_fst.tendsto' _ _ rfl).comp ((hw.tendsto hδ).comp hG))
  refine ⟨(σ : ℤ) * (m * T * (c + 0)), ((hw0.const_add c).const_mul _).const_mul _ |>.congr' ?_⟩
  filter_upwards [(tendsto_re_endCoordinate p σ).eventually_gt_atTop s₀, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (chart_source_mem_nhds ℂ p)] with z h1 h2 h3
  have h4 : u.endPoint p 1 (Real.exp (-(2 * Real.pi * (G z).1)), (G z).2 + t₀) = z := by
    have h5 : u.endPoint p 1 (Real.exp (-(2 * Real.pi * (G z).1)), (G z).2 + t₀) =
        endMap u p 1 ((σ : ℤ) * endCoordinate u p σ z) := by
      rw [endMap]
      congr 2 <;> simp [G]
    refine (h5.trans ?_).trans (endMap_endCoordinate σ h3 h2)
    simp [endMap_eq, mul_assoc]
  have h5 := congrArg Prod.fst (h (G z) h1)
  rw [h4] at h5
  have h6 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  rw [h5]
  simp only [G]
  linear_combination -m * T * (endCoordinate u p σ z).re * h6

end EmbeddedContact.Ends

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

/-- **The ends of the curve of a current** are near cylinders over closed orbits. -/
theorem exists_hasTubeEnd (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)
    (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    (k : Fin R.card) {p : (R.current k).curve.Domain} (hp : p ∈ (R.current k).curve.punctures) :
    ∃ a, HasTubeEnd ((R.current k).toNormalGraph hα hJ.1 hX) (T ((R.current k).orbit p))
      ((R.current k).cover p * (T ((R.current k).orbit p)).period) ((R.current k).phase p) a
      ((R.current k).twist p) p := by
  let C := R.current k
  have hv := C.isFramedCurve.isCurve
  obtain ⟨a, ha⟩ := Ends.exists_tendsto_height hα hn hJ.1 hv (hP.isReebOrbit (C.orbit p))
    ((T (C.orbit p)).range_core ▸ C.isEnd p hp)
  refine ⟨a, hp, C.isTubeEnd p hp, C.isRigidGraph.tendsto p hp, ?_⟩
  obtain ⟨r, K, hr, hK⟩ := exists_forall_norm_constantMove_sub_le (F := ℝ) (ι := fun _ => 0) hα hn
    hJ.1 R.isLocalAddition C.isFramedCurve contMDiff_const
  have hf : Tendsto C.function (𝓝[≠] p) (𝓝 0) :=
    (continuous_fst.tendsto' _ _ rfl).comp (C.isRigidGraph.tendsto p hp)
  have h1 : Tendsto (fun z => ((C.toNormalGraph hα hJ.1 hX).map z).1 - (C.curve.map z).1)
      (𝓝[≠] p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun z => K * ‖C.function z‖) (𝓝[≠] p) (𝓝 0) from
      (hf.norm.const_mul K).trans_eq (by simp))
    filter_upwards [eventually_mem_interior p, hf.norm.eventually_lt_const (by simpa using hr)]
      with z hz hz'
    exact (norm_fst_le _).trans (hK z hz _ hz')
  rw [← zero_add a]
  exact (h1.add ha).congr fun z => sub_add_sub_cancel _ _ _

end SeibergWitten.VortexSurface
