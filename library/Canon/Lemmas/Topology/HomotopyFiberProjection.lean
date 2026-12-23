import Canon.Topology.Category.CompactlyGenerated.Equivariant
import Canon.Topology.Category.DeltaGenerated.Quillen.Deform

/-!
# The homotopy fibre of a map is a Serre fibration over its source

* `ContinuousMap.HomotopyFiberOver.isSerreFibration_proj`
-/

open DeltaGeneratedQuillen Topology
open scoped unitInterval

namespace ContinuousMap.HomotopyFiberOver

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The projection of the homotopy fibre of `f : X → Y` over a point to `X`. -/
def proj (f : C(X, Y)) (y₀ : Y) : C(f.HomotopyFiberOver y₀, X) :=
  ⟨fun w => w.1.2, by fun_prop⟩

/-- The homotopy fibre of a map is a Serre fibration over its source: the paths follow the images
of the points. -/
theorem isSerreFibration_proj (f : C(X, Y)) (y₀ : Y) :
    DeltaGeneratedQuillen.IsSerreFibration (proj f y₀) := by
  intro n g H hH
  let r : C(C(I, Y), C(I, Y)) := ⟨fun q => q.comp ⟨σ, unitInterval.continuous_symm⟩, by fun_prop⟩
  have hgc : Continuous fun c => (g c).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp g.continuous)
  obtain ⟨G, hG0, hG⟩ := isSerreFibration_endPathsStart (ContinuousMap.const Unit y₀) n
    ⟨fun c => ⟨((), r (g c).1.1), (congrArg (g c).1.1 unitInterval.symm_one).trans (g c).2.1⟩,
      (continuous_const.prodMk (r.continuous.comp hgc)).subtype_mk _⟩ (f.comp H) fun c => by
      change f (H (c, 0)) = (g c).1.1 (σ 0)
      rw [hH, unitInterval.symm_zero, (g c).2.2]
      rfl
  have hGc : Continuous fun z => (G z).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp G.continuous)
  refine ⟨⟨fun z => ⟨(r (G z).1.2, H z), ?_, ?_⟩,
    ((r.continuous.comp hGc).prodMk H.continuous).subtype_mk _⟩, fun c => ?_, rfl⟩
  · exact (congrArg (G z).1.2 unitInterval.symm_zero).trans (G z).2
  · exact (congrArg (G z).1.2 unitInterval.symm_one).trans (DFunLike.congr_fun hG z)
  · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) (hH c))
    refine (congrArg (fun w : EndPaths (ContinuousMap.const Unit y₀) => w.1.2 (σ t))
      (hG0 c)).trans ?_
    exact congrArg (g c).1.1 (unitInterval.symm_symm t)

end ContinuousMap.HomotopyFiberOver
