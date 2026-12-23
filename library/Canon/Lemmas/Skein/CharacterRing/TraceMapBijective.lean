/-
The trace maps of a thickened compact surface are bijective.
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.UnitaryDensity
import Canon.Lemmas.CharacterVariety.SurfaceGroup.UnitaryDensityLowGenus
import Canon.Lemmas.CharacterVariety.UnitaryRetract
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Skein.CharacterRing.TraceMapSurface
import Canon.Lemmas.Skein.TraceMap
import Canon.Lemmas.Surface.ClosedRetractGroup

/-!
# The trace maps of a thickened compact surface are bijective

Let `S` be a compact connected oriented surface and `π` the fundamental group of the thickened
surface `S × ℝ`.  The trace map from the Kauffman bracket skein module of `S × ℝ` at `A = -1` to
the algebra of trace functions on the representations of `π` is bijective, for `SL₂(ℂ)` and for
`SU(2)`.

Both maps are surjective, as for every 3-manifold (`Skein.SkeinModule.traceMap_surjective`), and
the map of `SL₂(ℂ)` is injective (`Skein.injective_traceMap_thickenedSurface`).  The map of
`SU(2)` is the map of `SL₂(ℂ)` followed by the restriction of functions to the unitary
representations (`Skein.SkeinModule.traceMap_su2_eq_unitaryRestriction`), and this restriction is
injective on the trace functions: the projection identifies `π` with the fundamental group of
`S`, a retract of the fundamental group of a closed surface
(`Surface.exists_retract_surfaceRelator`), whose unitary representations are dense.

## Main statements

* `Skein.injOn_unitaryRestriction_traceAlgebra_thickenedSurface`: a trace function on the
  representations of `π` in `SL₂(ℂ)` is determined by its values at the unitary representations.
* `Skein.bijective_traceMap_thickenedSurface_of_compact`: the two trace maps are bijective.
-/

open scoped Manifold ContDiff
open CharacterVariety Matrix

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]
  [T2Space S] [CompactSpace S]

/-- **Unitary representations of the fundamental group of a thickened compact oriented surface
are dense**: a trace function on its representations in `SL₂(ℂ)` is determined by its values at
the unitary representations. -/
theorem injOn_unitaryRestriction_traceAlgebra_thickenedSurface (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation J S) (x : S) :
    Set.InjOn (unitaryRestriction (FundamentalGroup (S × ℝ) (x, (0 : ℝ))))
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (FundamentalGroup (S × ℝ) (x, (0 : ℝ)))) := by
  obtain ⟨g, i, r, hri⟩ := Surface.exists_retract_surfaceRelator hE o x
  have hg : Set.InjOn (unitaryRestriction (PresentedGroup {Surface.surfaceRelator g}))
      (traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (PresentedGroup {Surface.surfaceRelator g})) := by
    rcases Nat.lt_or_ge g 2 with h | h
    · exact injOn_unitaryRestriction_traceAlgebra_surfaceRelator_of_le_one g (by omega)
    · exact injOn_unitaryRestriction_traceAlgebra_surfaceRelator_of_two_le g h
  exact injOn_unitaryRestriction_traceAlgebra_of_retract
    (FundamentalGroup.fstMulEquiv x (0 : ℝ)).toMonoidHom
    (FundamentalGroup.fstMulEquiv x (0 : ℝ)).symm.toMonoidHom
    (fun a => (FundamentalGroup.fstMulEquiv x (0 : ℝ)).symm_apply_apply a)
    (injOn_unitaryRestriction_traceAlgebra_of_retract i r hri hg)

/-- **The skein module at `A = -1` and trace functions**, for a compact connected oriented
surface `S`: the trace maps of the thickened surface `S × ℝ` to the algebras of trace functions
on the representations of its fundamental group in `SL₂(ℂ)` and in `SU(2)` are bijective. -/
theorem bijective_traceMap_thickenedSurface_of_compact [ConnectedSpace S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation J S) (x : S) :
    Function.Bijective
        (SkeinModule.traceMap (thickenedOrientation o) ((x, 0) : S × ℝ)
          (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))) ∧
      Function.Bijective
        (SkeinModule.traceMap (thickenedOrientation o) ((x, 0) : S × ℝ)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype) := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  have hinj := injective_traceMap_thickenedSurface hE o x
  refine ⟨⟨hinj, SkeinModule.traceMap_surjective _ _ _ (fun g => g.det_coe) hE3⟩, ⟨?_,
    SkeinModule.traceMap_surjective _ _ _
      (fun g => (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2) hE3⟩⟩
  intro a b hab
  apply hinj
  apply Subtype.ext
  apply injOn_unitaryRestriction_traceAlgebra_thickenedSurface hE o x (Subtype.property _)
    (Subtype.property _)
  rw [← SkeinModule.traceMap_su2_eq_unitaryRestriction,
    ← SkeinModule.traceMap_su2_eq_unitaryRestriction, hab]

end Skein
