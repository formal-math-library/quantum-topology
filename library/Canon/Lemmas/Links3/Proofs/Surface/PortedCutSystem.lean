import Canon.Lemmas.Links3.Proofs.Surface.CutSystem
import Canon.Lemmas.Port.Manifold.Surface.Twists.Basic

/-!
# The cut systems of the ported lemmas

The ported lemmas call finitely many disjoint smooth curves with connected complement a cut system.
The official cut systems of a closed surface of genus `g` are sets of `g` isotopy classes with such
representatives.  So the families of the ported lemmas are the subfamilies of the official cut
systems, and those of `g` curves are the official ones.

## Main results

All in the namespace `Published3.Links.PortedCutSystem`.

* `isCutSystem_iff_exists_subset`: any number of curves.
* `isCutSystem_iff_exists_eq`: as many curves as the genus.
-/

open Function Set
open Surface (CurveClass)
open scoped Manifold ContDiff

namespace Published3.Links.PortedCutSystem

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {n g : ℕ}

omit [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- The points of a smooth curve form a simple closed curve. -/
theorem isSimpleClosedCurve_range (γ : Port.SimpleClosedCurve (𝓡 2) F) :
    Surface.IsSimpleClosedCurve γ.range :=
  Canon.SimpleClosedCurve.isSimpleClosedCurve_range
    ⟨γ.toFun, γ.contMDiff_toFun, γ.periodic, γ.injective_mod, γ.immersion⟩

/-- Disjoint smooth curves of a closed surface of genus `g` are a cut system of the ported lemmas
exactly when their classes are distinct and belong to one official cut system. -/
theorem isCutSystem_iff_exists_subset (hF : Surface.IsOfType F g 0 0)
    {x : Fin n → Port.SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range) :
    Port.IsCutSystem x ↔
      Injective (fun i => CurveClass.mk (x i).range (isSimpleClosedCurve_range (x i))) ∧
        ∃ s : Surface.CutSystem F g,
          range (fun i => CurveClass.mk (x i).range (isSimpleClosedCurve_range (x i))) ⊆ s.curves :=
  CutSystem.isCutSystem_iff_exists_subset hF (x := fun i => ⟨(x i).toFun, (x i).contMDiff_toFun,
    (x i).periodic, (x i).injective_mod, (x i).immersion⟩) hx

/-- As many disjoint smooth curves as the genus are a cut system of the ported lemmas exactly when
their classes form an official cut system. -/
theorem isCutSystem_iff_exists_eq (hF : Surface.IsOfType F g 0 0)
    {x : Fin g → Port.SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range) :
    Port.IsCutSystem x ↔ ∃ s : Surface.CutSystem F g,
      s.curves = range fun i => CurveClass.mk (x i).range (isSimpleClosedCurve_range (x i)) :=
  CutSystem.isCutSystem_iff_exists_eq hF (x := fun i => ⟨(x i).toFun, (x i).contMDiff_toFun,
    (x i).periodic, (x i).injective_mod, (x i).immersion⟩) hx

end Published3.Links.PortedCutSystem
