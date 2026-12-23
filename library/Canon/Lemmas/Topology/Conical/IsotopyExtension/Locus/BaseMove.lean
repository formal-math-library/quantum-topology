/-
Moves along the cone-locus of a chart.
-/
import Canon.Lemmas.Analysis.ContractingDisplacement
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Read
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.InverseAdd
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moves along the cone-locus of a chart

A smooth displacement of the Euclidean coordinate of a chart which is a contraction in that
coordinate gives a family of conically smooth isomorphisms of the image of the chart onto itself,
which keeps the cone coordinate.

## Main results

* `Topology.BasicChart.exists_baseMove`.
-/

open Set Filter Function
open scoped NNReal Topology

noncomputable section

namespace Topology

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- **Moves along the cone-locus.** -/
theorem BasicChart.exists_baseMove (hφ : φ ∈ Y.charts)
    (δ : P × EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin φ.dim))
    (hδ : ContDiff ℝ (⊤ : ℕ∞) δ) (hlip : ∀ p, LipschitzWith (1 / 2) fun q => δ (p, q)) :
    ∃ L : PartialFamily P Y, L.source = univ ×ˢ range φ.map ∧
      L.target = univ ×ˢ range φ.map ∧
      ∀ p x, L.fn (p, φ.map x) = φ.map (x.1 + δ (p, x.1), x.2) := by
  have := Y.str.compactSpace_link hφ
  obtain ⟨g, hg, hg₁, hg₂⟩ := exists_contDiff_inverse_add hδ hlip
  have hu : ∀ {u : P × EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin φ.dim)},
      ContDiff ℝ (⊤ : ℕ∞) u → conicallySmoothLevel.SmoothOn φ.str φ.str
        (P × EuclideanSpace ℝ (Fin φ.dim)) (EuclideanSpace ℝ (Fin φ.dim)) univ
        fun x => (u x.1, x.2) :=
    fun hu => Conical.smoothOn_base φ.str isOpen_univ hu.contDiffOn (mapsTo_univ _ _)
  let L : PartialFamily P Y := PartialFamily.ofChart hφ isOpen_univ isOpen_univ
    (hu (contDiff_snd.add hδ)) (hu hg) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun x _ => Prod.ext (hg₂ x.1.1 x.1.2) rfl) fun x _ => Prod.ext (hg₁ x.1.1 x.1.2) rfl
  have hrange : φ.prodMap P '' univ = univ ×ˢ range φ.map := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨trivial, _, rfl⟩
    · rintro ⟨-, x, hx⟩
      exact ⟨((z.1, x.1), x.2), trivial, Prod.ext rfl hx⟩
  exact ⟨L, hrange, hrange, fun p x => congrArg Prod.snd
    ((isOpenEmbedding_prodMap (E := P) hφ).injective.extend_apply
      (fun x => (x.1.1, φ.map (x.1.2 + δ x.1, x.2))) id ((p, x.1), x.2))⟩

end Topology
