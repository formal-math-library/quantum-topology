/-
The circle bundle of the quantised moduli space as the unit vectors of a line bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.StatementNotions.PrequantumLineBundle

/-!
# The unit vectors of the prequantum line bundle

Over the irreducible locus of the moduli space of flat `SU(n)`-connections the prequantum line
bundle is a Hermitian line bundle with a connection, and its circle bundle consists of the unit
vectors.

## Main result

* `QuantumRep.SUn.QuantumModuli.exists_lineBundle_circleBundle`
-/

open Bundle FlatConnection Supplements Manifold StatementNotions
open scoped ContDiff

noncomputable section

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n} [hg : Fact (2 ≤ g)]

local instance : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d) :=
  (moduliAtlas hg.out n d).1

local instance : IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d) :=
  (moduliAtlas hg.out n d).2.1

/-- **The circle bundle consists of the unit vectors of a Hermitian line bundle** `V` over the
irreducible locus, each counted once, and `V` has a connection with the curvature `-√-1` times the
form of the prequantum line bundle, for which the sections and their covariant derivatives are
those of the circle bundle. -/
theorem QuantumModuli.exists_lineBundle_circleBundle (Q : QuantumModuli g n d) :
    ∃ (V : irreducibleModuli g n d → Type) (_ : TopologicalSpace (TotalSpace ℂ V))
      (_ : ∀ x, NormedAddCommGroup (V x)) (_ : ∀ x, InnerProductSpace ℂ (V x))
      (_ : FiberBundle ℂ V) (_ : VectorBundle ℝ ℂ V)
      (_ : ContMDiffVectorBundle ∞ ℂ V (𝓡 (moduliDim g n)))
      (D : PrequantumConnection (𝓡 (moduliDim g n)) V (prequantumForm Q))
      (e : ∀ p : Q.CircleBundle, V (Q.projIrr p)), (prequantumCircleBundle Q).IsUnitBundle D e ∧
        ∀ x (u : V x), ‖u‖ = 1 → ∃! p : Q.CircleBundle,
          TotalSpace.mk' ℂ (Q.projIrr p) (e p) = TotalSpace.mk' ℂ x u := by
  have : T2Space (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.t2Space_moduli
  obtain ⟨V, h1, h2, h3, h4, h5, h6, D, e, he⟩ := (prequantumCircleBundle Q).exists_lineBundle
  exact ⟨V, h1, h2, h3, h4, h5, h6, D, e, he, fun x u hu => he.existsUnique hu⟩

end QuantumRep.SUn
