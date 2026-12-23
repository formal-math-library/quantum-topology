import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.GrassmannianParts.GLTwoTranslations
import Canon.SatakeTheory.GrassmannianClass

/-!
# The parts of the affine Grassmannian of `GL₂`

The loops `[[1, c t⁻¹], [0, 1]]` give different points of the part of level one of the affine
Grassmannian of `GL₂`, so that part is infinite, while the translations `t^l` have finitely many
points there.  So the part is not the closure of the points of the torus.

## Main results

* `SatakeTheory.infinite_grassmannianPart_glTwo`
* `SatakeTheory.closure_translations_ne_grassmannianPart`
* `SatakeTheory.jetTranslation_mem_grassmannianPart`: for every group the parts are stable under the
  translations by arcs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement MatrixRealisation
open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

namespace SatakeTheory

/-- **The parts of the affine Grassmannian are stable under the group of arcs.** -/
theorem jetTranslation_mem_grassmannianPart {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {n : ℕ} (h : ArcGroup k H k)
    {z : (ρ.latticeAmbient n k).left} (hz : z ∈ grassmannianPart ρ n) :
    (ρ.jetTranslation n (ArcGroup.jetPoint h (2 * n))).hom.left z ∈ grassmannianPart ρ n := by
  refine map_mem_closure (ρ.jetTranslation n _).hom.left.continuous hz ?_
  rintro _ ⟨g, ⟨hg, -⟩, rfl⟩
  exact ⟨ArcGroup.toLoopGroup k H k h * g, ⟨ρ.isBounded_toLoopGroup_mul hg h, Set.mem_univ _⟩,
    (ρ.jetTranslation_loopClosedPoint n h fun j => ((ρ.isBounded_iff n).1 hg j).1).symm⟩

variable (k : Type) [Field k] [IsAlgClosed k]

variable [CharZero k] {n : ℕ}

/-- **The parts of positive level of the affine Grassmannian of `GL₂` are infinite.** -/
theorem infinite_grassmannianPart_glTwo (hn : 1 ≤ n) :
    (grassmannianPart (standard k) n).Infinite := by
  have hb (c : k) : (standard k).IsBounded n (line k k c) := fun j a b m hm =>
    isBounded_line k c j a b m (by omega)
  refine (Set.infinite_range_of_injective (f := fun c : k =>
    (standard k).loopClosedPoint n (line k k c)) fun c c' h => class_line_injective k
      ((LanglandsSatake.loopClosedPoint_glTwo_eq_iff k (hb c) (hb c')).1 h)).mono ?_
  rintro _ ⟨c, rfl⟩
  exact subset_closure ⟨line k k c, ⟨hb c, Set.mem_univ _⟩, rfl⟩

/-- **The part of a positive level of the affine Grassmannian of `GL₂` is not the closure of the
points of the translations**, the points that the diagonal torus has there. -/
theorem closure_translations_ne_grassmannianPart (hn : 1 ≤ n) :
    closure ((standard k).levelPoints n (Set.range fun l =>
      loopQuotientPoint k (G k) (CommAlgCat.of k k) ((glTwo k).loopPoint l))) ≠
        grassmannianPart (standard k) n := by
  have hf := finite_translations k (n := n)
  have hc : IsClosed ((standard k).levelPoints n (Set.range fun l =>
      loopQuotientPoint k (G k) (CommAlgCat.of k k) ((glTwo k).loopPoint l))) := by
    rw [← Set.biUnion_of_singleton ((standard k).levelPoints n _)]
    refine hf.isClosed_biUnion ?_
    rintro _ ⟨g, -, rfl⟩
    exact (standard k).isClosed_loopClosedPoint g
  rw [hc.closure_eq]
  exact fun h => infinite_grassmannianPart_glTwo k hn (h ▸ hf)

end SatakeTheory

end
