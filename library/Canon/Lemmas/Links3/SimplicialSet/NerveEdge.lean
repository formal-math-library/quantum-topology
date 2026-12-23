import Canon.Lemmas.Checks.ClassifyingSpace
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# The edges of the nerve of a group as pointed simplices

The nerve of a group `G` has one vertex, and its edges are the elements of `G`. The class of the
edge of `g` in the fundamental group of the realization is trivial exactly when `g = 1`.

## Main results

* `Published3.nerveEdge g`: the edge of `g`.
* `Published3.sphereClass_nerveEdge_mul`: the class of the edge of `g * h` is the product.
* `Published3.sphereClass_nerveEdge_injective`: the classes determine the elements.
-/

universe u

open CategoryTheory Simplicial SSet Checks.ClassifyingSpace

noncomputable section

namespace Published3

/-- The faces of a pointed simplex lie at the vertex. -/
theorem isSphere_yonedaEquiv {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} (f : X.PtSimplex (n + 1) x) :
    IsSphere x (yonedaEquiv f.map) := fun i => by
  rw [← stdSimplex.yonedaEquiv_δ_comp, PtSimplex.δ_map]
  rfl

variable {G : Type u} [Group G]

/-- The edge of the nerve of a group given by an element, a pointed simplex of dimension one. -/
def nerveEdge (g : G) :
    (nerve (SingleObj G)).PtSimplex 1 (vertex G) where
  map := yonedaEquiv.symm (ComposableArrows.mk₁ (C := SingleObj G) (X₀ := SingleObj.star G)
    (X₁ := SingleObj.star G) g)
  comm := boundary.hom_ext fun _ => yonedaEquiv.injective
    (nerveEquiv.injective (Subsingleton.elim (α := SingleObj G) _ _))

/-- The nerve of a group has one vertex, so that every edge is a pointed simplex. -/
theorem isSphere_nerve (s : (nerve (SingleObj G)) _⦋1⦌) :
    IsSphere (vertex G) s := fun _ =>
  nerveEquiv.injective (Subsingleton.elim (α := SingleObj G) _ _)

/-- The element of the edge of `g` is `g`. -/
theorem map'_nerveEdge (g : G) :
    ComposableArrows.map' (yonedaEquiv (nerveEdge g).map) 0 1 = g :=
  congrArg (fun s : (nerve (SingleObj G)) _⦋1⦌ => (ComposableArrows.map' s 0 1 : G))
    (Equiv.apply_symm_apply yonedaEquiv _)

/-- An edge of the nerve of a group is determined by its element. -/
theorem nerve_ext {s t : (nerve (SingleObj G)) _⦋1⦌}
    (h : (ComposableArrows.map' s 0 1 : G) = ComposableArrows.map' t 0 1) : s = t :=
  ComposableArrows.ext₁ (Subsingleton.elim (α := SingleObj G) _ _)
    (Subsingleton.elim (α := SingleObj G) _ _) (h.trans (by simp))

/-- The class of the edge of a product is the product of the classes. -/
theorem sphereClass_nerveEdge_mul (g h : G) :
    sphereClass ⟨_, isSphere_yonedaEquiv (nerveEdge (g * h))⟩ =
      sphereClass ⟨_, isSphere_yonedaEquiv (nerveEdge g)⟩ *
        sphereClass ⟨_, isSphere_yonedaEquiv (nerveEdge h)⟩ := by
  let y : (nerve (SingleObj G)) _⦋2⦌ := ComposableArrows.mk₂ (C := SingleObj G)
    (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (X₂ := SingleObj.star G) h g
  refine Eq.trans ?_ ((sphereClass_mul (y := y) (fun i hi => absurd hi (Nat.not_lt_zero _))
    fun k => isSphere_nerve _).symm.trans ?_)
  · exact congrArg sphereClass (Subtype.ext (nerve_ext (map'_nerveEdge _)))
  · exact congrArg₂ (· * ·)
      (congrArg sphereClass (Subtype.ext (nerve_ext (map'_nerveEdge g).symm)))
      (congrArg sphereClass (Subtype.ext (nerve_ext (map'_nerveEdge h).symm)))

/-- The class of the edge of an element is trivial exactly when the element is. -/
theorem sphereClass_nerveEdge_eq_one_iff (g : G) :
    sphereClass ⟨_, isSphere_yonedaEquiv (nerveEdge g)⟩ = 1 ↔ g = 1 := by
  have : KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
  constructor
  · intro h
    obtain ⟨y, h2, h'⟩ := exists_of_sphereClass_eq_one h
    let w : Fin 3 ⥤ SingleObj G := y
    let val : (nerve (SingleObj G)) _⦋1⦌ → G := fun s => ComposableArrows.map' s 0 1
    have hw : val ((nerve (SingleObj G)).δ 1 y) =
        val ((nerve (SingleObj G)).δ 0 y) * val ((nerve (SingleObj G)).δ (Fin.last 2) y) :=
      w.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
        (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
    rw [h2, h' 1 (by decide), h' 0 (by decide), left_eq_mul] at hw
    exact (map'_nerveEdge g).symm.trans hw
  · rintro rfl
    exact (congrArg sphereClass (Subtype.ext (nerve_ext (map'_nerveEdge 1)))).trans
      (sphereClass_constSimplex 0)

/-- Different elements have edges of different classes. -/
theorem sphereClass_nerveEdge_injective :
    Function.Injective fun g : G => sphereClass ⟨_, isSphere_yonedaEquiv (nerveEdge g)⟩ :=
  (injective_iff_map_eq_one (MonoidHom.mk' _ sphereClass_nerveEdge_mul)).2 fun g =>
    (sphereClass_nerveEdge_eq_one_iff g).1

end Published3
