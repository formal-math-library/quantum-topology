/-
Pieces and planes numbered differently.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.InPlanes
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.PairSpread
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Juxtaposition and renumbering

Juxtaposition in pieces, and in embedded planes, does not depend on the numbering. In particular
two planes, numbered in either way, which are the planes of a pair give the juxtaposition of the
pair.

## Main statements

* `RibbonGraphB.SkeinCat.comap_comp_juxtaposeFamily`, `comap_comp_inPlanes`.
* `RibbonGraphB.SkeinCat.comap_comp_inPlanes_pair`: two planes of a pair in any order.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N} {n r : ℕ}

/-- **Juxtaposition does not depend on the numbering of the pieces.** -/
theorem comap_comp_juxtaposeFamily {V : Fin r → Opens N} (hV : ∀ i, V i ≤ U)
    (hVd : Pairwise fun i j => Disjoint (V i : Set N) (V j)) (e : Fin n ≃ Fin r) :
    Pi.comap (fun i => SkeinCat k θ (V i) (C := C)) e ⋙
        juxtaposeFamily k θ (fun i => hV (e i)) (hVd.comp_of_injective e.injective) =
      juxtaposeFamily k θ hV hVd := by
  have hobj : ∀ X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (V i) C,
      SurfaceBoundary.juxtaposeFamily (fun i => hV (e i)) (hVd.comp_of_injective e.injective)
          (fun i => X (e i)) = SurfaceBoundary.juxtaposeFamily hV hVd X := fun X =>
    SurfaceBoundary.ext_pts (e.surjective.iUnion_comp fun i => (X i).pts)
  have ho : ∀ P, (Pi.comap (fun i => SkeinCat k θ (V i) (C := C)) e ⋙
      juxtaposeFamily k θ (fun i => hV (e i)) (hVd.comp_of_injective e.injective)).obj P =
      (juxtaposeFamily k θ hV hVd).obj P :=
    fun P => congrArg (obj k θ) (hobj fun i => boundary k θ (P i))
  refine CategoryTheory.Functor.ext ho fun P Q f => ?_
  have hJ := isMultilinear_juxtaposeFamily k θ hV hVd
  have hJ' := isMultilinear_juxtaposeFamily k θ (fun i => hV (e i))
    (hVd.comp_of_injective e.injective)
  have hupd : ∀ {P Q : ∀ i, SkeinCat k θ (V i) (C := C)} (f : P ⟶ Q) (j : Fin n)
      (g : P (e j) ⟶ Q (e j)),
      (Pi.comap (fun i => SkeinCat k θ (V i) (C := C)) e).map (Function.update f (e j) g) =
        Function.update ((Pi.comap (fun i => SkeinCat k θ (V i) (C := C)) e).map f) j g :=
    fun f j g => Function.update_comp_eq_of_injective' f e.injective j g
  induction f using pi_hom_induction with
  | @diagrams P Q T =>
    obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hV hVd T
    obtain ⟨D', hD'⟩ := SurfaceDiagram.exists_figure_iSup (fun i => hV (e i))
      (hVd.comp_of_injective e.injective) fun i => T (e i)
    refine eq_eqToHom_comp_of_arrow_mk_eq ?_ (ho P) (ho Q)
    refine (congrArg Arrow.mk (juxtaposeFamily_map_homMk k θ (fun i => hV (e i))
      (hVd.comp_of_injective e.injective) (fun i => T (e i)) hD')).trans
      (Eq.trans ?_ (congrArg Arrow.mk (juxtaposeFamily_map_homMk k θ hV hVd T hD)).symm)
    exact arrow_mk_homMk_eq_of_figure_eq k θ (hobj fun i => boundary k θ (P i))
      (hobj fun i => boundary k θ (Q i))
      ((hD'.trans (e.iSup_comp (g := fun i => (T i).figure))).trans hD.symm).symm
  | comp f g hf hg =>
    rw [Functor.map_comp, hf, hg, Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | zero f j =>
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hJ.map_update_zero, Functor.comp_map, hupd, Limits.zero_comp, Limits.comp_zero]
    exact hJ'.map_update_zero _ j
  | add f j g g' hg hg' =>
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Functor.comp_map, hupd] at hg hg' ⊢
    rw [hJ.map_update_add, Preadditive.add_comp, Preadditive.comp_add]
    exact (hJ'.map_update_add _ j _ _).trans (congrArg₂ (· + ·) hg hg')
  | smul f j a g hg =>
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Functor.comp_map, hupd] at hg ⊢
    rw [hJ.map_update_smul, Linear.smul_comp, Linear.comp_smul]
    exact (hJ'.map_update_smul _ j a _).trans (congrArg (a • ·) hg)

/-- **Objects inside planes do not depend on the numbering of the planes.** -/
theorem comap_comp_inPlanes {φ : Fin r → PlaneEmbedding N}
    (hφ : PlaneEmbedding.PairwiseDisjoint φ) (hle : ∀ i, (φ i).range ≤ U) (e : Fin n ≃ Fin r) :
    Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) e ⋙
        inPlanes k θ (φ := fun i => φ (e i)) (hφ.comp_of_injective e.injective)
          (fun i => hle (e i)) =
      inPlanes k θ hφ hle :=
  congrArg (Functor.pi (fun i => planeInduced k θ (φ i)) ⋙ ·)
    (comap_comp_juxtaposeFamily k θ hle hφ e)

/-- **Two planes of a pair, numbered in any way, give the juxtaposition of the pair.** -/
theorem comap_comp_inPlanes_pair {ψ : Fin n → PlaneEmbedding (ℝ × ℝ)}
    (hψ : PlaneEmbedding.PairwiseDisjoint ψ) (e : Fin n ≃ Fin 2)
    (h : ∀ i, (ψ i).toFun = (pairPlane (e i)).toFun) :
    Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) e ⋙
        inPlanes k θ hψ (fun _ => le_top) = pairJuxtapose k θ := by
  have hext : ∀ {a b : PlaneEmbedding (ℝ × ℝ)}, a.toFun = b.toFun → a = b := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
    rfl
  obtain rfl : ψ = fun i => pairPlane (e i) := funext fun i => hext (h i)
  exact comap_comp_inPlanes k θ pairwiseDisjoint_pairPlane (fun _ => le_top) e

end SkeinCat

end RibbonGraphB

end
