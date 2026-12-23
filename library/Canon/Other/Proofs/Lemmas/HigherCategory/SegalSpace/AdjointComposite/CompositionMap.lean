import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ChainPair

/-!
# Composition maps between spaces of morphisms

In an injectively fibrant `n`-fold Segal space the chains of two morphisms through three objects
map by a levelwise weak equivalence to the pairs of morphisms. So some map of the product of two
spaces of morphisms into the third sends the short edges of every triangle to the component of its
long edge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}

/-- Some composition map of spaces of morphisms of an injectively fibrant `n`-fold Segal space
sends the short edges of every triangle over three objects to the component of its long edge. -/
theorem exists_compositionMap (x y z : X.Object) (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) :
    ∃ μ : Hom x y ⊗ Hom y z ⟶ Hom x z,
      ∀ (b : MultiSimplex n) (f : ((Hom x y).obj (op b)) _⦋0⦌) (g : ((Hom y z).obj (op b)) _⦋0⦌)
        (h : ((Hom x z).obj (op b)) _⦋0⦌) (σ : ((X.slice.obj (op ⦋2⦌)).obj (op b)) _⦋0⦌),
        ((X.slice.map (SimplexCategory.δ (2 : Fin 3)).op).app (op b)).app _ σ = f.1 →
        ((X.slice.map (SimplexCategory.δ (1 : Fin 3)).op).app (op b)).app _ σ = h.1 →
        ((X.slice.map (SimplexCategory.δ (0 : Fin 3)).op).app (op b)).app _ σ = g.1 →
        SSet.π₀.mk ((μ.app (op b)).app _ (f, g)) = SSet.π₀.mk h := by
  have hH := isInjectivelyFibrant_hom x z hX
  let p : chainSpace (a := ⦋2⦌) ![x, y, z] ⟶ Hom x y ⊗ Hom y z := pairEdges ![x, y, z]
  let q : chainSpace (a := ⦋2⦌) ![x, y, z] ⟶ Hom x z :=
    chainArrow (a := ⦋2⦌) (SimplexCategory.δ (1 : Fin 3)) ![x, y, z]
  obtain ⟨c, hc⟩ := (mapSpace.isWeakEquivalence_precomp_of_levelwise
    (f := p) (isLevelwiseWeakEquivalence_pairEdges hX (hN.isSegal 0) ![x, y, z])
    hH).bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom q))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨μ, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  refine ⟨μ, fun b f g h σ hf hh hg ↦ ?_⟩
  have hσ : σ ∈ (chainSubcomplex (a := ⦋2⦌) ![x, y, z] b).obj (op ⦋0⦌) := by
    have key : ∀ (e : Fin 3) (i : Fin 2) (a : Fin 3),
        SimplexCategory.δ i ≫ SimplexCategory.δ e = SimplexCategory.const ⦋0⦌ ⦋2⦌ a →
        ((X.slice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ a).op).app (op b)).app _ σ =
          ((X.slice.map (SimplexCategory.δ i).op).app (op b)).app _
            (((X.slice.map (SimplexCategory.δ e).op).app (op b)).app _ σ) := fun e i a h ↦ by
      rw [← h, op_comp, X.slice.map_comp]
      rfl
    intro i
    fin_cases i
    · refine Set.mem_of_eq_of_mem ((key 2 1 0 (by decide)).trans ?_) f.2.1
      rw [hf]; rfl
    · refine Set.mem_of_eq_of_mem ((key 2 0 1 (by decide)).trans ?_) f.2.2
      rw [hf]; rfl
    · refine Set.mem_of_eq_of_mem ((key 0 0 2 (by decide)).trans ?_) g.2.2
      rw [hg]; rfl
  let t : ((chainSpace (a := ⦋2⦌) ![x, y, z]).obj (op b)) _⦋0⦌ := ⟨σ, hσ⟩
  refine Eq.trans ?_ (((mapSpace.isHomotopic_app_of_π₀_eq hH hc (op b)).π₀_mk_eq t).trans
    (congrArg SSet.π₀.mk (Subtype.ext hh : (q.app (op b)).app _ t = h)))
  exact congrArg (fun r ↦ SSet.π₀.mk ((μ.app (op b)).app _ r))
    (Prod.ext (Subtype.ext hf.symm) (Subtype.ext hg.symm))

end Canon.MultiSimplicialSpace
