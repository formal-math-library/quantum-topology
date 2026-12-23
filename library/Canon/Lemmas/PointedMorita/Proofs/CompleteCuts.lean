import Canon.Lemmas.HigherCat.Proofs.InvertibleTetrahedron
import Canon.Lemmas.HigherCat.WeaklyEquivalentDiagrams
import Canon.Lemmas.PointedMorita.Proofs.DegenerateCuts
import Canon.Lemmas.PointedMorita.Proofs.InvertibleCuts

/-!
# Invertible bimodules are given by maps of algebras

Constructible factorization algebras on `ℝⁿ` are composed in each direction of space: there their
spaces form a Segal space in the number of hyperplanes.  This Segal space is complete.  For let `e`
be invertible, with the inverse `e'`, and let `M` be the composite of `e`, `e'` and `e`, an algebra
with three parallel hyperplanes.  Since both composites of neighbours are identities, `M` does not
see its first hyperplane.

## Main results

* `FactorizationHomology.isCompleteSegalSpace_slice_place`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat
open InfinityCat hiding sliceFunctor

namespace FactorizationHomology

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {𝒯 : Set (Set (Fin n))}
  {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))}

/-- **Completeness in the directions of space.** Let the spaces of cells of `Z` be, over
stratifications of `ℝⁿ`, the spaces of chains of maps between constructible factorization algebras.
If `Z` is a Segal space in a direction `d < n`, then it is a complete one. -/
theorem isCompleteSegalSpace_slice_place (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
    {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hZ : CobordismProgram.AreWeaklyEquivalent
      ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z) (factorizationSpaces π 𝒯 h))
    (k : SegalGamma) (d : Fin n) (K : Fin (n + 1 + m) → SimplexCategory)
    (hS : IsSegalSpace ((Z.obj k).slice (place m d) K)) :
    IsCompleteSegalSpace ((Z.obj k).slice (place m d) K) := by
  obtain ⟨f₁, f₂, g₀, g₁, g₂, hf₁, hf₂, hg₀, hg₁, hg₂, hc, key⟩ :=
    exists_combMaps (π := π) (𝒯 := 𝒯) (h := h) d K
  let S := (Z.obj k).slice (place m d) K
  let G := (𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z
  let F := factorizationSpaces π 𝒯 h
  let c {a b : SimplexCategory} {s t : ℕ} (f : comb d K a s ⟶ comb d K b t) :
    (k, comb d K a s) ⟶ (k, comb d K b t) := (𝟙 k, f)
  have map {a b : SimplexCategory} {s t : ℕ} {f : comb d K a s ⟶ comb d K b t} {α : b ⟶ a}
      (hf : f.index = (sliceFunctor (place m d) K).map α) : G.map (c f) = S.map α.op := by
    change (Z.map (𝟙 k)).app _ ≫ (Z.obj k).map f.index.op = _
    rw [hf, CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  have const {E : SimplexCategory ⥤ SimplexCategory} {x : SimplexCategory}
      (hE : E = (Functor.const _).obj x) {a b : SimplexCategory} (α : a ⟶ b) : IsIso (E.map α) := by
    subst hE
    exact IsIso.id x
  obtain ⟨φ, hφ⟩ := hZ.exists_π₀_equiv
  have nat {a b : SimplexCategory} {s t : ℕ} {f : comb d K a s ⟶ comb d K b t} {α : b ⟶ a}
      (hf : f.index = (sliceFunctor (place m d) K).map α) {p : (S.obj (op a)) _⦋0⦌}
      {q : (F.obj (k, comb d K a s)) _⦋0⦌} (hq : π₀.mk q = φ (k, comb d K a s) (π₀.mk p)) :
      π₀.mk ((F.map (c f)).app _ q) = φ (k, comb d K b t) (π₀.mk ((S.map α.op).app _ p)) :=
    map hf ▸ (congrArg (mapπ₀ (F.map (c f))) hq).trans (hφ (c f) (π₀.mk p)).symm
  refine Bridge.isCompleteSegalSpace_of_diag hS ?_ fun e he => ?_
  · have := (hZ.isHomotopyPullback_iff (a := 𝟙 _) (b := 𝟙 _) (f := c g₀) (g := c g₀) rfl).2 (by
      rw [CategoryTheory.Functor.map_id]
      exact isHomotopyPullback_factorizationSpaces_map k g₀ hc hπ fun i hi => hg₀ ▸ const
        (if_neg fun h => (h ▸ hi).not_gt d.2) _)
    rw [CategoryTheory.Functor.map_id, show _ = S.σ (0 : Fin 1) from map hg₀] at this
    exact this
  · obtain ⟨t, e', h₁, h₂⟩ := exists_tetrahedron_degenerate hS he
    obtain ⟨M, hM⟩ := π₀.mk_surjective (φ (k, comb d K ⦋3⦌ 0) (π₀.mk t))
    obtain ⟨N', hN'⟩ := π₀.mk_surjective (φ (k, comb d K ⦋1⦌ 2) (π₀.mk e'))
    obtain ⟨N, hN⟩ := π₀.mk_surjective (φ (k, comb d K ⦋1⦌ 0) (π₀.mk e))
    obtain ⟨N₀, hN₀⟩ := key k M N' N
      ((nat hg₁ hN').trans ((congrArg _ h₁).trans (nat hf₁ hM).symm))
      ((nat hg₂ hN).trans ((congrArg _ h₂).trans (nat hf₂ hM).symm))
    obtain ⟨x, hx⟩ := (φ (k, comb d K ⦋0⦌ 0)).surjective (π₀.mk N₀)
    obtain ⟨x, rfl⟩ := π₀.mk_surjective x
    exact ⟨x, (φ (k, comb d K ⦋1⦌ 0)).injective
      ((nat hg₀ hx.symm).symm.trans ((congrArg π₀.mk hN₀).trans hN))⟩

end FactorizationHomology
