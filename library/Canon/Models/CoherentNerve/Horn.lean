import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory Simplicial SSet

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The `n`-simplices of Mathlib's simplicial nerve are the simplicial functors from the
simplicial thickening of `[n]` to `C`. -/
lemma simplicialNerve_obj (n : ℕ) :
    (SimplicialNerve C) _⦋n⦌ =
      EnrichedFunctor SSet (SimplicialThickening (ULift (Fin (n + 1)))) C :=
  rfl

/-- The `j`-th face of an `(n + 1)`-simplex of the simplicial nerve is its composite with the
thickening of the coface map `δ j`. -/
lemma simplicialNerve_δ {n : ℕ} (j : Fin (n + 2)) (G : (SimplicialNerve C) _⦋n + 1⦌) :
    (SimplicialNerve C).δ j G =
      (SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet G :=
  rfl

/-- The extension property of HTT 1.1.5.10 for the inner horn `Λ[n + 2, i]` in the language of
simplicial categories: every compatible family of simplicial functors on the faces `j ≠ i` is
the family of faces of one simplicial functor on the thickening of `[n + 2]`. -/
def FacesExtend (n : ℕ) (i : Fin (n + 3)) : Prop :=
  ∀ F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌,
    horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj)) →
      ∃ G : (SimplicialNerve C) _⦋n + 2⦌, ∀ j hj, (SimplicialNerve C).δ j G = F j hj

/-- If compatible families of simplicial functors on the faces of every inner horn extend, the
simplicial nerve is a quasi-category: HTT 1.1.5.10's rephrasing of the horn-filling
problem. -/
theorem quasicategory_of_facesExtend
    (h : ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) → FacesExtend C n i) :
    (SimplicialNerve C).Quasicategory := by
  refine ⟨fun n i σ₀ h0 hn => ?_⟩
  have hc : horn.IsCompatible
      (fun j hj => yonedaEquiv.symm (yonedaEquiv (horn.ι i j hj ≫ σ₀))) := by
    simp only [Equiv.symm_apply_apply]
    exact horn.IsCompatible.of_hom σ₀
  obtain ⟨G, hG⟩ := h n i h0 hn _ hc
  refine ⟨yonedaEquiv.symm G, horn.hom_ext' (fun j hj => ?_)⟩
  rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hG j hj, Equiv.symm_apply_apply]

/-- In a compatible family of simplicial functors on the faces of `Λ[n + 2, i]`, the functors on
faces `j < k` agree on their common face: the thickening of `[n]` sits in both, by `δ (k - 1)`
in the face `j` and by `δ j` in the face `k`. This is what makes `ℭ[Λⁿᵢ]` glue. -/
lemma facesAgree {n : ℕ} {i : Fin (n + 3)}
    (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj)))
    (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    (SimplicialThickening.functor
        (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))).toOrderHom.uliftMap).comp SSet
        (F j hj) =
      (SimplicialThickening.functor
        (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))).toOrderHom.uliftMap).comp SSet
        (F k hk) := by
  have h := (horn.isCompatible_iff _).1 hF j k hj hk hjk
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at h
  exact yonedaEquiv.symm.injective h

end Canon.Models.CoherentNerve
