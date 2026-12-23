/-
Smooth models of compact orientable surfaces with a complexity.
-/
import Canon.Surface.ChiMinus
import Canon.Lemmas.Surface.BordismModel
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Smooth models of compact orientable surfaces

A Hausdorff space with a complexity `χ₋`, a finite disjoint union of compact surfaces of finite
type, is homeomorphic to a compact smooth surface with boundary: each piece is the carrier of a
smooth bordism, and finite disjoint unions of smooth surfaces are smooth surfaces.

## Main results

* `Surface.HasChiMinus.exists_smoothModel`
-/

open Set
open scoped Manifold ContDiff

namespace Surface

/-- A Hausdorff space with a finite cover by disjoint open pieces, each homeomorphic to a compact
smooth surface with boundary, is homeomorphic to one. -/
theorem exists_smoothModel_of_pieces : ∀ (k : ℕ) {X : Type} [TopologicalSpace X] [T2Space X]
    (C : Fin k → Set X), (∀ j, IsOpen (C j)) → Pairwise (fun i j => Disjoint (C i) (C j)) →
    ⋃ j, C j = univ →
    (∀ j, ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F),
      Nonempty (F ≃ₜ C j)) →
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F),
      Nonempty (F ≃ₜ X)
  | 0, X, _, _, C, _, _, hcov, _ => by
    have : IsEmpty X := by
      refine ⟨fun x => ?_⟩
      have := hcov.symm.subset (mem_univ x)
      simp at this
    exact ⟨PEmpty, inferInstance, inferInstance, inferInstance, ChartedSpace.empty _ _,
      inferInstance, ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
                        continuous_toFun := continuous_of_discreteTopology
                        continuous_invFun := continuous_of_const fun x => isEmptyElim x }⟩⟩
  | k + 1, X, _, _, C, hopen, hdisj, hcov, hmodel => by
    let X' : Set X := ⋃ j : Fin k, C j.castSucc
    obtain ⟨F₀, _, _, _, _, _, ⟨e₀⟩⟩ := hmodel (Fin.last k)
    have hX' : IsOpen X' := isOpen_iUnion fun j => hopen _
    obtain ⟨F₁, _, _, _, _, _, ⟨e₁⟩⟩ := exists_smoothModel_of_pieces k (X := X')
      (fun j => Subtype.val ⁻¹' C j.castSucc) (fun j => (hopen _).preimage continuous_subtype_val)
      (fun i j hij => (hdisj fun h => hij (Fin.castSucc_injective _ h)).preimage _)
      (eq_univ_of_forall fun x => mem_iUnion.2 ((mem_iUnion (s := fun j : Fin k => C j.castSucc)).1 x.2))
      (fun j => by
        obtain ⟨F, i₁, i₂, i₃, i₄, i₅, ⟨e⟩⟩ := hmodel j.castSucc
        exact ⟨F, i₁, i₂, i₃, i₄, i₅, ⟨e.trans
          { toFun := fun x => ⟨⟨x.1, mem_iUnion.2 ⟨j, x.2⟩⟩, x.2⟩
            invFun := fun x => ⟨x.1.1, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }⟩⟩)
    let g : F₀ ⊕ F₁ → X := Sum.elim (fun a => (e₀ a : X)) fun b => (e₁ b : X)
    have hg : Continuous g :=
      continuous_sum_dom.2 ⟨continuous_subtype_val.comp e₀.continuous,
        continuous_subtype_val.comp e₁.continuous⟩
    have hne : ∀ a b, (e₀ a : X) ≠ (e₁ b : X) := fun a b h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (e₁ b).2
      exact disjoint_left.1 (hdisj (Fin.castSucc_lt_last j).ne') (h ▸ (e₀ a).2) hj
    have hbij : Function.Bijective g := by
      refine ⟨?_, fun x => ?_⟩
      · rintro (a | b) (a' | b') h
        · exact congrArg Sum.inl (e₀.injective (Subtype.ext h))
        · exact absurd h (hne a b')
        · exact absurd h.symm (hne a' b)
        · exact congrArg Sum.inr (e₁.injective (Subtype.ext h))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
        cases j using Fin.lastCases with
        | last => exact ⟨.inl (e₀.symm ⟨x, hj⟩), by simp [g]⟩
        | cast j => exact ⟨.inr (e₁.symm ⟨x, mem_iUnion.2 ⟨j, hj⟩⟩), by simp [g]⟩
    exact ⟨F₀ ⊕ F₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hg⟩⟩

/-- A Hausdorff space with a complexity is homeomorphic to a compact smooth surface with
boundary. -/
theorem HasChiMinus.exists_smoothModel {S : Type} [TopologicalSpace S] [T2Space S] {c : ℕ}
    (h : HasChiMinus S c) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F),
      Nonempty (F ≃ₜ S) := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcov, htype, -⟩ := h
  refine exists_smoothModel_of_pieces k C hopen hdisj hcov fun j => ?_
  obtain ⟨_, W, ⟨e⟩⟩ := (htype j).exists_bordism
  exact ⟨W.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨e⟩⟩

end Surface
