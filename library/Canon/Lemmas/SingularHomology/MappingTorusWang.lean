import Canon.Lemmas.SingularHomology.CyclicCoveringWang
import Canon.Lemmas.SingularHomology.HomotopicChainMap
import Canon.Lemmas.Topology.MappingTorus.Presentation

/-!
# Vanishing of the homology of a mapping torus

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`, and let `t` be
the deck transformation `y ↦ 1 +ᵥ y`.  The Wang sequence
`H_{k+1}(E) → H_{k+1}(Y) → H_k(E) → H_k(E)`, whose last map is `t - 1`, shows that `H_{k+1}(Y)`
vanishes when `H_{k+1}(E)` does and `t` fixes no class of `H_k(E)` other than zero
(`CyclicCovering.subsingleton_homology_succ_of_deck`).  The proof is on singular chains: a cycle
`ζ` of `Y` lifts to a chain `ζ'` of `E` whose boundary is `t u - u` for a cycle `u`; the class
of `u` is fixed by `t`, so `u = ∂ v`, and `ζ' - (t v - v)` is a cycle of `E` over `ζ`.

For a space `M` presented as the mapping torus of a homeomorphism `φ` of `X`, the covering is
`X × ℝ → M`, the projection `X × ℝ → X` is a homotopy equivalence, and it carries the deck
transformation to `φ`.  Hence `H_{k+1}(M)` vanishes when `H_{k+1}(X)` does and `φ` fixes no class
of `H_k(X)` other than zero (`MappingTorusB.IsPresentation.subsingleton_homology_succ`).
-/

open CategoryTheory AlgebraicTopology

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- **Exactness of the Wang sequence at the base.**  If the `(k + 1)`-st integral homology of
the covering space of an infinite cyclic covering vanishes and the deck transformation fixes no
class of its `k`-th homology other than zero, then the `(k + 1)`-st homology of the base
vanishes. -/
theorem subsingleton_homology_succ_of_deck (k : ℕ)
    (hE : Subsingleton ((singularChainComplexB ℤ E).homology (k + 1)))
    (hfix : ∀ z : (singularChainComplexB ℤ E).homology k,
      (HomologicalComplex.homologyMap (singularChainMap ℤ (deck hp 1)) k).hom z = z → z = 0) :
    Subsingleton ((singularChainComplexB ℤ Y).homology (k + 1)) := by
  -- the projection does not see the deck transformation
  have hpt : ∀ (n : ℕ) (c : (singularChainComplexB ℤ E).X n),
      ((singularChainMap ℤ (proj hp)).f n).hom (((singularChainMap ℤ (deck hp 1)).f n).hom c) =
        ((singularChainMap ℤ (proj hp)).f n).hom c := by
    intro n c
    have e : TopCat.ofHom (deck hp 1) ≫ TopCat.ofHom (proj hp) = TopCat.ofHom (proj hp) := by
      ext y
      exact hp.map_vadd 1
    have h : singularChainMap ℤ (deck hp 1) ≫ singularChainMap ℤ (proj hp) =
        singularChainMap ℤ (proj hp) := by
      rw [← Functor.map_comp, e]
    exact congrArg (fun g => (g.f n).hom c) h
  have key : ∀ z : (singularChainComplexB ℤ Y).homology (k + 1), z = 0 := by
    intro z
    obtain ⟨ζ, hζ, rfl⟩ := exists_cycleClass ℤ (k + 1) z
    obtain ⟨ζ', rfl⟩ := surjective_singularChainMap_proj hp (k + 1) ζ
    -- the boundary of the lift `ζ'` dies in the base, so it is `t u - u`
    have hcomm := congrArg (fun g => g.hom ζ') ((singularChainMap ℤ (proj hp)).comm (k + 1) k)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
    have h1 : ((singularChainMap ℤ (proj hp)).f k).hom
        (((singularChainComplexB ℤ E).d (k + 1) k).hom ζ') = 0 :=
      hcomm.symm.trans ((isCycle_succ_iff ℤ k _).1 hζ)
    obtain ⟨u, hu⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hp k _ h1
    -- `u` is a cycle, since `t - 1` is injective on chains
    have hu' : IsCycle ℤ _ k u := by
      apply eq_zero_of_singularChainMap_deck_eq hp
      change ((singularChainMap ℤ (deck hp 1)).f ((ComplexShape.down ℕ).next k)).hom
          (((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom u) =
        ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom u
      have h3 := congrArg ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom hu
      have h5 : ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom
          (((singularChainComplexB ℤ E).d (k + 1) k).hom ζ') = 0 := isCycle_d ℤ k ζ'
      rw [map_sub, h5] at h3
      have h6 := congrArg (fun g => g.hom u)
        ((singularChainMap ℤ (deck hp 1)).comm k ((ComplexShape.down ℕ).next k))
      exact h6.symm.trans (sub_eq_zero.1 h3.symm)
    -- the class of `u` is fixed by the deck transformation, hence zero, and `u = ∂ v`
    have h2 : (HomologicalComplex.homologyMap (singularChainMap ℤ (deck hp 1)) k).hom
        (cycleClass ℤ _ k u) = cycleClass ℤ _ k u := by
      rw [homologyMap_cycleClass ℤ _ k u hu', ← sub_eq_zero,
        ← cycleClass_sub ℤ k _ _ (isCycle_map ℤ _ k u hu') hu', ← hu, cycleClass_d]
    obtain ⟨v, hv⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k u hu' (hfix _ h2)
    -- `ζ' - (t v - v)` is a cycle of the covering space with the same image in the base
    have hcomm' := congrArg (fun g => g.hom v) ((singularChainMap ℤ (deck hp 1)).comm (k + 1) k)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm'
    have h4 : IsCycle ℤ _ (k + 1)
        (ζ' - (((singularChainMap ℤ (deck hp 1)).f (k + 1)).hom v - v)) := by
      rw [isCycle_succ_iff, map_sub, map_sub, hcomm', hv, hu, sub_self]
    have h5 : ((singularChainMap ℤ (proj hp)).f (k + 1)).hom
        (ζ' - (((singularChainMap ℤ (deck hp 1)).f (k + 1)).hom v - v)) =
          ((singularChainMap ℤ (proj hp)).f (k + 1)).hom ζ' := by
      rw [map_sub, map_sub, hpt, sub_self, sub_zero]
    rw [← h5, ← homologyMap_cycleClass ℤ _ (k + 1) _ h4,
      Subsingleton.elim (cycleClass ℤ _ (k + 1)
        (ζ' - (((singularChainMap ℤ (deck hp 1)).f (k + 1)).hom v - v))) 0, map_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end CyclicCovering

namespace MappingTorusB.IsPresentation

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- **The homology of a mapping torus above the fixed classes.**  Let `M` be presented as the
mapping torus of a homeomorphism `φ` of `X`.  If the `(k + 1)`-st integral homology of `X`
vanishes and `φ` fixes no class of the `k`-th homology of `X` other than zero, then the
`(k + 1)`-st homology of `M` vanishes. -/
theorem subsingleton_homology_succ (hq : IsPresentation φ q) (k : ℕ)
    (hX : Subsingleton ((singularChainComplexB ℤ X).homology (k + 1)))
    (hφ : ∀ z : (singularChainComplexB ℤ X).homology k,
      (HomologicalComplex.homologyMap (singularChainMap ℤ (φ : C(X, X))) k).hom z = z → z = 0) :
    Subsingleton ((singularChainComplexB ℤ M).homology (k + 1)) := by
  let _ := shiftAction φ
  have hp : IsAddQuotientCoveringMap q ℤ := hq.isAddQuotientCoveringMap
  let pr : C(X × ℝ, X) := (prodRealHomotopyEquiv X).toFun
  let i : C(X, X × ℝ) := (prodRealHomotopyEquiv X).invFun
  -- the projection to `X` is injective on homology
  have hpr : ∀ (n : ℕ) (z : (singularChainComplexB ℤ (X × ℝ)).homology n),
      (HomologicalComplex.homologyMap (singularChainMap ℤ pr) n).hom z = 0 → z = 0 := by
    intro n z hz
    have h1 : HomologicalComplex.homologyMap (singularChainMap ℤ (i.comp pr)) n =
        HomologicalComplex.homologyMap (singularChainMap ℤ (ContinuousMap.id (X × ℝ))) n :=
      homologyMap_singularChainMap_eq_of_homotopic ℤ (prodRealHomotopyEquiv X).left_inv n
    rw [singularChainMap_comp, HomologicalComplex.homologyMap_comp, singularChainMap_id,
      HomologicalComplex.homologyMap_id] at h1
    have h2 := congrArg (fun g => g.hom z) h1
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at h2
    rw [← h2, hz, map_zero]
  refine CyclicCovering.subsingleton_homology_succ_of_deck hp k
    ⟨fun a b => ?_⟩ fun z hz => hpr k z (hφ _ ?_)
  · have h0 : ∀ c : (singularChainComplexB ℤ (X × ℝ)).homology (k + 1), c = 0 := fun c =>
      hpr (k + 1) c (Subsingleton.elim _ _)
    rw [h0 a, h0 b]
  · -- the projection carries the deck transformation to `φ`
    have h1 : pr.comp (CyclicCovering.deck hp 1) = (φ : C(X, X)).comp pr := by
      ext a
      exact congrArg Prod.fst (shift_one_apply φ a)
    have h2 : HomologicalComplex.homologyMap (singularChainMap ℤ (CyclicCovering.deck hp 1)) k ≫
        HomologicalComplex.homologyMap (singularChainMap ℤ pr) k =
          HomologicalComplex.homologyMap (singularChainMap ℤ pr) k ≫
            HomologicalComplex.homologyMap (singularChainMap ℤ (φ : C(X, X))) k := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        ← singularChainMap_comp, ← singularChainMap_comp, h1]
    have h3 := congrArg (fun g => g.hom z) h2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
    rw [← h3, hz]

end MappingTorusB.IsPresentation
