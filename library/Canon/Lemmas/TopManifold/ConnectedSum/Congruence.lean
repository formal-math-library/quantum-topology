/-
Connected sums and oriented homeomorphisms.
-/
import Canon.Lemmas.TopManifold.ConnectedSum.Pieces

/-!
# Connected sums and oriented homeomorphisms

Oriented homeomorphism of manifolds is an equivalence relation, and connected sums only depend on
the oriented homeomorphism types of the summands and of the sum.

## Main results

* `TopManifold.OrientedManifold.Homeomorphic.symm`, `trans`.
* `TopManifold.IsConnectedSum.symm`: connected sums do not see the order.
* `TopManifold.IsConnectedSum.congr`: they respect oriented homeomorphisms.
-/

open FiniteTypeFoundations.LocalDegree Set Filter Topology Function

universe u

namespace TopManifold

variable {n : ℕ} {A A' B B' K P P' : OrientedManifold.{u} n}

/-- Connected sums do not see the order. -/
theorem IsConnectedSum.symm (h : IsConnectedSum A B P) : IsConnectedSum B A P :=
  let ⟨_, _, _, _, hd⟩ := h.exists_isSumBy
  hd.swap.isConnectedSum

variable [NeZero n]

/-- An oriented homeomorphism, point by point. -/
theorem carries_of_homeomorph {h : A.carrier ≃ₜ B.carrier}
    (hh : A.orientation.PreservesOn B.orientation h univ) {x : A.carrier}
    (hx : x ∈ manifoldInterior n A.carrier) :
    Carries (localClass A.orientation) (localClass B.orientation) h x :=
  (preservesOn_iff A.isTopologicalManifold B.isTopologicalManifold isOpen_univ
    (h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1 hh x (mem_univ x) hx

namespace OrientedManifold

/-- Every oriented manifold is homeomorphic to itself. -/
theorem Homeomorphic.refl (A : OrientedManifold.{u} n) : A.Homeomorphic A :=
  ⟨Homeomorph.refl _, (preservesOn_iff A.isTopologicalManifold A.isTopologicalManifold isOpen_univ
    isOpen_univ.isOpenEmbedding_subtypeVal).2 fun x _ _ => Carries.self _ x⟩

/-- Oriented homeomorphism is symmetric. -/
theorem Homeomorphic.symm (h : A.Homeomorphic B) : B.Homeomorphic A := by
  obtain ⟨h, hh⟩ := h
  have := A.isTopologicalManifold.t2Space
  refine ⟨h.symm, (preservesOn_iff B.isTopologicalManifold A.isTopologicalManifold isOpen_univ
    (h.symm.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).2 fun y _ hy => ?_⟩
  obtain ⟨x, rfl⟩ := h.surjective y
  have he : IsOpenEmbedding ((univ : Set A.carrier).domRestrict h) :=
    h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hx := (mem_manifoldInterior_iff_of_embedding isOpen_univ he (mem_univ x)).1 hy
  exact Carries.of_comp isOpen_univ (mem_univ x) he (carries_of_homeomorph hh hx)
    ((Carries.self _ x).congr (Eventually.of_forall fun z => (h.symm_apply_apply z).symm))

/-- Oriented homeomorphism is transitive. -/
theorem Homeomorphic.trans (h : A.Homeomorphic B) (g : B.Homeomorphic K) : A.Homeomorphic K := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨g, hg⟩ := g
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  refine ⟨h.trans g, (preservesOn_iff A.isTopologicalManifold K.isTopologicalManifold isOpen_univ
    ((h.trans g).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).2 fun x _ hx => ?_⟩
  exact (carries_of_homeomorph hh hx).comp (carries_of_homeomorph hg
    ((mem_manifoldInterior_iff_of_embedding isOpen_univ
      (h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mem_univ x)).2 hx))

end OrientedManifold

/-- A connected sum followed by an oriented homeomorphism. -/
theorem IsConnectedSum.congr_sum (h : IsConnectedSum A B P) (hP : P.Homeomorphic P') :
    IsConnectedSum A B P' := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := h.exists_isSumBy
  obtain ⟨φ, hφ⟩ := hP
  have := P.isTopologicalManifold.t2Space
  have piece : ∀ {A : OrientedManifold.{u} n} {U : Set A.carrier} {j : A.carrier → P.carrier},
      IsOpen U → IsOpenEmbedding (U.domRestrict j) →
      A.orientation.PreservesOn P.orientation j U →
      IsOpenEmbedding (U.domRestrict (φ ∘ j)) ∧
        A.orientation.PreservesOn P'.orientation (φ ∘ j) U := by
    intro A U j hU hj hp
    have hA := A.isTopologicalManifold
    have := hA.t2Space
    have he : IsOpenEmbedding (U.domRestrict (φ ∘ j)) := φ.isOpenEmbedding.comp hj
    refine ⟨he, (preservesOn_iff hA P'.isTopologicalManifold hU he).2 fun a ha hai => ?_⟩
    exact ((preservesOn_iff hA P.isTopologicalManifold hU hj).1 hp a ha hai).comp
      (carries_of_homeomorph hφ ((mem_manifoldInterior_iff_of_embedding hU hj ha).2 hai))
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  obtain ⟨e₁, p₁⟩ := piece isOpen_compl_singleton hd.piece₁ hd.preserves₁
  obtain ⟨e₂, p₂⟩ := piece isOpen_compl_singleton hd.piece₂ hd.preserves₂
  refine ⟨i₁, i₂, φ ∘ j₁, φ ∘ j₂, hd.chart₁, hd.chart₂, e₁, e₂, p₁, p₂, ?_, ?_,
    fun x hx => congrArg φ (hd.glue x hx)⟩
  · rw [image_comp, image_comp, ← image_union, hd.cover, image_univ, φ.surjective.range_eq]
  · rw [image_comp, image_comp, ← image_inter φ.injective, hd.meet, ← image_comp φ j₁]

/-- A connected sum after an oriented homeomorphism of the first summand. -/
theorem IsConnectedSum.congr_left (h : IsConnectedSum A B P) (hA : A.Homeomorphic A') :
    IsConnectedSum A' B P := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := h.exists_isSumBy
  obtain ⟨φ, hφ'⟩ := hA.symm
  have hA' := A'.isTopologicalManifold
  have := hA'.t2Space
  have := A.isTopologicalManifold.t2Space
  have hmem : ∀ a : ({φ.symm (i₁ 0)}ᶜ : Set A'.carrier), φ a ∈ ({i₁ 0}ᶜ : Set A.carrier) :=
    fun a e => a.2 (mem_singleton_iff.2
      ((φ.symm_apply_apply a.1).symm.trans (congrArg φ.symm e)))
  have hU : IsOpen ({φ.symm (i₁ 0)}ᶜ : Set A'.carrier) := isOpen_compl_singleton
  have he : IsOpenEmbedding (({φ.symm (i₁ 0)}ᶜ : Set A'.carrier).domRestrict (j₁ ∘ φ)) :=
    hd.piece₁.comp (IsOpenEmbedding.of_comp
      (fun a : ({φ.symm (i₁ 0)}ᶜ : Set A'.carrier) =>
        (⟨φ a, hmem a⟩ : ({i₁ 0}ᶜ : Set A.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (φ.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal))
  have him : (j₁ ∘ φ) '' {φ.symm (i₁ 0)}ᶜ = j₁ '' {i₁ 0}ᶜ := by
    rw [image_comp, image_compl_eq φ.bijective, image_singleton, φ.apply_symm_apply]
  refine ⟨φ.symm ∘ i₁, i₂, j₁ ∘ φ, j₂, φ.symm.isOpenEmbedding.comp hd.chart₁, hd.chart₂, he,
    hd.piece₂, (preservesOn_iff hA' P.isTopologicalManifold hU he).2 fun a ha hai => ?_,
    hd.preserves₂, him ▸ hd.cover, ?_, fun x hx => ?_⟩
  · exact (carries_of_homeomorph hφ' hai).comp (hd.carries₁ (hmem ⟨a, ha⟩)
      ((mem_manifoldInterior_iff_of_embedding isOpen_univ
        (φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mem_univ a)).2 hai))
  · show (j₁ ∘ φ) '' {φ.symm (i₁ 0)}ᶜ ∩ _ = _
    rw [him, hd.meet, image_comp φ.symm i₁, image_comp j₁ φ, ← image_comp φ φ.symm,
      φ.self_comp_symm, image_id]
  · show j₁ (φ (φ.symm (i₁ x))) = _
    rw [φ.apply_symm_apply]
    exact hd.glue x hx

/-- **Connected sums respect oriented homeomorphisms.** -/
theorem IsConnectedSum.congr (h : IsConnectedSum A B P) (hA : A.Homeomorphic A')
    (hB : B.Homeomorphic B') (hP : P.Homeomorphic P') : IsConnectedSum A' B' P' :=
  ((h.congr_left hA).symm.congr_left hB).symm.congr_sum hP

end TopManifold
