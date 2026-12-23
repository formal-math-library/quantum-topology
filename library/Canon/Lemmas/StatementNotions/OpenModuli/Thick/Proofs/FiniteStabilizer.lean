/-
The stabilisers of the mapping class group in the Teichmüller space are finite.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Isotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.FiniteIndex

/-!
# Finite stabilisers

The mapping class group of a surface with open boundaries acts on its Teichmüller space with finite
stabilisers.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.finite_setOf_app_eq`
-/

open ChainFactorization Set Function Topology Manifold CategoryTheory Opposite Simplicial
open StableMappingClass.EarleEells
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- Surfaces with open boundaries have finitely many components. -/
theorem finite_connectedComponents (X : SurfaceFamily α β n) :
    Finite (ConnectedComponents X.carrier) := by
  let b : ExtendedSimplex n := Classical.arbitrary _
  let z₀ : halfAnnulus := middlePoint 0
  have hK := (X.isCompact_core b).image (ConnectedComponents.continuous_coe (α := X.carrier))
  have h : ∀ {f : halfAnnulus → X.carrier}, IsOpenEmbedding f → ∀ z,
      (f z₀ : ConnectedComponents X.carrier) = f z := fun hf z => ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range hf.continuous).subset_connectedComponent (mem_range_self z)
      (mem_range_self z₀))
  refine finite_univ_iff.1 ((hK.finite_of_discrete.union ((finite_range fun i =>
    (X.incoming i b z₀ : ConnectedComponents X.carrier)).union (finite_range fun j =>
      (X.outgoing j b z₀ : ConnectedComponents X.carrier)))).subset fun c _ => ?_)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  by_cases hx : x ∈ ((⋃ i, X.incoming i b '' {z | radius z < 2}) ∪
    ⋃ j, X.outgoing j b '' {z | 4 < radius z})ᶜ
  · exact .inl (mem_image_of_mem _ hx)
  · rcases not_not.1 hx with hx | hx
    · obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 hx
      exact .inr (.inl ⟨i, h ((X.isCollar_incoming i).isEmbeddingFamily.isOpenEmbedding b) z⟩)
    · obtain ⟨j, z, -, rfl⟩ := mem_iUnion.1 hx
      exact .inr (.inr ⟨j, h ((X.isCollar_outgoing j).isEmbeddingFamily.isOpenEmbedding b) z⟩)

variable {Y : SurfaceFamily α β 0}

/-- Components with open boundaries are not discs or annuli. -/
theorem not_isExceptional_of_mem_collars {x : Y.carrier} (hx : x ∈ Y.collars) :
    ¬ IsExceptional x := by
  intro h
  obtain ⟨o, ho⟩ := Y.exists_isComplexOrientation default
  obtain ⟨z, hz⟩ : ∃ z : EuclideanHalfSpace 2, 1 < ‖z.1‖ ∧ ‖z.1‖ < 2 :=
    ⟨⟨EuclideanSpace.single 1 (3 / 2), by simp⟩, by norm_num [PiLp.norm_single]⟩
  have h1 : ∀ {f : halfAnnulus → Y.carrier}, IsOpenEmbedding f → ∀ w, IsExceptional (f w) →
      ∀ w, IsExceptional (f w) := fun hf w hw w' =>
    (isPreconnected_range hf.continuous).subset_isClopen isClopen_isExceptional
      ⟨_, mem_range_self w, hw⟩ (mem_range_self w')
  rcases hx with hx | hx
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hx
    exact (isEnds ho).not_isExceptional (.inl i) hz.1 hz.2
      (h1 ((Y.isCollar_incoming i).isEmbeddingFamily.isOpenEmbedding default) w h _)
  · obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hx
    exact (isEnds ho).not_isExceptional (.inr j) hz.1 hz.2
      (h1 ((Y.isCollar_outgoing j).isEmbeddingFamily.isOpenEmbedding default) w h _)

/-- The automorphisms of a surface with open boundaries for one of its complex structures. -/
def automorphisms (J : Y.Structures 0) : Subgroup (Equiv.Perm Y.carrier) where
  carrier := {φ | IsIso (family J) (family J) fun _ => φ}
  one_mem' := .refl _
  mul_mem' h h' := h'.trans h
  inv_mem' {φ} h := h.symm fun _ => φ.symm_apply_apply

/-- Automorphisms isotopic to the identity have finite index among all automorphisms. -/
theorem relIndex_automorphisms_ne_zero (J : Y.Structures 0) :
    (isotopyGroup (𝓡∂ 2) Y.collars).relIndex (automorphisms J) ≠ 0 := by
  have := Y.finite_connectedComponents
  obtain ⟨o, ho⟩ := (family J).exists_isComplexOrientation default
  refine relIndex_isotopyGroup_ne_zero o (J.2.isComplexFamily.comp_self default)
    (J.2.isComplexFamily.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    Y.nonempty_freeBoundary Y.isOpen_collars (fun _ => not_isExceptional_of_mem_collars)
    (fun x => ?_)
    (fun φ (hφ : IsIso _ _ _) => hφ.isEmbeddingFamily.isLocalDiffeomorph_apply default)
    (fun φ (hφ : IsIso _ _ _) => hφ.isSmoothEmbedding.preservesAt ho ho)
    (fun φ (hφ : IsIso _ _ _) x hx => ?_)
    fun φ (hφ : IsIso _ _ _) => hφ.holomorphic default
  · by_cases h : (connectedComponent x ∩ Y.collars).Nonempty
    · exact .inl h
    · refine .inr ((Y.isCompact_core default).of_isClosed_subset isClosed_connectedComponent
        fun y hy hy' => h ⟨y, hy, hy'.imp (fun h => ?_) fun h => ?_⟩)
      · exact iUnion_mono (fun i => image_subset_range _ _) h
      · exact iUnion_mono (fun i => image_subset_range _ _) h
  · rcases hx with hx | hx
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
      exact hφ.incoming i default z
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
      exact hφ.outgoing j default z

/-- **Finite stabilisers.** The mapping class group acts on the Teichmüller space with finite
stabilisers. -/
theorem finite_setOf_app_eq (x : Y.teichmuller _⦋n⦌) :
    {g | (Y.teichmullerAction.ρ g).app (op ⦋n⦌) x = x}.Finite := by
  suffices h : ∀ x : Y.teichmuller _⦋0⦌,
      {g | (Y.teichmullerAction.ρ g).app (op ⦋0⦌) x = x}.Finite by
    let θ : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ 0
    refine (h (Y.teichmuller.map θ.op x)).subset fun g hg => ?_
    have h1 := ConcreteCategory.congr_hom ((Y.teichmullerAction.ρ g).naturality θ.op) x
    exact h1.trans (congrArg (Y.teichmuller.map θ.op) hg)
  intro x
  induction x using Quotient.inductionOn with
  | h J =>
  have : ∀ γ : Y.diffeomorphisms, ∃ φ : automorphisms J,
      (Y.teichmullerAction.ρ γ).app (op ⦋0⦌) (Quotient.mk _ J) = Quotient.mk _ J →
        γ.1⁻¹ * φ.1 ∈ isotopyGroup (𝓡∂ 2) Y.collars := fun γ => by
    by_cases hγ : (Y.teichmullerAction.ρ γ).app (op ⦋0⦌) (Quotient.mk _ J) = Quotient.mk _ J
    · obtain ⟨φ, -, h⟩ := Quotient.exact (s := Y.teichmullerSetoid _) hγ
      have h1 : IsIso (family J) (family J) fun _ => (φ default).1 ∘ γ.1 := by
        convert (isIso_map γ J).trans h using 2 with b
        rw [Subsingleton.elim b default]
      refine ⟨⟨(φ default).1 * γ.1, h1⟩, fun _ => ?_⟩
      simpa [mul_assoc] using conj_mem_isotopyGroup γ⁻¹ (φ default).2
    · exact ⟨1, fun h => (hγ h).elim⟩
  choose φ hφ using this
  have : ((isotopyGroup (𝓡∂ 2) Y.collars).subgroupOf (automorphisms J)).FiniteIndex :=
    ⟨relIndex_automorphisms_ne_zero J⟩
  refine finite_setOf_coset (fun γ => (φ γ : automorphisms J ⧸
    (isotopyGroup (𝓡∂ 2) Y.collars).subgroupOf (automorphisms J))) fun γ γ' h h' he => ?_
  have h1 : (φ γ)⁻¹ * φ γ' ∈ (isotopyGroup (𝓡∂ 2) Y.collars).subgroupOf (automorphisms J) :=
    QuotientGroup.eq.1 he
  have h2 := mul_mem (mul_mem (hφ γ h) h1) (inv_mem (hφ γ' h'))
  show γ.1⁻¹ * γ'.1 ∈ isotopyGroup (𝓡∂ 2) Y.collars
  simpa [mul_assoc] using h2

end StatementNotions.OpenModuli.SurfaceFamily

end
