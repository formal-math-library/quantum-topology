/-
The irreducible common values of two families of maps of representations form a compact set.
-/
import Canon.Lemmas.SU2Rep.LocusTangent
import Canon.Lemmas.SU2Rep.RepSpaceTopology

/-!
# Compactness of the irreducible meetings

Let `f t` and `h t` be continuous families of maps from `Hom(G₁, SU(2))` and `Hom(G₂, SU(2))` to
`Hom(Γ, SU(2))` that commute with conjugation.  The pairs of irreducible classes with the same image
form a compact set if near each reducible pair there are no irreducible ones.

## Main results

* `ComparisonTheorems.Walker.exists_isCompact_meetings`
* `ComparisonTheorems.Walker.isCompact_setOf_mem_of_family`: the maps of irreducible classes are proper.
-/

open Matrix SU2Rep Topology Filter Set

namespace ComparisonTheorems.Walker

attribute [local instance] homTopology

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂]
  {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : ℝ → (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
  {H : ℝ × irreducibleLocus G₂ → irreducibleLocus Γ}

/-- The classes that a continuous family of maps of representations sends to a compact set of
irreducible classes, in a compact time, form a compact set. -/
theorem isCompact_setOf_mem_of_family
    (hf : Continuous fun z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) => f z.1 z.2)
    (hred : ∀ t σ, IsIrreducible (f t σ) → IsIrreducible σ)
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ))
    {T : Set ℝ} (hT : IsCompact T) {S : Set (irreducibleLocus Γ)} (hS : IsCompact S) :
    IsCompact {z : ℝ × irreducibleLocus G₁ | z.1 ∈ T ∧ F z ∈ S} := by
  have := compactSpace_hom (Γ := G₁) isInducing_homTopology
  have := t2Space_repSpace (Γ := Γ)
  have hS' : IsClosed (Subtype.val '' S : Set (RepSpace Γ)) :=
    (hS.image continuous_subtype_val).isClosed
  have hZ : IsCompact {z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) |
      z.1 ∈ T ∧ RepSpace.mk (f z.1 z.2) ∈ Subtype.val '' S} :=
    (hT.prod isCompact_univ).of_isClosed_subset
      ((hT.isClosed.preimage continuous_fst).inter
        (hS'.preimage (continuous_repSpaceMk.comp hf))) fun z hz => ⟨hz.1, trivial⟩
  have hi : IsInducing (Prod.map id Subtype.val : ℝ × irreducibleLocus G₁ → ℝ × RepSpace G₁) :=
    IsInducing.id.prodMap IsInducing.subtypeVal
  rw [hi.isCompact_iff]
  convert hZ.image (continuous_fst.prodMk (continuous_repSpaceMk.comp continuous_snd)) using 1
  ext ⟨t, a⟩
  constructor
  · rintro ⟨⟨t', ⟨a', ha'⟩⟩, ⟨ht, hS⟩, he⟩
    obtain ⟨σ, rfl, hσ⟩ := ha'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact ⟨(t', σ), ⟨ht, _, hS, hF _ _ _⟩, rfl⟩
  · rintro ⟨⟨t', σ⟩, ⟨ht, x, hx, hxe⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    have hσ : RepSpace.mk σ ∈ irreducibleLocus G₁ :=
      mk_mem_irreducibleLocus_iff.2 (hred t' σ (mk_mem_irreducibleLocus_iff.1 (hxe ▸ x.2)))
    refine ⟨(t', ⟨RepSpace.mk σ, hσ⟩), ⟨ht, ?_⟩, rfl⟩
    rwa [show F (t', ⟨RepSpace.mk σ, hσ⟩) = x from Subtype.ext ((hF _ _ _).trans hxe.symm)]

/-- **The irreducible meetings form a compact set** if near each pair with a reducible member all
pairs with the same image have one. -/
theorem exists_isCompact_meetings
    (hf : Continuous fun z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) => f z.1 z.2)
    (hh : Continuous fun z : ℝ × (G₂ →* specialUnitaryGroup (Fin 2) ℂ) => h z.1 z.2)
    (hconj : ∀ t k τ, h t (conj k τ) = conj k (h t τ))
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ))
    (hH : ∀ t τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H (t, ⟨RepSpace.mk τ, hτ⟩)).1 = RepSpace.mk (h t τ))
    {T : Set ℝ} (hT : IsCompact T)
    (hiso : ∀ t ∈ T, ∀ σ τ, f t σ = h t τ → ¬(IsIrreducible σ ∧ IsIrreducible τ) →
      ∀ᶠ z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) × (G₂ →* specialUnitaryGroup (Fin 2) ℂ) in
        𝓝 (t, σ, τ), f z.1 z.2.1 = h z.1 z.2.2 → ¬(IsIrreducible z.2.1 ∧ IsIrreducible z.2.2)) :
    ∃ K : Set (irreducibleLocus G₁ × irreducibleLocus G₂), IsCompact K ∧
      ∀ t ∈ T, ∀ a b, F (t, a) = H (t, b) → (a, b) ∈ K := by
  have := compactSpace_hom (Γ := G₁) isInducing_homTopology
  have := compactSpace_hom (Γ := G₂) isInducing_homTopology
  have := t2Space_hom (Γ := Γ) isInducing_homTopology
  let Z : Set (ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) × (G₂ →* specialUnitaryGroup (Fin 2) ℂ)) :=
    {z | z.1 ∈ T ∧ f z.1 z.2.1 = h z.1 z.2.2 ∧ IsIrreducible z.2.1 ∧ IsIrreducible z.2.2}
  have hZ : IsClosed Z := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hcl : IsClosed {z : ℝ × (G₁ →* specialUnitaryGroup (Fin 2) ℂ) ×
        (G₂ →* specialUnitaryGroup (Fin 2) ℂ) | z.1 ∈ T ∧ f z.1 z.2.1 = h z.1 z.2.2} :=
      (hT.isClosed.preimage continuous_fst).inter
        (isClosed_eq (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
          (hh.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have hsub : Z ⊆ {z | z.1 ∈ T ∧ f z.1 z.2.1 = h z.1 z.2.2} := fun y hy => ⟨hy.1, hy.2.1⟩
    obtain ⟨h1, h2⟩ := closure_minimal hsub hcl hz
    refine ⟨h1, h2, by_contra fun h3 => ?_⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_frequently.1 hz |>.and_eventually
      (hiso _ h1 _ _ h2 h3) |>.exists
    exact hy' hy.2.1 hy.2.2
  have hZc : IsCompact Z :=
    (hT.prod isCompact_univ).of_isClosed_subset hZ fun z hz => ⟨hz.1, trivial⟩
  refine ⟨{p | ∃ z ∈ Z, RepSpace.mk z.2.1 = p.1.1 ∧ RepSpace.mk z.2.2 = p.2.1}, ?_, ?_⟩
  · have hi : IsInducing (Prod.map Subtype.val Subtype.val :
        irreducibleLocus G₁ × irreducibleLocus G₂ → RepSpace G₁ × RepSpace G₂) :=
      IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
    rw [hi.isCompact_iff]
    convert hZc.image ((continuous_repSpaceMk.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_repSpaceMk.comp (continuous_snd.comp continuous_snd))) using 1
    ext ⟨a, b⟩
    constructor
    · rintro ⟨p, ⟨z, hz, h1, h2⟩, he⟩
      exact ⟨z, hz, he ▸ Prod.ext h1 h2⟩
    · rintro ⟨z, hz, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨(⟨_, mk_mem_irreducibleLocus_iff.2 hz.2.2.1⟩,
        ⟨_, mk_mem_irreducibleLocus_iff.2 hz.2.2.2⟩), ⟨z, hz, rfl, rfl⟩, rfl⟩
  · rintro t ht ⟨a, σ, rfl, hσ⟩ ⟨b, τ, rfl, hτ⟩ he
    have h1 : RepSpace.mk (h t τ) = RepSpace.mk (f t σ) :=
      (hH t τ _).symm.trans ((congrArg Subtype.val he.symm).trans (hF t σ _))
    obtain ⟨k, hk⟩ := Quotient.exact h1
    have h2 : RepSpace.mk (conj k τ) = RepSpace.mk τ :=
      (Quotient.sound (s := conjSetoid G₂) ⟨k, rfl⟩).symm
    refine ⟨(t, σ, conj k τ), ⟨ht, hk.symm.trans (hconj t k τ).symm, hσ, ?_⟩, rfl, h2⟩
    exact mk_mem_irreducibleLocus_iff.1 (h2 ▸ mk_mem_irreducibleLocus_iff.2 hτ)

end ComparisonTheorems.Walker
