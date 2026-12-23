/-
The pieces of a regluing.
-/
import Canon.Manifold3.Regluing

/-!
# The pieces of a regluing

For closed pieces and a homeomorphism of their intersection, the adjunction space is the same as a
space in which the two pieces are embedded as closed subspaces, cover it and meet exactly along
the glued intersection.

## Main results

* `Manifold3.IsRegluing.of_isClosedEmbedding`: two such embeddings give a regluing.
* `Manifold3.IsRegluing.exists_isClosedEmbedding`: a regluing of closed pieces by a homeomorphism
  has two such embeddings.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {H₁ H₂ : Set M} {N : Type*} [TopologicalSpace N]

/-- Two pieces embedded as closed subspaces, which cover the space and meet exactly where `ψ`
glues, give a regluing. -/
theorem IsRegluing.of_isClosedEmbedding {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {j₁ : H₁ → N}
    {j₂ : H₂ → N} (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hu : range j₁ ∪ range j₂ = univ)
    (hi : range j₁ ∩ range j₂ = j₁ '' {x | (x : M) ∈ H₂})
    (hg : ∀ x : ↥(H₁ ∩ H₂), j₁ ⟨x, x.2.1⟩ = j₂ ⟨ψ x, (ψ x).2.2⟩) : IsRegluing H₁ H₂ ψ N := by
  let r : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ → Prop := fun a b =>
    ∃ x : ↥(H₁ ∩ H₂), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨ψ x, (ψ x).2.2⟩
  let Φ : Quot r → N := Quot.lift (Sum.elim j₁ j₂) (by
    rintro _ _ ⟨x, rfl, rfl⟩
    exact hg x)
  have meet : ∀ x y, j₁ x = j₂ y → Quot.mk r (Sum.inl x) = Quot.mk r (Sum.inr y) := fun x y h => by
    obtain ⟨x', hx', e⟩ := hi.subset ⟨mem_range_self x, y, h.symm⟩
    obtain rfl := h₁.injective e
    exact Quot.sound ⟨⟨x', x'.2, hx'⟩, rfl,
      congrArg Sum.inr (h₂.injective (h.symm.trans (hg ⟨x', x'.2, hx'⟩)))⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨a | a⟩ ⟨b | b⟩ h
    · exact congrArg (fun x => Quot.mk r (Sum.inl x)) (h₁.injective h)
    · exact meet a b h
    · exact (meet b a h.symm).symm
    · exact congrArg (fun x => Quot.mk r (Sum.inr x)) (h₂.injective h)
  have hsurj : Function.Surjective Φ := fun p => by
    rcases (hu ▸ mem_univ p : p ∈ range j₁ ∪ range j₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [⟨Quot.mk r (Sum.inl x), rfl⟩, ⟨Quot.mk r (Sum.inr x), rfl⟩]
  have hc : Continuous Φ := continuous_quot_lift _ (h₁.continuous.sumElim h₂.continuous)
  have hclosed : IsClosedMap Φ := fun C hC => by
    have e : Φ '' C = j₁ '' ((fun x => Quot.mk r (Sum.inl x)) ⁻¹' C) ∪
        j₂ '' ((fun x => Quot.mk r (Sum.inr x)) ⁻¹' C) := by
      ext p
      constructor
      · rintro ⟨⟨a | a⟩, ha, rfl⟩
        exacts [Or.inl ⟨a, ha, rfl⟩, Or.inr ⟨a, ha, rfl⟩]
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        exacts [⟨_, ha, rfl⟩, ⟨_, ha, rfl⟩]
    rw [e]
    exact (h₁.isClosedMap _ (hC.preimage (continuous_quot_mk.comp continuous_inl))).union
      (h₂.isClosedMap _ (hC.preimage (continuous_quot_mk.comp continuous_inr)))
  exact ⟨((Equiv.ofBijective Φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hc hclosed).symm⟩

/-- A regluing of closed pieces by a homeomorphism of their intersection has the two pieces as
closed subspaces, which cover it and meet exactly along the glued intersection. -/
theorem IsRegluing.exists_isClosedEmbedding (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} (h : IsRegluing H₁ H₂ ψ N) :
    ∃ (j₁ : H₁ → N) (j₂ : H₂ → N), IsClosedEmbedding j₁ ∧ IsClosedEmbedding j₂ ∧
      range j₁ ∪ range j₂ = univ ∧ range j₁ ∩ range j₂ = j₁ '' {x | (x : M) ∈ H₂} ∧
      ∀ x : ↥(H₁ ∩ H₂), j₁ ⟨x, x.2.1⟩ = j₂ ⟨ψ x, (ψ x).2.2⟩ := by
  classical
  obtain ⟨φ⟩ := h
  let r : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ → Prop := fun a b =>
    ∃ x : ↥(H₁ ∩ H₂), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨ψ x, (ψ x).2.2⟩
  let rep : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ := Sum.elim Sum.inl fun y =>
    if h : (y : M) ∈ H₁ then Sum.inl ⟨ψ.symm ⟨y, h, y.2⟩, (ψ.symm ⟨y, h, y.2⟩).2.1⟩
    else Sum.inr y
  have hrep : ∀ a b, r a b → rep a = rep b := by
    rintro _ _ ⟨x, rfl, rfl⟩
    simp only [rep, Sum.elim_inl, Sum.elim_inr, dif_pos (ψ x).2.1]
    exact congrArg Sum.inl (Subtype.ext (congrArg Subtype.val (ψ.symm_apply_apply x)).symm)
  have e : ∀ a b, Quot.mk r a = Quot.mk r b → rep a = rep b := fun a b h =>
    congrArg (Quot.lift rep hrep) h
  let k₁ : H₁ → Quot r := fun x => Quot.mk r (Sum.inl x)
  let k₂ : H₂ → Quot r := fun y => Quot.mk r (Sum.inr y)
  have glue : ∀ x : ↥(H₁ ∩ H₂), k₁ ⟨x, x.2.1⟩ = k₂ ⟨ψ x, (ψ x).2.2⟩ := fun x =>
    Quot.sound ⟨x, rfl, rfl⟩
  have meet : ∀ x y, k₁ x = k₂ y →
      ∃ z : ↥(H₁ ∩ H₂), (z : M) = x ∧ (ψ z : M) = y := fun x y h => by
    have h' := e _ _ h
    by_cases hy : (y : M) ∈ H₁
    · refine ⟨ψ.symm ⟨y, hy, y.2⟩, ?_, by simp⟩
      simp only [rep, Sum.elim_inl, Sum.elim_inr, dif_pos hy, Sum.inl.injEq] at h'
      exact (congrArg Subtype.val h').symm
    · simp [rep, hy] at h'
  have inj₁ : Function.Injective k₁ := fun x x' h => Sum.inl_injective (e _ _ h)
  have inj₂ : Function.Injective k₂ := fun y y' h => by
    have h' := e _ _ h
    by_cases hy : (y : M) ∈ H₁ <;> by_cases hy' : (y' : M) ∈ H₁ <;>
      simp only [rep, Sum.elim_inr, dif_pos, dif_neg, hy, hy', not_false_eq_true, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at h'
    · have h₀ := ψ.symm.injective (a₁ := ⟨y, hy, y.2⟩) (a₂ := ⟨y', hy', y'.2⟩)
        (Subtype.ext (congrArg (fun z : ↥H₁ => (z : M)) h'))
      exact Subtype.ext (congrArg (fun z : ↥(H₁ ∩ H₂) => (z : M)) h₀)
    · exact h'
  have c₁ : IsClosedEmbedding fun z : ↥(H₁ ∩ H₂) => (⟨z, z.2.1⟩ : H₁) :=
    .of_comp h₁.isClosedEmbedding_subtypeVal.isEmbedding
      (h₁.inter h₂).isClosedEmbedding_subtypeVal
  have c₂ : IsClosedEmbedding fun z : ↥(H₁ ∩ H₂) => (⟨z, z.2.2⟩ : H₂) :=
    .of_comp h₂.isClosedEmbedding_subtypeVal.isEmbedding
      (h₁.inter h₂).isClosedEmbedding_subtypeVal
  have hm : IsQuotientMap (Quot.mk r) := isQuotientMap_quot_mk
  have closed₁ : IsClosedMap k₁ := fun C hC => by
    rw [← hm.isClosed_preimage, isClosed_sum_iff, ← preimage_comp, ← preimage_comp]
    refine ⟨by simpa only [show Quot.mk r ∘ Sum.inl = k₁ from rfl, inj₁.preimage_image] using hC,
      ?_⟩
    convert c₂.isClosedMap _ (hC.preimage (c₁.continuous.comp ψ.symm.continuous)) using 1
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨z, hz, hy⟩ := meet x y hxy
      refine ⟨ψ z, show (⟨ψ.symm (ψ z), _⟩ : H₁) ∈ C from ?_, Subtype.ext hy⟩
      rwa [show (⟨(ψ.symm (ψ z) : M), (ψ.symm (ψ z)).2.1⟩ : H₁) = x from
        Subtype.ext (by rw [ψ.symm_apply_apply]; exact hz)]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨_, hz, ?_⟩
      exact (glue (ψ.symm z)).trans (congrArg k₂ (Subtype.ext (by simp)))
  have closed₂ : IsClosedMap k₂ := fun C hC => by
    rw [← hm.isClosed_preimage, isClosed_sum_iff, ← preimage_comp, ← preimage_comp]
    refine ⟨?_, by simpa only [show Quot.mk r ∘ Sum.inr = k₂ from rfl,
      inj₂.preimage_image] using hC⟩
    convert c₁.isClosedMap _ (hC.preimage (c₂.continuous.comp ψ.continuous)) using 1
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨z, hz, hzy⟩ := meet x y hxy.symm
      exact ⟨z, show (⟨ψ z, (ψ z).2.2⟩ : H₂) ∈ C by
        rwa [show (⟨ψ z, (ψ z).2.2⟩ : H₂) = y from Subtype.ext hzy], Subtype.ext hz⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, (glue z).symm⟩
  refine ⟨φ.symm ∘ k₁, φ.symm ∘ k₂,
    φ.symm.isClosedEmbedding.comp (.of_continuous_injective_isClosedMap
      (continuous_quot_mk.comp continuous_inl) inj₁ closed₁),
    φ.symm.isClosedEmbedding.comp (.of_continuous_injective_isClosedMap
      (continuous_quot_mk.comp continuous_inr) inj₂ closed₂), eq_univ_of_forall ?_, ?_,
    fun x => congrArg φ.symm (glue x)⟩
  · intro p
    obtain ⟨a, ha⟩ : ∃ a, Quot.mk r a = φ p := Quot.exists_rep (φ p)
    rcases a with x | y
    · exact Or.inl ⟨x, φ.symm_apply_eq.2 ha⟩
    · exact Or.inr ⟨y, φ.symm_apply_eq.2 ha⟩
  · rw [range_comp, range_comp, ← image_inter φ.symm.injective, image_comp]
    congr 1
    refine subset_antisymm ?_ ?_
    · rintro p ⟨⟨x, rfl⟩, y, hy⟩
      obtain ⟨z, hz, -⟩ := meet x y hy.symm
      exact ⟨x, show (x : M) ∈ H₂ from hz ▸ z.2.2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, ⟨_, (glue ⟨x, x.2, hx⟩).symm⟩⟩

end Manifold3
