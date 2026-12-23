/-
Existence and uniqueness of the space got by regluing two closed pieces.
-/
import Canon.Manifold3.Regluing
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The space got by regluing

Two closed pieces of a compact Hausdorff space, glued again along their intersection by a
homeomorphism, give a compact Hausdorff space, and only one up to homeomorphism.

## Main results

* `StableMappingClass.BirmanCraggs.exists_isRegluing`: existence.
* `StableMappingClass.BirmanCraggs.exists_homeomorph_of_isRegluing`: uniqueness, also when the
  gluing map is changed by a homeomorphism of the second piece.
-/

universe u

open Set Topology

namespace StableMappingClass.BirmanCraggs

/-- The image of a compact Hausdorff space by a closed continuous surjection is Hausdorff. -/
theorem t2Space_of_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [CompactSpace X] {f : X → Y} (hf : Continuous f) (hcl : IsClosedMap f)
    (hs : Function.Surjective f) : T2Space Y := by
  have hsing : ∀ y : Y, IsClosed ({y} : Set Y) := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    simpa using hcl _ (isClosed_singleton (x := x))
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hd⟩ :=
    normal_separation ((hsing a).preimage hf) ((hsing b).preimage hf)
      ((disjoint_singleton.2 hab).preimage f)
  refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl,
    (hcl _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxa⟩
    exact hx (haU (show f x ∈ ({a} : Set Y) from hxa))
  · rintro ⟨x, hx, hxb⟩
    exact hx (hbV (show f x ∈ ({b} : Set Y) from hxb))
  · rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨x, rfl⟩ := hs y
    exact (Set.disjoint_left.1 hd) (by_contra fun h => hy ⟨x, h, rfl⟩)
      (by_contra fun h => hy' ⟨x, h, rfl⟩)

variable {M : Type u} [TopologicalSpace M] {H₁ H₂ : Set M}

/-- Closed pieces of a compact Hausdorff space reglued by a homeomorphism of their intersection
give a compact Hausdorff space. -/
theorem exists_isRegluing [CompactSpace M] [T2Space M] (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)) :
    ∃ (N : Type u) (_ : TopologicalSpace N), T2Space N ∧ CompactSpace N ∧
      Manifold3.IsRegluing H₁ H₂ ψ N := by
  classical
  let r : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ → Prop := fun a b =>
    ∃ x : ↥(H₁ ∩ H₂), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨ψ x, (ψ x).2.2⟩
  let mk : ↥H₁ ⊕ ↥H₂ → Quot r := Quot.mk r
  have hmk : ∀ x : ↥(H₁ ∩ H₂), mk (Sum.inl ⟨x, x.2.1⟩) = mk (Sum.inr ⟨ψ x, (ψ x).2.2⟩) :=
    fun x => Quot.sound ⟨x, rfl, rfl⟩
  -- the representative in the first piece where there is one
  let f : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ := Sum.elim Sum.inl fun b =>
    if hb : (b : M) ∈ H₁ then Sum.inl ⟨ψ.symm ⟨b, hb, b.2⟩, (ψ.symm _).2.1⟩ else Sum.inr b
  have hf : ∀ a b, r a b → f a = f b := by
    rintro _ _ ⟨x, rfl, rfl⟩
    have hx : (⟨(ψ x : M), (ψ x).2.1, (ψ x).2.2⟩ : ↥(H₁ ∩ H₂)) = ψ x := Subtype.ext rfl
    simp only [f, Sum.elim_inl, Sum.elim_inr, dif_pos (ψ x).2.1, hx, Homeomorph.symm_apply_apply]
  have hrep : ∀ a, mk (f a) = mk a := by
    rintro (a | b)
    · rfl
    · by_cases hb : (b : M) ∈ H₁
      · simp only [f, Sum.elim_inr, dif_pos hb]
        rw [hmk]
        simp
      · simp [f, hb]
  have heq : ∀ a b, mk a = mk b ↔ f a = f b := fun a b =>
    ⟨fun h => congrArg (Quot.lift f hf) h, fun h => by rw [← hrep a, h, hrep b]⟩
  have hsurj : Function.Surjective mk := Quot.mk_surjective
  have hcont : Continuous mk := continuous_quot_mk
  have : CompactSpace ↥H₁ := isCompact_iff_compactSpace.1 h₁.isCompact
  have : CompactSpace ↥H₂ := isCompact_iff_compactSpace.1 h₂.isCompact
  have hcl : IsClosedMap mk := by
    intro C hC
    rw [← (isQuotientMap_quot_mk (r := r)).isClosed_preimage]
    show IsClosed (mk ⁻¹' (mk '' C))
    let A : Set ↥(H₁ ∩ H₂) := {x | Sum.inl ⟨x, x.2.1⟩ ∈ C}
    let B : Set ↥(H₁ ∩ H₂) := {x | Sum.inr ⟨ψ x, (ψ x).2.2⟩ ∈ C}
    have hA : IsClosed A := hC.preimage
      (continuous_inl.comp (continuous_subtype_val.subtype_mk _))
    have hB : IsClosed B := hC.preimage
      (continuous_inr.comp ((continuous_subtype_val.comp ψ.continuous).subtype_mk _))
    let i : ↥(H₁ ∩ H₂) → ↥H₁ ⊕ ↥H₂ := fun x => Sum.inl ⟨x, x.2.1⟩
    let j : ↥(H₁ ∩ H₂) → ↥H₁ ⊕ ↥H₂ := fun x => Sum.inr ⟨ψ x, (ψ x).2.2⟩
    have : CompactSpace ↥(H₁ ∩ H₂) := isCompact_iff_compactSpace.1 (h₁.inter h₂).isCompact
    have hi : Continuous i := continuous_inl.comp (continuous_subtype_val.subtype_mk _)
    have hj : Continuous j :=
      continuous_inr.comp ((continuous_subtype_val.comp ψ.continuous).subtype_mk _)
    have e : mk ⁻¹' (mk '' C) = C ∪ (i '' B ∪ j '' A) := by
      refine Subset.antisymm ?_ ?_
      · rintro a ⟨c, hc, hca⟩
        rcases a with a | a <;> rcases c with c | c
        · have h := (heq _ _).1 hca
          simp only [f, Sum.elim_inl] at h
          exact Or.inl (h ▸ hc)
        · have h := (heq _ _).1 hca
          by_cases hc₁ : (c : M) ∈ H₁
          · simp only [f, Sum.elim_inr, dif_pos hc₁, Sum.elim_inl, Sum.inl.injEq] at h
            exact Or.inr (Or.inl ⟨ψ.symm ⟨c, hc₁, c.2⟩, by simpa [B] using hc, by simp [i, h]⟩)
          · simp [f, hc₁] at h
        · have h := (heq _ _).1 hca
          by_cases ha₁ : (a : M) ∈ H₁
          · simp only [f, Sum.elim_inr, dif_pos ha₁, Sum.elim_inl, Sum.inl.injEq] at h
            refine Or.inr (Or.inr ⟨ψ.symm ⟨a, ha₁, a.2⟩, ?_, ?_⟩)
            · simpa [A, ← h] using hc
            · simp [j]
          · simp [f, ha₁] at h
        · have h := (heq _ _).1 hca
          by_cases ha₁ : (a : M) ∈ H₁ <;> by_cases hc₁ : (c : M) ∈ H₁
          · simp only [f, Sum.elim_inr, dif_pos ha₁, dif_pos hc₁, Sum.inl.injEq] at h
            have h' : ψ.symm ⟨c, hc₁, c.2⟩ = ψ.symm ⟨a, ha₁, a.2⟩ :=
              Subtype.ext (congrArg (fun z : ↥H₁ => (z : M)) h)
            have hca : c = a := Subtype.ext
              (congrArg (fun z : ↥(H₁ ∩ H₂) => (z : M)) (ψ.symm.injective h'))
            exact Or.inl (hca ▸ hc)
          · simp [f, ha₁, hc₁] at h
          · simp [f, ha₁, hc₁] at h
          · simp only [f, Sum.elim_inr, dif_neg ha₁, dif_neg hc₁] at h
            exact Or.inl (h ▸ hc)
      · rintro a (ha | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨a, ha, rfl⟩
        · exact ⟨_, hx, (hmk x).symm⟩
        · exact ⟨_, hx, hmk x⟩
    rw [e]
    exact hC.union ((hB.isCompact.image hi).isClosed.union (hA.isCompact.image hj).isClosed)
  have ht2 := t2Space_of_isClosedMap hcont hcl hsurj
  have hcs : CompactSpace (Quot r) := hsurj.compactSpace hcont
  exact ⟨Quot r, inferInstance, ht2, hcs, ⟨Homeomorph.refl _⟩⟩

/-- Two regluings of the same pieces are homeomorphic if a homeomorphism of the second piece
turns the first gluing map into the second one; the homeomorphism can keep the first piece. -/
theorem exists_homeomorph_of_isRegluing {ψ ψ' : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {N N' : Type*}
    [TopologicalSpace N] [TopologicalSpace N'] (h : Manifold3.IsRegluing H₁ H₂ ψ N)
    (h' : Manifold3.IsRegluing H₁ H₂ ψ' N') (T : ↥H₂ ≃ₜ ↥H₂)
    (hT : ∀ x, T ⟨ψ x, (ψ x).2.2⟩ = ⟨ψ' x, (ψ' x).2.2⟩) : Nonempty (N ≃ₜ N') := by
  obtain ⟨φ⟩ := h
  obtain ⟨φ'⟩ := h'
  let r : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ → Prop := fun a b =>
    ∃ x : ↥(H₁ ∩ H₂), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨ψ x, (ψ x).2.2⟩
  let r' : ↥H₁ ⊕ ↥H₂ → ↥H₁ ⊕ ↥H₂ → Prop := fun a b =>
    ∃ x : ↥(H₁ ∩ H₂), a = Sum.inl ⟨x, x.2.1⟩ ∧ b = Sum.inr ⟨ψ' x, (ψ' x).2.2⟩
  -- the homeomorphism of the two pieces carries the one gluing relation to the other
  let S : ↥H₁ ⊕ ↥H₂ ≃ₜ ↥H₁ ⊕ ↥H₂ := (Homeomorph.refl _).sumCongr T
  have hS : ∀ a b, r a b → r' (S a) (S b) := by
    rintro _ _ ⟨x, rfl, rfl⟩
    exact ⟨x, rfl, congrArg Sum.inr (hT x)⟩
  have hS' : ∀ a b, r' a b → r (S.symm a) (S.symm b) := by
    rintro _ _ ⟨x, rfl, rfl⟩
    exact ⟨x, rfl, congrArg Sum.inr (T.symm_apply_eq.2 (hT x).symm)⟩
  let e : Quot r ≃ₜ Quot r' :=
    { toFun := Quot.map S hS
      invFun := Quot.map S.symm hS'
      left_inv := by
        rintro ⟨a⟩
        exact congrArg (Quot.mk r) (S.symm_apply_apply a)
      right_inv := by
        rintro ⟨a⟩
        exact congrArg (Quot.mk r') (S.apply_symm_apply a)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp S.continuous)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp S.symm.continuous) }
  exact ⟨(φ.trans e).trans φ'.symm⟩

end StableMappingClass.BirmanCraggs
