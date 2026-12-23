/-
The part of a completion over a closed subspace.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.HomologyBranching

/-!
# Completions over subspaces

Let `ι : Q → P` be a closed embedding with `ι ⁻¹' S = D` and `p` a covering of the complement of
`S`.  Its restriction is a covering of the complement of `D`, connected when the first homology
of the complement of `D` maps onto that of the complement of `S`; the completion of a covering
of the complement of `D` mapped isomorphically onto the restriction is the part of the completion
of `p` over `Q`.

## Main results

* `FarTopology.CG.exists_restrictedCover`: the restricted covering.
* `FarTopology.CG.exists_completion_embedding`: the part of the completion over the subspace.
-/

open Set Topology CategoryTheory AlgebraicTopology CassonGordon

noncomputable section

namespace FarTopology.CG

variable {P : Type} [TopologicalSpace P] {S : Set P} {Q : Type} [TopologicalSpace Q] {D : Set Q}
  {ι : C(Q, P)} {E : Type} [TopologicalSpace E] {p : E → ↥Sᶜ}

/-- **The restricted covering.**  The restriction of a cyclic covering with `n` sheets to a
closed subspace; it is connected if the complements are connected and the subspace carries the
first homology. -/
theorem exists_restrictedCover (hι : IsEmbedding ι) (hS : ι ⁻¹' S = D) (hp : IsCoveringMap p)
    {T : E ≃ₜ E} (hT : ∀ a, p (T a) = p a) (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b)
    {n : ℕ} (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) :
    ∃ (E₀ : Type) (_ : TopologicalSpace E₀) (π : E₀ → ↥Dᶜ) (τ : E₀ ≃ₜ E₀) (g : C(E₀, E)),
      IsCoveringMap π ∧ (∀ y, Nat.card (π ⁻¹' {y}) = n) ∧ (∀ a, π (τ a) = π a) ∧
      (∀ a b, π a = π b → ∃ k : ℤ, (τ ^ k) a = b) ∧ IsEmbedding g ∧
      (∀ a, (p (g a) : P) = ι (π a)) ∧ (∀ a y, (p a : P) = ι y → ∃ b, g b = a) ∧
      (∀ a, g (τ a) = T (g a)) ∧
      ∀ j : C(↥Dᶜ, ↥Sᶜ), (∀ y, (j y : P) = ι y) → 0 < n → PathConnectedSpace ↥Dᶜ →
        PathConnectedSpace E →
        Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom j)).hom → PathConnectedSpace E₀ := by
  subst hS
  let j : C(↥(ι ⁻¹' S)ᶜ, ↥Sᶜ) := ⟨fun y => ⟨ι y, y.2⟩,
    (ι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hje : IsEmbedding j :=
    IsEmbedding.of_comp j.continuous continuous_subtype_val (hι.comp IsEmbedding.subtypeVal)
  let θ : ↥(ι ⁻¹' S)ᶜ ≃ₜ ↥(range j) := hje.toHomeomorph
  let E₀ := ↥(p ⁻¹' range j)
  let π : E₀ → ↥(ι ⁻¹' S)ᶜ := θ.symm ∘ (range j).restrictPreimage p
  have hπj : ∀ a : E₀, j (π a) = p a.1 := fun a => congrArg Subtype.val (θ.apply_symm_apply _)
  have hmaps : ∀ a, a ∈ p ⁻¹' range j ↔ T a ∈ p ⁻¹' range j := fun a => by
    rw [mem_preimage, mem_preimage, hT]
  let τ : E₀ ≃ₜ E₀ := T.subtype hmaps
  have hτ : ∀ a, π (τ a) = π a := fun a => hje.injective (by
    rw [hπj, hπj]
    exact hT a.1)
  have hτk : ∀ (k : ℤ) (a : E₀), ((τ ^ k) a).1 = (T ^ k) a.1 := fun k a => by
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
      rfl
    | pred k ih =>
      rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
      rfl
  refine ⟨E₀, inferInstance, π, τ, ⟨Subtype.val, continuous_subtype_val⟩,
    (hp.restrictPreimage (range j)).homeomorph_comp θ.symm, fun y => ?_, hτ, fun a b hab => ?_,
    IsEmbedding.subtypeVal, fun a => (congrArg Subtype.val (hπj a)).symm, fun a y ha => ?_,
    fun _ => rfl, fun j' hj' hn _ _ hsurj => ?_⟩
  · rw [← hcard (j y)]
    exact Nat.card_congr
      { toFun := fun a => ⟨a.1.1, by
          rw [mem_preimage, ← hπj, show π a.1 = y from a.2]
          exact mem_singleton _⟩
        invFun := fun a => ⟨⟨a.1, by rw [mem_preimage, show p a.1 = j y from a.2]; exact ⟨y, rfl⟩⟩,
          hje.injective ((hπj _).trans a.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · obtain ⟨k, hk⟩ := htrans a.1 b.1 (by rw [← hπj, ← hπj, hab])
    exact ⟨k, Subtype.ext ((hτk k a).trans hk)⟩
  · exact ⟨⟨a, ⟨⟨y, fun hy => (p a).2 (ha ▸ hy)⟩, Subtype.ext ha.symm⟩⟩, rfl⟩
  · obtain rfl : j' = j := ContinuousMap.ext fun y => Subtype.ext (hj' y)
    have hs : Function.Surjective p := fun y => by
      obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.1 ((hcard y).symm ▸ hn)).1
      exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := exists_joinedIn_of_surjective_homology hp hs hT htrans j hsurj
    exact isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_preimage_of_joinedIn hp hT htrans (isPathConnected_range j.continuous) ha)

/-- **The completion over the subspace.** -/
theorem exists_completion_embedding [T2Space P] [T2Space E] (hι : IsClosedEmbedding ι)
    (hS : ι ⁻¹' S = D) {E₀ : Type} [TopologicalSpace E₀] {π : E₀ → ↥Dᶜ}
    [CompactSpace (Completion π)] {g : C(E₀, E)} (hg : IsEmbedding g)
    (hgp : ∀ a, (p (g a) : P) = ι (π a)) (honto : ∀ a y, (p a : P) = ι y → ∃ b, g b = a) :
    ∃ J : C(Completion π, Completion p), IsClosedEmbedding J ∧
      range J = Completion.proj ⁻¹' range ι ∧
      (∀ u, Completion.proj (J u) = ι (Completion.proj u)) ∧
      ∀ a, J (Completion.ofCover a) = Completion.ofCover (g a) := by
  have := Completion.t2Space (p := p)
  have hmem : ∀ z : D, ι z ∈ S := fun z => (Set.ext_iff.1 hS z).2 z.2
  let φ : D → S := fun z => ⟨ι z, hmem z⟩
  have hc : Continuous (Completion.map (p := π) (p' := p) g φ) :=
    Completion.continuous_map g.continuous ι.continuous hgp fun _ => rfl
  have hproj : ∀ u, Completion.proj (Completion.map (p := π) (p' := p) g φ u) =
      ι (Completion.proj u) := fun u => by
    rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact hgp a
    · rfl
  refine ⟨⟨_, hc⟩, hc.isClosedEmbedding ?_, ?_, hproj, fun _ => rfl⟩
  · intro u v huv
    rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩ <;>
      rcases Completion.exists_eq v with ⟨b, rfl⟩ | ⟨w, rfl⟩
    · exact congrArg _ (hg.injective (Completion.ofCover_injective huv))
    · exact absurd huv Sum.inl_ne_inr
    · exact absurd huv Sum.inr_ne_inl
    · exact congrArg _ (Subtype.ext (hι.injective
        (congrArg Subtype.val (Sum.inr_injective huv))))
  · refine subset_antisymm (range_subset_iff.2 fun u => ⟨_, (hproj u).symm⟩) ?_
    rintro v ⟨y, hy⟩
    rcases Completion.exists_eq v with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨b, rfl⟩ := honto a y hy.symm
      exact ⟨Completion.ofCover b, rfl⟩
    · exact ⟨Completion.ofBranch ⟨y, (Set.ext_iff.1 hS y).1 (show ι y ∈ S from hy ▸ z.2)⟩,
        congrArg Completion.ofBranch (Subtype.ext hy)⟩

end FarTopology.CG
