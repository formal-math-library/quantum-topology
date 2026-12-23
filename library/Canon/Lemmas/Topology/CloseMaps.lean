/-
Families of points at bounded distance under a cocompact group.
-/
import Canon.Lemmas.Topology.EquivariantExtension

/-!
# Close families of points

Two families of points of a space with a group action are close if corresponding points lie in a
common translate of one compact set.  For the deck group of a covering of a compact space this is an
equivalence relation, and every equivariant continuous map of the covering space moves all points to
close ones.

## Main definitions

* `AreClose Γ f g`: the families `f` and `g` are close.

## Main results

* `AreClose.trans`, `AreClose.of_map_smul`
* `AreClose.of_abs_le`, `AreClose.exists_forall_level`: points near one level of a function
-/

open Set Topology Pointwise

variable {Γ X X' N ι κ : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [TopologicalSpace X'] [MulAction Γ X'] [TopologicalSpace N] {p : X → N} {f g h : ι → X}

variable (Γ) in
/-- The families `f` and `g` are **close**: corresponding points lie in a common translate of one
compact set. -/
def AreClose (f g : ι → X) : Prop :=
  ∃ K, IsCompact K ∧ ∀ i, ∃ γ : Γ, f i ∈ γ • K ∧ g i ∈ γ • K

theorem AreClose.symm (hf : AreClose Γ f g) : AreClose Γ g f :=
  let ⟨K, hK, h⟩ := hf
  ⟨K, hK, fun i => (h i).imp fun _ h => h.symm⟩

theorem AreClose.comp (hf : AreClose Γ f g) (s : κ → ι) : AreClose Γ (f ∘ s) (g ∘ s) :=
  let ⟨K, hK, h⟩ := hf
  ⟨K, hK, fun k => h (s k)⟩

/-- Translates of close points are close. -/
theorem AreClose.smul (hf : AreClose Γ f g) (γ : ι → Γ) :
    AreClose Γ (fun i => γ i • f i) fun i => γ i • g i := by
  obtain ⟨K, hK, h⟩ := hf
  refine ⟨K, hK, fun i => ?_⟩
  obtain ⟨δ, h₁, h₂⟩ := h i
  exact ⟨γ i * δ, by rw [mul_smul]; exact smul_mem_smul_set h₁,
    by rw [mul_smul]; exact smul_mem_smul_set h₂⟩

/-- An equivariant map carries close points to close points. -/
theorem AreClose.map (hf : AreClose Γ f g) {F : X → X'} (hF : Continuous F)
    (hFΓ : ∀ (γ : Γ) x, F (γ • x) = γ • F x) : AreClose Γ (F ∘ f) (F ∘ g) := by
  obtain ⟨K, hK, h⟩ := hf
  refine ⟨F '' K, hK.image hF, fun i => ?_⟩
  obtain ⟨γ, ⟨k, hk, hki⟩, l, hl, hli⟩ := h i
  exact ⟨γ, ⟨F k, mem_image_of_mem F hk, by rw [Function.comp, ← hki]; exact (hFΓ γ k).symm⟩,
    F l, mem_image_of_mem F hl, by rw [Function.comp, ← hli]; exact (hFΓ γ l).symm⟩

/-- The values at close points of a function which changes by a constant under each element of the
group differ by a bounded amount. -/
theorem AreClose.exists_abs_sub_le (hf : AreClose Γ f g) {b : X → ℝ} (hb : Continuous b)
    {u : Γ → ℝ} (hu : ∀ γ x, b (γ • x) = b x + u γ) : ∃ C, ∀ i, |b (f i) - b (g i)| ≤ C := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  refine ⟨C + C, fun i => ?_⟩
  obtain ⟨γ, ⟨k, hk, hki⟩, l, hl, hli⟩ := h i
  rw [← hki, ← hli, show b ((fun x => γ • x) k) = b k + u γ from hu γ k,
    show b ((fun x => γ • x) l) = b l + u γ from hu γ l, add_sub_add_right_eq_sub]
  exact (abs_sub _ _).trans (add_le_add (hC k hk) (hC l hl))

/-- Finitely many translates of a compact set meet another one. -/
theorem IsQuotientCoveringMap.finite_setOf_nonempty [T2Space N] (hp : IsQuotientCoveringMap p Γ)
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) :
    {γ : Γ | (γ • K ∩ L).Nonempty}.Finite := by
  have := hp.toContinuousConstSMul
  have hloc : ∀ z : X × X, ∃ U ∈ 𝓝 z, {γ : Γ | ∃ x, (x, γ • x) ∈ U}.Finite := by
    rintro ⟨x, y⟩
    by_cases hxy : p x = p y
    · obtain ⟨δ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hxy.symm
      obtain ⟨U, hU, hd⟩ := hp.disjoint x
      refine ⟨U ×ˢ (δ • U), prod_mem_nhds hU ((smul_mem_nhds_smul_iff δ).2 hU),
        (finite_singleton δ).subset ?_⟩
      rintro γ ⟨z, hz, u, hu, hzu⟩
      refine (inv_mul_eq_one.1 (hd (δ⁻¹ * γ) ⟨u, ⟨z, hz, ?_⟩, hu⟩)).symm
      show (δ⁻¹ * γ) • z = u
      rw [mul_smul, inv_smul_eq_iff]
      exact hzu.symm
    · obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hxy
      refine ⟨(p ⁻¹' A) ×ˢ (p ⁻¹' B), prod_mem_nhds ((hA.preimage hp.continuous).mem_nhds hxA)
        ((hB.preimage hp.continuous).mem_nhds hyB), finite_empty.subset ?_⟩
      rintro γ ⟨z, hz, hz'⟩
      exact disjoint_left.1 hAB hz (hp.map_smul γ ▸ hz')
  choose U hU hfin using hloc
  obtain ⟨t, -, ht⟩ := (hK.prod hL).elim_nhds_subcover U fun z _ => hU z
  refine (t.finite_toSet.biUnion fun z _ => hfin z).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hy⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht (mk_mem_prod hx hy))
  exact mem_biUnion hz ⟨x, hxz⟩

theorem AreClose.trans [T2Space N] (hp : IsQuotientCoveringMap p Γ) (hf : AreClose Γ f g)
    (hg : AreClose Γ g h) : AreClose Γ f h := by
  have := hp.toContinuousConstSMul
  obtain ⟨K, hK, hfg⟩ := hf
  obtain ⟨L, hL, hgh⟩ := hg
  have hfin := hp.finite_setOf_nonempty hL hK
  refine ⟨K ∪ ⋃ δ ∈ hfin.toFinset, δ • L, hK.union (hfin.toFinset.isCompact_biUnion fun δ _ =>
    hL.smul δ), fun i => ?_⟩
  obtain ⟨γ, h₁, h₂⟩ := hfg i
  obtain ⟨γ', h₃, h₄⟩ := hgh i
  refine ⟨γ, smul_set_mono subset_union_left h₁, smul_set_mono (subset_union_of_subset_right
    (subset_biUnion_of_mem (u := fun δ : Γ => δ • L) (x := γ⁻¹ * γ') ?_) _) ?_⟩
  · rw [Finset.mem_coe, hfin.mem_toFinset]
    refine ⟨γ⁻¹ • g i, ?_, mem_smul_set_iff_inv_smul_mem.1 h₂⟩
    rw [mul_smul]
    exact smul_mem_smul_set h₃
  · rwa [smul_smul, mul_inv_cancel_left]

/-- An equivariant map moves the points of a covering space of a compact space to close ones. -/
theorem AreClose.of_map_smul [T2Space N] [CompactSpace N] [LocallyCompactSpace X]
    (hp : IsQuotientCoveringMap p Γ) {F : X → X} (hF : Continuous F)
    (hFΓ : ∀ (γ : Γ) x, F (γ • x) = γ • F x) (f : ι → X) : AreClose Γ f (F ∘ f) := by
  obtain ⟨K, hK, hcov⟩ := hp.exists_isCompact_forall_mem_smul
  refine ⟨K ∪ F '' K, hK.union (hK.image hF), fun i => ?_⟩
  obtain ⟨γ, k, hk, hki⟩ := hcov (f i)
  exact ⟨γ, ⟨k, .inl hk, hki⟩, F k, .inr (mem_image_of_mem F hk), by
    rw [Function.comp, ← hki]; exact (hFΓ γ k).symm⟩

section Level

variable {L : X → ℝ} {u : Γ → ℤ} {D : ℝ}

/-- The translates of a compact set which come near one level of a function lie in the translates
of a larger one by the group of the level. -/
theorem exists_isCompact_forall_smul_subset [ContinuousConstSMul Γ X] {K : Set X} (hK : IsCompact K)
    (hL : Continuous L) (hu : ∀ γ x, L (γ • x) = L x + u γ) (D : ℝ) :
    ∃ K', IsCompact K' ∧ ∀ γ : Γ, (∃ x ∈ γ • K, |L x| ≤ D) → ∃ δ : Γ, u δ = 0 ∧ γ • K ⊆ δ • K' := by
  classical
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  let r : ℤ → Γ := fun m => if h : ∃ γ, u γ = m then h.choose else 1
  have hr : ∀ γ, u (r (u γ)) = u γ := fun γ => by
    have h : ∃ δ, u δ = u γ := ⟨γ, rfl⟩
    simp only [r, dif_pos h]
    exact h.choose_spec
  set B := ⌈D + C⌉
  refine ⟨⋃ m ∈ Finset.Icc (-B) B, r m • K, (Finset.Icc _ _).isCompact_biUnion fun m _ =>
    hK.smul (r m), ?_⟩
  rintro γ ⟨_, ⟨k, hk, rfl⟩, hx⟩
  have hm : u γ ∈ Finset.Icc (-B) B := by
    have h1 : L (γ • k) = L k + u γ := hu γ k
    have h2 : |(u γ : ℝ)| ≤ B := by
      refine le_trans ?_ (Int.le_ceil _)
      rw [show (u γ : ℝ) = L (γ • k) - L k by rw [h1]; ring]
      exact (abs_sub _ _).trans (add_le_add hx (hC k hk))
    rw [abs_le] at h2
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  refine ⟨γ * (r (u γ))⁻¹, ?_, ?_⟩
  · have h1 := hu (γ * (r (u γ))⁻¹) (r (u γ) • k)
    rw [smul_smul, inv_mul_cancel_right, hu, hu, hr] at h1
    exact_mod_cast (show (u (γ * (r (u γ))⁻¹) : ℝ) = 0 by linarith)
  · refine Subset.trans ?_ (smul_set_mono (subset_biUnion_of_mem (u := fun m => r m • K) hm))
    rw [smul_smul, inv_mul_cancel_right]

/-- A map that commutes with the group of the levels of a function moves the points near one level
to close ones. -/
theorem AreClose.of_abs_le [T2Space N] [CompactSpace N] [LocallyCompactSpace X]
    (hp : IsQuotientCoveringMap p Γ) (hL : Continuous L) (hu : ∀ γ x, L (γ • x) = L x + u γ)
    {F : X → X} (hF : Continuous F) (hFΓ : ∀ γ : Γ, u γ = 0 → ∀ x, F (γ • x) = γ • F x)
    (hf : ∀ i, |L (f i)| ≤ D) : AreClose Γ f (F ∘ f) := by
  have := hp.toContinuousConstSMul
  obtain ⟨K, hK, hcov⟩ := hp.exists_isCompact_forall_mem_smul
  obtain ⟨K', hK', h⟩ := exists_isCompact_forall_smul_subset hK hL hu D
  refine ⟨K' ∪ F '' K', hK'.union (hK'.image hF), fun i => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov (f i)
  obtain ⟨δ, hδ, hsub⟩ := h γ ⟨f i, hγ, hf i⟩
  obtain ⟨k, hk, hki⟩ := hsub hγ
  exact ⟨δ, ⟨k, .inl hk, hki⟩, F k, .inr (mem_image_of_mem F hk), by
    rw [Function.comp, ← hki]; exact (hFΓ δ hδ k).symm⟩

/-- Close families in one level of a function are close under the group of the levels. -/
theorem AreClose.exists_forall_level [ContinuousConstSMul Γ X] (hf : AreClose Γ f g)
    (hL : Continuous L) (hu : ∀ γ x, L (γ • x) = L x + u γ) (hfL : ∀ i, L (f i) = 0) :
    ∃ K, IsCompact K ∧ ∀ i, ∃ γ : Γ, u γ = 0 ∧ f i ∈ γ • K ∧ g i ∈ γ • K := by
  obtain ⟨K, hK, h⟩ := hf
  obtain ⟨K', hK', h'⟩ := exists_isCompact_forall_smul_subset hK hL hu 0
  refine ⟨K', hK', fun i => ?_⟩
  obtain ⟨γ, h₁, h₂⟩ := h i
  obtain ⟨δ, hδ, hsub⟩ := h' γ ⟨f i, h₁, by rw [hfL, abs_zero]⟩
  exact ⟨δ, hδ, hsub h₁, hsub h₂⟩

end Level
