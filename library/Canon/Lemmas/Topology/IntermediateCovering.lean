/-
The covering between the quotients by a group and by a subgroup.
-/
import Mathlib.Topology.Covering.Quotient

/-!
# Intermediate covering maps

When a space covers another as the quotient by a group, the quotient by a subgroup covers it too.

## Main results

* `Canon.isCoveringMap_of_comp_quotient_subgroup`.
-/

open Set Topology Function

namespace Canon

variable {E V X H : Type*} [TopologicalSpace E] [TopologicalSpace V] [TopologicalSpace X] [Group H]
  [MulAction H E] {q : E → X} {π : E → V} {r : V → X}

/-- **The quotient by a subgroup covers the quotient by the group.** -/
theorem isCoveringMap_of_comp_quotient_subgroup (hq : IsQuotientCoveringMap q H)
    (hπ : IsQuotientMap π) (K : Subgroup H) (hπK : ∀ {a b}, π a = π b ↔ ∃ k ∈ K, k • b = a)
    (hr : ∀ e, r (π e) = q e) : IsCoveringMap r := by
  have := hq.toContinuousConstSMul
  have hqg : ∀ (g : H) e, q (g • e) = q e := fun g e => hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have hπo : IsOpenMap π := fun O hO => by
    rw [← hπ.isOpen_preimage]
    have he : π ⁻¹' (π '' O) = ⋃ k ∈ K, (fun e => k • e) ⁻¹' O := by
      ext e
      simp only [mem_preimage, mem_image, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨o, ho, he⟩
        obtain ⟨k, hk, hko⟩ := hπK.1 he
        exact ⟨k, hk, hko ▸ ho⟩
      · rintro ⟨k, hk, ho⟩
        exact ⟨_, ho, hπK.2 ⟨k, hk, rfl⟩⟩
    exact he ▸ isOpen_biUnion fun k _ => hO.preimage (continuous_const_smul k)
  let : TopologicalSpace (H ⧸ K) := ⊥
  have : DiscreteTopology (H ⧸ K) := ⟨rfl⟩
  suffices hx : ∀ x, ∃ t : Bundle.Trivialization (H ⧸ K) r, x ∈ t.baseSet by
    choose t ht using hx
    exact IsCoveringMap.mk _ (fun _ => H ⧸ K) t ht
  intro x
  obtain ⟨e, rfl⟩ := hq.surjective x
  obtain ⟨U, hU, hdisj⟩ := hq.disjoint e
  set O := interior U
  have hO : ∀ g : H, ∀ o ∈ O, g • o ∈ O → g = 1 := fun g o ho hgo =>
    hdisj g ⟨g • o, ⟨o, interior_subset ho, rfl⟩, interior_subset hgo⟩
  have : Nonempty (X → V) := ⟨fun _ => π e⟩
  -- the sheet of a coset
  let T : H ⧸ K → Set V := fun g => π '' ((fun e => g.out • e) ⁻¹' O)
  have hTo : ∀ g, IsOpen (T g) := fun g =>
    hπo _ (isOpen_interior.preimage (continuous_const_smul _))
  have hopen : IsOpen (q '' O) := hq.isOpenQuotientMap.isOpenMap _ isOpen_interior
  have hrc : Continuous r := hπ.continuous_iff.2 (by
    rw [show r ∘ π = q from funext hr]
    exact hq.continuous)
  have hinj : ∀ g, InjOn r (T g) := by
    rintro g _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hr, hr] at hab
    obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.1 hab
    have h1 := hO (g.out * h * g.out⁻¹) (g.out • b) hb (by
      simp only [mul_smul, inv_smul_smul]
      exact (show h • b = a from hh) ▸ ha)
    rw [mul_inv_eq_one, mul_eq_left] at h1
    rw [show a = b by rw [← (show h • b = a from hh), h1, one_smul]]
  have hrimg : ∀ g, ∀ a ∈ T g, r a ∈ q '' O := by
    rintro g _ ⟨a, ha, rfl⟩
    exact ⟨_, ha, (hqg _ _).trans (hr a).symm⟩
  refine ⟨IsOpen.trivializationDiscrete T (q '' O) hopen (fun g W hW => ⟨fun hWo =>
    (hWo.preimage hrc).inter (hTo g), fun hWo => ?_⟩) hinj (fun g => ?_) (fun g₁ g₂ hne => ?_) ?_,
    e, mem_interior_iff_mem_nhds.2 hU, rfl⟩
  · -- a set whose part in a sheet is open is open
    have hre : W = q '' (π ⁻¹' (r ⁻¹' W ∩ T g)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨o, ho, rfl⟩ := hW hy
        refine ⟨g.out⁻¹ • o, ⟨?_, _, ?_, rfl⟩, hqg _ _⟩
        · rw [mem_preimage, hr, hqg]; exact hy
        · rw [mem_preimage, smul_inv_smul]; exact ho
      · rintro ⟨a, ha, rfl⟩
        exact hr a ▸ ha.1
    exact hre ▸ hq.isOpenQuotientMap.isOpenMap _ (hWo.preimage hπ.continuous)
  · rintro _ ⟨o, ho, rfl⟩
    refine ⟨π (g.out⁻¹ • o), ⟨_, by rwa [mem_preimage, smul_inv_smul], rfl⟩, ?_⟩
    rw [hr, hqg]
  · refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain ⟨k, hk, rfl⟩ := hπK.1 hab.symm
    have h1 := hO (g₁.out * k * g₂.out⁻¹) (g₂.out • b) hb (by
      simpa [mul_smul] using ha)
    rw [mul_inv_eq_one] at h1
    refine hne ?_
    rw [← g₁.out_eq', ← g₂.out_eq', QuotientGroup.eq, ← h1, inv_mul_cancel_left]
    exact hk
  · intro v hv
    obtain ⟨a, rfl⟩ := hπ.surjective v
    obtain ⟨o, ho, hoa⟩ := (mem_preimage.1 hv : r (π a) ∈ q '' O)
    rw [hr] at hoa
    obtain ⟨h, hh⟩ := hq.apply_eq_iff_mem_orbit.1 hoa
    -- the coset of `h` is the sheet of `a`
    set g : H ⧸ K := QuotientGroup.mk h
    have hk : h⁻¹ * g.out ∈ K := QuotientGroup.eq.1 g.out_eq'.symm
    refine mem_iUnion.2 ⟨g, (g.out⁻¹ * h) • a, ?_, hπK.2 ⟨g.out⁻¹ * h, ?_, rfl⟩⟩
    · rw [mem_preimage, ← mul_smul, mul_inv_cancel_left]
      exact (show h • a = o from hh) ▸ ho
    · simpa [mul_inv_rev] using inv_mem hk

end Canon
