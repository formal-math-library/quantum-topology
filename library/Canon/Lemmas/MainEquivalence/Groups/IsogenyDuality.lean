import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie

/-!
# Duality along isogenies

If an isogeny `G₁ → G₂` of pinned connected reductive groups and one in the other direction between
two further groups induce transposed maps of the character lattices, and the second groups are dual
to each other, so are the first.

## Main results

* `MainEquivalence.IsIsogeny.isDual`
-/

open Set HopfAlgebra

universe u

namespace MainEquivalence.IsIsogeny

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] {Hd₁ Hd₂ : Type u}
  [CommRing Hd₁] [HopfAlgebra k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ X₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ X₂)}
  {φd : Hd₁ →ₐc[k] Hd₂}

/-- **Groups isogenous to dual groups are dual**, if the isogenies are transposed to each other. -/
theorem isDual (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hd₁ : IsReductive k Hd₁)
    (hd₂ : IsReductive k Hd₂) (h : IsIsogeny P₁ P₂ φ f)
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom) (hP : P₂.IsDual Pd₂) :
    P₁.IsDual Pd₁ := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have : Algebra.Smooth k Hd₂ := hd₂.1
  obtain ⟨ι₂, _, R₂, b₂, hR₂, hb₂, hbd₂⟩ := hP
  obtain ⟨ι₁, _, R₁, hR₁, hred, ⟨F⟩⟩ := h₁.exists_rootDecomposition P₁.torus_surjective fun ξ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P₁.torus_surjective P₁.isMaximalTorus
      h₁ hξ
  obtain ⟨b₁, -, hb₁⟩ := F.exists_hasBasedRootDatum
  -- the isogeny matches the roots
  have hroot (i) : ∃ j, f (R₂.root j) = R₁.root i := by
    have hle : AddSubmonoid.closure (R₁.root '' b₁.support) ≤ f.range.toAddSubmonoid :=
      AddSubmonoid.closure_le.2 (hb₁.image_support.trans_subset h.simpleRoots_subset)
    have hi : R₁.root i ∈ f.range := (b₁.root_mem_or_neg_mem i).elim (fun h ↦ hle h)
      fun h ↦ neg_mem_iff.1 (hle h)
    obtain ⟨α, hα⟩ := hi
    obtain ⟨j, rfl⟩ : α ∈ range R₂.root := by
      rw [hb₂.range_root, ← h.mem_roots_iff h₁ h₂, hα, ← hb₁.range_root]
      exact mem_range_self i
    exact ⟨j, hα⟩
  have hroot' (j) : ∃ i, f (R₂.root j) = R₁.root i := by
    have hj : f (R₂.root j) ∈ range R₁.root := by
      rw [hb₁.range_root, h.mem_roots_iff h₁ h₂, ← hb₂.range_root]
      exact mem_range_self j
    obtain ⟨i, hi⟩ := hj
    exact ⟨i, hi.symm⟩
  have hcoroot {i j} (hij : f (R₂.root j) = R₁.root i) :
      f.toIntLinearMap.dualMap.toAddMonoidHom (R₁.coroot i) = R₂.coroot j := by
    refine LinearMap.ext fun x ↦ ?_
    have hc := DFunLike.congr_fun (BorelTorus.IsCoroot.unique _ (h.isCoroot_comp
      (hb₂.range_root ▸ mem_range_self j) (hij ▸ hb₁.isCoroot i)) (hb₂.isCoroot j)) x
    simpa [hR₁, hR₂] using hc
  have hmem (i) : R₁.coroot i ∈ Pd₁.roots := by
    obtain ⟨j, hij⟩ := hroot i
    rw [← hd.mem_roots_iff hd₂ hd₁, hcoroot hij, ← hbd₂.range_root]
    exact mem_range_self j
  refine ⟨ι₁, ‹_›, R₁, b₁, hR₁, hb₁, Subset.antisymm (range_subset_iff.2 hmem) fun l hl ↦ ?_,
    fun i ↦ ?_, hd.injective.image_injective ?_⟩
  · obtain ⟨j, hj⟩ := hbd₂.range_root.superset ((hd.mem_roots_iff hd₂ hd₁).2 hl)
    obtain ⟨i, hij⟩ := hroot' j
    exact ⟨i, hd.injective ((hcoroot hij).trans hj)⟩
  · obtain ⟨j, hij⟩ := hroot i
    have hj := hbd₂.isCoroot j
    rw [RootPairing.flip_root, ← hcoroot hij] at hj
    rw [RootPairing.flip_root]
    convert hd.isCoroot_comp (hmem i) hj using 1
    refine AddMonoidHom.ext fun l ↦ ?_
    simp [hR₁, hR₂, ← hij]
  · rw [hd.image_simpleRoots hd₂, ← hbd₂.image_support]
    have hsimple : f '' (R₂.root '' b₂.support) = R₁.root '' b₁.support := by
      rw [hb₂.image_support, h.image_simpleRoots h₁, hb₁.image_support]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨_, ⟨j, hj, rfl⟩, hij⟩ := hsimple.superset (mem_image_of_mem _ hi)
      exact ⟨j, hj, (hcoroot hij).symm⟩
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hij⟩ := hsimple.subset (mem_image_of_mem f (mem_image_of_mem _ hj))
      exact ⟨_, ⟨i, hi, rfl⟩, hcoroot hij.symm⟩

end MainEquivalence.IsIsogeny
