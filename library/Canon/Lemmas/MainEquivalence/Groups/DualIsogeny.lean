import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.MainEquivalence.Groups.FiniteIndex
import Canon.Lemmas.MainEquivalence.Groups.Isogeny
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie

/-!
# The dual isogeny

An isogeny of pinned connected reductive groups gives one of the dual groups in the other direction,
which is the transposed map on the characters of the dual tori.

## Main results

* `MainEquivalence.IsIsogeny.exists_dual`
-/

noncomputable section

open Set HopfAlgebra

universe u

namespace MainEquivalence.IsIsogeny

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  [ConnectedSpace (PrimeSpectrum H₁)] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ X₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ X₂)}

/-- **An isogeny gives one of the dual groups in the other direction.** -/
theorem exists_dual (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hd₁ : P₁.IsDual Pd₁)
    (hd₂ : P₂.IsDual Pd₂) (hr₁ : IsReductive k Hd₁) (hr₂ : IsReductive k Hd₂)
    (h : IsIsogeny P₁ P₂ φ f) :
    ∃ φd, IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.Smooth k Hd₂ := hr₂.1
  have := h.finite_quotient
  obtain ⟨ι₁, _, R₁, b₁, hR₁, hb₁, hbd₁⟩ := hd₁
  obtain ⟨ι₂, _, R₂, b₂, hR₂, hb₂, hbd₂⟩ := hd₂
  have hsimple : f '' (R₂.root '' b₂.support) = R₁.root '' b₁.support := by
    rw [hb₂.image_support, h.image_simpleRoots h₁, hb₁.image_support]
  have hroot (i) (hi : i ∈ b₁.support) : ∃ j ∈ b₂.support, f (R₂.root j) = R₁.root i := by
    obtain ⟨_, ⟨j, hj, rfl⟩, hij⟩ := hsimple.superset (mem_image_of_mem _ hi)
    exact ⟨j, hj, hij⟩
  have hcoroot {i : ι₁} {j : ι₂} (hij : f (R₂.root j) = R₁.root i) :
      f.toIntLinearMap.dualMap (R₁.coroot i) = R₂.coroot j := by
    refine LinearMap.ext fun x ↦ ?_
    have hc := DFunLike.congr_fun (BorelTorus.IsCoroot.unique _ (h.isCoroot_comp
      (hb₂.range_root ▸ mem_range_self j) (hij ▸ hb₁.isCoroot i)) (hb₂.isCoroot j)) x
    simpa [hR₁, hR₂] using hc
  refine exists_isIsogeny hr₂ hr₁ injective_dualMap
    (finite_quotient_range_dualMap h.injective) ?_ ?_
  · rw [← hbd₁.image_support, ← hbd₂.image_support]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨j, hj, hij⟩ := hroot i hi
      exact ⟨j, hj, (hcoroot hij).symm⟩
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hij⟩ := hsimple.subset (mem_image_of_mem f (mem_image_of_mem _ hj))
      exact ⟨_, ⟨i, hi, rfl⟩, hcoroot hij.symm⟩
  · rw [← hbd₁.image_support]
    rintro _ ⟨i, hi, rfl⟩ c hc
    obtain ⟨j, -, hij⟩ := hroot i hi
    convert hbd₁.isCoroot i using 1
    refine AddMonoidHom.ext fun l ↦ ?_
    have hcj := DFunLike.congr_fun (BorelTorus.IsCoroot.unique _ hc
      (hcoroot hij ▸ hbd₂.isCoroot j)) (f.toIntLinearMap.dualMap l)
    simpa [hR₁, hR₂, hij] using hcj

end MainEquivalence.IsIsogeny

end
