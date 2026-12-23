/-
The kernel of the Johnson homomorphism in genus three.
-/
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Invariance
import Canon.Lemmas.StableMappingClass.Kernel.RankCount
import Canon.Lemmas.StableMappingClass.Johnson.TauValues
import Canon.Lemmas.StableMappingClass.Torelli.Lantern

/-!
# The kernel of `tau` in genus three

A normal subgroup of the stabiliser of genus three that contains the separating twists contains
the kernel of the Johnson homomorphism: modulo the separating twists the Torelli group is spanned
by twenty commuting elements, and twenty is the rank of the exterior cube of the homology.

## Main results

* `StableMappingClass.Kernel.mem_of_tau_eq_one_three`
-/

open Surface Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.Kernel

open StableMappingClass.Torelli (HandleFree sepTwist bpMap)
open StableMappingClass.Johnson (wordTorelli tau wordTorelli_le_wordStabilizer)

variable {Q : Type*} [Group Q] {π : wordStabilizer 3 →* Q}

/-- The twenty lie in the image of the Torelli group. -/
theorem twenty_mem_map_torelliThree (i : Fin ((4 + 4) + (6 + 6))) :
    twenty π i ∈ torelliThree.map π := by
  have hp : ∀ (j : Fin 3) {n : ℕ}, n < 4 → pushes (part π j) n ∈ torelliThree.map π :=
    fun j n hn => ⟨_, pairExt_mem_wordTorelli j (pairWord_pushPlaces_mem hn), rfl⟩
  have hs : ∀ i, six π i ∈ torelliThree.map π := fun i =>
    sixSpan_le_map_torelliThree (Subgroup.subset_closure ⟨i, rfl⟩)
  obtain ⟨f₀, f₁, f₂, f₃⟩ := farPushes_eq (π := π)
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => rw [twenty_pair]; exact hp 0 i.isLt
    | right i =>
      rw [twenty_far]
      fin_cases i
      exacts [f₀ ▸ hp 1 (show 0 < 4 by omega), f₁ ▸ hp 2 (show 0 < 4 by omega),
        f₂ ▸ hp 1 (show 2 < 4 by omega), f₃ ▸ hp 2 (show 2 < 4 by omega)]
  | right i =>
    induction i using Fin.addCases with
    | left i => rw [twenty_six]; exact hs i
    | right i => rw [twenty_turned]; exact conj_mem_map_torelliThree _ (hs i)

/-- The image of the Torelli group lies in the span of the twenty. -/
theorem map_torelliThree_le_twentySpan (hπ : KillsAllSep π) (hker : π.ker ≤ torelliThree) :
    torelliThree.map π ≤ twentySpan π := by
  have hN : ((twentySpan π).comap π).Normal := ⟨fun x hx σ => by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact conj_mem_twentySpan hπ hker σ hx⟩
  rw [Subgroup.map_le_iff_le_comap]
  intro x hx
  refine Torelli.ker_wordAction_le hN ?_ hx.2
  have hB : bpMap 0 1 (show 1 < 3 by omega) ∈ (twentySpan π).comap π := by
    have e : bpMap 0 1 (show 1 < 3 by omega) = pairExt 0 (pairWord [12]) := by
      refine Subtype.ext ?_
      rw [coe_pairExt, coe_pairWord_bpMap, show pairEmb 0 = Handles.firstHandles
          (show 2 ≤ 3 by omega) from DFunLike.ext _ _ fun i => by fin_cases i <;> rfl,
        Torelli.ext_firstHandles_bpMap]
    rw [Subgroup.mem_comap, e]
    exact ((mem_twentySpan (π := π)).1 3 (by omega)).1
  rintro _ (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
  · exact Torelli.bpMap_mem_normal _ hB hi
  · rw [SetLike.mem_coe, Subgroup.mem_comap, hπ]
    exact one_mem _

/-- **Genus three.** A normal subgroup with the separating twists contains the kernel of `tau`. -/
theorem mem_of_tau_eq_one_three (K : Subgroup (wordStabilizer 3)) (hK : K.Normal)
    (hsep : ∀ p q (hq : q ≤ 3), sepTwist p q hq ∈ K) (α : wordTorelli 3) (hα : tau 3 α = 1) :
    (⟨α, α.2.1⟩ : wordStabilizer 3) ∈ K := by
  let ι : wordTorelli 3 →* wordStabilizer 3 :=
    Subgroup.inclusion wordTorelli_le_wordStabilizer
  let T := (tau 3).ker.map ι
  have hT : T.Normal := ⟨by
    rintro _ ⟨a, ha, rfl⟩ σ
    exact ⟨Johnson.conjTorelli σ a, Johnson.conjTorelli_mem_ker_tau σ ha, rfl⟩⟩
  let K' := K ⊓ T
  let π := QuotientGroup.mk' K'
  have hπ : KillsAllSep π := fun p q hq => (QuotientGroup.eq_one_iff _).2
    ⟨hsep p q hq, _, Johnson.sepTwist_mem_ker_tau p q hq, rfl⟩
  have hker : π.ker ≤ torelliThree := fun x hx => by
    rw [QuotientGroup.ker_mk'] at hx
    obtain ⟨a, -, rfl⟩ := hx.2
    exact a.2
  have h := mem_of_tau_eq_one_of_generators (n := (4 + 4) + (6 + 6)) (by decide) (π.comp ι)
    (fun a ha => by
      obtain ⟨b, hb, e⟩ := ((QuotientGroup.eq_one_iff _).1 ha).2
      rw [← Subgroup.inclusion_injective _ e]
      exact hb)
    (twenty π)
    (fun i j => commute_twenty hπ hker (Subgroup.subset_closure ⟨i, rfl⟩)
      (Subgroup.subset_closure ⟨j, rfl⟩))
    (by
      rintro _ ⟨a, rfl⟩
      exact map_torelliThree_le_twentySpan hπ hker ⟨ι a, a.2, rfl⟩)
    (fun i => by
      obtain ⟨x, hx, e⟩ := twenty_mem_map_torelliThree (π := π) i
      exact ⟨⟨x, hx⟩, e⟩)
    hα
  exact ((QuotientGroup.eq_one_iff _).1 h).1

end StableMappingClass.Kernel
