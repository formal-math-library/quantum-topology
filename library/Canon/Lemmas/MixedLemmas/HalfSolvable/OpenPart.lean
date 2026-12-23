/-
Dual cocycles of the infinite cyclic covering of an open part.
-/
import Canon.Lemmas.Duality.Oriented.CompactExtension
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.LineCover

/-!
# Dual cocycles of the covering of an open part

Let `j : X₀ → X` be an open embedding and `f` a map of `X` to the circle.  The infinite cyclic
covering given by `f ∘ j` is the part over `X₀` of the covering given by `f`.  Cocycles with compact
support on it, dual to given cycles, extend to the whole covering, with the same values on the
cycles over `X₀`.

## Main definitions

* `MixedLemmas.HalfSolvable.LineCover.partMap`: the covering of the part in that of the whole.

## Main results

* `MixedLemmas.HalfSolvable.exists_dual_cocycles_of_isOpenEmbedding`.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

variable {X₀ X : Type} [TopologicalSpace X₀] [TopologicalSpace X]

/-- The covering of the part, as a part of the covering of the whole. -/
def LineCover.partMap (j : C(X₀, X)) (f : C(X, Circle)) : C(LineCover (f.comp j), LineCover f) :=
  ⟨fun z => ⟨(j z.1.1, z.1.2), z.2⟩, by fun_prop⟩

variable {j : C(X₀, X)} (hj : IsOpenEmbedding j) (f : C(X, Circle))

include hj in
/-- The covering of an open part is an open part of the covering. -/
theorem LineCover.isOpenEmbedding_partMap : IsOpenEmbedding (partMap j f) := by
  have h1 : IsLocalHomeomorph (partMap j f) := by
    refine IsLocalHomeomorph.of_comp (g := fun z : LineCover f => z.1.1) ?_
      (isAddQuotientCoveringMap f).isCoveringMap.isLocalHomeomorph (partMap j f).continuous
    exact hj.isLocalHomeomorph.comp (f := fun z : LineCover (f.comp j) => z.1.1)
      (isAddQuotientCoveringMap (f.comp j)).isCoveringMap.isLocalHomeomorph
  refine h1.isOpenEmbedding_of_injective fun z w h => Subtype.ext (Prod.ext ?_ ?_)
  · exact hj.injective (congrArg (fun z : LineCover f => z.1.1) h)
  · exact congrArg (fun z : LineCover f => z.1.2) h

/-- The covering of the part is the part over `X₀`. -/
theorem LineCover.range_partMap :
    range (partMap j f) = (fun z : LineCover f => z.1.1) ⁻¹' range j := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.1.1, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(x, z.1.2), (congrArg f hx).trans z.2⟩, Subtype.ext (Prod.ext hx rfl)⟩

/-- The deck transformations of the part are those of the whole. -/
theorem LineCover.deck_comp_partMap (k : ℤ) :
    (deck (isAddQuotientCoveringMap f) k).comp (partMap j f) =
      (partMap j f).comp (deck (isAddQuotientCoveringMap (f.comp j)) k) :=
  rfl

variable {f} {O : singularChain X 4 → X → Prop} {m : ℕ}
  {α₀ : Fin m → singularCochain (LineCover (f.comp j)) ℚ 2}
  {l₀ : Fin m → singularChain (LineCover (f.comp j)) 2}

include hj in
/-- **Dual cocycles of an open part extend.**  Cocycles with compact support on the covering of an
open part, dual to cycles there, extend to the covering of the whole: dual to the same cycles, with
compact support over the part, and on the part equal to the given ones up to coboundaries with
compact support; so with the same values on the cycles over the part. -/
theorem exists_dual_cocycles_of_isOpenEmbedding [T2Space X₀] [T2Space X] (hO : IsOrientation O)
    (hα₀ : ∀ i, singularCoboundary ℚ _ ℚ 2 (α₀ i) = 0) {K : Set (LineCover (f.comp j))}
    (hK : IsCompact K) (hα₀K : ∀ i, IsVanishingOn (α₀ i) Kᶜ)
    (hdual : ∀ i ω, singularCoboundary ℚ _ ℚ 2 ω = 0 →
      Oriented.cupPairing
        (pullbackOrientation (proj (LineCover.isAddQuotientCoveringMap (f.comp j)))
          (pullbackOrientation j O)) univ ω (α₀ i) = Finsupp.linearCombination ℤ ω (l₀ i)) :
    ∃ α : Fin m → singularCochain (LineCover f) ℚ 2,
      (∀ i, singularCoboundary ℚ _ ℚ 2 (α i) = 0) ∧
      (∀ i, IsVanishingOn (α i) (LineCover.partMap j f '' K)ᶜ) ∧
      (∀ i ω, singularCoboundary ℚ _ ℚ 2 ω = 0 →
        Oriented.cupPairing (pullbackOrientation (proj (LineCover.isAddQuotientCoveringMap f)) O)
          univ ω (α i) =
            Finsupp.linearCombination ℤ ω (singularChainPush 2 (LineCover.partMap j f) (l₀ i))) ∧
      (∀ i, ∃ η, IsVanishingOn η Kᶜ ∧
        singularCochainMap ℚ ℚ 2 (LineCover.partMap j f) (α i) =
          α₀ i + singularCoboundary ℚ _ ℚ 1 η) ∧
      ∀ i c, singularChainBoundary _ 2 c = 0 →
        Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (LineCover.partMap j f) c) =
          Finsupp.linearCombination ℤ (α₀ i) c := by
  have hJ := LineCover.isOpenEmbedding_partMap hj f
  set J := LineCover.partMap j f
  set p := proj (LineCover.isAddQuotientCoveringMap f)
  set p₀ := proj (LineCover.isAddQuotientCoveringMap (f.comp j))
  have hO₁ : IsOrientation (pullbackOrientation p O) :=
    hO.pullback (LineCover.isAddQuotientCoveringMap f).isCoveringMap.isLocalHomeomorph
  have hO₀ : IsOrientation (pullbackOrientation p₀ (pullbackOrientation j O)) :=
    (hO.pullback hj.isLocalHomeomorph).pullback
      (LineCover.isAddQuotientCoveringMap (f.comp j)).isCoveringMap.isLocalHomeomorph
  have hmaps : MapsOrientation J (pullbackOrientation p₀ (pullbackOrientation j O))
      (pullbackOrientation p O) := by
    refine mapsOrientation_pullbackOrientation_of_forall hJ.injective hJ.isOpenMap
      (fun x y h => hj.injective h) fun z y h => ?_
    have h1 := mapsOrientation_pullbackOrientation_self hO hj.injective _ _ h
    rw [← singularChainPush_comp] at h1 ⊢
    exact h1
  choose α hα hαd η hη hαη using fun i =>
    exists_isVanishingOn_compl_image_extension hJ hK (hα₀K i) (hα₀ i)
  refine ⟨α, hαd, hα, fun i ω hω => ?_, fun i => ⟨η i, hη i, hαη i⟩, fun i c hc => ?_⟩
  · have hJω : singularCochainMap ℚ ℚ 2 J ω ∈ cocyclesOn univ 2 := by
      rw [cocyclesOn_univ, mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary, hω,
        map_zero]
    rw [← Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding hJ hO₀ hO₁ hmaps
        (by norm_num : 2 + 2 = 4) (mem_singularCocycles_iff.2 hω)
        ⟨⟨J '' K, hK.image J.continuous, image_subset_range _ _, hα i⟩, hαd i⟩, hαη,
      Oriented.cupPairing_add_right hO₀ isOpen_univ (by norm_num : 2 + 2 = 4) hJω
        ⟨⟨K, hK, subset_univ _, hα₀K i⟩, hα₀ i⟩
        ⟨⟨K, hK, subset_univ _, (hη i).singularCoboundary ℚ⟩,
          singularCoboundary_singularCoboundary 1 (η i)⟩,
      Oriented.cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO₀ isOpen_univ
        (by norm_num : 2 + 2 = 4) hJω
        (mem_compactSupportCoboundaries_succ.2 ⟨η i, ⟨K, hK, subset_univ _, hη i⟩, rfl⟩),
      add_zero, hdual i _ (by rw [← singularCochainMap_singularCoboundary, hω, map_zero]),
      linearCombination_singularCochainMap_eq]
  · rw [← linearCombination_singularCochainMap_eq (R := ℚ), hαη, linearCombination_add_cochain,
      linearCombination_singularCoboundary_eq, hc, map_zero, add_zero]

end MixedLemmas.HalfSolvable
