/-
Cocycles dual to the middle classes of a 4-manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Interior
import Canon.Lemmas.Manifold.SupportedCocycle
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.MixedLemmas.HalfSolvable.TubeClasses
import Canon.Lemmas.MixedLemmas.SmoothManifold.TopologicalOrientation
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Dual cocycles and intersection numbers

A class of degree two of an oriented 4-manifold `X`, compact or not and with or without boundary,
has a dual cocycle that vanishes off a compact set of interior points, and the values of this
cocycle are the intersection numbers.  When `T` is a piece of `X`, a cocycle dual to a class of `T`
continues by zero to one that is dual to the image of the class: the classes of the piece keep their
intersection numbers and do not meet the classes outside.

## Main results

* `MixedLemmas.exists_isDualCocycle`, `MixedLemmas.IsDualCocycle.isIntersectionNumber`
* `MixedLemmas.IsDualCocycle.push`, `MixedLemmas.IsDualCocycle.exists_extension`
* `MixedLemmas.isIntersectionNumber_push`, `MixedLemmas.isIntersectionNumber_push_of_disjoint`
* `MixedLemmas.bijective_push_of_interior`
* `MixedLemmas.IsDualCocycle.isCapClass`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold Manifold.IsHomologyIntersectionForm
open FarTopology.Rho MixedLemmas.HalfSolvable
open scoped Manifold

noncomputable section

namespace MixedLemmas

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

/-- The cocycle `α` of the oriented 4-manifold `X` vanishes off the compact set `K` of interior
points and is Poincaré dual to the class `x`. -/
structure IsDualCocycle (μ : Orientation (2 + 2) X) (x : H₂ X) (K : Set X)
    (α : singularCochain X ℤ 2) : Prop where
  isCompact : IsCompact K
  subset : K ⊆ manifoldInterior (2 + 2) X
  mem : α ∈ relativeCocycles ℤ X ℤ Kᶜ 2
  exists_chain : ∃ ν, singularChainBoundary _ (2 + 2) ν ∈
      singularChainsIn _ (interiorInclusion X ⁻¹' K)ᶜ (2 + 2 - 1) ∧
    (∀ p, interiorInclusion X p ∈ K → relChainClass {p}ᶜ (2 + 2) ν = (μ.toFun p).val) ∧
    ∃ x', IsCapClass ν (singularCochainMap ℤ ℤ 2 (interiorInclusion X) α) x' ∧
      push₂ (interiorInclusion X) x' = x

variable {μ : Orientation (2 + 2) X} {μT : Orientation (2 + 2) T}

/-- Every class has a dual cocycle. -/
theorem exists_isDualCocycle (hX : IsTopologicalManifold (2 + 2) X) (μ : Orientation (2 + 2) X)
    (x : H₂ X) : ∃ K α, IsDualCocycle μ x K α := by
  have := hX.2.1
  obtain ⟨m, x', y', K, ν, α, hx, -, hK, hν, hνμ, hcap, -⟩ :=
    exists_isIntersectionNumber hX two_pos μ x 0
  have hi := isOpenEmbedding_interiorInclusion hX
  obtain ⟨φ, hφ, hφK, hφα⟩ := FarTopology.CG.exists_pushedCochain hi hK α.2.2
    (mem_relativeCochains_iff_isVanishingOn.1 α.2.1)
  have hφα' : singularCochainMap ℤ ℤ 2 (interiorInclusion X) φ = α.1 := funext hφα
  have e : interiorInclusion X ⁻¹' (interiorInclusion X '' K) = K :=
    preimage_image_eq K hi.injective
  refine ⟨interiorInclusion X '' K, φ, hK.image (map_continuous _), ?_,
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ⟩, ν, ?_, fun p hp => hνμ p ?_, x', ?_, hx⟩
  · rintro _ ⟨p, -, rfl⟩
    exact p.2
  · rwa [e]
  · rwa [← mem_preimage, e] at hp
  · rwa [hφα']

namespace IsDualCocycle

variable {x : H₂ T} {K : Set T} {α : singularCochain T ℤ 2}

/-- The part of the compact set in the interior is compact. -/
theorem isCompact_preimage (hT : IsTopologicalManifold (2 + 2) T) (h : IsDualCocycle μT x K α) :
    IsCompact (interiorInclusion T ⁻¹' K) :=
  (isOpenEmbedding_interiorInclusion hT).isInducing.isCompact_preimage' h.isCompact fun p hp =>
    ⟨⟨p, h.subset hp⟩, rfl⟩

/-- The restriction of a dual cocycle to the interior. -/
theorem map_mem (h : IsDualCocycle μT x K α) :
    singularCochainMap ℤ ℤ 2 (interiorInclusion T) α ∈
      relativeCocycles ℤ _ ℤ (interiorInclusion T ⁻¹' K)ᶜ 2 :=
  map_mem_relativeCocycles (S := (interiorInclusion T ⁻¹' K)ᶜ) (interiorInclusion T)
    (fun _ h => h) h.mem

/-- **The values of a dual cocycle are the intersection numbers.** -/
theorem isIntersectionNumber (hT : IsTopologicalManifold (2 + 2) T) (h : IsDualCocycle μT x K α)
    (y : H₂ T) : IsIntersectionNumber μT x y (singularCocycleEval ℤ 2 ⟨α, h.mem.2⟩ y) := by
  obtain ⟨ν, hν, hνμ, x', hcap, rfl⟩ := h.exists_chain
  obtain ⟨y', rfl⟩ := (bijective_homologyMap_manifoldInterior hT 2).2 y
  exact ⟨x', y', interiorInclusion T ⁻¹' K, ν, ⟨_, h.map_mem⟩, rfl, rfl, h.isCompact_preimage hT,
    hν, hνμ, hcap, (singularCocycleEval_push (interiorInclusion T) ⟨α, h.mem.2⟩ ⟨_, h.map_mem.2⟩
      rfl y').symm⟩

/-- Dual cocycles of a piece continue by zero. -/
theorem exists_extension [T2Space X] (hT : IsTopologicalManifold (2 + 2) T) {f : C(T, X)}
    (hfi : IsOpenEmbedding (f.comp (interiorInclusion T))) (h : IsDualCocycle μT x K α) :
    ∃ β ∈ relativeCocycles ℤ X ℤ (f '' K)ᶜ 2,
      singularCochainMap ℤ ℤ 2 (f.comp (interiorInclusion T)) β =
        singularCochainMap ℤ ℤ 2 (interiorInclusion T) α := by
  obtain ⟨φ, hφ, hφK, hφα⟩ := FarTopology.CG.exists_pushedCochain hfi (h.isCompact_preimage hT)
    h.map_mem.2 (mem_relativeCochains_iff_isVanishingOn.1 h.map_mem.1)
  have e : f.comp (interiorInclusion T) '' (interiorInclusion T ⁻¹' K) = f '' K := by
    rw [ContinuousMap.coe_comp, image_comp, image_preimage_eq_of_subset]
    exact fun p hp => ⟨⟨p, h.subset hp⟩, rfl⟩
  rw [e] at hφK
  exact ⟨φ, ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ⟩, funext hφα⟩

end IsDualCocycle

/-- Embeddings of the interior of a manifold go to the interior. -/
theorem exists_isOpenEmbedding_interior (hT : IsTopologicalManifold (2 + 2) T) {f : C(T, X)}
    (hf : IsOpenEmbedding (f.comp (interiorInclusion T))) :
    ∃ g : C(↥(manifoldInterior (2 + 2) T), ↥(manifoldInterior (2 + 2) X)), IsOpenEmbedding g ∧
      (interiorInclusion X).comp g = f.comp (interiorInclusion T) := by
  have h : ∀ p, f.comp (interiorInclusion T) p ∈ manifoldInterior (2 + 2) X := fun p =>
    mem_manifoldInterior_iff.2 fun hp => mem_manifoldInterior_iff.1 p.2
      ((mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_interiorInclusion hT) p).2
        ((mem_boundary_iff_of_isOpenEmbedding hf p).1 hp))
  let g : C(↥(manifoldInterior (2 + 2) T), ↥(manifoldInterior (2 + 2) X)) :=
    ⟨fun p => ⟨_, h p⟩, (map_continuous _).subtype_mk _⟩
  refine ⟨g, ⟨.of_comp (map_continuous g) continuous_subtype_val hf.isEmbedding, ?_⟩, rfl⟩
  rw [show range g = Subtype.val ⁻¹' range (f.comp (interiorInclusion T)) from
    Set.ext fun q => exists_congr fun p => Subtype.ext_iff]
  exact hf.isOpen_range.preimage continuous_subtype_val

/-- A homeomorphism gives a bijection of the second homology groups. -/
theorem bijective_push_of_homeomorph (h : T ≃ₜ X) : Function.Bijective (push₂ (h : C(T, X))) := by
  have e : ∀ {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] (h : S ≃ₜ S') (x : H₂ S),
      push₂ (h.symm : C(S', S)) (push₂ (h : C(S, S')) x) = x := fun h x => by
    rw [← push_comp_apply, Homeomorph.symm_comp_toContinuousMap, push₂]
    exact congrArg (fun φ : H₂ _ ⟶ H₂ _ => φ.hom x) (CategoryTheory.Functor.map_id _ _)
  exact ⟨Function.LeftInverse.injective (e h), Function.RightInverse.surjective (e h.symm)⟩

/-- An embedding onto a piece that contains the interior gives a bijection of the second homology
groups. -/
theorem bijective_push_of_interior (hT : IsTopologicalManifold (2 + 2) T)
    (hX : IsTopologicalManifold (2 + 2) X) {f : C(T, X)}
    (hf : IsOpenEmbedding (f.comp (interiorInclusion T)))
    (hs : manifoldInterior (2 + 2) X ⊆ f '' manifoldInterior (2 + 2) T) :
    Function.Bijective (push₂ f) := by
  obtain ⟨g, hg, hgf⟩ := exists_isOpenEmbedding_interior hT hf
  have hgs : Function.Surjective g := fun q => by
    obtain ⟨p, hp, e⟩ := hs q.2
    have h : interiorInclusion X (g ⟨p, hp⟩) = f p := DFunLike.congr_fun hgf ⟨p, hp⟩
    exact ⟨⟨p, hp⟩, Subtype.ext (h.trans e)⟩
  have h1 := (bijective_homologyMap_manifoldInterior hX 2).comp
    (bijective_push_of_homeomorph (hg.isEmbedding.toHomeomorphOfSurjective hgs))
  have h2 : push₂ f ∘ push₂ (interiorInclusion T) = push₂ (interiorInclusion X) ∘ push₂ g :=
    funext fun x => by
      rw [Function.comp_apply, Function.comp_apply, ← push_comp_apply, ← push_comp_apply, hgf]
  refine (Function.Bijective.of_comp_iff _ (bijective_homologyMap_manifoldInterior hT 2)).1 ?_
  exact h2 ▸ h1

variable [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
  {o : Manifold.Orientation (𝓡∂ 4) X} (hμ : Published3.IsTopologicalOrientation o μ)

include hμ

section Push

variable [ChartedSpace (EuclideanHalfSpace 4) T] [IsManifold (𝓡∂ 4) 1 T]
  {oT : Manifold.Orientation (𝓡∂ 4) T} (hμT : Published3.IsTopologicalOrientation oT μT)
  (hX : IsTopologicalManifold (2 + 2) X) (hT : IsTopologicalManifold (2 + 2) T) {f : C(T, X)}
  (hf : Function.Injective f) (hfi : IsOpenEmbedding (f.comp (interiorInclusion T)))
  (hfd : ∀ p ∈ (𝓡∂ 4).interior T, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f p)
  (ho : ∀ p ∈ (𝓡∂ 4).interior T, oT.PreservesAt o f p)

include hμT hX hT hf hfi hfd ho

/-- **Dual cocycles of a piece.**  Let `f` embed the oriented 4-manifold `T` in `X` so that the
image of the interior of `T` is open.  A cocycle dual to a class of `T`, continued by zero, is dual
to the image of the class. -/
theorem IsDualCocycle.push {x : H₂ T} {K : Set T} {α : singularCochain T ℤ 2}
    (h : IsDualCocycle μT x K α) {β : singularCochain X ℤ 2}
    (hβ : β ∈ relativeCocycles ℤ X ℤ (f '' K)ᶜ 2)
    (hβα : singularCochainMap ℤ ℤ 2 (f.comp (interiorInclusion T)) β =
      singularCochainMap ℤ ℤ 2 (interiorInclusion T) α) :
    IsDualCocycle μ (push₂ f x) (f '' K) β := by
  have := hX.2.1
  obtain ⟨g, hg, hgf⟩ := exists_isOpenEmbedding_interior hT hfi
  have hgf' : ∀ p, (g p : X) = f p := fun p => DFunLike.congr_fun hgf p
  obtain ⟨ν, hν, hνμ, x', hcap, rfl⟩ := h.exists_chain
  have hgK : ∀ p, interiorInclusion T p ∈ K ↔ interiorInclusion X (g p) ∈ f '' K := fun p =>
    ⟨fun hp => ⟨p, hp, (hgf' p).symm⟩, fun ⟨q, hq, e⟩ => by
      obtain rfl := hf (e.trans (hgf' p))
      exact hq⟩
  have hgK' : MapsTo g (interiorInclusion T ⁻¹' K)ᶜ (interiorInclusion X ⁻¹' (f '' K))ᶜ :=
    fun p hp hq => hp ((hgK p).2 hq)
  refine ⟨h.isCompact.image (map_continuous f), ?_, hβ, singularChainPush (2 + 2) g ν, ?_, ?_,
    push₂ g x', ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hgf' ⟨p, h.subset hp⟩ ▸ (g ⟨p, h.subset hp⟩).2
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ hgK' hν
  · rintro p' ⟨q, hq, e⟩
    obtain rfl : g ⟨q, h.subset hq⟩ = p' := Subtype.ext ((hgf' _).trans e)
    set p : ↥(manifoldInterior (2 + 2) T) := ⟨q, h.subset hq⟩
    have hp : (p : T) ∈ (𝓡∂ 4).interior T := Published3.manifoldInterior_eq_interior 4 T ▸ p.2
    have hp' : f p ∈ (𝓡∂ 4).interior X :=
      Published3.manifoldInterior_eq_interior 4 X ▸ hgf' p ▸ (g p).2
    refine (map_relChainClass (S := {p}ᶜ) (T := {g p}ᶜ) g (fun q hq h => hq (hg.injective h))
      (singularChainsIn_mono ?_ _ hν)).symm.trans ?_
    · exact compl_subset_compl.2 (singleton_subset_iff.2 hq)
    · rw [hνμ p hq]
      exact hμT.map_eq (by simp) (by simp) hμ hX.isOpen_manifoldInterior hf (map_continuous g)
        hg.injective hgf' p hp hp' (hfd p hp) (ho p hp)
  · refine IsCapClass.map g ?_
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hgf, hβα]
    exact hcap
  · rw [← push_comp_apply, ← push_comp_apply, hgf]

/-- **The classes of a piece keep their intersection numbers.** -/
theorem isIntersectionNumber_push {x y : H₂ T} {m : ℤ} (h : IsIntersectionNumber μT x y m) :
    IsIntersectionNumber μ (push₂ f x) (push₂ f y) m := by
  have := hX.2.1
  obtain ⟨K, α, hα⟩ := exists_isDualCocycle hT μT x
  obtain ⟨β, hβ, hβα⟩ := hα.exists_extension hT hfi
  obtain rfl := IsIntersectionNumber.eq hT two_pos (hα.isIntersectionNumber hT y) h
  have h' := (hα.push hμ hμT hX hT hf hfi hfd ho hβ hβα).isIntersectionNumber hX (push₂ f y)
  obtain ⟨y', rfl⟩ := (bijective_homologyMap_manifoldInterior hT 2).2 y
  have e := singularCocycleEval_push (f.comp (interiorInclusion T)) ⟨β, hβ.2⟩
    ⟨_, hα.map_mem.2⟩ hβα.symm y'
  rw [push_comp_apply] at e
  rw [e] at h'
  exact (singularCocycleEval_push (interiorInclusion T) ⟨α, hα.mem.2⟩ ⟨_, hα.map_mem.2⟩ rfl y') ▸ h'

/-- **The classes of a piece do not meet the classes outside.** -/
theorem isIntersectionNumber_push_of_disjoint (x : H₂ T) {S : Type} [TopologicalSpace S]
    {s : C(S, X)} (hs : ∀ u, ∀ p ∈ (𝓡∂ 4).interior T, s u ≠ f p) (y : H₂ S) :
    IsIntersectionNumber μ (push₂ f x) (push₂ s y) 0 := by
  have := hX.2.1
  obtain ⟨K, α, hα⟩ := exists_isDualCocycle hT μT x
  obtain ⟨β, hβ, hβα⟩ := hα.exists_extension hT hfi
  have h' := (hα.push hμ hμT hX hT hf hfi hfd ho hβ hβα).isIntersectionNumber hX (push₂ s y)
  rwa [singularCocycleEval_push_eq_zero hβ s] at h'
  rintro u ⟨p, hp, e⟩
  exact hs u p (Published3.manifoldInterior_eq_interior 4 T ▸ hα.subset hp) e.symm

end Push

omit [IsManifold (𝓡∂ 4) 1 X] hμ in
/-- Dual cocycles vanish on the boundary. -/
theorem IsDualCocycle.mem_relativeCocycles_boundary {x : H₂ X} {K : Set X}
    {α : singularCochain X ℤ 2} (h : IsDualCocycle μ x K α) :
    α ∈ relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2 :=
  ⟨relativeCochains_le_of_subset (fun p hp hpK =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).1
      ((Published3.manifoldInterior_eq_interior 4 X).subset (h.subset hpK)) hp) _ h.mem.1, h.mem.2⟩

/-- **Dual cocycles and fundamental cycles.**  A class of a compact manifold is the cap product of
a fundamental cycle with each of its dual cocycles. -/
theorem IsDualCocycle.isCapClass [T2Space X] [CompactSpace X] {x : H₂ X} {K : Set X}
    {α : singularCochain X ℤ 2} (h : IsDualCocycle μ x K α) {z : singularChain X (2 + 2)}
    (hz : Manifold.IsFundamentalCycle o z) : IsCapClass z α x := by
  obtain ⟨ν, hν, hνμ, x', hcap, rfl⟩ := h.exists_chain
  have hK : ∀ p ∈ K, (𝓡∂ 4).IsInteriorPoint p := fun p hp =>
    (Published3.manifoldInterior_eq_interior 4 X).subset (h.subset hp)
  have hbd : (𝓡∂ 4).boundary X ⊆ Kᶜ := fun p hp hpK =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint p).1 (hK p hpK) hp
  have hzK := singularChainsIn_mono hbd _ hz.2.1
  have hi : MapsTo (interiorInclusion X) (interiorInclusion X ⁻¹' K)ᶜ Kᶜ := fun _ h => h
  have hνK : singularChainBoundary X (2 + 2) (singularChainPush (2 + 2) (interiorInclusion X) ν) ∈
      singularChainsIn X Kᶜ (2 + 2 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ hi hν
  -- the two chains represent the orientation near the support
  have hloc : ∀ p ∈ K, HomologousRel {p}ᶜ
      (z - singularChainPush (2 + 2) (interiorInclusion X) ν) 0 := by
    intro q hq
    obtain ⟨p, rfl⟩ : ∃ p, interiorInclusion X p = q := ⟨⟨q, h.subset hq⟩, rfl⟩
    obtain ⟨z₁, hz₁, h₁⟩ := hμ p
    have hp : ({p} : Set ↥(manifoldInterior 4 X)) ⊆ interiorInclusion X ⁻¹' K :=
      singleton_subset_iff.2 hq
    have hp' : {interiorInclusion X p} ⊆ K := singleton_subset_iff.2 hq
    have h₂ := map_relChainClass (S := {p}ᶜ) (T := {interiorInclusion X p}ᶜ) (interiorInclusion X)
      (fun q hq h => hq (Subtype.ext h)) (singularChainsIn_mono (compl_subset_compl.2 hp) _ hν)
    have h₃ : HomologousRel {interiorInclusion X p}ᶜ
        (singularChainPush (2 + 2) (interiorInclusion X) ν) z₁ := by
      refine homologousRel_of_relChainClass_eq (d := 3)
        (singularChainsIn_mono (compl_subset_compl.2 hp') _ hνK)
        (Published3.singularChainBoundary_mem_of_isLocalCycleAt (n := 4) (by simp) hz₁) ?_
      refine h₂.symm.trans (Eq.trans ?_ h₁.symm)
      rw [hνμ p hq]
      rfl
    obtain ⟨e, u, hu, he⟩ := (hz₁.of_homologousRel h₃.symm).homologousRel (n := 4) (by simp)
      (hK _ hq) (hz.2.2 _ (hK _ hq))
    exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
  obtain ⟨e, u, hu, he⟩ := (Manifold.isLocallyDetected_of_isInteriorPoint (n := 4) (by simp)
    h.isCompact hK).2 (z - singularChainPush (2 + 2) (interiorInclusion X) ν)
      (by rw [map_sub]; exact Submodule.sub_mem _ hzK hνK) hloc
  have h1 : IsCapClass (singularChainPush (2 + 2) (interiorInclusion X) ν) α _ :=
    IsCapClass.map (p := 2) (q := 2) (interiorInclusion X) hcap
  refine (isCapClass_iff h.mem_relativeCocycles_boundary hz.2.1).2 (h1.eq_cycleClass.trans ?_)
  exact cycleClass_capChain_eq_of_sub_sub_mem h.mem hνK hzK hu (w := e) (by rw [he]; abel)

end MixedLemmas
