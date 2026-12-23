import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.InertComponent
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.AkMonotone
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscGluing

/-!
# A tame clasper carried by a map defined near it

A map which is an injective orientation-preserving local diffeomorphism near a tame clasper
carries it to a tame one, and so carries the result of surgery on it to the result of surgery on
the carried clasper.

## Main results

* `Canon.GraphClasper.IsTamingMap.exists_transport`
* `Canon.GraphClasper.IsFor.congr`
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {J : ModelWithCorners ℝ V H}
  {J' : ModelWithCorners ℝ V H'} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  {o : ManifoldOrientation J M} {o' : ManifoldOrientation J' N} {U : Set M} {f : M → N}

/-- A positive embedding of an open set of space is a push of that set. -/
theorem Clasper.IsPositiveEmbeddingOn.isOpenPush {U : Set V} {e : V → N}
    (he : IsPositiveEmbeddingOn o' U e) (hU : IsOpen U) :
    IsOpenPush (standardOrientation 3) o' U e :=
  ⟨hU, he.injOn, fun _ hp => isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      BoundarylessManifold.isInteriorPoint (he.isInteriorPoint hU hp) (hU.mem_nhds hp) he.2.1
      (PreservesOrientation.bijective (E := V) (F := V) (he.preservesOrientationAt hp)),
    fun _ hp => he.preservesOrientationAt hp⟩

/-- A push of an open set restricted to a smaller one. -/
theorem IsOpenPush.mono (h : IsOpenPush o o' U f) {U' : Set M} (hU : IsOpen U') (hsub : U' ⊆ U) :
    IsOpenPush o o' U' f :=
  ⟨hU, h.injOn.mono hsub, fun p hp => h.isLocalDiffeomorphAt p (hsub hp),
    fun p hp => h.preservesOrientationAt p (hsub hp)⟩

namespace GraphClasper

omit [IsManifold J' ∞ N] in
/-- Whether a clasper is for a link depends only on the part of the link in its region. -/
theorem IsFor.congr {G : GraphClasper o} {γ γ' : Set M} (h : G.IsFor γ)
    (hγ : γ ∩ G.region = γ' ∩ G.region) : G.IsFor γ' := by
  have hiff : ∀ {x}, x ∈ G.region → (x ∈ γ' ↔ x ∈ γ) := fun {x} hx =>
    ⟨fun hm => (hγ.ge ⟨hm, hx⟩).1, fun hm => (hγ.le ⟨hm, hx⟩).1⟩
  refine ⟨fun e => ?_, fun v => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · exact disjoint_left.2 fun x hx hm =>
      disjoint_left.1 (h.1 e) hx ((hiff (.inr (mem_iUnion.2 ⟨e, hx⟩))).1 hm)
  · obtain ⟨P, hP, hmem⟩ := (h.2 v).1 hk
    exact ⟨P, hP, fun p hp => (hiff (.inl (mem_iUnion.2
      ⟨v, mem_image_of_mem _ (by rw [hk]; exact hp)⟩))).trans (hmem p hp)⟩
  · exact disjoint_left.2 fun x hx hm =>
      disjoint_left.1 ((h.2 v).2 hk) hx ((hiff (.inl (mem_iUnion.2 ⟨v, hx⟩))).1 hm)

variable [T2Space M] [T2Space N]

/-- A taming map of a clasper is carried to one of the carried clasper, equal to it through the
map near the clasper and to the identity off the image of the region. -/
theorem IsTamingMap.exists_transport {G : GraphClasper o} {φ : M → M} (hφ : G.IsTamingMap φ)
    (hf : IsOpenPush o o' U f) (hG : G.region ⊆ U) :
    ∃ ψ, (G.transport hf hG).IsTamingMap ψ ∧ (∀ p ∈ U, ψ (f p) = f (φ p)) ∧
      ∀ x ∉ f '' G.region, ψ x = x := by
  obtain ⟨τ, σ, hτ, h, hfix⟩ := hφ
  have hU : IsOpen (U ∩ J.interior M) :=
    hf.isOpen.inter (J.isOpen_interior (M := M) (n := ∞) (by simp))
  obtain ⟨ψ, hψ, hψf, hout⟩ := exists_gluing_of_injOn (o := o') hU (fun _ hp => hp.2)
    (fun x hx => ⟨hG hx, G.isInteriorPoint_of_mem_region hx⟩)
    (hf.injOn.mono inter_subset_left) (fun p hp => hf.isLocalDiffeomorphAt p hp.1)
    (fun p hp => hf.preservesOrientationAt p hp.1) h G.isCompact_region
    (fun i => (hτ.2 i).1.trans interior_subset) hfix
  refine ⟨ψ, ⟨_, _, G.isSurgeryLink_transport hf hG hτ, hψ,
    fun x hx => hout x (G.transport_region hf hG ▸ hx)⟩, fun p hp => ?_, hout⟩
  by_cases hpi : J.IsInteriorPoint p
  · exact hψf p ⟨hp, hpi⟩
  · have hpG : p ∉ G.region := fun hm => hpi (G.isInteriorPoint_of_mem_region hm)
    rw [hfix p hpG, hout]
    rintro ⟨q, hq, e⟩
    exact hpG (hf.injOn (hG hq) hp e ▸ hq)

end GraphClasper

end Canon
