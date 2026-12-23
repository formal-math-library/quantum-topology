import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.AkMonotone
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.Manifold.Link.Move

/-!
# Links carried by the map of a tame clasper

In a three-manifold with boundary the map of a tame clasper is a move off the associated link, so
it carries every link that the clasper is for to a link, and surgery has a result.

## Main results

* `Canon.GraphClasper.IsTamingMap.exists_isMoveOn`
* `Canon.GraphClasper.IsTamingMap.exists_link_eq_comp`
-/

noncomputable section

open Set Topology Filter Module
open scoped Manifold ContDiff

namespace Canon.GraphClasper

open Clasper
open UnknotTube (V)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {G : GraphClasper o} {ψ : M → M}

/-- The map of a tame clasper may be applied to the links in an open set that contains all the
sets the clasper is for. -/
theorem IsTamingMap.exists_isMoveOn (hψ : G.IsTamingMap ψ) :
    ∃ O, IsMoveOn J O ψ ∧ ∀ γ, G.IsFor γ → γ ⊆ O := by
  obtain ⟨τ, σ, ⟨hlink, hτ⟩, h, hfix⟩ := hψ
  have := hlink.finite
  have hO : IsOpen (⋃ i, coreCircle (τ i))ᶜ :=
    (isCompact_iUnion fun i => isCompact_range ((hlink.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hbij : ∀ x ∈ (⋃ i, coreCircle (τ i))ᶜ, Function.Bijective (mfderiv J J ψ x) :=
    fun x hx => PreservesOrientation.bijective (E := V) (F := V)
      (h.orientation x fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩))
  refine ⟨(⋃ i, coreCircle (τ i))ᶜ,
    ⟨hO, h.contMDiffOn, h.injOn, fun x hx => (hbij x hx).1,
      fun x hx hi => ((h.contMDiffOn.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt
        (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij x hx).2 hi,
      fun x _ hb => eventually_of_mem (G.isCompact_region.isClosed.isOpen_compl.mem_nhds fun hm =>
        (J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hb (G.isInteriorPoint_of_mem_region hm))
        hfix⟩,
    fun γ hG x hx hm => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  exact notMem_halfEdgeImage_hairpin hG i ((hτ i).2.1 ▸ hi) hx

/-- The map of a tame clasper carries each link that the clasper is for to a link. -/
theorem IsTamingMap.exists_link_eq_comp {c a : ℕ} (hψ : G.IsTamingMap ψ)
    (L : ProperLink J M c a) (hG : G.IsFor L.image) :
    ∃ L' : ProperLink J M c a, (∀ i t, L'.circle i t = ψ (L.circle i t)) ∧
      ∀ i t, L'.arc i t = ψ (L.arc i t) := by
  obtain ⟨O, hmove, hO⟩ := hψ.exists_isMoveOn
  exact ⟨L.map hmove (hO _ hG), fun _ _ => rfl, fun _ _ => rfl⟩

end Canon.GraphClasper

end
