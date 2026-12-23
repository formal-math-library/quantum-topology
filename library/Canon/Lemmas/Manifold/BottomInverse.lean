/-
Inverting a map of a half-open cylinder along the bottom.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# Inverting a map of a half-open cylinder along the bottom

Let a map of the half-open cylinder `[0, ∞) × N` over a compact manifold `N` fix the points of the
bottom and be a local diffeomorphism there.  Near the bottom it has an inverse.  Squeezing the half
line into a small interval turns the inverse into an embedding of the whole cylinder.

## Main results

* `Manifold.exists_bottomInverse`: the embedding.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [CompactSpace N] [T2Space N]

/-- **Inverting along the bottom.**  If a map `Θ` of a half-open cylinder over a compact manifold
fixes the points of the bottom and is a local diffeomorphism there, some embedding of the cylinder
into a given neighbourhood of the bottom is inverse to `Θ` up to an increasing function of the
height, which is the identity near the bottom. -/
theorem exists_bottomInverse {Θ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    (hΘ0 : ∀ y, Θ (halfLineMk 0, y) = (halfLineMk 0, y))
    (hloc : ∀ y, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ (halfLineMk 0, y))
    {U : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hU0 : ∀ y, (halfLineMk 0, y) ∈ U) :
    ∃ (σ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N) (κ : ℝ → ℝ),
      IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ σ ∧ Injective σ ∧ (∀ p, σ p ∈ U) ∧
      (∀ y, σ (halfLineMk 0, y) = (halfLineMk 0, y)) ∧
      (∀ p, Θ (σ p) = (halfLineMap κ p.1, p.2)) ∧ StrictMono κ ∧ ∃ a > 0, ∀ t ≤ a, κ t = t := by
  set S : Set (EuclideanHalfSpace 1 × N) := {halfLineMk 0} ×ˢ univ
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  obtain ⟨T, hT, hinjT⟩ := InjOn.exists_mem_nhdsSet (s := S) (f := Θ)
    (fun p hp q hq h => by rw [hSeq p hp, hSeq q hq, hΘ0, hΘ0] at h; rw [hSeq p hp, hSeq q hq, h])
    (isCompact_singleton.prod isCompact_univ)
    (fun p hp => by rw [hSeq p hp]; exact (hloc p.2).contMDiffAt.continuousAt)
    (fun p hp => by rw [hSeq p hp]; exact (hloc p.2).exists_injOn)
  set O := {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ p} ∩ interior T ∩ U
  have hO : IsOpen O := by
    refine (IsOpen.inter (isOpen_iff_mem_nhds.2 fun p hp => ?_) isOpen_interior).inter hU
    obtain ⟨Φ, hx, hΦ⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hO0 : ∀ y, (halfLineMk 0, y) ∈ O := fun y =>
    ⟨⟨hloc y, subset_interior_iff_mem_nhdsSet.2 hT ⟨rfl, mem_univ y⟩⟩, hU0 y⟩
  have hopen : IsOpen (Θ '' O) := isOpen_iff_mem_nhds.2 fun z ⟨p, hp, hz⟩ => by
    obtain ⟨Φ, hx, hΦ⟩ := hp.1.1
    have hmap : map Θ (𝓝 p) = 𝓝 (Θ p) :=
      (map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx))).trans
        ((Φ.toOpenPartialHomeomorph.map_nhds_eq hx).trans (congrArg 𝓝 (hΦ hx).symm))
    exact hz ▸ hmap ▸ image_mem_map (hO.mem_nhds hp)
  obtain ⟨ε, hε, hεO⟩ :=
    exists_forall_halfLineCoord_lt_mem hopen fun y => ⟨_, hO0 y, hΘ0 y⟩
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  set sq : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N := Prod.map (halfLineMap κ) id
  have hsq : ∀ p, sq p ∈ Θ '' O := fun p => hεO _ (by
    show halfLineCoord (halfLineMap κ p.1) < ε
    rw [halfLineCoord_map (hκ0 ▸ hκm.monotone (halfLineCoord_nonneg _))]
    exact hκlt _)
  choose σ hσO hσ using hsq
  refine ⟨σ, κ, fun p => ?_, fun p q h =>
    injective_prodMap_halfLineMap hκm hκ0 ((hσ p).symm.trans ((congrArg Θ h).trans (hσ q))),
    fun p => (hσO p).2, fun y => ?_, hσ, hκm, ε / 4, by positivity, hκid⟩
  · have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ (σ p) := (hσO p).1.1
    have hsd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ sq p :=
      ((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
        (Diffeomorph.refl J N ∞).isLocalDiffeomorph) p
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hsd.comp _ _ (hσ p ▸ hd.localInverse_isLocalDiffeomorphAt)) ?_
    have hback : Tendsto (fun q => hd.localInverse (sq q)) (𝓝 p) (𝓝 (σ p)) := by
      have h1 := (hsd.contMDiffAt.continuousAt).tendsto
      rw [← hσ p] at h1
      have h2 := hd.localInverse_contMDiffAt.continuousAt.tendsto.comp h1
      rwa [hd.localInverse_left_inv hd.localInverse_mem_target] at h2
    filter_upwards [hback.eventually (hO.mem_nhds (hσO p)),
      (hsd.contMDiffAt.continuousAt).tendsto.eventually
        (hσ p ▸ hd.localInverse_eventuallyEq_right)] with q hq hr
    exact hinjT (interior_subset hq.1.2) (interior_subset (hσO q).1.2) (hr.trans (hσ q).symm)
  · have h : sq (halfLineMk 0, y) = (halfLineMk 0, y) := prodMap_halfLineMap_of_eq (by
      show κ (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
      rw [halfLineCoord_mk_of_nonneg le_rfl, hκ0])
    exact hinjT (interior_subset (hσO _).1.2) (interior_subset (hO0 y).1.2)
      ((hσ _).trans (h.trans (hΘ0 y).symm))

end Manifold
