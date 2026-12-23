/-
Transverse intersections with a pushoff persist under a small change of the parameter.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Generic
import Canon.Lemmas.DiscEmbedding.GeneralData.Persistence
import Mathlib.Topology.Compactness.Compact

/-!
# Stability of intersections with pushoffs

Let `G : B × EA → N` be a local diffeomorphism.  A transverse pair of a map `f` and a pushoff
`G (·, v₀)` persists with the same sign for the parameters near `v₀`.
Hence over a compact set whose pairs at `v₀` are transverse interior points the signed count is
constant near `v₀`, and so is the intersection number of a transverse pushoff.

## Main results

* `Manifold.eventually_finsum_pushoff_eq`: the count over a compact set.
* `Manifold.eventually_intersectionNumber_pushoff_eq`: the intersection number.
-/

open Set Filter Module Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {G : B × EA → N} {v₀ : EA}

/-- **The count over a compact set is locally constant**: if the pairs at `v₀` in a compact set
are transverse interior points of it, then near `v₀` so are they, with the same signed count. -/
theorem eventually_finsum_pushoff_eq [IA.Boundaryless] [IB.Boundaryless] [T2Space A] [T2Space B]
    [T2Space N]
    (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) (hf : ContMDiff IA IN ∞ f)
    {C : Set (A × B)} (hC : IsCompact C)
    (hint : ∀ p ∈ C, f p.1 = G (p.2, v₀) → p ∈ interior C)
    (hsign : ∀ p ∈ C, f p.1 = G (p.2, v₀) →
      intersectionSign oA oB oN f (fun b => G (b, v₀)) p.1 p.2 ≠ 0) :
    ∀ᶠ v in 𝓝 v₀, (∀ p ∈ C, f p.1 = G (p.2, v) →
        intersectionSign oA oB oN f (fun b => G (b, v)) p.1 p.2 ≠ 0) ∧
      ∑ᶠ p ∈ C ∩ {p | f p.1 = G (p.2, v)},
          intersectionSign oA oB oN f (fun b => G (b, v)) p.1 p.2 =
        ∑ᶠ p ∈ C ∩ {p | f p.1 = G (p.2, v₀)},
          intersectionSign oA oB oN f (fun b => G (b, v₀)) p.1 p.2 := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact Eventually.of_forall fun v => ⟨fun p => hB.elim p.2,
      finsum_mem_congr (ext fun p => hB.elim p.2) fun p => hB.elim p.2⟩
  have hdim := finrank_add_finrank_of_tube hG b₀
  have := Manifold.locallyCompact_of_finiteDimensional (M := A) IA
  have := Manifold.locallyCompact_of_finiteDimensional (M := B) IB
  have hfc : Continuous f := hf.continuous
  have hGc : Continuous G := hG.contMDiff.continuous
  have hclosed : IsClosed {p : A × B | f p.1 = G (p.2, v₀)} := isClosed_eq
    (hfc.comp continuous_fst) (hGc.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨K, hK, hK₀, hKC⟩ := exists_compact_between (hC.inter_right hclosed) isOpen_interior
    (show C ∩ {p : A × B | f p.1 = G (p.2, v₀)} ⊆ interior C from fun p hp => hint p hp.1 hp.2)
  have hnear : ∀ᶠ v in 𝓝 v₀, ∀ p ∈ C \ interior K, f p.1 ≠ G (p.2, v) :=
    (hC.diff isOpen_interior).eventually_forall_of_forall_eventually fun p hp =>
      (isOpen_ne_fun (hfc.comp (continuous_fst.comp continuous_snd))
        (hGc.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))).mem_nhds
        (show (v₀, p) ∈ {z : EA × A × B | f z.2.1 ≠ G (z.2.2, z.1)} from
          fun h => hp.2 (hK₀ ⟨hp.1, h⟩))
  have hcond : ∀ v, (∀ p ∈ C \ interior K, f p.1 ≠ G (p.2, v)) →
      ∀ p ∈ C, f p.1 = G (p.2, v) → p ∈ interior C := fun v hv p hp h =>
    hKC (interior_subset (by_contra fun hpK => hv p ⟨hp, hpK⟩ h))
  have hsum : ∀ v, (∀ p ∈ C \ interior K, f p.1 ≠ G (p.2, v)) →
      ∑ᶠ p ∈ interior C, intersectionSign oA oB oN f (fun b => G (b, v)) p.1 p.2 =
        ∑ᶠ p ∈ C ∩ {p | f p.1 = G (p.2, v)},
          intersectionSign oA oB oN f (fun b => G (b, v)) p.1 p.2 := fun v hv =>
    finsum_mem_inter_support_eq' _ _ _ fun p hp => by
      have he : f p.1 = G (p.2, v) := by_contra fun h => hp (intersectionSign_of_ne h)
      exact ⟨fun h => ⟨interior_subset h, he⟩, fun h => hcond v hv p h.1 he⟩
  have h := DiscEmbedding.eventually_forall_meeting (F := fun z : A × EA => f z.1) (G := G)
    (w₀ := v₀) oA oB oN ((hf.comp contMDiff_fst).of_le (by simp)) (hG.contMDiff.of_le (by simp))
    hdim isOpen_interior hK hKC
    (hnear.mono fun v hv p hp h => interior_subset
      (by_contra fun hpK => hv p ⟨interior_subset hp, hpK⟩ h))
    fun p hp h => (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN
      (g := fun b => G (b, v₀)) hdim h).2 (hsign p (interior_subset hp) h)
  filter_upwards [h, hnear] with v hv hvn
  refine ⟨fun p hp he => (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN
    (g := fun b => G (b, v)) hdim he).1 (hv.2.1 p (hcond v hvn p hp he) he), ?_⟩
  rw [← hsum v hvn, ← hsum v₀ hnear.self_of_nhds]
  exact hv.2.2

/-- **The intersection number of a transverse pushoff is locally constant** in the parameter,
when the pairs stay in compact sets. -/
theorem eventually_intersectionNumber_pushoff_eq [IA.Boundaryless] [IB.Boundaryless] [T2Space A]
    [T2Space B] [T2Space N] (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) (hf : ContMDiff IA IN ∞ f)
    {LA : Set A} {LB : Set B} (hLA : IsCompact LA) (hLB : IsCompact LB)
    (hL : ∀ᶠ v in 𝓝 v₀, ∀ a b, f a = G (b, v) → a ∈ LA ∧ b ∈ LB)
    (hint : ∀ a b, f a = G (b, v₀) → a ∈ interior LA ∧ b ∈ interior LB)
    (htr : Transverse IA IB IN f fun b => G (b, v₀)) :
    ∀ᶠ v in 𝓝 v₀, Transverse IA IB IN f (fun b => G (b, v)) ∧
      intersectionNumber oA oB oN f (fun b => G (b, v)) =
        intersectionNumber oA oB oN f fun b => G (b, v₀) := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact Eventually.of_forall fun v => ⟨fun a b => hB.elim b, finsum_congr fun p => hB.elim p.2⟩
  have hdim := finrank_add_finrank_of_tube hG b₀
  have h := eventually_finsum_pushoff_eq (oA := oA) (oB := oB) (oN := oN) (v₀ := v₀) hG hf
    (hLA.prod hLB) (fun p _ hp => by
      rw [interior_prod_eq]
      exact hint _ _ hp)
    fun p _ hp => (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN
      (g := fun b => G (b, v₀)) hdim hp).1 (htr _ _ hp)
  filter_upwards [h, hL] with v h1 h2
  refine ⟨fun a b hab => (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN
    (g := fun b => G (b, v)) hdim hab).2 (h1.1 (a, b) (h2 a b hab) hab), ?_⟩
  have heq : ∀ w, (∀ a b, f a = G (b, w) → a ∈ LA ∧ b ∈ LB) →
      LA ×ˢ LB ∩ {p : A × B | f p.1 = G (p.2, w)} = {p | f p.1 = G (p.2, w)} := fun w hw =>
    inter_eq_right.2 fun p hp => hw _ _ hp
  rw [intersectionNumber_eq_finsum_mem, intersectionNumber_eq_finsum_mem, ← heq v h2,
    ← heq v₀ hL.self_of_nhds]
  exact h1.2

end Manifold
