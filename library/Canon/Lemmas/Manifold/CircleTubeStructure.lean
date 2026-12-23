import Canon.Lemmas.Manifold.CircleTubes
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Pieces
import Canon.Lemmas.Torus.Automorphism
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth structures on spaces fibred in circles

Let a space `P` be mapped to a smooth manifold `X` and be given, over small open subsets of `X`, by
smooth manifolds which are products with a circle off some isolated fibres. The changes between
these manifolds are continuous only. A homeomorphism of each of them over the base makes them
smooth, so that `P` is a manifold.

## Main results

* `Topology.IsOpenEmbedding.exists_homeomorph_extend`: extension by the identity.
* `Manifold.exists_isManifold_of_circleTubes`: the smooth structure.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

/-- A homeomorphism of an open part of a space which is the identity near the rest extends by the
identity. -/
theorem Topology.IsOpenEmbedding.exists_homeomorph_extend {W N : Type*} [TopologicalSpace W]
    [TopologicalSpace N] {e : W → N} (he : IsOpenEmbedding e) (K : W ≃ₜ W)
    (h : ∀ a ∉ range e, ∀ᶠ x in 𝓝 a, ∀ w, e w = x → K w = w) :
    ∃ L : N ≃ₜ N, (∀ w, L (e w) = e (K w)) ∧ ∀ a ∉ range e, L a = a := by
  have hcont : ∀ K : W ≃ₜ W, (∀ a ∉ range e, ∀ᶠ x in 𝓝 a, ∀ w, e w = x → K w = w) →
      Continuous (extend e (e ∘ K) id) := fun K h => by
    refine continuous_iff_continuousAt.2 fun a => ?_
    by_cases ha : a ∈ range e
    · obtain ⟨w, rfl⟩ := ha
      refine he.continuousAt_iff.1 ?_
      rw [extend_comp he.injective]
      exact (he.continuous.comp K.continuous).continuousAt
    · refine continuousAt_id.congr ?_
      filter_upwards [h a ha] with x hx
      by_cases hxe : x ∈ range e
      · obtain ⟨w, rfl⟩ := hxe
        rw [he.injective.extend_apply, comp_apply, hx w rfl, id]
      · rw [extend_apply' _ _ _ hxe]
  have hinv : ∀ (K : W ≃ₜ W) a, extend e (e ∘ K.symm) id (extend e (e ∘ K) id a) = a := by
    intro K a
    by_cases ha : a ∈ range e
    · obtain ⟨w, rfl⟩ := ha
      simp [he.injective.extend_apply]
    · rw [extend_apply' _ _ _ ha, id, extend_apply' _ _ _ ha, id]
  refine ⟨⟨⟨extend e (e ∘ K) id, extend e (e ∘ K.symm) id, hinv K, hinv K.symm⟩, hcont K h,
    hcont K.symm fun a ha => ?_⟩, fun w => he.injective.extend_apply _ _ w,
    fun a ha => extend_apply' _ _ _ ha⟩
  filter_upwards [h a ha] with x hx w hw
  rw [Homeomorph.symm_apply_eq, hx w hw]

namespace Manifold

/-- **A smooth structure on a space fibred in circles.** Let `π : P → X` be a continuous map to a
smooth manifold and let open sets `U i` cover `X`, such that a point off the open set `s` lies in
one of them only. Let the part of `P` over `U i` be homeomorphic, by `φ i`, to a smooth manifold
`N i` that is, by `T i`, the product with a circle over `s`. Then `P` has a smooth structure in
which every `N i`, after a homeomorphism `L i` over the base, is open. -/
theorem exists_isManifold_of_circleTubes {ι P X E H : Type*} {N : ι → Type*} {E' H' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X] [∀ i, TopologicalSpace (N i)]
    [∀ i, Nonempty (N i)] [∀ i, ChartedSpace H' (N i)] [∀ i, IsManifold I' ∞ (N i)]
    {π : P → X} (hπ : Continuous π) {φ : ∀ i, N i → P} (hφ : ∀ i, IsOpenEmbedding (φ i))
    {s : Set X} (hs : IsOpen s) {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hUc : ∀ x, ∃ i, x ∈ U i)
    (hUφ : ∀ i, π ⁻¹' U i = range (φ i)) (hUs : ∀ i k x, x ∈ U i → x ∈ U k → x ∉ s → i = k)
    {T : ∀ i, N i → X × Circle}
    (hTd : ∀ i a, π (φ i a) ∈ s → IsLocalDiffeomorphAt I' (I.prod (𝓡 1)) ∞ (T i) a)
    (hTi : ∀ i, InjOn (T i) {a | π (φ i a) ∈ s}) (hTπ : ∀ i a, (T i a).1 = π (φ i a))
    (hTs : ∀ i, ∀ x ∈ U i ∩ s, ∀ u, ∃ a, T i a = (x, u)) :
    ∃ (_ : ChartedSpace H' P) (_ : IsManifold I' ∞ P) (L : ∀ i, N i ≃ₜ N i), ∀ i,
      IsLocalDiffeomorph I' I' ∞ (φ i ∘ L i) ∧ ∀ a, π (φ i (L i a)) = π (φ i a) := by
  -- the part of a tube over regular points
  choose t hts htt htT htd htd' using fun i =>
    exists_openPartialHomeomorph_of_injOn (hs.preimage (hπ.comp (hφ i).continuous)) (hTi i) (hTd i)
  let e : ∀ i, (U i ∩ s : Set X) × Circle → N i := fun i a => (t i).symm (a.1, a.2)
  have hmem : ∀ i (a : (U i ∩ s : Set X) × Circle), ((a.1 : X), a.2) ∈ (t i).target := fun i a => by
    obtain ⟨b, hb⟩ := hTs i a.1 a.1.2 a.2
    rw [htt, ← hb]
    refine mem_image_of_mem _ (show π (φ i b) ∈ s from ?_)
    rw [← hTπ, hb]
    exact a.1.2.2
  have hes : ∀ i a, e i a ∈ (t i).source := fun i a => (t i).map_target (hmem i a)
  have hTe : ∀ i a, T i (e i a) = (a.1.1, a.2) := fun i a =>
    (congrFun (htT i) _).symm.trans ((t i).right_inv (hmem i a))
  have he : ∀ i, IsOpenEmbedding (e i) := fun i => by
    have hj : IsOpenEmbedding
        (Prod.map Subtype.val id : (U i ∩ s : Set X) × Circle → X × Circle) :=
      ((hU i).inter hs).isOpenEmbedding_subtypeVal.prodMap .id
    refine .of_continuous_injective_isOpenMap ?_ (fun a a' haa => ?_) fun O hO => ?_
    · exact (t i).symm.continuousOn.comp_continuous hj.continuous (hmem i)
    · exact hj.injective ((t i).symm.injOn (hmem i a) (hmem i a') haa)
    · rw [show e i = (t i).symm ∘ Prod.map Subtype.val id from rfl, image_comp]
      exact (t i).symm.isOpen_image_of_subset_source (hj.isOpenMap O hO)
        (by rintro _ ⟨a, -, rfl⟩; exact hmem i a)
  have hπe : ∀ i a, π (φ i (e i a)) = a.1 := fun i a => by rw [← hTπ, hTe]
  have her : ∀ i a, a ∈ range (e i) ↔ π (φ i a) ∈ s := fun i a => by
    constructor
    · rintro ⟨a, rfl⟩
      rw [hπe]
      exact a.1.2.2
    · intro ha
      refine ⟨(⟨π (φ i a), (hUφ i).superset (mem_range_self a), ha⟩, (T i a).2),
        hTi i (show π _ ∈ s by rwa [hπe]) ha ?_⟩
      exact (hTe i _).trans (Prod.ext (hTπ i a).symm rfl)
  have hct : ∀ i, IsCircleTube π (φ i ∘ e i) (Subtype.val : (U i ∩ s : Set X) → X) := fun i =>
    { isOpenEmbedding := (hφ i).comp (he i)
      isOpenEmbedding_base := ((hU i).inter hs).isOpenEmbedding_subtypeVal
      apply_eq := hπe i
      mem_range := fun x v hx => by
        obtain ⟨a, rfl⟩ := (hUφ i).subset (show π x ∈ U i from hx ▸ v.2.1)
        rw [range_comp]
        exact mem_image_of_mem _ ((her i a).2 (hx ▸ v.2.2)) }
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU
    fun x _ => mem_iUnion.2 (hUc x)
  obtain ⟨K, hK1, hKid, hKt⟩ := exists_smooth_circleTubes hct ρ (s := s)
    (fun i => by rw [Subtype.range_coe]; exact inter_subset_right)
    (fun i => by rw [Subtype.range_coe]; exact inter_subset_inter_left _ (hρ i))
  have hone : ∀ i, ∀ b ∈ U i, b ∉ s → ∀ᶠ y in 𝓝 b, ρ i y = 1 := fun i b hb hbs => by
    filter_upwards [ρ.eventually_finsupport_subset b] with y hy
    have h1 : ρ.finsupport y ⊆ {i} := fun m hm => Finset.mem_singleton.2
      (hUs m i b (hρ m ((ρ.mem_fintsupport_iff b m).1 (hy hm))) hb hbs)
    have h2 := ρ.sum_finsupport y (mem_univ y)
    rwa [Finset.sum_subset h1 fun m _ hm => notMem_support.1 fun h3 => hm
      ((ρ.mem_finsupport y).2 h3), Finset.sum_singleton] at h2
  have hL : ∀ i, ∃ L : N i ≃ₜ N i, (∀ w, L (e i w) = e i (K i w)) ∧ ∀ a ∉ range (e i), L a = a :=
    fun i => (he i).exists_homeomorph_extend (K i) fun a ha => by
      rw [her] at ha
      filter_upwards [(hπ.comp (hφ i).continuous).continuousAt.eventually
        (hone i _ ((hUφ i).superset (mem_range_self a)) ha)] with x hx w hw
      refine hKid i w ?_
      rwa [← hw, comp_apply, hπe] at hx
  choose L hLe hLa using hL
  have hLp : ∀ i a, π (φ i (L i a)) = π (φ i a) := fun i a => by
    by_cases ha : a ∈ range (e i)
    · obtain ⟨w, rfl⟩ := ha
      rw [hLe, hπe, hπe, hK1]
    · rw [hLa i a ha]
  obtain ⟨cP, mP, hP⟩ := exists_isManifold_of_pieces (I := I') (Ψ := fun i => φ i ∘ L i)
    (fun i => (hφ i).comp (L i).isOpenEmbedding) (fun x => by
      obtain ⟨i, hi⟩ := hUc (π x)
      obtain ⟨a, rfl⟩ := (hUφ i).subset hi
      exact ⟨i, (L i).symm a, by simp⟩) fun i k a b hik hab => by
    have h1 : π (φ i a) = π (φ k b) := by
      rw [← hLp, ← hLp k]
      exact congrArg π hab
    have h2 : π (φ i a) ∈ s := by
      by_contra h
      exact hik (hUs i k _ ((hUφ i).superset (mem_range_self a))
        (h1 ▸ (hUφ k).superset (mem_range_self b)) h)
    obtain ⟨⟨v, u⟩, rfl⟩ := (her i a).2 h2
    obtain ⟨⟨w, u'⟩, rfl⟩ := (her k b).2 (h1 ▸ h2)
    rw [hπe, hπe] at h1
    obtain ⟨θ, ε, hθ, -, hev⟩ := hKt i k v w h1
    have hTs' : ContMDiffAt I' (I.prod (𝓡 1)) ∞ (T i) (e i (v, u)) := (hTd i _ h2).contMDiffAt
    have hTv : (T i (e i (v, u))).1 = v := by rw [hTe]
    have hfst : ContMDiffAt I' I ∞ (fun x => (T i x).1) (e i (v, u)) := contMDiffAt_fst.comp _ hTs'
    have hin : ContMDiffAt I' (I.prod (𝓡 1)) ∞ (fun x =>
        ((T i x).1, Circle.exp (θ (T i x).1) * (T i x).2 ^ ε)) (e i (v, u)) :=
      hfst.prodMk ((contMDiff_circleExp.contMDiffAt.comp (e i (v, u))
          (ContMDiffAt.comp (e i (v, u)) (by rwa [hTv]) hfst)).mul
        ((Torus.contMDiff_circle_zpow ε).contMDiffAt.comp (e i (v, u))
          (contMDiffAt_snd.comp _ hTs')))
    refine ⟨fun x => (t k).symm ((T i x).1, Circle.exp (θ (T i x).1) * (T i x).2 ^ ε),
      ContMDiffAt.comp (e i (v, u)) ((htd' k).contMDiffAt ((t k).open_target.mem_nhds ?_)) hin, ?_⟩
    · have h5 := hmem k (w, Circle.exp (θ w) * (T i (e i (v, u))).2 ^ ε)
      rwa [← h1, ← hTv] at h5
    · have t1 : Tendsto (fun x => (T i x).1) (𝓝 (e i (v, u))) (𝓝 (v : X)) := by
        simpa only [hTv] using hfst.continuousAt.tendsto
      filter_upwards [t1.eventually hev, t1.eventually (((hU k).inter hs).mem_nhds (h1 ▸ w.2)),
        (he i).isOpen_range.mem_nhds (mem_range_self _)] with x h1 h2 h3
      obtain ⟨⟨v', u'⟩, rfl⟩ := h3
      simp only [hTe] at h1 h2 ⊢
      have h4 := h1 v' ⟨_, h2⟩ rfl rfl u'
      rw [comp_apply, comp_apply, hLe]
      exact (congrArg (φ k) (hLe k (⟨_, h2⟩, _))).trans h4.symm
  exact ⟨cP, mP, L, fun i => ⟨hP i, hLp i⟩⟩

end Manifold
