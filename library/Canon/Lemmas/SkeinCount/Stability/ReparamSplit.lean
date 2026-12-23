/-
The linking numbers of the curves near one that is not transverse.
-/
import Canon.Lemmas.SkeinCount.Stability.Split
import Canon.Lemmas.SkeinCount.Stability.Transfer

/-!
# The linking number through reparametrisations

Let a curve without nodes be transverse outside a set which it sends into an open set `O`.  The
nearby curves are maps of its surface, near it in the first derivatives.  The linking number of a
transverse one is the number of hits of the given curve off `O` and that of the map in `O`.

## Main results

* `SkeinsOnBranes.WeightedScheme.eventually_chainNumber_eq_add`: the linking numbers near a curve.
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- **The linking numbers near a curve that is not transverse.**  Let `c` be smooth and transverse
outside `Z`, and let the open set `O` contain the image of `Z` and have no interior hit on its
frontier.  A nearby curve of a nearby time is a map `v ∘ ψ` of the surface of `c`, near `c` in the
first derivatives, and its linking number is that of `c` off `O` and the hits of `v ∘ ψ` in `O`. -/
theorem WeightedScheme.eventually_chainNumber_eq_add [T2Space X] (S : WeightedScheme B)
    (hdim : finrank ℝ E = 6) {γ : ℝ → S.Param} {t₀ : ℝ} {T : Set ℝ} (hγ : Continuous γ)
    {c : S.Point} (hc : c ∈ S.moduli (γ t₀)) (hn : (S.curve c).nodes = ∅)
    {Z : Set (S.curve c).carrier} (htr : (S.curve c).IsTransverseOff B (S.time (γ t₀)) Z)
    {O : Set X} (hO : IsOpen O) (hZ : ∀ p ∈ Z, (S.curve c).toFun p ∈ O)
    (hfr : ∀ q ∈ (𝓡∂ 2).interior (S.curve c).carrier, ∀ w,
      (S.curve c).toFun q = B.chainMap (S.time (γ t₀)) w → (S.curve c).toFun q ∉ frontier O)
    {P : ℝ → ((S.curve c).carrier → X) → Prop}
    (hP : ∀ᶠ x : ℝ × ((S.curve c).carrier → X) in
      𝓝[T] t₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) (S.curve c).toFun univ, P x.1 x.2)
    {a : ℝ → S.Point} (ha : Tendsto a (𝓝[T] t₀) (𝓝 c)) (ham : ∀ t ∈ T, a t ∈ S.moduli (γ t)) :
    ∀ᶠ t in 𝓝[T] t₀, (S.curve (a t)).IsTransverse B (S.time (γ t)) →
      ∃ ψ : (S.curve c).carrier → (S.curve (a t)).carrier, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧
        (∀ q, (S.curve c).orientation.PreservesAt (S.curve (a t)).orientation ψ q ∧
          (q ∈ (𝓡∂ 2).boundary (S.curve c).carrier ↔
            ψ q ∈ (𝓡∂ 2).boundary (S.curve (a t)).carrier)) ∧
        P t ((S.curve (a t)).toFun ∘ ψ) ∧
        (∀ q ∈ (𝓡∂ 2).interior (S.curve c).carrier, ∀ w,
          (S.curve (a t)).toFun (ψ q) = B.chainMap (S.time (γ t)) w →
            intersectionSign (S.curve c).orientation B.chainOrientation B.ambientOrientation
              ((S.curve (a t)).toFun ∘ ψ) (B.chainMap (S.time (γ t))) q w ≠ 0) ∧
        (S.curve (a t)).chainNumber B (S.time (γ t)) =
          (S.curve c).chainHits B (S.curve c).toFun (S.time (γ t₀)) univ O +
          (S.curve c).chainHits B ((S.curve (a t)).toFun ∘ ψ) (S.time (γ t)) univ Oᶜ := by
  obtain ⟨pt, hpt, pf, hpf, hPt⟩ := eventually_prod_iff.1 hP
  have hnode : ∀ p q, s(p, q) ∈ (S.curve c).nodes → (S.curve c).toFun p ∈ (∅ : Set X) :=
    fun p q hpq => absurd hpq (by simp [hn])
  have hrep := S.hasCurveTopology.eventually_exists_reparam c isOpen_empty hnode (P := pf)
    (by rwa [compl_empty, preimage_univ])
  have hoff := S.hasCurveTopology.eventually_chainHits_eq hdim htr
    (S.isHolomorphicAlongBoundary _ c hc) (S.isTamed _) (S.isCompatible _) isOpen_empty hnode hO
    (by simp) hZ hfr
  have htime : Tendsto (fun t => S.time (γ t)) (𝓝[T] t₀) (𝓝 (S.time (γ t₀))) :=
    ((S.continuous_time.comp hγ).tendsto t₀).mono_left nhdsWithin_le_nhds
  filter_upwards [hpt, self_mem_nhdsWithin, ha.eventually hrep,
    (htime.prodMk_nhds ha).eventually hoff] with
    t ht htT ⟨_, V, ψ, _, hsub, hψ, hψi, hp, hpx, hrest⟩ hcount htr'
  obtain rfl : V = univ := univ_subset_iff.1 (by simpa using hsub)
  have hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := contMDiffOn_univ.1 hψ
  have hpu := fun q => hp q (mem_univ q)
  refine ⟨ψ, hψs, hpu, hPt ht hpx, fun q hq w hw => ?_, ?_⟩
  · have hi : ψ q ∈ (𝓡∂ 2).interior (S.curve (a t)).carrier :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) _).2 fun hb =>
        (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) _).1 hq
          ((hpu q).2.2 hb)
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) = finrank ℝ E := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]
    have hs := (htr'.2.2 _ ⟨hi, notMem_empty _⟩).2 w hw
    rw [intersectionSign_comp_of_preservesAt (hψs.mdifferentiableAt (by simp))
      ((S.curve (a t)).contMDiff_toFun.mdifferentiableAt (by simp)) (hpu q).1]
    exact intersectionSign_ne_zero_iff.2 ⟨hw,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hs, hs⟩
  · have hon : ∀ y, y ∈ ψ '' univ := fun y => by_contra fun hy => hrest ⟨y, hy, rfl⟩
    rw [(S.curve (a t)).chainNumber_eq_chainHits_add_mem B O (htr'.finite_hits _ B hdim
        (S.isHolomorphicAlongBoundary _ _ (ham t htT)) (S.isTamed _) (S.isCompatible _)),
      hcount (S.isMapTo _ _ (ham t htT)).1,
      ← NodalMap.chainHits_comp _ _ B isOpen_univ hψ hψi hp subset_rfl fun y _ => hon y]
    simp [NodalMap.chainHits]

end SkeinsOnBranes
