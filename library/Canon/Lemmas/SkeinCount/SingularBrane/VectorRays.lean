/-
The chains of the rays of a vector field, in a tube of tangent vectors.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteParts
import Canon.Lemmas.SkeinCount.SingularBrane.LocalRays

/-!
# The rays of a vector field

Let `Φ` map a neighbourhood of the zero vectors of a manifold to a space `X`.  A vector field `ξ`
moves the manifold in `X` along its rays: a proper homotopy, if the field is small.  The images of a
cycle under `ξ` and `-ξ` meet the zero vectors only at the zeros of `ξ`.  There, if the dimension is
odd and the zeros are transverse, the two images cancel up to chains of vectors on the rays.

## Main results

* `SkeinsOnBranes.exists_scaling`: a multiple of a vector field in an open set.
* `SkeinsOnBranes.exists_properHomotopy`: the homotopy.
* `SkeinsOnBranes.exists_rayChains_of_tube`: the chains of the rays.
-/

open AlgebraicTopology Bundle Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : Type} [TopologicalSpace X] {d : ℕ}

section Homotopy

variable [IsManifold I 1 M] {ξ : ∀ m : M, TangentSpace I m}
  (hξ : Continuous fun m => (⟨m, ξ m⟩ : TangentBundle I M)) {D : Set (TangentBundle I M)}
include hξ

private theorem continuous_smul_section :
    Continuous fun p : ℝ × M => (⟨p.2, p.1 • ξ p.2⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun p => (FiberBundle.continuousAt_totalSpace _ _).2
    ⟨continuousAt_snd, ?_⟩
  let e := trivializationAt V (TangentSpace I) p.2
  have h := ((FiberBundle.continuousAt_totalSpace _ _).1 (hξ.continuousAt (x := p.2))).2
  refine (continuousAt_fst.smul (h.comp continuousAt_snd)).congr ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt V (TangentSpace I) p.2))] with q hq
  exact ((e.linear ℝ hq).map_smul q.1 (ξ q.2)).symm

/-- A vector field has a positive multiple which stays in a given neighbourhood of the zero vectors,
with its rays and the opposite ones. -/
theorem exists_scaling [T4Space M] [ParacompactSpace M] (hD : IsOpen D)
    (h0 : ∀ m, (⟨m, 0⟩ : TangentBundle I M) ∈ D) :
    ∃ u : C(M, ℝ), ∀ m, 0 < u m ∧ u m ≤ 1 ∧
      ∀ t : ℝ, |t| ≤ u m → (⟨m, t • ξ m⟩ : TangentBundle I M) ∈ D := by
  refine exists_continuous_forall_mem_convex_of_local_const (t := fun m => {u : ℝ | 0 < u ∧ u ≤ 1 ∧
    ∀ t : ℝ, |t| ≤ u → (⟨m, t • ξ m⟩ : TangentBundle I M) ∈ D}) (fun m => OrdConnected.convex
      ⟨fun u hu v hv w hw => ⟨hu.1.trans_le hw.1, hw.2.trans hv.2.1, fun t ht =>
        hv.2.2 t (ht.trans hw.2)⟩⟩) fun m => ?_
  have h := (hD.preimage (continuous_smul_section hξ)).mem_nhds (x := (0, m)) (by
    simpa using h0 m)
  obtain ⟨S, hS, W, hW, hSW⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨r, hr, hrS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hS
  refine ⟨min r 1, Filter.mem_of_superset hW fun m' hm' => ⟨lt_min hr one_pos, min_le_right _ _,
    fun t ht => @hSW (t, m') ⟨hrS ?_, hm'⟩⟩⟩
  simpa using ht.trans (min_le_left r 1)

/-- **The homotopy along the rays** of the vector field `c ξ`.  It is proper if its vectors do not
move the points far, measured with an exhaustion `f` of the space. -/
theorem exists_properHomotopy [T2Space X] [LocallyCompactSpace X] {Φ : TangentBundle I M → X}
    (hΦ : ContinuousOn Φ D) {i : C(M, X)} (hi : IsProperMap i) {f : X → ℝ} (hf : Continuous f)
    (hfc : ∀ c, IsCompact (f ⁻¹' Iic c)) (hfD : ∀ v ∈ D, f (i v.1) < f (Φ v) + 1) {c : C(M, ℝ)}
    (hc : ∀ (m : M) (t : unitInterval), (⟨m, (t * c m) • ξ m⟩ : TangentBundle I M) ∈ D) :
    ∃ G : C(unitInterval × M, X), IsProperMap G ∧ ∀ t m, G (t, m) = Φ ⟨m, (t * c m) • ξ m⟩ := by
  let G : C(unitInterval × M, X) := ⟨fun p => Φ ⟨p.2, (p.1 * c p.2) • ξ p.2⟩, hΦ.comp_continuous
    ((continuous_smul_section hξ).comp (f := fun p : unitInterval × M => ((p.1 * c p.2 : ℝ), p.2))
      (by fun_prop)) fun p => hc p.2 p.1⟩
  refine ⟨G, isProperMap_iff_isCompact_preimage.2 ⟨G.continuous, fun K hK => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨R, hR⟩ := hK.bddAbove_image hf.continuousOn
  refine (isCompact_univ.prod (hi.isCompact_preimage (hfc (R + 1)))).of_isClosed_subset
    (hK.isClosed.preimage G.continuous) fun p hp => ⟨trivial, ?_⟩
  exact ((hfD _ (hc p.2 p.1)).trans_le (add_le_add_left (hR (mem_image_of_mem f hp)) 1)).le

end Homotopy

section Chains

variable {Z : Type*} {e : Z → singularChain X (d + 2)}

/-- Chains near the points of a discrete set are a locally finite family. -/
private theorem isLocallyFiniteFamily_of_near {f : X → ℝ} (hf : Continuous f) {i : Z → X}
    (hfin : ∀ R, ({z | f (i z) ≤ R} : Set Z).Finite) {S : Z → Set X}
    (he : ∀ z, e z ∈ singularChainsIn X (S z) (d + 2)) (hS : ∀ z, ∀ x ∈ S z, f (i z) < f x + 1) :
    IsLocallyFiniteFamily e := fun K hK => by
  obtain ⟨R, hR⟩ := hK.bddAbove_image hf.continuousOn
  refine (hfin (R + 1)).subset fun z ⟨s, hs, t, ht⟩ => ?_
  have h := (mem_singularChainsIn_iff _).1 (he z) s (Finsupp.mem_support_iff.2 hs) t
  exact ((hS z _ h).trans_le (add_le_add_left (hR ⟨_, ht, rfl⟩) 1)).le

variable {i : C(M, X)} (hi : IsProperMap i) {G : C(unitInterval × M, X)} (hG : IsProperMap G)
  (l : locallyFiniteChains M (d + 1)) (B : locallyFiniteChains M (d + 2))
  (he : IsLocallyFiniteFamily e)

/-- The chain of the rays of the homotopy `G` through the cycle `l - ∂ B`, with the chains `e`. -/
private def rayChain : locallyFiniteChains X (d + 2) :=
  -locallyFinitePrism (d + 1) hG (l - locallyFiniteBoundary (d + 1) B) + locallyFiniteSum he +
    locallyFinitePush (d + 2) hi B

variable {l} in
private theorem boundary_rayChain_sub (hG0 : ∀ m, G (0, m) = i m)
    (hl : locallyFiniteBoundary d l = 0) :
    locallyFiniteBoundary (d + 1) (rayChain hi hG l B he) - locallyFinitePush (d + 1) hi l =
      -locallyFinitePush (d + 1) (isProperMap_homotopySlice hG 1)
          (l - locallyFiniteBoundary (d + 1) B) +
        locallyFiniteSum (he.map (isProperChainMap_succBoundary X (d + 1))) := by
  set l' := l - locallyFiniteBoundary (d + 1) B with hl'
  have hl0 : locallyFiniteBoundary d l' = 0 := by
    rw [hl', map_sub, hl, locallyFiniteBoundary_boundary, sub_zero]
  have h1 := locallyFiniteBoundary_prism d hG l'
  rw [hl0, map_zero, add_zero] at h1
  have h2 : locallyFinitePush (d + 1) (isProperMap_homotopySlice hG 0) l' =
      locallyFinitePush (d + 1) hi l' :=
    extendChainMap_congr _ _ (by rw [show homotopySlice G 0 = i from ContinuousMap.ext hG0]) l'
  have h3 : locallyFiniteBoundary (d + 1) (locallyFiniteSum he) = _ :=
    extendChainMap_locallyFiniteSum he (isProperChainMap_succBoundary X (d + 1))
  have h4 : locallyFinitePush (d + 1) hi l = locallyFinitePush (d + 1) hi l' +
      locallyFinitePush (d + 1) hi (locallyFiniteBoundary (d + 1) B) := by
    rw [← map_add, hl', sub_add_cancel]
  rw [rayChain, map_add, map_add, map_neg, h1, h2, h3, h4, locallyFiniteBoundary_push]
  abel

private theorem mem_locallyFiniteChainsIn_univ {k : ℕ} (c : locallyFiniteChains M k) :
    c ∈ locallyFiniteChainsIn univ k :=
  fun _ _ _ => trivial

private theorem rayChain_mem {S : Set X} (hGS : ∀ t m, G (t, m) ∈ S) (hiS : ∀ m, i m ∈ S)
    (heS : ∀ z, e z ∈ singularChainsIn X S (d + 2)) :
    rayChain hi hG l B he ∈ locallyFiniteChainsIn S (d + 2) :=
  add_mem (add_mem (neg_mem (extendChainMap_mem _ (S := univ) (fun _ hz =>
    prismOperator_mem_singularChainsIn G _ (fun m _ t => hGS t m) hz)
      (mem_locallyFiniteChainsIn_univ _))) (locallyFiniteSum_mem he heS))
    (locallyFinitePush_mem hi (fun m _ => hiS m) (mem_locallyFiniteChainsIn_univ B))

end Chains

/-- **The chains of the rays of a vector field** `ξ` with transverse zeros, on a manifold `M` of odd
dimension.  Let `Φ` embed a neighbourhood `D` of the zero vectors in `X`.  The image of a cycle of
`M` of the top dimension is, up to a chain off the zero vectors or over the zeros of `ξ`, the
boundary of a chain of vectors on the rays through `ξ`; also of a chain of vectors on the opposite
rays.  The boundary of the sum of these chains is twice the image up to a chain off the zero
vectors. -/
theorem exists_rayChains_of_tube [FiniteDimensional ℝ V] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T4Space M] [ParacompactSpace M] [T2Space X] [LocallyCompactSpace X]
    (hV : finrank ℝ V = d + 1) (hd : Even d) {ξ : ∀ m : M, TangentSpace I m}
    (hξ : ContMDiff I I.tangent ∞ fun m => (⟨m, ξ m⟩ : TangentBundle I M))
    (h : Transverse I I I.tangent (fun m => (⟨m, ξ m⟩ : TangentBundle I M)) fun m => ⟨m, 0⟩)
    {D : Set (TangentBundle I M)} (hD : IsOpen D) (h0 : ∀ m, (⟨m, 0⟩ : TangentBundle I M) ∈ D)
    {Φ : TangentBundle I M → X} (hΦ : ContinuousOn Φ D) (hinj : InjOn Φ D)
    {i : C(M, X)} (hi : IsProperMap i) (hi0 : ∀ m, Φ ⟨m, 0⟩ = i m)
    {f : X → ℝ} (hf : Continuous f) (hfc : ∀ c, IsCompact (f ⁻¹' Iic c))
    {l : locallyFiniteChains M (d + 1)} (hl : locallyFiniteBoundary d l = 0) :
    ∃ d₁ d₂ : locallyFiniteChains X (d + 2),
      d₁ ∈ locallyFiniteChainsIn (Φ '' {v ∈ D | SameRay ℝ (ξ v.1) v.2}) (d + 2) ∧
      d₂ ∈ locallyFiniteChainsIn (Φ '' {v ∈ D | SameRay ℝ (ξ v.1) (-v.2)}) (d + 2) ∧
      locallyFiniteBoundary (d + 1) d₁ - locallyFinitePush (d + 1) hi l ∈
        locallyFiniteChainsIn (Φ '' {v ∈ D | ξ v.1 = 0 ∨ v.2 ≠ 0}) (d + 1) ∧
      locallyFiniteBoundary (d + 1) d₂ - locallyFinitePush (d + 1) hi l ∈
        locallyFiniteChainsIn (Φ '' {v ∈ D | ξ v.1 = 0 ∨ v.2 ≠ 0}) (d + 1) ∧
      locallyFiniteBoundary (d + 1) (d₁ + d₂) - 2 • locallyFinitePush (d + 1) hi l ∈
        locallyFiniteChainsIn (Φ '' {v ∈ D | v.2 ≠ 0}) (d + 1) := by
  have hopen {g : TangentBundle I M → ℝ} (hg : Continuous g) :
      IsOpen (D ∩ {v | g v < f (Φ v) + 1}) :=
    (hg.continuousOn.prodMk (hf.comp_continuousOn hΦ)).isOpen_inter_preimage hD
      (isOpen_lt continuous_fst (continuous_snd.add continuous_const))
  -- the homotopies along the rays of the field and of the opposite field
  obtain ⟨u, hu⟩ := exists_scaling hξ.continuous (hopen (hf.comp (i.continuous.comp
    (FiberBundle.continuous_proj V (TangentSpace I))))) fun m => ⟨h0 m, by simp [hi0]⟩
  have hu' (m : M) (t : unitInterval) : |t * u m| ≤ u m := by
    rw [abs_of_nonneg (mul_nonneg t.2.1 (hu m).1.le)]
    exact mul_le_of_le_one_left (hu m).1.le t.2.2
  obtain ⟨G₁, hG₁, hGe₁⟩ := exists_properHomotopy hξ.continuous (hΦ.mono inter_subset_left) hi hf
    hfc (fun v hv => hv.2) (c := u) fun m t => (hu m).2.2 _ (hu' m t)
  obtain ⟨G₂, hG₂, hGe₂⟩ := exists_properHomotopy hξ.continuous (hΦ.mono inter_subset_left) hi hf
    hfc (fun v hv => hv.2) (c := -u) fun m t => (hu m).2.2 _ (by simpa using hu' m t)
  have hΓ₁ (m : M) : homotopySlice G₁ 1 m = Φ ⟨m, u m • ξ m⟩ := (hGe₁ 1 m).trans (by simp)
  have hΓ₂ (m : M) : homotopySlice G₂ 1 m = Φ ⟨m, -u m • ξ m⟩ := (hGe₂ 1 m).trans (by simp)
  have huD (m : M) (t : ℝ) (ht : |t| ≤ u m) : (⟨m, t • ξ m⟩ : TangentBundle I M) ∈ D :=
    ((hu m).2.2 t ht).1
  have hu₁ (m : M) : |u m| = u m := abs_of_pos (hu m).1
  have hu₂ (m : M) : |-u m| = u m := (abs_neg _).trans (hu₁ m)
  -- the parts of the cycle near the zeros
  let Z : Set M := {m | ξ m = 0}
  have hZ : IsClosed Z := by
    have h1 : Z = {m | homotopySlice G₁ 1 m = i m} := by
      ext m
      change ξ m = 0 ↔ homotopySlice G₁ 1 m = i m
      rw [hΓ₁, ← hi0]
      refine ⟨fun h => by rw [h, smul_zero], fun h => ?_⟩
      have h2 := eq_of_heq (TotalSpace.mk.inj (hinj (huD m _ (hu₁ m).le) (h0 m) h)).2
      exact (smul_eq_zero.1 h2).resolve_left (hu m).1.ne'
    rw [h1]
    exact isClosed_eq (homotopySlice G₁ 1).continuous i.continuous
  have hloc (z : Z) := exists_localRays hV hd hξ h BoundarylessManifold.isInteriorPoint z.2
    (hopen (g := fun _ => f (i z)) continuous_const) ⟨h0 z, by simp [hi0]⟩
    (hΦ.mono inter_subset_left)
  choose U hU hUZ hrays using hloc
  obtain ⟨B, b, hb, hbU, hbz, hr⟩ :=
    exists_locallyFiniteSum_near hZ hU (fun z m hm => hUZ z m hm) hl
  choose e₁ e₂ h1 h2 h3 h4 h5 using fun z => hrays z u (homotopySlice G₁ 1) (homotopySlice G₂ 1)
    (fun m => ⟨(hu m).1, (hu m).2.1⟩) hΓ₁ hΓ₂ (b z) (hbU z) (hbz z)
  have hfin (R : ℝ) : ({z | f (i z) ≤ R} : Set Z).Finite := by
    obtain ⟨t, ht⟩ := ((hi.isCompact_preimage (hfc R)).inter_left hZ).elim_nhds_subcover'
      (fun m hm => U ⟨m, hm.1⟩) fun m hm => hU ⟨m, hm.1⟩
    refine (t.finite_toSet.image fun m => (⟨m.1, m.2.1⟩ : Z)).subset fun z hz => ?_
    obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 (ht ⟨z.2, hz⟩)
    exact ⟨m, hm, Subtype.ext (hUZ _ z hzm z.2).symm⟩
  have hL₁ := isLocallyFiniteFamily_of_near hf hfin h1 fun z x ⟨v, hv, hx⟩ => hx ▸ hv.1.2
  have hL₂ := isLocallyFiniteFamily_of_near hf hfin h2 fun z x ⟨v, hv, hx⟩ => hx ▸ hv.1.2
  have hsub {P : TangentBundle I M → Prop} (z : Z) :
      Φ '' {v | v ∈ D ∩ {v | f (i z) < f (Φ v) + 1} ∧ P v} ⊆ Φ '' {v ∈ D | P v} :=
    image_mono fun v hv => ⟨hv.1.1, hv.2⟩
  -- the ends of the rays
  have hend {m : M} {c : ℝ} (hc : |c| = u m) (hm : ξ m ≠ 0) :
      Φ ⟨m, c • ξ m⟩ ∈ Φ '' {v ∈ D | v.2 ≠ 0} :=
    mem_image_of_mem Φ ⟨huD m c hc.le, smul_ne_zero (abs_pos.1 (hc ▸ (hu m).1)) hm⟩
  have hend' {m : M} {c : ℝ} (hc : |c| = u m) :
      Φ ⟨m, c • ξ m⟩ ∈ Φ '' {v ∈ D | ξ v.1 = 0 ∨ v.2 ≠ 0} := by
    by_cases hm : ξ m = 0
    · exact mem_image_of_mem Φ ⟨huD m c hc.le, .inl hm⟩
    · refine image_mono (fun v hv => ?_) (hend hc hm)
      exact ⟨hv.1, .inr hv.2⟩
  have hG₁0 (m : M) : G₁ (0, m) = i m := (hGe₁ 0 m).trans (by simp [hi0])
  have hG₂0 (m : M) : G₂ (0, m) = i m := (hGe₂ 0 m).trans (by simp [hi0])
  refine ⟨rayChain hi hG₁ l B hL₁, rayChain hi hG₂ l B hL₂, ?_, ?_, ?_, ?_, ?_⟩
  · refine rayChain_mem hi hG₁ l B hL₁ (fun t m => ?_)
      (fun m => ⟨_, ⟨h0 m, .zero_right _⟩, hi0 m⟩)
      fun z => singularChainsIn_mono (hsub z) _ (h1 z)
    rw [hGe₁]
    exact mem_image_of_mem Φ ⟨huD _ _ (hu' m t),
      sameRay_smul_right_iff.2 (.inl (mul_nonneg t.2.1 (hu m).1.le))⟩
  · refine rayChain_mem hi hG₂ l B hL₂ (fun t m => ?_)
      (fun m => ⟨_, ⟨h0 m, by simp⟩, hi0 m⟩)
      fun z => singularChainsIn_mono (hsub z) _ (h2 z)
    rw [hGe₂]
    refine mem_image_of_mem Φ ⟨huD _ _ ?_, ?_⟩
    · simpa using hu' m t
    · change SameRay ℝ (ξ m) (-((t * -u m) • ξ m))
      rw [mul_neg, neg_smul, neg_neg]
      exact sameRay_smul_right_iff.2 (.inl (mul_nonneg t.2.1 (hu m).1.le))
  · rw [boundary_rayChain_sub hi hG₁ B hL₁ hG₁0 hl]
    exact add_mem (neg_mem (locallyFinitePush_mem _ (fun m _ => hΓ₁ m ▸ hend' (hu₁ m))
      (mem_locallyFiniteChainsIn_univ _)))
      (locallyFiniteSum_mem _ fun z => singularChainsIn_mono (hsub z) _ (h3 z))
  · rw [boundary_rayChain_sub hi hG₂ B hL₂ hG₂0 hl]
    exact add_mem (neg_mem (locallyFinitePush_mem _ (fun m _ => hΓ₂ m ▸ hend' (hu₂ m))
      (mem_locallyFiniteChainsIn_univ _)))
      (locallyFiniteSum_mem _ fun z => singularChainsIn_mono (hsub z) _ (h4 z))
  · have hT₁ := isProperChainMap_singularChainPush (d + 1) (isProperMap_homotopySlice hG₁ 1)
    have hT₂ := isProperChainMap_singularChainPush (d + 1) (isProperMap_homotopySlice hG₂ 1)
    have hT := (hT₁.add hT₂).neg
    have e (l' : locallyFiniteChains M (d + 1)) :
        -locallyFinitePush (d + 1) (isProperMap_homotopySlice hG₁ 1) l' +
          -locallyFinitePush (d + 1) (isProperMap_homotopySlice hG₂ 1) l' =
        extendChainMap hT (l' - locallyFiniteSum hb) + locallyFiniteSum (hb.map hT) := by
      rw [← extendChainMap_locallyFiniteSum hb hT, ← map_add, sub_add_cancel,
        extendChainMap_neg (hT₁.add hT₂), extendChainMap_add hT₁ hT₂, neg_add]
      rfl
    rw [map_add, two_smul, add_sub_add_comm, boundary_rayChain_sub hi hG₁ B hL₁ hG₁0 hl,
      boundary_rayChain_sub hi hG₂ B hL₂ hG₂0 hl, add_add_add_comm, e, ← locallyFiniteSum_add,
      add_assoc, ← locallyFiniteSum_add]
    refine add_mem (extendChainMap_mem hT (fun z hz => ?_) hr) (locallyFiniteSum_mem _ fun z => ?_)
    · exact neg_mem (add_mem
        (singularChainPush_mem_singularChainsIn _ _ (fun m hm => hΓ₁ m ▸ hend (hu₁ m) hm) hz)
        (singularChainPush_mem_singularChainsIn _ _ (fun m hm => hΓ₂ m ▸ hend (hu₂ m) hm) hz))
    · convert singularChainsIn_mono (hsub z) _ (h5 z) using 1
      rw [map_add]
      exact neg_add_eq_sub _ _

end SkeinsOnBranes
