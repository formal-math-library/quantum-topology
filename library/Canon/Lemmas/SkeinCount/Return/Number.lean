/-
The number of hits of the curves near one whose boundary lies on the returning chain in one point.
-/
import Canon.Lemmas.SkeinCount.Return.Count
import Canon.Lemmas.SkeinCount.Return.Hit
import Canon.Lemmas.Manifold.CrossingPersistence
import Canon.Lemmas.SkeinCount.Stability.BoundaryHit

/-!
# The number of hits away from the passing point

Let the boundary of a curve meet the returning chain in exactly one point.  Apart from the hits near
this point the curves near it have a constant number of hits with the chain.

## Main definitions

* `SkeinsOnBranes.NodalMap.PassesAt`: the boundary of the curve meets the returning chain in one
  point.
* `SkeinsOnBranes.NodalMap.hitSum`: the weighted signed number of the interior hits of a map.

## Main results

* `SkeinsOnBranes.NodalMap.PassesAt.exists_hitSum`.
-/

open Set Filter Function Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {Λ : Type*} {l : Filter Λ} {h : Λ → A → N} {g : Λ → B → N} {u : A → N} {v : B → N}
  {a₀ : A} {b₀ : B}

/-- The sign of the nearby crossings. -/
theorem TendstoC1At.eventually_sign (Hh : TendstoC1At IA IN l h u a₀)
    (Hg : TendstoC1At IB IN l g v b₀) (h₀ : u a₀ = v b₀)
    (hb₀ : Bijective (sumDeriv IA IB IN u v a₀ b₀)) (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) :
    ∀ᶠ p : Λ × A × B in l ×ˢ 𝓝 (a₀, b₀), h p.1 p.2.1 = g p.1 p.2.2 →
      intersectionSign oA oB oN (h p.1) (g p.1) p.2.1 p.2.2 =
        intersectionSign oA oB oN u v a₀ b₀ := by
  have hA : Tendsto (extChartAt IA a₀) (𝓝 a₀) (𝓝[range IA] (extChartAt IA a₀ a₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt a₀, Eventually.of_forall fun q =>
      mem_range_self _⟩
  have hB : Tendsto (extChartAt IB b₀) (𝓝 b₀) (𝓝[range IB] (extChartAt IB b₀ b₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt b₀, Eventually.of_forall fun q =>
      mem_range_self _⟩
  have h1 : Tendsto (fun p : Λ × A × B => (p.1, extChartAt IA a₀ p.2.1, extChartAt IB b₀ p.2.2))
      (l ×ˢ 𝓝 (a₀, b₀)) (l ×ˢ (𝓝[range IA] (extChartAt IA a₀ a₀) ×ˢ
        𝓝[range IB] (extChartAt IB b₀ b₀))) := by
    rw [nhds_prod_eq]
    exact tendsto_id.prodMap (hA.prodMap hB)
  have h2 : ∀ᶠ p : Λ × A × B in l ×ˢ 𝓝 (a₀, b₀),
      p.2.1 ∈ (extChartAt IA a₀).source ∧ p.2.2 ∈ (extChartAt IB b₀).source :=
    tendsto_snd.eventually (prod_mem_nhds (extChartAt_source_mem_nhds a₀)
      (extChartAt_source_mem_nhds b₀))
  filter_upwards [h1.eventually (Hh.eventually_intersectionSign_eq Hg h₀ hb₀ oA oB oN), h2]
    with p hp hs
  simpa only [(extChartAt IA a₀).left_inv hs.1, (extChartAt IB b₀).left_inv hs.2] using hp

end Manifold

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (u : NodalMap E X) (B : BraneFamily σ IM M)

namespace NodalMap

/-- At the time `s₀` **the boundary of the curve meets the returning chain in exactly one pair**
`(p₀, w₀)`, where the curve and the Lagrangian are transverse to the chain, and the curve is
otherwise transverse to the brane and holomorphic along its boundary. -/
structure PassesAt (s₀ : ℝ) (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (p₀ : u.carrier) (w₀ : B.Chain) : Prop where
  mapsTo : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s₀))
  linearIndependent : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, B.map s₀ m = u.toFun p →
    LinearIndependent ℝ ![u.partialDeriv p 1,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map s₀) m (B.vectorField s₀ m))]
  notMem_interior : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∉ range (B.map s₀)
  surjective : ∀ p w, u.toFun p = B.chainMap s₀ w → w ∉ range B.boundaryParam →
    Surjective (sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s₀) p w)
  mem_boundary : p₀ ∈ (𝓡∂ 2).boundary u.carrier
  notMem_range : w₀ ∉ range B.boundaryParam
  hit : u.toFun p₀ = B.chainMap s₀ w₀
  surjective_map : ∀ m, B.map s₀ m = u.toFun p₀ →
    Surjective (sumDeriv IM (𝓡∂ 4) 𝓘(ℝ, E) (B.map s₀) (B.chainMap s₀) m w₀)
  eq_of_hit : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ w ∉ range B.boundaryParam,
    u.toFun p = B.chainMap s₀ w → (p, w) = (p₀, w₀)
  isHolomorphicOn : u.IsHolomorphicOn J ((𝓡∂ 2).boundary u.carrier)
  isTamed : (σ s₀).IsTamed J
  isCompatible : B.IsCompatible s₀ J

open Classical in
/-- The weighted signed number of the interior hits of the map `h` with the chain at `s`. -/
def hitSum (h : u.carrier → X) (s : ℝ) : ℤ :=
  ∑ᶠ q : u.carrier × B.Chain,
    if q.1 ∈ (𝓡∂ 2).interior u.carrier then
      B.chainWeight q.2 * intersectionSign u.orientation B.chainOrientation
        B.ambientOrientation h (B.chainMap s) q.1 q.2
    else 0

namespace PassesAt

variable {u B} {s₀ : ℝ} {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {p₀ : u.carrier} {w₀ : B.Chain} (H : u.PassesAt B s₀ J p₀ w₀)
include H

theorem bijective (hdim : finrank ℝ E = 6) {p : u.carrier} {w : B.Chain}
    (h : u.toFun p = B.chainMap s₀ w) (hw : w ∉ range B.boundaryParam) :
    Bijective (sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, E) u.toFun (B.chainMap s₀) p w) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) = finrank ℝ E := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdim]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 (H.surjective p w h hw),
    H.surjective p w h hw⟩

omit H in
theorem isInteriorPoint_chain {w : B.Chain} (hw : w ∉ range B.boundaryParam) :
    (𝓡∂ 4).IsInteriorPoint w :=
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 4) w).2
    fun hc => hw (B.isBoundary.2.2.1 ▸ hc)

theorem notMem_of_interior {p : u.carrier} {w : B.Chain} (hp : p ∈ (𝓡∂ 2).interior u.carrier)
    (h : u.toFun p = B.chainMap s₀ w) : w ∉ range B.boundaryParam := by
  rintro ⟨b, rfl⟩
  exact H.notMem_interior p hp ⟨_, (B.chainMap_boundaryParam s₀ b).symm.trans h.symm⟩

variable {Λ : Type*} {l : Filter Λ} {s : Λ → ℝ} {h : Λ → u.carrier → X}

/-- Near a hit of the limit the interior hits are near an interior hit or the passing point. -/
theorem eventually_interior_hit (hs : Tendsto s l (𝓝 s₀))
    (hh : ∀ q, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l h u.toFun q)
    (hbd : ∀ᶠ a in l, MapsTo (h a) ((𝓡∂ 2).boundary u.carrier) (range (B.map (s a))))
    {x : u.carrier × B.Chain} (hx : u.toFun x.1 = B.chainMap s₀ x.2)
    {G : Set (u.carrier × B.Chain)} (hG : x = (p₀, w₀) ∨ x.1 ∈ (𝓡∂ 2).interior u.carrier →
      G ∈ 𝓝 x) :
    ∀ᶠ p : Λ × u.carrier × B.Chain in l ×ˢ (𝓝 x.1 ×ˢ 𝓝 x.2),
      h p.1 p.2.1 = B.chainMap (s p.1) p.2.2 → p.2.1 ∈ (𝓡∂ 2).interior u.carrier → p.2 ∈ G := by
  have key : G ∈ 𝓝 x → ∀ᶠ p : Λ × u.carrier × B.Chain in l ×ˢ (𝓝 x.1 ×ˢ 𝓝 x.2),
      h p.1 p.2.1 = B.chainMap (s p.1) p.2.2 → p.2.1 ∈ (𝓡∂ 2).interior u.carrier → p.2 ∈ G :=
    fun hGx => by
      rw [← nhds_prod_eq]
      exact (tendsto_snd.eventually (show ∀ᶠ y in 𝓝 x, y ∈ G from hGx)).mono fun p hp _ _ => hp
  rcases ModelWithCorners.isInteriorPoint_or_isBoundaryPoint (I := 𝓡∂ 2) x.1 with hi | hb
  · exact key (hG (Or.inr hi))
  by_cases hw : x.2 ∈ range B.boundaryParam
  · filter_upwards [eventually_chain_hit_mem_boundary u B hs (hh x.1) univ_mem
      (hbd.mono fun a ha => ha.mono_left inter_subset_left) hb H.mapsTo H.isTamed H.isCompatible
      (H.isHolomorphicOn _ hb) (H.linearIndependent _ hb) hw hx] with p hp hhit hpi
    exact absurd (hp hhit)
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) p.2.1).1 hpi)
  · exact key (hG (Or.inl (H.eq_of_hit _ hb _ hw hx)))

/-- The interior hits are near interior hits of the limit or the passing point. -/
theorem eventually_forall_interior_hit (hs : Tendsto s l (𝓝 s₀))
    (hh : ∀ q, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l h u.toFun q)
    (hbd : ∀ᶠ a in l, MapsTo (h a) ((𝓡∂ 2).boundary u.carrier) (range (B.map (s a))))
    {G : Set (u.carrier × B.Chain)} (hG₀ : G ∈ 𝓝 (p₀, w₀))
    (hG : ∀ x : u.carrier × B.Chain, x.1 ∈ (𝓡∂ 2).interior u.carrier →
      u.toFun x.1 = B.chainMap s₀ x.2 → G ∈ 𝓝 x) :
    ∀ᶠ a in l, ∀ x : u.carrier × B.Chain, x.1 ∈ (𝓡∂ 2).interior u.carrier →
      h a x.1 = B.chainMap (s a) x.2 → x ∈ G := by
  have h1 : ∀ q ∈ (univ : Set u.carrier), {p : Λ × u.carrier | ∀ w,
      h p.1 p.2 = B.chainMap (s p.1) w → p.2 ∈ (𝓡∂ 2).interior u.carrier → (p.2, w) ∈ G} ∈
        l ×ˢ 𝓝 q := fun q _ =>
    B.eventually_forall_hit hs (hh q).tendsto (Q := fun p => p.2.1 ∈ (𝓡∂ 2).interior u.carrier →
      p.2 ∈ G) fun w hw => H.eventually_interior_hit hs hh hbd (x := (q, w)) hw.symm fun hx => by
        rcases hx with hx | hx
        · exact hx ▸ hG₀
        · exact hG _ hx hw.symm
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    (isCompact_univ.mem_prod_nhdsSet_of_forall h1)
  rw [nhdsSet_univ] at hQ
  exact hP.mono fun a ha x hxi hx => hPQ ha (hQ x.1) x.2 hx hxi

/-- An interior hit persists, uniquely near it, with its weight and sign. -/
theorem exists_persists (hdim : finrank ℝ E = 6) (hs : Tendsto s l (𝓝 s₀))
    (hh : ∀ q, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l h u.toFun q) {x : u.carrier × B.Chain}
    (hxi : x.1 ∈ (𝓡∂ 2).interior u.carrier) (hx : u.toFun x.1 = B.chainMap s₀ x.2) :
    ∃ W ∈ 𝓝 x, ∀ O ∈ 𝓝 x, ∀ᶠ a in l, ∃ y ∈ O, (y.1 ∈ (𝓡∂ 2).interior u.carrier ∧
      h a y.1 = B.chainMap (s a) y.2) ∧ (∀ z ∈ W, h a z.1 = B.chainMap (s a) z.2 → z = y) ∧
      B.chainWeight y.2 * intersectionSign u.orientation B.chainOrientation B.ambientOrientation
          (h a) (B.chainMap (s a)) y.1 y.2 =
        B.chainWeight x.2 * intersectionSign u.orientation B.chainOrientation B.ambientOrientation
          u.toFun (B.chainMap s₀) x.1 x.2 := by
  have hw := H.notMem_of_interior hxi hx
  have key := fun (U : Set (u.carrier × B.Chain)) (hU : U ∈ 𝓝 x) =>
    (hh x.1).exists_nhds_eventually_existsUnique (B.tendstoC1At_chainMap hs x.2) hxi
      (isInteriorPoint_chain hw) hx (H.bijective hdim hx hw) u.orientation B.chainOrientation
      B.ambientOrientation hU
  obtain ⟨W, hWo, hxW, -, hW⟩ := key univ univ_mem
  refine ⟨W, hWo.mem_nhds hxW, fun O hO => ?_⟩
  obtain ⟨V, hVo, hxV, hVO, hV⟩ := key
    (O ∩ W ∩ ((𝓡∂ 2).interior u.carrier ×ˢ {w | B.chainWeight w = B.chainWeight x.2}))
    (inter_mem (inter_mem hO (hWo.mem_nhds hxW)) (prod_mem_nhds
      (((𝓡∂ 2).isOpen_interior (n := 1) one_ne_zero).mem_nhds hxi)
      ((B.chainWeight.isLocallyConstant.isOpen_fiber _).mem_nhds rfl)))
  filter_upwards [hW, hV] with a ⟨y', hy', hyh', hyu', _⟩ ⟨y, hy, hyh, _, hys⟩
  have hyO := hVO hy
  have hyy : y = y' := hyu' y hyO.1.2 hyh
  refine ⟨y, hyO.1.1, ⟨hyO.2.1, hyh⟩, fun z hz hzh => (hyu' z hz hzh).trans hyy.symm, ?_⟩
  rw [hys, show B.chainWeight y.2 = B.chainWeight x.2 from hyO.2.2]

/-- The curve has finitely many interior hits, if none is near the passing point. -/
theorem finite_interior_hits [T2Space X] (hdim : finrank ℝ E = 6)
    {N₁ : Set (u.carrier × B.Chain)} (hN₁ : N₁ ∈ 𝓝 (p₀, w₀))
    (hno : ∀ y ∈ N₁, y.1 ∈ (𝓡∂ 2).interior u.carrier → u.toFun y.1 ≠ B.chainMap s₀ y.2) :
    {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧
      u.toFun x.1 = B.chainMap s₀ x.2}.Finite := by
  have hcst : ∀ q, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) (𝓝 (0 : ℝ)) (fun _ => u.toFun) u.toFun q :=
    fun q => tendstoC1At_slice (G := fun (_ : ℝ) => u.toFun) (n := ∞)
      (u.contMDiff_toFun.comp contMDiff_snd) (by simp) 0 q
  have hs : Tendsto (fun _ : ℝ => s₀) (𝓝 0) (𝓝 s₀) := tendsto_const_nhds
  have hu := u.contMDiff_toFun.continuous
  have hc : Continuous (B.chainMap s₀) :=
    B.contMDiff_chainMap.continuous.comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact (Prod.snd '' ((fun p : ℝ × B.Chain => (p.1, B.chainMap p.1 p.2)) ⁻¹'
      ({s₀} ×ˢ range u.toFun))) :=
    (B.isProperMap_chainMap.isCompact_preimage
      (isCompact_singleton.prod (isCompact_range hu))).image continuous_snd
  have hHc : IsCompact {x : u.carrier × B.Chain | u.toFun x.1 = B.chainMap s₀ x.2} := by
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod hK)
      (isClosed_eq (hu.comp continuous_fst) (hc.comp continuous_snd)) fun x hx => ⟨trivial, ?_⟩
    exact ⟨(s₀, x.2), ⟨rfl, x.1, hx⟩, rfl⟩
  have key : ∀ x ∈ {x : u.carrier × B.Chain | u.toFun x.1 = B.chainMap s₀ x.2},
      ∃ W ∈ 𝓝 x, ∀ y ∈ W, y.1 ∈ (𝓡∂ 2).interior u.carrier → u.toFun y.1 = B.chainMap s₀ y.2 →
        y = x := fun x hx => by
    by_cases hxi : x.1 ∈ (𝓡∂ 2).interior u.carrier
    · obtain ⟨W, hW, hWu⟩ := H.exists_persists hdim hs hcst hxi hx
      obtain ⟨y, -, -, hy, -⟩ := (hWu univ univ_mem).self_of_nhds
      exact ⟨W, hW, fun z hz _ hzh => (hy z hz hzh).trans (hy x (mem_of_mem_nhds hW) hx).symm⟩
    · have h1 := H.eventually_interior_hit hs hcst (Eventually.of_forall fun _ => H.mapsTo) hx
        (G := N₁ ∩ {y | x = (p₀, w₀)}) fun hx' => by
          have := hx'.resolve_right hxi
          exact inter_mem (this ▸ hN₁) (by simp [this])
      obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 h1
      rw [← nhds_prod_eq] at hpz
      exact ⟨_, hpz, fun y hy hyi hyh => absurd hyh (hno y (hp hpa.self_of_nhds hy hyh hyi).1 hyi)⟩
  choose! W hW hWu using key
  obtain ⟨t, htH, htc⟩ := hHc.elim_nhds_subcover W hW
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htc hy.2)
  rw [hWu x (htH x hx) y hyx hy.1 hy.2]
  exact hx

/-- **The number of hits away from the passing point is constant.** -/
theorem exists_hitSum [T2Space X] (hdim : finrank ℝ E = 6) (hs : Tendsto s l (𝓝 s₀))
    (hh : ∀ q, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, E) l h u.toFun q)
    (hbd : ∀ᶠ a in l, MapsTo (h a) ((𝓡∂ 2).boundary u.carrier) (range (B.map (s a))))
    {N₁ : Set (u.carrier × B.Chain)} (hN₁ : N₁ ∈ 𝓝 (p₀, w₀))
    (hno : ∀ y ∈ N₁, y.1 ∈ (𝓡∂ 2).interior u.carrier → u.toFun y.1 ≠ B.chainMap s₀ y.2) :
    ∃ K : ℤ, ∃ N ∈ 𝓝 (p₀, w₀), N ⊆ N₁ ∧ ∀ᶠ a in l,
      ((∀ y ∈ N, y.1 ∈ (𝓡∂ 2).interior u.carrier → h a y.1 ≠ B.chainMap (s a) y.2) →
        u.hitSum B (h a) (s a) = K) ∧
      ∀ x ∈ N, x.1 ∈ (𝓡∂ 2).interior u.carrier → h a x.1 = B.chainMap (s a) x.2 →
        (∀ y ∈ N, y.1 ∈ (𝓡∂ 2).interior u.carrier → h a y.1 = B.chainMap (s a) y.2 → y = x) →
          u.hitSum B (h a) (s a) = K + B.chainWeight w₀ * intersectionSign u.orientation
            B.chainOrientation B.ambientOrientation u.toFun (B.chainMap s₀) p₀ w₀ := by
  classical
  set f : Λ → u.carrier × B.Chain → ℤ := fun a q => if q.1 ∈ (𝓡∂ 2).interior u.carrier then
      B.chainWeight q.2 * intersectionSign u.orientation B.chainOrientation
        B.ambientOrientation (h a) (B.chainMap (s a)) q.1 q.2 else 0 with hf
  set Z : Λ → Set (u.carrier × B.Chain) := fun a => {x | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧
    h a x.1 = B.chainMap (s a) x.2} with hZ
  have hfZ : ∀ a, support (f a) ⊆ Z a := fun a x hx => by
    by_cases hi : x.1 ∈ (𝓡∂ 2).interior u.carrier
    · have hx' : f a x ≠ 0 := hx
      simp only [hf, if_pos hi] at hx'
      exact ⟨hi, (intersectionSign_ne_zero_iff.1 (right_ne_zero_of_mul hx')).1⟩
    · exact absurd (if_neg hi) hx
  have hI := H.finite_interior_hits hdim hN₁ hno
  let v : u.carrier × B.Chain → ℤ := fun x => B.chainWeight x.2 *
    intersectionSign u.orientation B.chainOrientation B.ambientOrientation u.toFun
      (B.chainMap s₀) x.1 x.2
  have hp₀ : p₀ ∉ (𝓡∂ 2).interior u.carrier := fun hc =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) p₀).1 hc H.mem_boundary
  obtain ⟨N₀, hN₀, hsum⟩ := exists_eventually_finsum_eq_add (l := l) (Z := Z) (f := f) hI
    (x₀ := (p₀, w₀)) (fun hc => hp₀ hc.1) (v := v) hfZ (fun x hx => by
      obtain ⟨W, hW, hWO⟩ := H.exists_persists hdim hs hh hx.1 hx.2
      refine ⟨W, hW, fun O hO => (hWO O hO).mono fun a ⟨y, hyO, hyZ, hyu, hyv⟩ =>
        ⟨y, hyO, hyZ, fun z hz hzZ => hyu z hz hzZ.2, ?_⟩⟩
      exact (if_pos hyZ.1).trans hyv) fun G hG =>
    (H.eventually_forall_interior_hit hs hh hbd (hG _ (mem_insert _ _)) fun x hxi hx =>
      hG x (mem_insert_of_mem _ ⟨hxi, hx⟩)).mono fun a ha x hx => ha x hx.1 hx.2
  obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 <|
    (hh p₀).eventually_sign (B.tendstoC1At_chainMap hs w₀) H.hit (H.bijective hdim H.hit
      H.notMem_range) u.orientation B.chainOrientation B.ambientOrientation
  set N := N₀ ∩ N₁ ∩ ({x | pz x} ∩ {x | B.chainWeight x.2 = B.chainWeight w₀}) with hNdef
  have hN : N ∈ 𝓝 (p₀, w₀) := inter_mem (inter_mem hN₀ hN₁) (inter_mem hpz
    (continuousAt_snd.preimage_mem_nhds
      ((B.chainWeight.isLocallyConstant.isOpen_fiber _).mem_nhds rfl)))
  refine ⟨∑ᶠ x ∈ {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧
    u.toFun x.1 = B.chainMap s₀ x.2}, v x, N, hN, fun x hx => hx.1.2, ?_⟩
  filter_upwards [hsum N hN fun x hx => hx.1.1, hpa] with a ha ha'
  refine ⟨fun hnone => ?_, fun x hx hxi hxh hxu => ?_⟩
  · have he : Z a ∩ N = ∅ := eq_empty_of_forall_notMem fun y hy => hnone y hy.2 hy.1.1 hy.1.2
    have h0 : ∑ᶠ y ∈ N, f a y = 0 := finsum_mem_eq_zero_of_forall_eq_zero fun y hy => by
      by_contra hne
      exact he.subset ⟨hfZ a hne, hy⟩
    exact (ha (by rw [he]; exact finite_empty)).trans (by rw [h0, add_zero])
  · have he : Z a ∩ N ⊆ {x} := fun y hy => hxu y hy.2 hy.1.1 hy.1.2
    have h0 : ∑ᶠ y ∈ N, f a y = f a x := by
      rw [finsum_mem_inter_support_eq (f a) N {x} ?_, finsum_mem_singleton]
      refine Set.ext fun y => ⟨fun hy => ⟨he ⟨hfZ a hy.2, hy.1⟩, hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
      rw [show y = x from hy.1]
      exact hx
    refine (ha ((finite_singleton x).subset he)).trans (congrArg _ (h0.trans ?_))
    refine (if_pos hxi).trans ?_
    rw [hp ha' hx.2.1 hxh, show B.chainWeight x.2 = B.chainWeight w₀ from hx.2.2]

end PassesAt

end NodalMap

end SkeinsOnBranes
