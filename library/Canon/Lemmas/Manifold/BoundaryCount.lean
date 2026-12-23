/-
The boundary of a map and intersection numbers in a product with the line.
-/
import Canon.Lemmas.DiscEmbedding.GeneralData.Persistence
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.BoundaryMeetings
import Canon.Lemmas.Manifold.IntersectionTwoMaps

/-!
# Common points with the boundary of a map

Let `f : A → N` meet the boundary of a proper map `g : S → N` transversely, where `A` has one
dimension more than the complement of `S`.  Let `ρ` be a function on `A`, nonnegative on a compact
set and positive where `f` meets the boundary of `g`.  The common points with this boundary are then
counted by the points of `A` on `g` where `ρ` vanishes: both are intersection numbers in `N × ℝ`.

## Main results

* `Manifold.finite_boundary_of_bijective`: there are finitely many common points with the boundary.
* `Manifold.eventually_finsum_boundary_eq`: they are the points of `(f, c * ρ)` on `(g, r)`, where
  `r` is a function which vanishes on the boundary and `c > 0` is small.
* `Manifold.finsum_intersectionSign_smul_eq_boundary`: the two counts are equal.
-/

open Module Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The common points of a map on a compact set with a proper map form a compact set. -/
theorem isCompact_setOf_eq_of_isProperMap {A S N : Type*} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace S] [TopologicalSpace N] [T2Space N] {f : A → N} (hf : Continuous f)
    {g : S → N} (hg : IsProperMap g) {Z : Set A} (hZ : IsCompact Z) :
    IsCompact {q : A × S | q.1 ∈ Z ∧ f q.1 = g q.2} :=
  (hZ.prod (hg.isCompact_preimage (hZ.image hf))).of_isClosed_subset
    ((hZ.isClosed.preimage continuous_fst).inter (isClosed_eq (hf.comp continuous_fst)
      (hg.continuous.comp continuous_snd))) fun q hq => ⟨hq.1, q.1, hq.1, hq.2⟩

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {f : A → N} {ρ : A → ℝ} {g : S → N} {r : S → ℝ}

/-- The differential of a function which is the first coordinate of the chart near the point. -/
theorem hasMFDerivAt_of_eventuallyEq_coordinate {b : S}
    (hr : r =ᶠ[𝓝 b] fun p => extChartAt (𝓡∂ n) b p 0) :
    HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, ℝ) r b
      (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine HasMFDerivAt.congr_of_eventuallyEq ⟨L.continuous.continuousAt.comp
    (continuousAt_extChartAt b), ?_⟩ hr
  refine HasFDerivWithinAt.congr_of_eventuallyEq L.hasFDerivAt.hasFDerivWithinAt ?_
    (congrArg L ((extChartAt (𝓡∂ n) b).right_inv (mem_extChartAt_target b)))
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) b] with u hu
  exact congrArg L ((extChartAt (𝓡∂ n) b).right_inv hu)

/-- The sum of the differentials of two maps to a product. -/
theorem sumDeriv_prodMk {a : A} {b : S} (hf : MDifferentiableAt IA IN f a)
    (hρ : MDifferentiableAt IA 𝓘(ℝ, ℝ) ρ a) (hg : MDifferentiableAt (𝓡∂ n) IN g b)
    (hr : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) r b) (w : EA × EuclideanSpace ℝ (Fin n)) :
    sumDeriv IA (𝓡∂ n) (IN.prod 𝓘(ℝ, ℝ)) (fun x => (f x, ρ x)) (fun y => (g y, r y)) a b w =
      (sumDeriv IA (𝓡∂ n) IN f g a b w, sumDeriv IA (𝓡∂ n) 𝓘(ℝ, ℝ) ρ r a b w) := by
  have h1 : (show EN × ℝ from mfderiv IA (IN.prod 𝓘(ℝ, ℝ)) (fun x => (f x, ρ x)) a w.1) =
      ((show EN from mfderiv IA IN f a w.1), (show ℝ from mfderiv IA 𝓘(ℝ, ℝ) ρ a w.1)) :=
    DFunLike.congr_fun (hf.hasMFDerivAt.prodMk hρ.hasMFDerivAt).mfderiv w.1
  have h2 : (show EN × ℝ from mfderiv (𝓡∂ n) (IN.prod 𝓘(ℝ, ℝ)) (fun x => (g x, r x)) b w.2) =
      ((show EN from mfderiv (𝓡∂ n) IN g b w.2), (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r b w.2)) :=
    DFunLike.congr_fun (hg.hasMFDerivAt.prodMk hr.hasMFDerivAt).mfderiv w.2
  exact congrArg₂ (· + ·) h1 h2

/-- The sum of the differentials at a common point with the boundary. -/
theorem sumDeriv_prodMk_coordinate {a : A} {b : S} (hf : MDifferentiableAt IA IN f a)
    (hg : MDifferentiableAt (𝓡∂ n) IN g b) (hr : r =ᶠ[𝓝 b] fun p => extChartAt (𝓡∂ n) b p 0)
    (w : EA × EuclideanSpace ℝ (Fin n)) :
    sumDeriv IA (𝓡∂ n) (IN.prod 𝓘(ℝ, ℝ)) (fun x => (f x, (0 : ℝ))) (fun y => (g y, r y)) a b w =
      (sumDeriv IA (𝓡∂ n) IN f g a b w, w.2 0) := by
  have h := hasMFDerivAt_of_eventuallyEq_coordinate hr
  rw [sumDeriv_prodMk hf mdifferentiableAt_const hg h.mdifferentiableAt]
  refine Prod.ext rfl ?_
  have h1 : (show ℝ from mfderiv IA 𝓘(ℝ, ℝ) (fun _ : A => (0 : ℝ)) a w.1) = 0 :=
    DFunLike.congr_fun mfderiv_const w.1
  have h2 : (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r b w.2) = w.2 0 := DFunLike.congr_fun h.mfderiv w.2
  exact (congrArg₂ (· + ·) h1 h2).trans (zero_add _)

variable [FiniteDimensional ℝ EA] [IA.Boundaryless] [T2Space A] [IsManifold (𝓡∂ n) ∞ S]
  [FiniteDimensional ℝ EN] [T2Space N]

/-- There are finitely many common points with the boundary. -/
theorem finite_boundary_of_bijective (hf : ContMDiff IA IN ∞ f) (hρ : ContMDiff IA 𝓘(ℝ, ℝ) ∞ ρ)
    (hg : ContMDiff (𝓡∂ n) IN ∞ g) (hgp : IsProperMap g) (hA : IsCompact {a | 0 ≤ ρ a})
    (h0 : ∀ a, ρ a = 0 → ∀ b ∈ (𝓡∂ n).boundary S, f a ≠ g b)
    (hT : ∀ a, 0 ≤ ρ a → ∀ b ∈ (𝓡∂ n).boundary S, f a = g b →
      Bijective fun w => (sumDeriv IA (𝓡∂ n) IN f g a b w, w.2 0)) :
    {q : A × S | 0 ≤ ρ q.1 ∧ q.2 ∈ (𝓡∂ n).boundary S ∧ f q.1 = g q.2}.Finite := by
  set Q := {q : A × S | 0 ≤ ρ q.1 ∧ q.2 ∈ (𝓡∂ n).boundary S ∧ f q.1 = g q.2} with hQ
  have hQc : IsCompact Q := by
    convert (isCompact_setOf_eq_of_isProperMap hf.continuous hgp hA).inter_right
      (((𝓡∂ n).isClosed_boundary (M := S) (n := ∞) (by simp)).preimage continuous_snd) using 1
    ext q
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  have hiso : ∀ q ∈ Q, ∃ W ∈ 𝓝 q, ∀ x ∈ W, x ∈ Q → x = q := fun q hq => by
    have hb (x : S) (hx : x ∈ (chartAt (EuclideanHalfSpace n) q.2).source) :=
      HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hx
    have hq0 := (hb q.2 (mem_chart_source _ _)).1 hq.2.1
    obtain ⟨ξ, -, hξ⟩ := exists_tendsto_eventually_boundary_iff (hf.of_le (by simp))
      (hρ.of_le (by simp)) (hg.of_le (by simp)) hq0 hq.2.2
      (hq.1.lt_of_ne fun h => h0 q.1 h.symm q.2 hq.2.1 hq.2.2) (hT q.1 hq.1 q.2 hq.2.1 hq.2.2)
    have h := hξ.curry.self_of_nhdsWithin self_mem_Ici
    refine ⟨_, inter_mem h (continuous_snd.continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds (EuclideanHalfSpace n) q.2)), fun x hx hxQ => ?_⟩
    have h1 := hx.1.1 ⟨hxQ.2.2, by rw [zero_mul]; exact (hb x.2 hx.2).1 hxQ.2.1⟩
    have h2 := h.self_of_nhds.1 ⟨hq.2.2, by rw [zero_mul]; exact hq0⟩
    exact h1.trans h2.symm
  choose! W hW hWq using hiso
  obtain ⟨t, htQ, ht⟩ := hQc.elim_nhds_subcover W hW
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (ht hx)
  rw [hWq q (htQ q hq) x hxq hx]
  exact hq

variable [IsManifold IA ∞ A] [IsManifold IN ∞ N] {M : Type*} [AddCommGroup M] {κ : S → M}

omit [T2Space A] [T2Space N] in
/-- Near a common point with the boundary, the maps `(f, c * ρ)` and `(g, r)` have one common point
for each small `c > 0`, and it has the same sign. -/
theorem exists_isOpen_eventually_boundary (oA : Orientation IA A) (oS : Orientation (𝓡∂ n) S)
    (oN : Orientation (IN.prod 𝓘(ℝ, ℝ)) (N × ℝ)) (hdim : finrank ℝ EA + n = finrank ℝ EN + 1)
    (hf : ContMDiff IA IN ∞ f) (hρ : ContMDiff IA 𝓘(ℝ, ℝ) ∞ ρ) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hr : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r) (hκ : IsLocallyConstant κ) {q : A × S}
    (hρq : 0 < ρ q.1) (hqb : q.2 ∈ (𝓡∂ n).boundary S) (hq : f q.1 = g q.2)
    (hrq : r =ᶠ[𝓝 q.2] fun p => extChartAt (𝓡∂ n) q.2 p 0)
    (hT : Bijective fun w => (sumDeriv IA (𝓡∂ n) IN f g q.1 q.2 w, w.2 0)) {U : Set (A × S)}
    (hU : U ∈ 𝓝 q) :
    ∃ W : Set (A × S), IsOpen W ∧ q ∈ W ∧ W ⊆ U ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ x ∈ W,
      (f x.1, c * ρ x.1) = (g x.2, r x.2) ∧
      (∀ y ∈ W, (f y.1, c * ρ y.1) = (g y.2, r y.2) → y = x) ∧
      Surjective (sumDeriv IA (𝓡∂ n) (IN.prod 𝓘(ℝ, ℝ)) (fun a => (f a, c * ρ a))
        (fun p => (g p, r p)) x.1 x.2) ∧
      intersectionSign oA oS oN (fun a => (f a, c * ρ a)) (fun p => (g p, r p)) x.1 x.2 • κ x.2 =
        intersectionSign oA oS oN (fun a => (f a, (0 : ℝ))) (fun p => (g p, r p)) q.1 q.2 •
          κ q.2 := by
  have hq0 := (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
    (mem_chart_source (EuclideanHalfSpace n) q.2)).1 hqb
  obtain ⟨ξ, hξt, hξ⟩ := exists_tendsto_eventually_boundary_iff (hf.of_le (by simp))
    (hρ.of_le (by simp)) (hg.of_le (by simp)) hq0 hq hρq hT
  have hsd := sumDeriv_prodMk_coordinate (hf.mdifferentiableAt (by simp) (x := q.1))
    (hg.mdifferentiableAt (by simp) (x := q.2)) hrq
  have hsign := DiscEmbedding.eventually_intersectionSign_eq (P := ℝ) oA oS oN
    (F := fun z : A × ℝ => (f z.1, z.2 * ρ z.1)) (G := fun z : S × ℝ => (g z.1, r z.1))
    (((hf.comp contMDiff_fst).prodMk (contMDiff_snd.mul (hρ.comp contMDiff_fst))).of_le (by simp))
    (((hg.comp contMDiff_fst).prodMk (hr.comp contMDiff_fst)).of_le (by simp))
    (by rw [finrank_euclideanSpace_fin, hdim, finrank_prod, finrank_self]) (a := q.1) (b := q.2)
    (w₀ := 0) (by simp only [zero_mul]; exact Prod.ext hq (hrq.self_of_nhds.trans hq0).symm)
    (by
      simp only [zero_mul]
      intro y
      obtain ⟨w, hw⟩ := hT.2 y
      exact ⟨w, (hsd w).trans hw⟩)
  simp only [zero_mul] at hsign
  have hswap : Tendsto (fun z : ℝ × A × S => (z.2, z.1)) (𝓝[≥] 0 ×ˢ 𝓝 q) (𝓝 (q, (0 : ℝ))) :=
    (tendsto_snd (g := 𝓝 q)).prodMk_nhds (tendsto_fst.mono_right nhdsWithin_le_nhds)
  have hκq : ∀ᶠ x in 𝓝 q, κ x.2 = κ q.2 :=
    continuous_snd.continuousAt.eventually (hκ.eventually_eq q.2)
  have hrq' : ∀ᶠ x : A × S in 𝓝 q, r x.2 = extChartAt (𝓡∂ n) q.2 x.2 0 :=
    continuous_snd.continuousAt.eventually hrq
  have hnear : ∀ᶠ z : ℝ × A × S in 𝓝[≥] 0 ×ˢ 𝓝 q,
      (κ z.2.2 = κ q.2 ∧ r z.2.2 = extChartAt (𝓡∂ n) q.2 z.2.2 0) ∧ z.2 ∈ U :=
    tendsto_snd.eventually ((hκq.and hrq').and hU)
  have hall := (hξ.and (hswap.eventually hsign)).and hnear
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hall
  obtain ⟨W, hWs, hWo, hqW⟩ := mem_nhds_iff.1 hpb
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
  refine ⟨W, hWo, hqW, fun x hx =>
    (hp (hpa.self_of_nhdsWithin self_mem_Ici) (hWs hx)).2.2, ?_⟩
  filter_upwards [hle hpa, (hξt.mono_left hle).eventually (hWo.mem_nhds hqW)] with c hc hξc
  have hiff (y : A × S) (hy : y ∈ W) : (f y.1, c * ρ y.1) = (g y.2, r y.2) ↔ y = ξ c := by
    obtain ⟨⟨h1, -⟩, ⟨-, h2⟩, -⟩ := hp hc (hWs hy)
    rw [← h1, Prod.mk.injEq, h2, eq_comm (a := c * ρ y.1)]
  have hx := (hiff _ hξc).2 rfl
  obtain ⟨⟨-, h1⟩, ⟨h2, -⟩, -⟩ := hp hc (hWs hξc)
  exact ⟨ξ c, hξc, hx, fun y hy => (hiff y hy).1, (h1 hx).1, congrArg₂ (· • ·) (h1 hx).2 h2⟩

variable [T2Space S]

/-- **Common points with the boundary as an intersection number**: for small `c > 0`, the maps
`(f, c * ρ)` and `(g, r)` are transverse, and their intersection number counts the common points of
`f` with the boundary of `g`. -/
theorem eventually_finsum_boundary_eq (oA : Orientation IA A) (oS : Orientation (𝓡∂ n) S)
    (oN : Orientation (IN.prod 𝓘(ℝ, ℝ)) (N × ℝ)) (hdim : finrank ℝ EA + n = finrank ℝ EN + 1)
    (hf : ContMDiff IA IN ∞ f) (hρ : ContMDiff IA 𝓘(ℝ, ℝ) ∞ ρ) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hgp : IsProperMap g) (hA : IsCompact {a | 0 ≤ ρ a})
    (h0 : ∀ a, ρ a = 0 → ∀ b ∈ (𝓡∂ n).boundary S, f a ≠ g b)
    (hT : ∀ a, 0 ≤ ρ a → ∀ b ∈ (𝓡∂ n).boundary S, f a = g b →
      Bijective fun w => (sumDeriv IA (𝓡∂ n) IN f g a b w, w.2 0))
    (hr : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r) (hr0 : ∀ p, 0 ≤ r p)
    (hrb : ∀ p, r p = 0 → p ∈ (𝓡∂ n).boundary S)
    (hrc : ∀ a, 0 ≤ ρ a → ∀ b ∈ (𝓡∂ n).boundary S, f a = g b →
      r =ᶠ[𝓝 b] fun p => extChartAt (𝓡∂ n) b p 0) (hκ : IsLocallyConstant κ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      Transverse IA (𝓡∂ n) (IN.prod 𝓘(ℝ, ℝ)) (fun a => (f a, c * ρ a)) (fun p => (g p, r p)) ∧
      ∑ᶠ q : A × S, intersectionSign oA oS oN (fun a => (f a, c * ρ a)) (fun p => (g p, r p))
          q.1 q.2 • κ q.2 =
        ∑ᶠ q ∈ {q : A × S | 0 ≤ ρ q.1 ∧ q.2 ∈ (𝓡∂ n).boundary S ∧ f q.1 = g q.2},
          intersectionSign oA oS oN (fun a => (f a, (0 : ℝ))) (fun p => (g p, r p)) q.1 q.2 •
            κ q.2 := by
  have hQf := finite_boundary_of_bijective hf hρ hg hgp hA h0 hT
  set Q := {q : A × S | 0 ≤ ρ q.1 ∧ q.2 ∈ (𝓡∂ n).boundary S ∧ f q.1 = g q.2} with hQ
  obtain ⟨V, hV, hVd⟩ := hQf.t2_separation
  have hloc : ∀ q ∈ Q, _ := fun q hq => exists_isOpen_eventually_boundary oA oS oN hdim hf hρ hg hr
    hκ (hq.1.lt_of_ne fun h => h0 q.1 h.symm q.2 hq.2.1 hq.2.2) hq.2.1 hq.2.2
    (hrc q.1 hq.1 q.2 hq.2.1 hq.2.2) (hT q.1 hq.1 q.2 hq.2.1 hq.2.2)
    ((hV q).2.mem_nhds (hV q).1)
  choose! W hWo hqW hWs hW using hloc
  -- no common point elsewhere
  have hK : IsCompact ({q : A × S | 0 ≤ ρ q.1 ∧ f q.1 = g q.2} \ ⋃ q ∈ Q, W q) :=
    (isCompact_setOf_eq_of_isProperMap hf.continuous hgp hA).diff (isOpen_biUnion hWo)
  have hne : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ {q : A × S | 0 ≤ ρ q.1 ∧ f q.1 = g q.2} \ ⋃ q ∈ Q, W q,
      c * ρ x.1 ≠ r x.2 := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (isOpen_ne_fun (continuous_fst.mul (hρ.continuous.comp (continuous_fst.comp
      continuous_snd))) (hr.continuous.comp (continuous_snd.comp continuous_snd))).mem_nhds
        fun h => hx.2 ?_
    have hxQ : x ∈ Q := ⟨hx.1.1, hrb x.2 (h.symm.trans (zero_mul _)), hx.1.2⟩
    exact mem_biUnion hxQ (hqW x hxQ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne, (hQf.eventually_all).2 hW]
    with c hc hc1 hc2
  choose! ξ hξW hξc hξu hξs hξi using hc2
  have hbij : BijOn ξ Q {x : A × S | (f x.1, c * ρ x.1) = (g x.2, r x.2)} := by
    refine ⟨fun q hq => hξc q hq, fun q hq q' hq' h => ?_, fun y hy => ?_⟩
    · by_contra hne'
      exact Set.disjoint_left.1 (hVd hq hq' hne') (hWs q hq (hξW q hq))
        (h ▸ hWs q' hq' (hξW q' hq'))
    · by_cases h : y ∈ ⋃ q ∈ Q, W q
      · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 h
        exact ⟨q, hq, (hξu q hq y hyq hy).symm⟩
      · have h1 : c * ρ y.1 = r y.2 := congrArg Prod.snd hy
        exact absurd h1 (hc1 y ⟨⟨nonneg_of_mul_nonneg_right (h1 ▸ hr0 y.2) hc,
          congrArg Prod.fst hy⟩, h⟩)
  refine ⟨fun a b he => ?_, ?_⟩
  · obtain ⟨q, hq, h⟩ := hbij.surjOn (show (a, b) ∈ _ from he)
    have := hξs q hq
    rwa [h] at this
  · refine ((finsum_mem_univ _).symm.trans (finsum_mem_inter_support_eq' _ _ _ fun x hx =>
      ⟨fun _ => ?_, fun _ => trivial⟩)).trans (finsum_mem_eq_of_bijOn ξ hbij fun q hq =>
        (hξi q hq).symm).symm
    by_contra h
    exact hx (by simp only [intersectionSign_of_ne (f := fun a => (f a, c * ρ a))
      (g := fun p => (g p, r p)) h, zero_smul])

/-- **The points on a map and on its boundary**: if `f` is transverse to the boundary of a proper
map `g`, then the common points with it are counted by the points of `f` on `g` where `ρ` vanishes.
The signs are taken in the product with the line, and the function `r` is a coordinate near the
common points with the boundary. -/
theorem finsum_intersectionSign_smul_eq_boundary [IN.Boundaryless] (oA : Orientation IA A)
    (oS : Orientation (𝓡∂ n) S)
    (oN : Orientation (IN.prod 𝓘(ℝ, ℝ)) (N × ℝ)) (hdim : finrank ℝ EA + n = finrank ℝ EN + 1)
    (hf : ContMDiff IA IN ∞ f) (hρ : ContMDiff IA 𝓘(ℝ, ℝ) ∞ ρ) (hg : ContMDiff (𝓡∂ n) IN ∞ g)
    (hgp : IsProperMap g) (hA : IsCompact {a | 0 ≤ ρ a})
    (h0 : ∀ a, ρ a = 0 → ∀ b ∈ (𝓡∂ n).boundary S, f a ≠ g b)
    (hT : ∀ a, 0 ≤ ρ a → ∀ b ∈ (𝓡∂ n).boundary S, f a = g b →
      Bijective fun w => (sumDeriv IA (𝓡∂ n) IN f g a b w, w.2 0))
    (hr : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r) (hr0 : ∀ p, 0 ≤ r p)
    (hrb : ∀ p, r p = 0 → p ∈ (𝓡∂ n).boundary S)
    (hrc : ∀ a, 0 ≤ ρ a → ∀ b ∈ (𝓡∂ n).boundary S, f a = g b →
      r =ᶠ[𝓝 b] fun p => extChartAt (𝓡∂ n) b p 0) (hκ : IsLocallyConstant κ)
    (h2 : Transverse IA (𝓡∂ n) (IN.prod 𝓘(ℝ, ℝ)) (fun a => (f a, ρ a)) fun p => (g p, (0 : ℝ))) :
    ∑ᶠ q : A × S, intersectionSign oA oS oN (fun a => (f a, ρ a)) (fun p => (g p, (0 : ℝ)))
        q.1 q.2 • κ q.2 =
      ∑ᶠ q ∈ {q : A × S | 0 ≤ ρ q.1 ∧ q.2 ∈ (𝓡∂ n).boundary S ∧ f q.1 = g q.2},
        intersectionSign oA oS oN (fun a => (f a, (0 : ℝ))) (fun p => (g p, r p)) q.1 q.2 •
          κ q.2 := by
  obtain ⟨c, hc, htr, hsum⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))
    (s := Ioi 0)).and (eventually_finsum_boundary_eq oA oS oN hdim hf hρ hg hgp hA h0 hT hr
      hr0 hrb hrc hκ)).exists
  replace hc : 0 < c := hc
  rw [← hsum]
  let Λ : ℝ → ℝ := fun t => 1 - t + t * c
  have hΛ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < Λ t := by
    obtain ⟨h1, h2⟩ := ht
    rcases h2.lt_or_eq with h | rfl
    · exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
    · simp only [Λ]; linarith
  have hΛs : ContMDiff (𝓘(ℝ, ℝ).prod IA) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × A => Λ z.1 :=
    (show ContDiff ℝ ∞ Λ by fun_prop).contMDiff.comp contMDiff_fst
  let F : ℝ × A → N × ℝ := fun z => (f z.2, Λ z.1 * ρ z.2)
  let G : ℝ × S → N × ℝ := fun z => (g z.2, z.1 * r z.2)
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod IA) (IN.prod 𝓘(ℝ, ℝ)) ∞ F :=
    (hf.comp contMDiff_snd).prodMk (hΛs.mul (hρ.comp contMDiff_snd))
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (IN.prod 𝓘(ℝ, ℝ)) ∞ G :=
    (hg.comp contMDiff_snd).prodMk (contMDiff_fst.mul (hr.comp contMDiff_snd))
  have e0 : (fun a => F (0, a)) = fun a => (f a, ρ a) := funext fun a => by simp [F, Λ]
  have e1 : (fun a => F (1, a)) = fun a => (f a, c * ρ a) := funext fun a => by simp [F, Λ]
  have e2 : (fun b => G (0, b)) = fun b => (g b, (0 : ℝ)) := funext fun a => by simp [G]
  have e3 : (fun b => G (1, b)) = fun b => (g b, r b) := funext fun a => by simp [G]
  -- the common points at all times
  let Z : Set (ℝ × A × S) := Icc (0 : ℝ) 1 ×ˢ {q : A × S | 0 ≤ ρ q.1 ∧ f q.1 = g q.2} ∩
    {z | Λ z.1 * ρ z.2.1 = z.1 * r z.2.2}
  have hZ : IsCompact Z := (isCompact_Icc.prod
    (isCompact_setOf_eq_of_isProperMap hf.continuous hgp hA)).inter_right
      (isClosed_eq (((show Continuous Λ by fun_prop).comp continuous_fst).mul
        (hρ.continuous.comp (continuous_fst.comp continuous_snd)))
        (continuous_fst.mul (hr.continuous.comp (continuous_snd.comp continuous_snd))))
  have key := finsum_intersectionSign_smul_eq_of_homotopies (K := Prod.snd '' Z) oA oS oN
    (by rw [hdim, finrank_prod, finrank_self]) hF hG hκ (hZ.image continuous_snd) ?_ ?_
    (by rw [e0, e2]; exact h2) (by rw [e1, e3]; exact htr)
  · rwa [e0, e1, e2, e3] at key
  · rintro q ⟨⟨t, q⟩, ⟨⟨ht, hq0, hq⟩, hz⟩, rfl⟩
    by_contra hb
    have hb' : q.2 ∈ (𝓡∂ n).boundary S := ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint q.2).2 hb
    have h1 : r q.2 = 0 := (hrc q.1 hq0 q.2 hb' hq).self_of_nhds.trans
      ((HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
        (mem_chart_source (EuclideanHalfSpace n) q.2)).1 hb')
    have h3 : Λ t * ρ q.1 = 0 := hz.trans (by simp only [h1, mul_zero])
    exact h0 q.1 ((mul_eq_zero.1 h3).resolve_left (hΛ t ht).ne') q.2 hb' hq
  · intro t ht a b h
    have h1 : Λ t * ρ a = t * r b := congrArg Prod.snd h
    exact ⟨(t, a, b), ⟨⟨ht, nonneg_of_mul_nonneg_right (h1 ▸ mul_nonneg ht.1 (hr0 b)) (hΛ t ht),
      congrArg Prod.fst h⟩, h1⟩, rfl⟩

end Manifold
