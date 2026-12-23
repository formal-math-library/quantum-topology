import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgeDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldContinuous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The singular field along a path over an edge

A path that runs once over an edge of a smooth triangulation passes the barycentre at one time.
Until then it fills the half of the edge at its start, and afterwards, up to the end, the singular
field of the triangulation points against it.

## Main results

* `Canon.exists_hasDerivAt_of_comp`: a parameter of a curve is differentiable with the curve.
* `Canon.SmoothTriangulation.exists_edge_weight`: the weight along a path over an edge.
* `Canon.SmoothTriangulation.exists_tailHalf`: the two halves of a path over an edge.
-/

noncomputable section

open Metric Set Filter Topology Asymptotics
open scoped Manifold

namespace Canon

/-- If a curve has a nonzero velocity and a reparametrisation of it is differentiable, then so is
the parameter. -/
theorem exists_hasDerivAt_of_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} {v w : E} {S : Set ℝ} {l : ℝ → ℝ} {t : ℝ} (hG : HasDerivWithinAt G v S (l t))
    (hl : ∀ᶠ s in 𝓝 t, l s ∈ S) (hc : ContinuousAt l t) (hGl : HasDerivAt (G ∘ l) w t)
    (hv : v ≠ 0) : ∃ c, HasDerivAt l c t ∧ w = c • v := by
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  have hlim : Tendsto l (𝓝 t) (𝓝[S] l t) := tendsto_nhdsWithin_iff.2 ⟨hc, hl⟩
  have h1 := ((L.hasFDerivAt.comp_hasDerivWithinAt (l t) hG).isLittleO).comp_tendsto hlim
  have h2 := (L.hasFDerivAt.comp_hasDerivAt t hGl).isLittleO
  simp only [Function.comp_def, hL, smul_eq_mul, mul_one] at h1 h2
  have hO : (fun s => l s - l t) =O[𝓝 t] fun s => s - t := by
    refine h1.right_isBigO_add.trans ?_
    simp only [sub_add_cancel]
    exact (L.hasFDerivAt.comp_hasDerivAt t hGl).isBigO_sub
  have hlc : HasDerivAt l (L w) t := by
    refine .of_isLittleO (((h2.sub (h1.trans_isBigO hO))).congr_left fun s => ?_)
    simp only [smul_eq_mul]
    ring
  refine ⟨L w, hlc, hGl.unique ?_⟩
  have hU : {s | l s ∈ S} ∈ 𝓝 t := hl
  exact (hG.scomp t hlc.hasDerivWithinAt fun s hs => hs).hasDerivAt hU

/-- A point of a closed edge is given by its weight at one of the ends. -/
theorem closedSimplex_pair_eq_lineMap {V : Type*} [Fintype V] [DecidableEq V] {i j : V}
    (hij : i ≠ j) {y : V → ℝ} (hy : y ∈ closedSimplex {i, j}) :
    y = AffineMap.lineMap (Pi.single i 1 : _ → ℝ) (Pi.single j 1 : _ → ℝ) (y j) := by
  have hsum : y i + y j = 1 := by
    rw [← hy.1.2, ← Finset.sum_subset (Finset.subset_univ {i, j}) fun v _ hv => hy.2 v hv,
      Finset.sum_pair hij]
  funext v
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne v i with rfl | hvi
  · simp [hij]; linarith
  rcases eq_or_ne v j with rfl | hvj
  · simp [hij.symm]
  · simp [hvi, hvj, hy.2 v (by simp [hvi, hvj])]

/-- The points with weight in `[0, 1]` at one end lie in the closed edge. -/
theorem lineMap_mem_closedSimplex_pair {V : Type*} [Fintype V] [DecidableEq V] (i j : V) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (Pi.single i 1 : _ → ℝ) (Pi.single j 1 : _ → ℝ) r ∈ closedSimplex {i, j} := by
  refine ⟨(convex_stdSimplex ℝ V).lineMap_mem (single_mem_stdSimplex ℝ i)
    (single_mem_stdSimplex ℝ j) hr, fun v hv => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  simp [AffineMap.lineMap_apply_module, hv.1, hv.2]

/-- The field of an edge is parallel to it and changes its sign at the middle. -/
theorem simplexField_lineMap {V : Type*} [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j)
    (r : ℝ) :
    simplexField (AffineMap.lineMap (Pi.single i 1 : _ → ℝ) (Pi.single j 1 : _ → ℝ) r) =
      (r * (1 - r) * (1 - 2 * r)) • ((Pi.single j 1 : V → ℝ) - Pi.single i 1) := by
  set y : V → ℝ := AffineMap.lineMap (Pi.single i 1 : _ → ℝ) (Pi.single j 1 : _ → ℝ) r
  have hy : ∀ v, y v = if v = i then 1 - r else if v = j then r else 0 := fun v => by
    simp only [y, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne v i with rfl | hvi
    · simp [hij]
    rcases eq_or_ne v j with rfl | hvj
    · simp [hij.symm]
    · simp [hvi, hvj]
  have hsq : ∑ v, y v ^ 2 = (1 - r) ^ 2 + r ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun v _ hv => ?_, Finset.sum_pair hij]
    · simp [hy, hij.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hy, hv.1, hv.2]
  funext v
  simp only [simplexField, hsq]
  simp only [hy, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rcases eq_or_ne v i with rfl | hvi
  · simp [hij]; ring
  rcases eq_or_ne v j with rfl | hvj
  · simp [hij.symm]; ring
  · simp [hvi, hvj]

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : SmoothTriangulation n M)

/-- Where a differentiable curve over an edge moves towards an end past the middle, the singular
field points against it. -/
theorem stiefelField_eq_neg_smul_of_edge {i j : Fin T.numVertices} (hij : i ≠ j)
    (hface : {i, j} ∈ T.complex.faces) {f : ℝ → M} (hf : Continuous f) {a b t : ℝ}
    (ht : t ∈ Ioo a b)
    (hmem : ∀ s ∈ Icc a b, (T.homeo.symm (f s)).1 ∈ closedSimplex {i, j})
    (hmono : MonotoneOn (fun s => (T.homeo.symm (f s)).1 j) (Icc a b))
    (h2 : 1 / 2 < (T.homeo.symm (f t)).1 j) (h1 : (T.homeo.symm (f t)).1 j < 1)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0)
    (hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) f t
      ((1 : ℝ →L[ℝ] ℝ).smulRight w : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n))) :
    ∃ κ : ℝ, 0 < κ ∧ (T.stiefelField (f t) : EuclideanSpace ℝ (Fin n)) = -(κ • w) := by
  classical
  set l : ℝ → ℝ := fun s => (T.homeo.symm (f s)).1 j
  have hlc : Continuous l := (continuous_apply j).comp
    (continuous_subtype_val.comp (T.homeo.symm.continuous.comp hf))
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  set P : ℝ → Fin T.numVertices → ℝ := ⇑(AffineMap.lineMap (k := ℝ)
    (Pi.single i 1 : Fin T.numVertices → ℝ) (Pi.single j 1 : Fin T.numVertices → ℝ))
  have hP : ∀ s ∈ Icc a b, (T.homeo.symm (f s)).1 = P (l s) := fun s hs =>
    closedSimplex_pair_eq_lineMap hij (hmem s hs)
  have hfP : ∀ s ∈ Icc a b, f s = T.extend (P (l s)) := fun s hs => by
    rw [← hP s hs, T.extend_apply, Homeomorph.apply_symm_apply]
  have hlI : ∀ s ∈ Icc a b, l s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    mem_Icc_of_mem_stdSimplex (hmem s hs).1 j
  have hPmem : P (l t) ∈ closedSimplex {i, j} := lineMap_mem_closedSimplex_pair i j (hlI t htI)
  set D := mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex {i, j}) (P (l t))
  set d : Fin T.numVertices → ℝ := Pi.single j 1 - Pi.single i 1
  have hD : HasFDerivWithinAt
      (fun y => extChartAt (𝓡 n) (T.extend (P (l t))) (T.extend y)) D
      (closedSimplex {i, j}) (P (l t)) := by
    have h := ((T.contMDiffOn _ hface _ hPmem).mdifferentiableWithinAt
      one_ne_zero).hasMFDerivWithinAt.2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h
    exact h
  have hd' : HasDerivAt (fun s => extChartAt (𝓡 n) (T.extend (P (l t))) (f s)) w t := by
    have h := hd.2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      modelWithCornersSelf_coe, range_id] at h
    rw [← hfP t htI]
    exact HasDerivAt.congr_deriv (HasFDerivAt.hasDerivAt (hasFDerivWithinAt_univ.1 h))
      (one_smul ℝ w)
  have hG : HasDerivWithinAt (fun r => extChartAt (𝓡 n) (T.extend (P (l t))) (T.extend (P r)))
      (D d) (Icc 0 1) (l t) :=
    hD.comp_hasDerivWithinAt (l t) AffineMap.hasDerivWithinAt_lineMap fun r hr =>
      lineMap_mem_closedSimplex_pair i j hr
  have hIcc : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hcomp : HasDerivAt ((fun r => extChartAt (𝓡 n) (T.extend (P (l t))) (T.extend (P r))) ∘ l)
      w t := hd'.congr_of_eventuallyEq (by
    filter_upwards [hIcc] with s hs
    simp only [Function.comp_apply, ← hfP s hs])
  have hDd : (D d : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h => by
    have h0 := T.injective_mfderivWithin _ hface _ hPmem d
      (by simp [d, Finset.sum_sub_distrib]) (fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [d, hv.1, hv.2]) h
    simpa [d, hij] using congrFun h0 j
  set v : EuclideanSpace ℝ (Fin n) := D d with hv
  obtain ⟨c, hlder, hwc⟩ : ∃ c : ℝ, HasDerivAt l c t ∧ w = c • v :=
    exists_hasDerivAt_of_comp hG (eventually_of_mem hIcc hlI) hlc.continuousAt hcomp hDd
  have hc : 0 < c := by
    refine lt_of_le_of_ne ?_ fun h => hw (by rw [hwc, ← h, zero_smul ℝ v])
    exact (hlder.hasDerivWithinAt (s := Icc a b)).nonneg_of_monotoneOn
      (accPt_iff_nhds.2 fun U hU => by
        obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hIcc)
        exact ⟨t + ε / 2, ⟨(hU (by simp [abs_of_pos hε, hε])).1,
          (hU (by simp [abs_of_pos hε, hε])).2⟩,
          by linarith⟩) hmono
  have hκ : 0 < l t * (1 - l t) * (2 * l t - 1) / c :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hc
  refine ⟨_, hκ, ?_⟩
  have hst : T.stiefelField (f t) = D (simplexField (P (l t))) := by
    rw [← T.homeo.apply_symm_apply (f t), T.stiefelField_homeo hface _ (hmem t htI), hP t htI]
  rw [hwc, smul_smul, div_mul_cancel₀ _ hc.ne', ← neg_smul, hst, simplexField_lineMap hij]
  exact (D.map_smul _ _).trans (congrArg (fun r : ℝ => r • v) (by ring))

variable [CWComplex (univ : Set M)]

omit [Nonempty M] in
/-- Along a path once over an edge, the weight at one of the ends increases from zero, and
the centre of the edge is passed at weight one half. -/
theorem exists_edge_weight (hT : T.IsBarycentricCellStructure) {e : Cell M 1} {f : ℝ → M}
    (hf : Continuous f) {a b : ℝ} (hab : a < b) (hfi : InjOn f (Ioo a b))
    (he : RelCWComplex.openCell (C := (univ : Set M)) 1 e = f '' Ioo a b) :
    ∃ i j, i ≠ j ∧ {i, j} ∈ T.complex.faces ∧
      (∀ t ∈ Icc a b, (T.homeo.symm (f t)).1 ∈ closedSimplex {i, j}) ∧
      StrictMonoOn (fun t => (T.homeo.symm (f t)).1 j) (Icc a b) ∧
      (T.homeo.symm (f a)).1 j = 0 ∧
      ∃ m ∈ Ioo a b, f m = cellCenter 1 e ∧ (T.homeo.symm (f m)).1 j = 1 / 2 := by
  classical
  obtain ⟨⟨cell, hcell⟩, hbary⟩ := hT
  obtain ⟨hcard, hopen⟩ := hcell ⟨1, e⟩
  obtain ⟨i₀, j₀, hij₀, hs⟩ := Finset.card_eq_two.1 hcard
  have hface₀ : {i₀, j₀} ∈ T.complex.faces := hs ▸ (cell ⟨1, e⟩).2
  replace hopen : T.openSimplexImage {i₀, j₀} = f '' Ioo a b := by rw [← hs, ← hopen, ← he]
  set W : M → Fin T.numVertices → ℝ := fun p => (T.homeo.symm p).1
  have hWc : Continuous W := continuous_subtype_val.comp T.homeo.symm.continuous
  have hWi : Function.Injective W := Subtype.val_injective.comp T.homeo.symm.injective
  have hWh : ∀ x, W (T.homeo x) = x.1 := fun x => congrArg Subtype.val (T.homeo.symm_apply_apply x)
  have hWo : ∀ t ∈ Ioo a b, W (f t) ∈ openSimplex {i₀, j₀} := fun t ht => by
    obtain ⟨x, hx, hxt⟩ := hopen.ge (mem_image_of_mem f ht)
    rw [← hxt, hWh]; exact hx
  have hfiW : InjOn (fun t => W (f t) j₀) (Ioo a b) := fun s hs t ht h => hfi hs ht (hWi (by
    rw [closedSimplex_pair_eq_lineMap hij₀ (hWo s hs).1,
      closedSimplex_pair_eq_lineMap hij₀ (hWo t ht).1]
    exact congrArg _ h))
  have hfWc : ∀ v, Continuous fun t => W (f t) v := fun v =>
    (continuous_apply v).comp (hWc.comp hf)
  obtain ⟨i, j, hij, hpair, hmono'⟩ : ∃ i j, i ≠ j ∧ ({i, j} : Finset _) = {i₀, j₀} ∧
      StrictMonoOn (fun t => W (f t) j) (Ioo a b) := by
    rcases (hfWc j₀).continuousOn.strictMonoOn_of_injOn_Ioo hab hfiW with h | h
    · exact ⟨i₀, j₀, hij₀, rfl, h⟩
    · refine ⟨j₀, i₀, hij₀.symm, Finset.pair_comm _ _, fun s hs t ht hst => ?_⟩
      have hsum : ∀ r ∈ Ioo a b, W (f r) i₀ = 1 - W (f r) j₀ := fun r hr => by
        have hy := (hWo r hr).1
        rw [eq_sub_iff_add_eq, ← hy.1.2,
          ← Finset.sum_subset (Finset.subset_univ {i₀, j₀}) fun v _ hv => hy.2 v hv,
          Finset.sum_pair hij₀]
      simp only [hsum s hs, hsum t ht]
      linarith [h hs ht hst]
  rw [← hpair] at hface₀ hopen hWo
  set l : ℝ → ℝ := fun t => W (f t) j with hl
  have hlc : Continuous l := hfWc j
  have hmem : ∀ t ∈ Icc a b, W (f t) ∈ closedSimplex {i, j} := fun t ht => by
    rw [← closure_Ioo hab.ne] at ht
    exact closure_minimal (fun s hs => (hWo s hs).1)
      ((isClosed_closedSimplex _).preimage (hWc.comp hf)) ht
  have hlI : ∀ t ∈ Icc a b, l t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    mem_Icc_of_mem_stdSimplex (hmem t ht).1 j
  have hle : ∀ x ∈ Icc a b, ∀ p ∈ Ioo a b, (x < p → l x ≤ l p) ∧ (p < x → l p ≤ l x) := by
    intro x hx p hp
    constructor <;> intro hxp
    · have : x ∈ closure (Ioo a p) := by rw [closure_Ioo hp.1.ne]; exact ⟨hx.1, hxp.le⟩
      exact closure_minimal (fun s hs => (hmono' ⟨hs.1, hs.2.trans hp.2⟩ hp hs.2).le)
        (isClosed_le hlc continuous_const) this
    · have : x ∈ closure (Ioo p b) := by rw [closure_Ioo hp.2.ne]; exact ⟨hxp.le, hx.2⟩
      exact closure_minimal (fun s hs => (hmono' hp ⟨hp.1.trans hs.1, hs.2⟩ hs.1).le)
        (isClosed_le continuous_const hlc) this
  have hmono : StrictMonoOn l (Icc a b) := fun x hx y hy hxy => by
    obtain ⟨p, hxp, hpy⟩ := exists_between hxy
    obtain ⟨q, hpq, hqy⟩ := exists_between hpy
    have hp : p ∈ Ioo a b := ⟨hx.1.trans_lt hxp, hpy.trans_le hy.2⟩
    have hq : q ∈ Ioo a b := ⟨hp.1.trans hpq, hqy.trans_le hy.2⟩
    linarith [(hle x hx p hp).1 hxp, hmono' hp hq hpq, (hle y hy q hq).2 hqy]
  have hsurj : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo a b, l t = r := fun r hr => by
    have hmemc := lineMap_mem_closedSimplex_pair i j (Ioo_subset_Icc_self hr)
    let x : geometricRealization T.complex := ⟨_, mem_iUnion₂.2 ⟨_, hface₀, hmemc⟩⟩
    obtain ⟨t, ht, htx⟩ : T.homeo x ∈ f '' Ioo a b := hopen ▸ mem_image_of_mem _
      (show x.1 ∈ openSimplex {i, j} from ⟨hmemc, by
        simp [x, AffineMap.lineMap_apply_module, hij, hij.symm, hr.1, hr.2]⟩)
    exact ⟨t, ht, by simp [hl, htx, hWh, x, AffineMap.lineMap_apply_module, hij.symm]⟩
  have haI := left_mem_Icc.2 hab.le
  have hla : l a = 0 := by
    refine ((hlI a haI).1.eq_or_lt).elim Eq.symm fun h => ?_
    obtain ⟨t, ht, htr⟩ := hsurj (l a / 2) ⟨by linarith, by linarith [(hlI a haI).2]⟩
    linarith [hmono haI (Ioo_subset_Icc_self ht) ht.1]
  obtain ⟨m, hm, hlm⟩ := hsurj (1 / 2) ⟨by norm_num, by norm_num⟩
  have hcentre : f m = cellCenter 1 e := by
    have hc : cellCenter 1 e ∈ f '' Ioo a b := he ▸ cellCenter_mem_openCell ⟨1, e⟩
    obtain ⟨t, ht, htc⟩ := hc
    obtain ⟨x, ⟨s, hs, hxs⟩, hx⟩ := hbary ⟨1, e⟩
    have hWs : W (f t) = simplexBarycentre s := by
      rw [htc, ← hxs, ← hWh x]
      exact congrArg W hx.symm
    have hsij : s = {i, j} := by
      ext v
      have h1 : W (f t) v ≠ 0 ↔ v ∈ ({i, j} : Finset _) := ⟨fun h => by_contra fun hv =>
        h ((hWo t ht).1.2 v hv), fun hv => ((hWo t ht).2 v hv).ne'⟩
      rw [← h1, hWs]
      refine ⟨fun hv => ?_, fun h => by_contra fun hv => h (if_neg hv)⟩
      rw [simplexBarycentre, if_pos hv]
      exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨v, hv⟩).ne')
    rw [← htc]
    refine congrArg f (hmono.injOn (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self ht) ?_)
    rw [hlm]
    show _ = W (f t) j
    rw [hWs, hsij]
    simp [simplexBarycentre, Finset.card_pair hij]
  exact ⟨i, j, hij, hface₀, hmem, hmono, hla, m, hm, hcentre, hlm⟩

/-- A path once over an edge fills the half at its start until the middle, and then the singular
field points against it. -/
theorem exists_tailHalf (hT : T.IsBarycentricCellStructure) {e : Cell M 1} {u : ℤˣ} {f : ℝ → M}
    (hf : Continuous f) {a b : ℝ} (hab : a < b) (hfi : InjOn f (Ioo a b))
    (he : RelCWComplex.openCell (C := (univ : Set M)) 1 e = f '' Ioo a b)
    (hfa : f a = cellMap 1 e (cubeEnd u)) :
    ∃ m ∈ Ioo a b, f m = cellCenter 1 e ∧ range (halfEdge e u) = f '' Icc a m ∧
      ∀ t ∈ Ioo m b, ∀ w : EuclideanSpace ℝ (Fin n), w ≠ 0 →
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) f t
          ((1 : ℝ →L[ℝ] ℝ).smulRight w : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) →
        ∃ κ : ℝ, 0 < κ ∧ (T.stiefelField (f t) : EuclideanSpace ℝ (Fin n)) = -(κ • w) := by
  classical
  obtain ⟨i, j, hij, hface, hmem, hmono, hla, m, hm, hcentre, hlm⟩ :=
    T.exists_edge_weight hT hf hab hfi he
  refine ⟨m, hm, hcentre, ?_, fun t ht w hw hd => ?_⟩
  · set W : M → Fin T.numVertices → ℝ := fun p => (T.homeo.symm p).1
    set l : ℝ → ℝ := fun t => W (f t) j with hl
    have hWc : Continuous W := continuous_subtype_val.comp T.homeo.symm.continuous
    have hWi : Function.Injective W := Subtype.val_injective.comp T.homeo.symm.injective
    change ∀ t ∈ Icc a b, W (f t) ∈ closedSimplex {i, j} at hmem
    change l m = 1 / 2 at hlm
    have haI := left_mem_Icc.2 hab.le
    have hlI : ∀ t ∈ Icc a b, l t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      mem_Icc_of_mem_stdSimplex (hmem t ht).1 j
    have heq : ∀ p : M, W p ∈ closedSimplex {i, j} → ∀ t ∈ Icc a b, W p j = l t → p = f t :=
      fun p hp t ht h => hWi (by
        rw [closedSimplex_pair_eq_lineMap hij hp, closedSimplex_pair_eq_lineMap hij (hmem t ht)]
        exact congrArg _ h)
    set g := (halfEdge e u).extend
    have hg : ∀ s : unitInterval, g s = halfEdge e u s := fun s => Path.extend_extends' _ s
    have hgopen : ∀ s : unitInterval, s ≠ 0 →
        halfEdge e u s ∈ RelCWComplex.openCell (C := (univ : Set M)) 1 e := fun s hs => by
      refine ⟨_, ?_, rfl⟩
      have hs0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]
      calc (1 - (s : ℝ)) * ‖(cubeEnd u : Fin 1 → ℝ)‖ ≤ (1 - s) * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (cubeEnd u).2)
              (sub_nonneg.2 s.2.2)
        _ < 1 := by linarith
    have hg0 : halfEdge e u 0 = f a := (halfEdge e u).source.trans hfa.symm
    have hgmem : ∀ s, ∃ t ∈ Icc a b, f t = halfEdge e u s := fun s => by
      rcases eq_or_ne s 0 with rfl | hs
      · exact ⟨a, haI, hg0.symm⟩
      · obtain ⟨t, ht, h⟩ := he ▸ hgopen s hs
        exact ⟨t, Ioo_subset_Icc_self ht, h⟩
    have hgW : Continuous fun s => W (g s) j :=
      (continuous_apply j).comp (hWc.comp (halfEdge e u).continuous_extend)
    have hg00 : W (g 0) j = 0 := by
      rw [show (0 : ℝ) = ((0 : unitInterval) : ℝ) from rfl, hg, hg0]; exact hla
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, ht, hts⟩ := hgmem s
      refine ⟨t, ⟨ht.1, le_of_not_gt fun hmt => ?_⟩, hts⟩
      have hts' : 1 / 2 < W (g s) j := by
        rw [hg, ← hts]; exact hlm ▸ hmono (Ioo_subset_Icc_self hm) ht hmt
      obtain ⟨r, hr, hr2⟩ := intermediate_value_Ioo s.2.1 hgW.continuousOn
        (show (1 / 2 : ℝ) ∈ Ioo (W (g 0) j) (W (g s) j) from ⟨by rw [hg00]; norm_num, hts'⟩)
      let r' : unitInterval := ⟨r, hr.1.le, hr.2.le.trans s.2.2⟩
      obtain ⟨t', ht', htr⟩ := hgmem r'
      have hr' : halfEdge e u r' = cellCenter 1 e := by
        rw [← htr, ← hcentre]
        refine congrArg f (hmono.injOn ht' (Ioo_subset_Icc_self hm) ?_)
        rw [hlm, hl]
        show W (f t') j = 1 / 2
        rw [htr, ← hg r']; exact hr2
      have hinj := (RelCWComplex.map (C := (univ : Set M)) 1 e).injOn
      have h0 : (1 - r) • (cubeEnd u : Fin 1 → ℝ) = 0 := by
        refine hinj ?_ ?_ hr'
        all_goals rw [RelCWComplex.source_eq]
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
          calc |1 - r| * ‖(cubeEnd u : Fin 1 → ℝ)‖ ≤ |1 - r| * 1 :=
                mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (cubeEnd u).2) (abs_nonneg _)
            _ < 1 := by rw [mul_one, abs_lt]; constructor <;> linarith [hr.1, hr.2, s.2.2]
        · exact mem_ball_self one_pos
      have := congrFun h0 0
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [cubeEnd] at this <;>
        linarith [hr.2, s.2.2]
    · rintro _ ⟨t, ht, rfl⟩
      have htI : t ∈ Icc a b := ⟨ht.1, ht.2.trans hm.2.le⟩
      have hlt : l t ∈ Icc (W (g 0) j) (W (g 1) j) := by
        rw [hg00, show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl, hg, (halfEdge e u).target,
          ← hcentre]
        exact ⟨(hlI t htI).1, hmono.monotoneOn htI (Ioo_subset_Icc_self hm) ht.2⟩
      obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc zero_le_one hgW.continuousOn hlt
      obtain ⟨t', ht', htr⟩ := hgmem ⟨r, hr⟩
      exact ⟨⟨r, hr⟩, heq _ (htr ▸ hmem t' ht') t htI (by rw [← hg ⟨r, hr⟩]; exact hrt)⟩
  · have htI : t ∈ Ioo a b := ⟨hm.1.trans ht.1, ht.2⟩
    refine T.stiefelField_eq_neg_smul_of_edge hij hface hf htI hmem hmono.monotoneOn ?_ ?_ hw hd
    · exact hlm ▸ hmono (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self htI) ht.1
    · exact (hmono (Ioo_subset_Icc_self htI) (right_mem_Icc.2 hab.le) ht.2).trans_le
        (mem_Icc_of_mem_stdSimplex (hmem b (right_mem_Icc.2 hab.le)).1 j).2

end SmoothTriangulation

end Canon

end
