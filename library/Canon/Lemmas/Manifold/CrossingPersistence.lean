/-
Persistence of transverse crossings of two converging maps.
-/
import Canon.Lemmas.Manifold.C1Limit
import Canon.Lemmas.Manifold.IntersectionStability
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Persistence of transverse crossings

Let `h a` tend to `u` at an interior point `a₀` and `g a` tend to `v` at an interior point `b₀`
with their tangent maps, and let `u` and `v` cross transversely at `(a₀, b₀)`, in complementary
dimensions.  Then for late `a` the maps `h a` and `g a` have exactly one crossing near `(a₀, b₀)`,
and its sign is that of the crossing of `u` and `v`.

## Main results

* `Manifold.TendstoC1At.eventually_intersectionSign_eq`: the sign of nearby crossings.
* `Manifold.TendstoC1At.exists_nhds_eventually_existsUnique`: the crossing persists uniquely.
-/

open scoped Manifold Topology ContDiff
open Module Set Filter Function Bundle Metric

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
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {Λ : Type*} {l : Filter Λ} {h : Λ → A → N} {g : Λ → B → N} {u : A → N} {v : B → N}
  {a₀ : A} {b₀ : B}

omit [FiniteDimensional ℝ EN] in
/-- The differential of an extended chart is the change of coordinates. -/
private theorem mfderiv_extChartAt_eq_tangentCoordChange {y₀ y : N} (hy : y ∈ (chartAt HN y₀).source) :
    (show EN →L[ℝ] EN from mfderiv IN 𝓘(ℝ, EN) (extChartAt IN y₀) y) =
      tangentCoordChange IN y y₀ y :=
  (TangentBundle.continuousLinearMapAt_trivializationAt hy).symm.trans
    (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy)

omit [FiniteDimensional ℝ EA] in
/-- The differential of an inverse extended chart is the change of coordinates. -/
private theorem mfderivWithin_extChartAt_symm_eq_tangentCoordChange {q₀ : A} {z : EA}
    (hz : z ∈ (extChartAt IA q₀).target) :
    (show EA →L[ℝ] EA from mfderivWithin 𝓘(ℝ, EA) IA (extChartAt IA q₀).symm (range IA) z) =
      tangentCoordChange IA q₀ ((extChartAt IA q₀).symm z) ((extChartAt IA q₀).symm z) := by
  have hq : (extChartAt IA q₀).symm z ∈ (chartAt HA q₀).source := by
    rw [← extChartAt_source IA]; exact (extChartAt IA q₀).map_target hz
  have e := TangentBundle.symmL_trivializationAt (I := IA) hq
  rw [(extChartAt IA q₀).right_inv hz] at e
  exact e.symm.trans (TangentBundle.symmL_trivializationAt_eq_core hq)

open scoped Classical in
/-- A crossing near `(a₀, b₀)` of maps with chart derivatives near those of `u` and `v` has the
sign of the crossing `(a₀, b₀)`. -/
theorem TendstoC1At.eventually_intersectionSign_eq (Hh : TendstoC1At IA IN l h u a₀)
    (Hg : TendstoC1At IB IN l g v b₀) (h₀ : u a₀ = v b₀)
    (hb₀ : Bijective (sumDeriv IA IB IN u v a₀ b₀)) (oA : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) :
    ∀ᶠ p : Λ × EA × EB in l ×ˢ (𝓝[range IA] (extChartAt IA a₀ a₀) ×ˢ
        𝓝[range IB] (extChartAt IB b₀ b₀)),
      h p.1 ((extChartAt IA a₀).symm p.2.1) = g p.1 ((extChartAt IB b₀).symm p.2.2) →
        intersectionSign oA oB oN (h p.1) (g p.1) ((extChartAt IA a₀).symm p.2.1)
          ((extChartAt IB b₀).symm p.2.2) = intersectionSign oA oB oN u v a₀ b₀ := by
  set α := extChartAt IA a₀ with hα
  set β := extChartAt IB b₀ with hβ
  set F := l ×ˢ (𝓝[range IA] (α a₀) ×ˢ 𝓝[range IB] (β b₀)) with hF
  have hpA : Tendsto (fun p : Λ × EA × EB => (p.1, p.2.1)) F (l ×ˢ 𝓝[range IA] (α a₀)) :=
    tendsto_id.prodMap tendsto_fst
  have hpB : Tendsto (fun p : Λ × EA × EB => (p.1, p.2.2)) F (l ×ˢ 𝓝[range IB] (β b₀)) :=
    tendsto_id.prodMap tendsto_snd
  have hzA : Tendsto (fun p : Λ × EA × EB => p.2.1) F (𝓝[range IA] (α a₀)) :=
    tendsto_fst.comp tendsto_snd
  have hzB : Tendsto (fun p : Λ × EA × EB => p.2.2) F (𝓝[range IB] (β b₀)) :=
    tendsto_snd.comp tendsto_snd
  have hqA : Tendsto (fun p : Λ × EA × EB => α.symm p.2.1) F (𝓝 a₀) := by
    have := ((continuousAt_extChartAt_symm (I := IA) a₀).tendsto.mono_left
      nhdsWithin_le_nhds).comp hzA
    rwa [α.left_inv (mem_extChartAt_source a₀)] at this
  have hqB : Tendsto (fun p : Λ × EA × EB => β.symm p.2.2) F (𝓝 b₀) := by
    have := ((continuousAt_extChartAt_symm (I := IB) b₀).tendsto.mono_left
      nhdsWithin_le_nhds).comp hzB
    rwa [β.left_inv (mem_extChartAt_source b₀)] at this
  obtain ⟨R, hR, hdh⟩ := Hh.1
  obtain ⟨R', hR', hdg⟩ := Hg.1
  let S : Λ × EA × EB → EA × EB →L[ℝ] EN := fun p =>
    (fderivWithin ℝ (extChartAt IN (u a₀) ∘ h p.1 ∘ α.symm) (range IA) p.2.1).comp
        (ContinuousLinearMap.fst ℝ EA EB) +
      (fderivWithin ℝ (extChartAt IN (v b₀) ∘ g p.1 ∘ β.symm) (range IB) p.2.2).comp
        (ContinuousLinearMap.snd ℝ EA EB)
  let S₀ : EA × EB →L[ℝ] EN :=
    (show EA →L[ℝ] EN from mfderiv IA IN u a₀).comp (ContinuousLinearMap.fst ℝ EA EB) +
      (show EB →L[ℝ] EN from mfderiv IB IN v b₀).comp (ContinuousLinearMap.snd ℝ EA EB)
  have hS₀ : Bijective S₀.toLinearMap := hb₀
  have hSlim : Tendsto S F (𝓝 S₀) := by
    refine Tendsto.add ?_ ?_
    · exact ((continuous_id.clm_comp continuous_const).tendsto _).comp
        (Hh.tendsto_fderivWithin.2.comp hpA)
    · exact ((continuous_id.clm_comp continuous_const).tendsto _).comp
        (Hg.tendsto_fderivWithin.2.comp hpB)
  have hsign₀ : intersectionSign oA oB oN u v a₀ b₀ =
      if _root_.Orientation.congr (LinearEquiv.ofBijective _ hS₀)
          (_root_.Orientation.prod
            (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a₀)
            (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b₀)) =
          (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (u a₀))
        then 1 else -1 := by
    have := (intersectionSign_eq_of_frames (oA := oA) (oB := oB) (oN := oN) h₀ hS₀
      (LinearEquiv.refl ℝ EA) (LinearEquiv.refl ℝ EB) (LinearEquiv.refl ℝ EN)
      (fun w => rfl)).2
    simp only [_root_.Orientation.map_refl] at this
    exact this
  have hhA : Tendsto (fun p : Λ × EA × EB => h p.1 (α.symm p.2.1)) F (𝓝 (u a₀)) :=
    Hh.tendsto_comp_symm.comp hpA
  filter_upwards [hqA.eventually (oA.locally_const a₀), hqB.eventually (oB.locally_const b₀),
    hhA.eventually (oN.locally_const (u a₀)),
    hhA.eventually ((chartAt HN (u a₀)).open_source.mem_nhds (mem_chart_source HN (u a₀))),
    hzA.eventually (extChartAt_target_mem_nhdsWithin a₀),
    hzB.eventually (extChartAt_target_mem_nhdsWithin b₀),
    hpA.eventually ((hdh.prod_inl _)), hqA.eventually hR, hpB.eventually ((hdg.prod_inl _)),
    hqB.eventually hR', hSlim.eventually (eventually_congr_eq hS₀ (_root_.Orientation.prod
      (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a₀)
      (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b₀)))]
    with p hA hB hN hy hza hzb hda hqa hdb hqb hS hcross
  obtain ⟨TA, hTA, hoA⟩ := hA
  obtain ⟨TB, hTB, hoB⟩ := hB
  obtain ⟨TN, hTN, hoN⟩ := hN
  obtain ⟨hSb, hSo⟩ := hS
  have hy' : g p.1 (β.symm p.2.2) ∈ (chartAt HN (v b₀)).source := by
    rw [← h₀]; exact hcross ▸ hy
  have hcomm : ∀ w, TN (sumDeriv IA IB IN (h p.1) (g p.1) (α.symm p.2.1) (β.symm p.2.2) w) =
      S p (TA w.1, TB w.2) := fun w => by
    have ea : tangentCoordChange IA a₀ (α.symm p.2.1) (α.symm p.2.1) (TA w.1) = w.1 :=
      (congrArg _ (hTA w.1)).trans ((tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source _, α.map_target hza⟩, mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _)))
    have eb : tangentCoordChange IB b₀ (β.symm p.2.2) (β.symm p.2.2) (TB w.2) = w.2 :=
      (congrArg _ (hTB w.2)).trans ((tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source _, β.map_target hzb⟩, mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _)))
    refine (hTN _).trans ?_
    set T := tangentCoordChange IN (h p.1 (α.symm p.2.1)) (u a₀) (h p.1 (α.symm p.2.1)) with hT
    set MA : EA →L[ℝ] EN :=
      (show EA →L[ℝ] EN from mfderiv IA IN (h p.1) (α.symm p.2.1))
    set MB : EB →L[ℝ] EN :=
      (show EB →L[ℝ] EN from mfderiv IB IN (g p.1) (β.symm p.2.2))
    have f1 : fderivWithin ℝ (extChartAt IN (u a₀) ∘ h p.1 ∘ α.symm) (range IA) p.2.1 (TA w.1) =
        T (MA w.1) := by
      rw [(hasFDerivWithinAt_extChartAt_comp hza (hda _ hqa) hy).fderivWithin
        (IA.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range a₀ hza)),
        mfderiv_extChartAt_eq_tangentCoordChange hy,
        mfderivWithin_extChartAt_symm_eq_tangentCoordChange hza]
      exact congrArg (fun x => T (MA x)) ea
    have f2 : fderivWithin ℝ (extChartAt IN (v b₀) ∘ g p.1 ∘ β.symm) (range IB) p.2.2 (TB w.2) =
        T (MB w.2) := by
      rw [(hasFDerivWithinAt_extChartAt_comp hzb (hdb _ hqb) hy').fderivWithin
        (IB.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range b₀ hzb)),
        mfderiv_extChartAt_eq_tangentCoordChange hy',
        mfderivWithin_extChartAt_symm_eq_tangentCoordChange hzb, hT, hcross, h₀]
      exact congrArg (fun x => tangentCoordChange IN (g p.1 (β.symm p.2.2)) (v b₀)
        (g p.1 (β.symm p.2.2)) (MB x)) eb
    exact (map_add T (MA w.1) (MB w.2)).trans (congrArg₂ (· + ·) f1 f2).symm
  rw [(intersectionSign_eq_of_frames (oA := oA) (oB := oB) (oN := oN) hcross hSb TA TB TN
    hcomm).2, hsign₀]
  exact if_congr (iff_of_eq (congrArg₂ Eq
    ((congrArg _ (congrArg₂ (fun (o : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
      (o' : _root_.Orientation ℝ EB (Fin (finrank ℝ EB))) => o.prod o') hoA hoB)).trans hSo)
      hoN)) rfl rfl

/-- A transverse crossing at interior points persists, uniquely near it, with its sign. -/
theorem TendstoC1At.exists_nhds_eventually_existsUnique (Hh : TendstoC1At IA IN l h u a₀)
    (Hg : TendstoC1At IB IN l g v b₀) (ha : IA.IsInteriorPoint a₀) (hb : IB.IsInteriorPoint b₀)
    (h₀ : u a₀ = v b₀) (hb₀ : Bijective (sumDeriv IA IB IN u v a₀ b₀)) (oA : Orientation IA A)
    (oB : Orientation IB B) (oN : Orientation IN N) {U : Set (A × B)} (hU : U ∈ 𝓝 (a₀, b₀)) :
    ∃ W : Set (A × B), IsOpen W ∧ (a₀, b₀) ∈ W ∧ W ⊆ U ∧ ∀ᶠ a in l, ∃ x ∈ W,
      h a x.1 = g a x.2 ∧ (∀ y ∈ W, h a y.1 = g a y.2 → y = x) ∧
        intersectionSign oA oB oN (h a) (g a) x.1 x.2 =
          intersectionSign oA oB oN u v a₀ b₀ := by
  set α := extChartAt IA a₀ with hα
  set β := extChartAt IB b₀ with hβ
  set z₀ : EA × EB := (α a₀, β b₀) with hz₀
  set φ := extChartAt IN (u a₀) with hφ
  let Du : EA →L[ℝ] EN := mfderiv IA IN u a₀
  let Dv : EB →L[ℝ] EN := mfderiv IB IN v b₀
  let L : EA × EB →L[ℝ] EN :=
    Du.comp (ContinuousLinearMap.fst ℝ EA EB) - Dv.comp (ContinuousLinearMap.snd ℝ EA EB)
  have hL : Bijective L := by
    have : ⇑L = sumDeriv IA IB IN u v a₀ b₀ ∘
        ((LinearEquiv.refl ℝ EA).prodCongr (LinearEquiv.neg ℝ)) := funext fun w => by
      change Du w.1 - Dv w.2 = Du w.1 + Dv (-w.2)
      rw [map_neg, sub_eq_add_neg]
    rw [this]
    exact hb₀.comp (LinearEquiv.bijective _)
  let L' : (EA × EB) ≃L[ℝ] EN :=
    (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  set c : NNReal := (2 * (‖(L'.symm : EN →L[ℝ] EA × EB)‖₊ + 1))⁻¹ with hc
  set K : ℝ := ((‖(L'.symm : EN →L[ℝ] EA × EB)‖₊ : ℝ))
  have hcpos : (0 : ℝ) < c := by
    rw [hc]; positivity
  have hcK : (c : ℝ) * K < 1 := by
    rw [hc, NNReal.coe_inv, inv_mul_lt_iff₀ (by positivity)]
    push_cast
    change K < 2 * (K + 1) * 1
    have : 0 ≤ K := NNReal.coe_nonneg _
    linarith
  have hc2 : (0 : ℝ) < (c : ℝ) / 2 := by positivity
  -- the eventualities
  have hranA : range IA ∈ 𝓝 (α a₀) := mem_interior_iff_mem_nhds.1 ha
  have hranB : range IB ∈ 𝓝 (β b₀) := mem_interior_iff_mem_nhds.1 hb
  have hA := Hh.tendsto_fderivWithin
  have hB := Hg.tendsto_fderivWithin
  have hFA : l ×ˢ 𝓝[range IA] (α a₀) = l ×ˢ 𝓝 (α a₀) := by
    rw [nhdsWithin_eq_nhds.2 hranA]
  have hFB : l ×ˢ 𝓝[range IB] (β b₀) = l ×ˢ 𝓝 (β b₀) := by
    rw [nhdsWithin_eq_nhds.2 hranB]
  have hF : l ×ˢ (𝓝[range IA] (α a₀) ×ˢ 𝓝[range IB] (β b₀)) = l ×ˢ 𝓝 z₀ := by
    rw [nhdsWithin_eq_nhds.2 hranA, nhdsWithin_eq_nhds.2 hranB, ← nhds_prod_eq]
  have hpA : Tendsto (fun p : Λ × EA × EB => (p.1, p.2.1)) (l ×ˢ 𝓝 z₀)
      (l ×ˢ 𝓝[range IA] (α a₀)) := by
    rw [hFA]; exact tendsto_id.prodMap (continuous_fst.tendsto z₀)
  have hpB : Tendsto (fun p : Λ × EA × EB => (p.1, p.2.2)) (l ×ˢ 𝓝 z₀)
      (l ×ˢ 𝓝[range IB] (β b₀)) := by
    rw [hFB]; exact tendsto_id.prodMap (continuous_snd.tendsto z₀)
  have hzU : ∀ᶠ z : EA × EB in 𝓝 z₀, z.1 ∈ range IA ∧ z.2 ∈ range IB ∧ z.1 ∈ α.target ∧
      z.2 ∈ β.target ∧ (α.symm z.1, β.symm z.2) ∈ U := by
    have h1 : α.target ∈ 𝓝 (α a₀) := by
      rw [← nhdsWithin_eq_nhds.2 hranA]; exact extChartAt_target_mem_nhdsWithin a₀
    have h2 : β.target ∈ 𝓝 (β b₀) := by
      rw [← nhdsWithin_eq_nhds.2 hranB]; exact extChartAt_target_mem_nhdsWithin b₀
    have h3 : ContinuousAt (fun z : EA × EB => (α.symm z.1, β.symm z.2)) z₀ :=
      (ContinuousAt.comp (g := α.symm) (f := Prod.fst) (x := z₀)
          (continuousAt_extChartAt_symm a₀) continuousAt_fst).prodMk
        (ContinuousAt.comp (g := β.symm) (f := Prod.snd) (x := z₀)
          (continuousAt_extChartAt_symm b₀) continuousAt_snd)
    have h4 : (α.symm z₀.1, β.symm z₀.2) = (a₀, b₀) :=
      Prod.ext (α.left_inv (mem_extChartAt_source a₀)) (β.left_inv (mem_extChartAt_source b₀))
    filter_upwards [prod_mem_nhds (inter_mem hranA h1) (inter_mem hranB h2),
      h3.preimage_mem_nhds (h4.symm ▸ hU)] with z hz hz'
    exact ⟨hz.1.1, hz.2.1, hz.1.2, hz.2.2, hz'⟩
  have hsrcA := (Hh.tendsto_comp_symm.comp hpA).eventually
    (extChartAt_source_mem_nhds (I := IN) (u a₀))
  have hsrcB := (Hg.tendsto_comp_symm.comp hpB).eventually
    (extChartAt_source_mem_nhds (I := IN) (v b₀))
  have hsign := hF ▸ Hh.eventually_intersectionSign_eq Hg h₀ hb₀ oA oB oN
  have hall := (hsrcA.and (hsrcB.and (hsign.and
    ((hpA.eventually (hA.1.and (Metric.tendsto_nhds.1 hA.2 ((c : ℝ) / 2) hc2))).and
      (hpB.eventually (hB.1.and (Metric.tendsto_nhds.1 hB.2 ((c : ℝ) / 2) hc2)))))))
  obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 hall
  obtain ⟨r, hr, hrz⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hpz hzU)
  have hψ : ContinuousOn (fun x : A × B => (α x.1, β x.2)) (α.source ×ˢ β.source) :=
    ((continuousOn_extChartAt a₀).comp continuousOn_fst fun x hx => hx.1).prodMk
      ((continuousOn_extChartAt b₀).comp continuousOn_snd fun x hx => hx.2)
  let W : Set (A × B) := (α.source ×ˢ β.source) ∩ (fun x => (α x.1, β x.2)) ⁻¹' ball z₀ r
  refine ⟨W, hψ.isOpen_inter_preimage ((isOpen_extChartAt_source a₀).prod
      (isOpen_extChartAt_source b₀)) isOpen_ball,
    ⟨⟨mem_extChartAt_source a₀, mem_extChartAt_source b₀⟩, mem_ball_self hr⟩, ?_, ?_⟩
  · rintro ⟨q, w⟩ ⟨⟨hq, hw⟩, hz⟩
    have := (hrz (ball_subset_closedBall hz)).2.2.2.2.2
    simpa only [α.left_inv hq, β.left_inv hw] using this
  -- the approximating maps
  let G : Λ → EA × EB → EN := fun a z => φ (h a (α.symm z.1)) - φ (g a (β.symm z.2))
  have hG0 : Tendsto (fun a => G a z₀) l (𝓝 0) := by
    have p1 : Tendsto (fun a : Λ => (a, α a₀)) l (l ×ˢ 𝓝[range IA] (α a₀)) :=
      tendsto_id.prodMk (by
        rw [nhdsWithin_eq_nhds.2 hranA]; exact tendsto_const_nhds)
    have p2 : Tendsto (fun a : Λ => (a, β b₀)) l (l ×ˢ 𝓝[range IB] (β b₀)) :=
      tendsto_id.prodMk (by
        rw [nhdsWithin_eq_nhds.2 hranB]; exact tendsto_const_nhds)
    have e1 : Tendsto (fun a => h a (α.symm z₀.1)) l (𝓝 (u a₀)) :=
      Hh.tendsto_comp_symm.comp p1
    have e2 : Tendsto (fun a => g a (β.symm z₀.2)) l (𝓝 (u a₀)) :=
      h₀ ▸ Hg.tendsto_comp_symm.comp p2
    have := ((continuousAt_extChartAt (I := IN) (u a₀)).tendsto.comp e1).sub
      ((continuousAt_extChartAt (I := IN) (u a₀)).tendsto.comp e2)
    rwa [sub_self] at this
  have hrad : 0 < (K⁻¹ - c) * (r / 2) ∨ K = 0 := by
    rcases (NNReal.coe_nonneg ‖(L'.symm : EN →L[ℝ] EA × EB)‖₊).lt_or_eq with hK | hK
    · refine Or.inl (mul_pos (sub_pos.2 ?_) (by positivity))
      rw [inv_eq_one_div, lt_div_iff₀ hK]
      exact hcK
    · exact Or.inr hK.symm
  have hclose : ∀ᶠ a in l, K = 0 ∨ ‖G a z₀‖ ≤ (K⁻¹ - c) * (r / 2) := by
    rcases hrad with hpos | h0
    · filter_upwards [hG0.eventually (closedBall_mem_nhds (0 : EN) hpos)] with a ha
      exact Or.inr (mem_closedBall_zero_iff.1 ha)
    · exact Eventually.of_forall fun a => Or.inl h0
  filter_upwards [hpa, hclose] with a ha hcl
  have hder : ∀ z ∈ closedBall z₀ r, ∃ D : EA × EB →L[ℝ] EN,
      HasFDerivWithinAt (G a) D (closedBall z₀ r) z ∧ ‖D - L‖ ≤ c := fun z hz => by
    obtain ⟨-, -, -, ⟨d1, n1⟩, ⟨d2, n2⟩⟩ := hp ha (hrz hz).1
    rw [← h₀] at d2 n2
    have hsub : closedBall z₀ r ⊆ range IA ×ˢ range IB := fun y hy =>
      ⟨(hrz hy).2.1, (hrz hy).2.2.1⟩
    refine ⟨_, (d1.comp z (ContinuousLinearMap.fst ℝ EA EB).hasFDerivWithinAt
        fun y hy => (hsub hy).1).sub
      (d2.comp z (ContinuousLinearMap.snd ℝ EA EB).hasFDerivWithinAt
        fun y hy => (hsub hy).2), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ c.coe_nonneg fun w => ?_
    rw [dist_eq_norm] at n1 n2
    calc ‖_‖ = ‖(fderivWithin ℝ (φ ∘ h a ∘ α.symm) (range IA) z.1 - Du) w.1 -
          (fderivWithin ℝ (φ ∘ g a ∘ β.symm) (range IB) z.2 - Dv) w.2‖ := by
          congr 1
          simp only [L, sub_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
          abel
      _ ≤ (c : ℝ) / 2 * ‖w.1‖ + (c : ℝ) / 2 * ‖w.2‖ :=
          (norm_sub_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right n1.le (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right n2.le (norm_nonneg _))))
      _ ≤ c * ‖w‖ := by
          have := norm_fst_le w; have := norm_snd_le w
          nlinarith [c.coe_nonneg]
  choose! D hD hDn using hder
  have happrox : ApproximatesLinearOn (G a) (L' : EA × EB →L[ℝ] EN) (closedBall z₀ r) c :=
    fun x hx y hy => (convex_closedBall z₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      hD hDn hy hx
  have hinj : InjOn (G a) (closedBall z₀ r) := fun x hx y hy hxy => by
    have h1 := happrox x hx y hy
    rw [hxy, sub_self, zero_sub, norm_neg] at h1
    have h2 : ‖x - y‖ ≤ K * ((c : ℝ) * ‖x - y‖) := by
      calc ‖x - y‖ = ‖(L'.symm : EN →L[ℝ] EA × EB) ((L' : EA × EB →L[ℝ] EN) (x - y))‖ := by simp
        _ ≤ K * ‖(L' : EA × EB →L[ℝ] EN) (x - y)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
    by_contra hne
    have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    nlinarith
  have hzero : ∃ z ∈ closedBall z₀ (r / 2), G a z = 0 := by
    rcases eq_or_ne (G a z₀) 0 with h0 | h0
    · exact ⟨z₀, mem_closedBall_self (by positivity), h0⟩
    rcases hcl with hK | hK
    · exfalso
      have := ContinuousLinearMap.le_opNorm (L'.symm : EN →L[ℝ] EA × EB) (G a z₀)
      rw [show ‖(L'.symm : EN →L[ℝ] EA × EB)‖ = K from rfl, hK, zero_mul, norm_le_zero_iff] at this
      exact h0 (L'.symm.injective (by simpa using this))
    · exact happrox.surjOn_closedBall_of_nonlinearRightInverse L'.toNonlinearRightInverse
        (by positivity) (closedBall_subset_closedBall (by linarith))
        (mem_closedBall.2 (by rw [dist_eq_norm, zero_sub, norm_neg]; exact hK))
  obtain ⟨z, hz, hGz⟩ := hzero
  have hzr : z ∈ ball z₀ r := closedBall_subset_ball (by linarith) hz
  obtain ⟨hs1, hs2, hsgn, -, -⟩ := hp ha (hrz (ball_subset_closedBall hzr)).1
  obtain ⟨-, -, ht1, ht2, -⟩ := (hrz (ball_subset_closedBall hzr)).2
  have hcross : h a (α.symm z.1) = g a (β.symm z.2) :=
    φ.injOn hs1 (by rw [hφ, h₀]; exact hs2) (sub_eq_zero.1 hGz)
  refine ⟨(α.symm z.1, β.symm z.2), ⟨⟨α.map_target ht1, β.map_target ht2⟩, ?_⟩, hcross,
    fun y hy hy' => ?_, hsgn hcross⟩
  · simpa only [mem_preimage, α.right_inv ht1, β.right_inv ht2] using hzr
  · have hy0 : G a (α y.1, β y.2) = 0 := by
      simp [G, α.left_inv hy.1.1, β.left_inv hy.1.2, hy']
    have := hinj (ball_subset_closedBall hy.2) (ball_subset_closedBall hzr) (hy0.trans hGz.symm)
    exact Prod.ext
      (by rw [← congrArg Prod.fst this, α.left_inv hy.1.1])
      (by rw [← congrArg Prod.snd this, β.left_inv hy.1.2])

end Manifold
