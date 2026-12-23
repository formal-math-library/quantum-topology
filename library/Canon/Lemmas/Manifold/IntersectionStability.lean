/-
Stability of signed crossings of two maps under deformation of one of them.
-/
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Stability of signed crossings

Let `f : A → N` be a map and `G : P → B → N` a family of maps, jointly of class `C¹`, between
manifolds of complementary dimensions, with `A` and `B` without boundary. If near the parameter
`p₀` all crossings of `f` and `G p` in an open set `Ω` of `A × B` lie in one compact subset of
`Ω`, and at `p₀` they are transverse, then for `p` near `p₀` the crossings in `Ω` are transverse,
finitely many, and their signs add up to the sum at `p₀`: each crossing moves continuously with
`p` and keeps its sign.

## Main results

* `Manifold.eventually_intersectionSign_eq`: the sign is locally constant on the crossings.
* `Manifold.exists_mem_nhds_eventually_existsUnique`: a transverse crossing persists uniquely.
* `Manifold.eventually_transverse_finite_finsum_eq`: the stability of signed crossings.
-/

open scoped Manifold Topology
open Module Set Filter Function

noncomputable section

namespace Manifold

section Linear

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Linear maps near a bijective one are bijective and carry orientations alike. -/
theorem eventually_congr_eq {S₀ : V →L[ℝ] W} (h₀ : Bijective S₀.toLinearMap)
    (o : _root_.Orientation ℝ V (Fin (finrank ℝ V))) :
    ∀ᶠ S : V →L[ℝ] W in 𝓝 S₀, ∃ h : Bijective S.toLinearMap,
      _root_.Orientation.congr (LinearEquiv.ofBijective _ h) o =
        _root_.Orientation.congr (LinearEquiv.ofBijective _ h₀) o := by
  set e₀ := LinearEquiv.ofBijective S₀.toLinearMap h₀ with he₀
  set L : W →L[ℝ] V := LinearMap.toContinuousLinearMap (e₀.symm : W →ₗ[ℝ] V) with hL
  have hc : Continuous fun S : V →L[ℝ] W => (L.comp S).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp continuous_id)
  have h1 : (L.comp S₀).det = 1 := by
    have : L.comp S₀ = ContinuousLinearMap.id ℝ V :=
      ContinuousLinearMap.ext fun v => e₀.symm_apply_apply v
    rw [this]
    exact LinearMap.det_id
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < (L.comp S₀).det by
    rw [h1]; norm_num))] with S hS
  let T : V ≃ₗ[ℝ] V := LinearEquiv.ofIsUnitDet (f := (L.comp S).toLinearMap)
    (v := finBasis ℝ V) (v' := finBasis ℝ V)
    (by rw [LinearMap.det_toMatrix]; exact IsUnit.mk0 _ hS.ne')
  have hT : ∀ v, e₀ (T v) = S v := fun v => e₀.apply_symm_apply (S v)
  have hb : Bijective S.toLinearMap := by
    have : ⇑S.toLinearMap = e₀ ∘ T := funext fun v => (hT v).symm
    rw [this]
    exact e₀.bijective.comp T.bijective
  refine ⟨hb, ?_⟩
  have he : LinearEquiv.ofBijective S.toLinearMap hb = T.trans e₀ :=
    LinearEquiv.ext fun v => (hT v).symm
  rw [he, _root_.Orientation.congr_trans_apply]
  congr 1
  show _root_.Orientation.reindex ℝ V (finCongr T.finrank_eq)
    (_root_.Orientation.map (Fin (finrank ℝ V)) T o) = o
  rw [Orientation.reindex_finCongr_self]
  exact (_root_.Orientation.map_eq_iff_det_pos o T (Fintype.card_fin _)).2 hS

end Linear

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {G : P → B → N} {p₀ : P}

omit [FiniteDimensional ℝ EN] in
open scoped Classical in
/-- The sign of a crossing read in other frames of the three tangent spaces. -/
theorem intersectionSign_eq_of_frames {g : B → N} {a : A} {b : B} (hab : f a = g b)
    {S : EA × EB →ₗ[ℝ] EN} (hS : Bijective S) (TA : EA ≃ₗ[ℝ] EA) (TB : EB ≃ₗ[ℝ] EB)
    (TN : EN ≃ₗ[ℝ] EN)
    (hcomm : ∀ w, TN (sumDeriv IA IB IN f g a b w) = S (TA w.1, TB w.2)) :
    Bijective (sumDeriv IA IB IN f g a b) ∧
      intersectionSign oA oB oN f g a b =
        if _root_.Orientation.congr (LinearEquiv.ofBijective S hS)
            (_root_.Orientation.prod
              (_root_.Orientation.map (Fin (finrank ℝ EA)) TA
                (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a))
              (_root_.Orientation.map (Fin (finrank ℝ EB)) TB
                (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b))) =
            _root_.Orientation.map (Fin (finrank ℝ EN)) TN
              (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a))
          then 1 else -1 := by
  have hb : Bijective (sumDeriv IA IB IN f g a b) := by
    have : ⇑(sumDeriv IA IB IN f g a b) = TN.symm ∘ S ∘ TA.prodCongr TB :=
      funext fun w => TN.injective ((hcomm w).trans (TN.apply_symm_apply _).symm)
    rw [this]
    exact TN.symm.bijective.comp (hS.comp (TA.prodCongr TB).bijective)
  refine ⟨hb, ?_⟩
  have he : (LinearEquiv.ofBijective _ hb).trans TN =
      (TA.prodCongr TB).trans (LinearEquiv.ofBijective S hS) :=
    LinearEquiv.ext fun w => hcomm w
  rw [← Orientation.reindex_finCongr_self TA.finrank_eq (_root_.Orientation.map _ TA _),
    ← Orientation.reindex_finCongr_self TB.finrank_eq (_root_.Orientation.map _ TB _),
    ← Orientation.reindex_finCongr_self TN.finrank_eq (_root_.Orientation.map _ TN _)]
  change _ = if _root_.Orientation.congr (LinearEquiv.ofBijective S hS)
      (_root_.Orientation.prod (_root_.Orientation.congr TA _)
        (_root_.Orientation.congr TB _)) = _root_.Orientation.congr TN _ then (1 : ℤ) else -1
  rw [← _root_.Orientation.congr_prodCongr_prod, ← _root_.Orientation.congr_trans_apply, ← he,
    _root_.Orientation.congr_trans_apply]
  unfold intersectionSign
  rw [dif_pos ⟨hab, hb⟩]
  exact (if_congr (Equiv.apply_eq_iff_eq _) rfl rfl).symm

section Family

variable [CompleteSpace P]

omit [CompleteSpace P] [FiniteDimensional ℝ EB] [IsManifold IB 1 B] [FiniteDimensional ℝ EN]
  [IsManifold IN 1 N] in
/-- The member of a jointly `C¹` family at a parameter is of class `C¹`. -/
theorem contMDiff_member (hG : ContMDiff (𝓘(ℝ, P).prod IB) IN 1 (uncurry G)) (p : P) :
    ContMDiff IB IN 1 (G p) :=
  hG.comp (contMDiff_const.prodMk contMDiff_id)

omit [CompleteSpace P] in
/-- Near a transverse crossing the crossings are transverse and have its sign. -/
theorem eventually_intersectionSign_eq (hf : ContMDiff IA IN 1 f)
    (hG : ContMDiff (𝓘(ℝ, P).prod IB) IN 1 (uncurry G)) {a₀ : A} {b₀ : B}
    (h₀ : f a₀ = G p₀ b₀) (hb₀ : Bijective (sumDeriv IA IB IN f (G p₀) a₀ b₀))
    (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N) :
    ∀ᶠ q : P × A × B in 𝓝 (p₀, a₀, b₀), f q.2.1 = G q.1 q.2.2 →
      Bijective (sumDeriv IA IB IN f (G q.1) q.2.1 q.2.2) ∧
        intersectionSign oA oB oN f (G q.1) q.2.1 q.2.2 =
          intersectionSign oA oB oN f (G p₀) a₀ b₀ := by
  classical
  let LA : A → EA →L[ℝ] EN :=
    inTangentCoordinates IA IN id f (fun a => mfderiv IA IN f a) a₀
  let LB : P × B → EB →L[ℝ] EN :=
    inTangentCoordinates IB IN Prod.snd (fun y => G y.1 y.2)
      (fun y : P × B => mfderiv IB IN (G y.1) y.2) (p₀, b₀)
  have hLA : ContinuousAt LA a₀ :=
    ((hf a₀).mfderiv_const (m := 0) (by simp)).continuousAt
  have hLB : ContinuousAt LB (p₀, b₀) :=
    (ContMDiffAt.mfderiv (I := IB) (I' := IN) (J := 𝓘(ℝ, P).prod IB) (m := 0) (n := 1)
      (fun (y : P × B) b => G y.1 b) Prod.snd
      ((hG.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt)
      contMDiffAt_snd (by simp)).continuousAt
  let S : P × A × B → EA × EB →L[ℝ] EN := fun q =>
    (LA q.2.1).comp (ContinuousLinearMap.fst ℝ EA EB) +
      (LB (q.1, q.2.2)).comp (ContinuousLinearMap.snd ℝ EA EB)
  have hq1 : ContinuousAt (fun q : P × A × B => q.2.1) (p₀, a₀, b₀) := by fun_prop
  have hq2 : ContinuousAt (fun q : P × A × B => q.2.2) (p₀, a₀, b₀) := by fun_prop
  have hq12 : ContinuousAt (fun q : P × A × B => (q.1, q.2.2)) (p₀, a₀, b₀) := by fun_prop
  have hSc : ContinuousAt S (p₀, a₀, b₀) := by
    have hA' : ContinuousAt (fun q : P × A × B => LA q.2.1) (p₀, a₀, b₀) :=
      ContinuousAt.comp (g := LA) hLA hq1
    have hB' : ContinuousAt (fun q : P × A × B => LB (q.1, q.2.2)) (p₀, a₀, b₀) :=
      ContinuousAt.comp (g := LB) hLB hq12
    exact (hA'.clm_comp continuousAt_const).add (hB'.clm_comp continuousAt_const)
  have hfc : ContinuousAt (fun q : P × A × B => f q.2.1) (p₀, a₀, b₀) :=
    ContinuousAt.comp (g := f) hf.continuous.continuousAt hq1
  -- the frames at a nearby crossing
  have key : ∀ᶠ q : P × A × B in 𝓝 (p₀, a₀, b₀), f q.2.1 = G q.1 q.2.2 →
      ∃ (TA : EA ≃ₗ[ℝ] EA) (TB : EB ≃ₗ[ℝ] EB) (TN : EN ≃ₗ[ℝ] EN),
        (∀ w, TN (sumDeriv IA IB IN f (G q.1) q.2.1 q.2.2 w) = S q (TA w.1, TB w.2)) ∧
        _root_.Orientation.map (Fin (finrank ℝ EA)) TA
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun q.2.1) =
            (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a₀) ∧
        _root_.Orientation.map (Fin (finrank ℝ EB)) TB
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun q.2.2) =
            (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b₀) ∧
        _root_.Orientation.map (Fin (finrank ℝ EN)) TN
          (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f q.2.1)) =
            (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a₀)) := by
    filter_upwards [hq1.eventually (oA.locally_const a₀), hq2.eventually (oB.locally_const b₀),
      hfc.eventually (oN.locally_const (f a₀)),
      hq1.eventually (extChartAt_source_mem_nhds (I := IA) a₀),
      hq2.eventually (extChartAt_source_mem_nhds (I := IB) b₀),
      hfc.eventually (extChartAt_source_mem_nhds (I := IN) (f a₀))] with q hA hB hN ha hb hn hq
    obtain ⟨TA, hTA, hoA⟩ := hA
    obtain ⟨TB, hTB, hoB⟩ := hB
    obtain ⟨TN, hTN, hoN⟩ := hN
    refine ⟨TA, TB, TN, fun w => ?_, hoA, hoB, hoN⟩
    have ha' : q.2.1 ∈ (chartAt HA a₀).source := by rw [← extChartAt_source IA]; exact ha
    have hb' : q.2.2 ∈ (chartAt HB b₀).source := by rw [← extChartAt_source IB]; exact hb
    have hn' : f q.2.1 ∈ (chartAt HN (f a₀)).source := by rw [← extChartAt_source IN]; exact hn
    change TN _ = LA q.2.1 (TA w.1) + LB (q.1, q.2.2) (TB w.2)
    have e1 : LA q.2.1 = (tangentCoordChange IN (f q.2.1) (f a₀) (f q.2.1)).comp
        ((show EA →L[ℝ] EN from mfderiv IA IN f q.2.1).comp
          (tangentCoordChange IA a₀ q.2.1 q.2.1)) :=
      inTangentCoordinates_eq (I := IA) (I' := IN) id f (fun a => mfderiv IA IN f a)
        ha' hn'
    have e2 : LB (q.1, q.2.2) = (tangentCoordChange IN (f q.2.1) (f a₀) (f q.2.1)).comp
        ((show EB →L[ℝ] EN from mfderiv IB IN (G q.1) q.2.2).comp
          (tangentCoordChange IB b₀ q.2.2 q.2.2)) := by
      rw [show LB (q.1, q.2.2) = _ from
        inTangentCoordinates_eq (I := IB) (I' := IN) Prod.snd (fun y : P × B => G y.1 y.2)
          (fun y : P × B => mfderiv IB IN (G y.1) y.2) (x₀ := (p₀, b₀))
          hb' (by simpa only [← hq, ← h₀] using hn')]
      simp only [← hq, ← h₀]
    have ea : tangentCoordChange IA a₀ q.2.1 q.2.1 (TA w.1) = w.1 :=
      (congrArg _ (hTA w.1)).trans ((tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source _, ha⟩, mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _)))
    have eb : tangentCoordChange IB b₀ q.2.2 q.2.2 (TB w.2) = w.2 :=
      (congrArg _ (hTB w.2)).trans ((tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source _, hb⟩, mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _)))
    rw [e1, e2]
    refine (hTN _).trans ?_
    set T : EN →L[ℝ] EN := tangentCoordChange IN (f q.2.1) (f a₀) (f q.2.1)
    set MA : EA →L[ℝ] EN := (show EA →L[ℝ] EN from mfderiv IA IN f q.2.1)
    set MB : EB →L[ℝ] EN := (show EB →L[ℝ] EN from mfderiv IB IN (G q.1) q.2.2)
    exact (map_add T (MA w.1) (MB w.2)).trans
      (congrArg₂ (fun u v => T (MA u) + T (MB v)) ea eb).symm
  obtain ⟨TA₀, TB₀, TN₀, hc₀, hoA₀, hoB₀, hoN₀⟩ := key.self_of_nhds h₀
  have hS₀ : Bijective (S (p₀, a₀, b₀)).toLinearMap := by
    have : ⇑(S (p₀, a₀, b₀)).toLinearMap =
        TN₀ ∘ sumDeriv IA IB IN f (G p₀) a₀ b₀ ∘ (TA₀.prodCongr TB₀).symm :=
      funext fun w => by
        refine Eq.trans ?_ (hc₀ ((TA₀.prodCongr TB₀).symm w)).symm
        simp
    rw [this]
    exact TN₀.bijective.comp (hb₀.comp (TA₀.prodCongr TB₀).symm.bijective)
  filter_upwards [key, hSc.eventually (eventually_congr_eq hS₀
    (_root_.Orientation.prod
      (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a₀)
      (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b₀)))] with q hk hS hq
  obtain ⟨TA, TB, TN, hc, hoA, hoB, hoN⟩ := hk hq
  obtain ⟨hSb, hSo⟩ := hS
  obtain ⟨hbij, hsign⟩ := intersectionSign_eq_of_frames (oA := oA) (oB := oB) (oN := oN) hq hSb
    TA TB TN hc
  refine ⟨hbij, ?_⟩
  rw [hsign, (intersectionSign_eq_of_frames (oA := oA) (oB := oB) (oN := oN) h₀ hS₀
    TA₀ TB₀ TN₀ hc₀).2, hoA, hoB, hoN, hoA₀, hoB₀, hoN₀, hSo]

/-- A transverse crossing persists, uniquely near it, for nearby parameters. -/
theorem exists_mem_nhds_eventually_existsUnique [IA.Boundaryless] [IB.Boundaryless]
    (hf : ContMDiff IA IN 1 f) (hG : ContMDiff (𝓘(ℝ, P).prod IB) IN 1 (uncurry G))
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {a₀ : A} {b₀ : B}
    (h₀ : f a₀ = G p₀ b₀) (hs₀ : Surjective (sumDeriv IA IB IN f (G p₀) a₀ b₀))
    (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N)
    {U : Set (A × B)} (hU : U ∈ 𝓝 (a₀, b₀)) :
    ∃ W : Set (A × B), IsOpen W ∧ (a₀, b₀) ∈ W ∧ W ⊆ U ∧ ∀ᶠ p in 𝓝 p₀, ∃ x ∈ W,
      f x.1 = G p x.2 ∧ (∀ y ∈ W, f y.1 = G p y.2 → y = x) ∧
        Surjective (sumDeriv IA IB IN f (G p) x.1 x.2) ∧
        intersectionSign oA oB oN f (G p) x.1 x.2 =
          intersectionSign oA oB oN f (G p₀) a₀ b₀ := by
  have hfin : finrank ℝ (EA × EB) = finrank ℝ EN := by rw [finrank_prod, hdim]
  have hb₀ : Bijective (sumDeriv IA IB IN f (G p₀) a₀ b₀) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hs₀, hs₀⟩
  set α := extChartAt IA a₀ with hα
  set β := extChartAt IB b₀ with hβ
  set ν := extChartAt IN (f a₀) with hν
  set u₀ : P × EA × EB := (p₀, α a₀, β b₀) with hu₀
  -- the derivatives of the two maps in the charts
  let LA : EA →L[ℝ] EN := mfderiv IA IN f a₀
  have hWA : HasStrictFDerivAt (fun u => ν (f (α.symm u))) LA (α a₀) :=
    hasStrictFDerivAt_writtenInExtChartAt hf a₀
  set DG : P × EB →L[ℝ] EN :=
    (show P × EB →L[ℝ] EN from
      mfderiv (𝓘(ℝ, P).prod IB) IN (uncurry G) (p₀, b₀)) with hDG
  have hWG : HasStrictFDerivAt (fun y : P × EB => ν (G y.1 (β.symm y.2))) DG (p₀, β b₀) := by
    have e : writtenInExtChartAt (𝓘(ℝ, P).prod IB) IN (p₀, b₀) (uncurry G) =
        fun y : P × EB => ν (G y.1 (β.symm y.2)) := by
      rw [hν, h₀]
      funext y
      simp [writtenInExtChartAt, extChartAt_prod, hβ, uncurry, extChartAt_model_space_eq_id,
        -extChartAt]
    have e' : extChartAt (𝓘(ℝ, P).prod IB) (p₀, b₀) (p₀, b₀) = (p₀, β b₀) := by
      simp [extChartAt_prod, hβ, extChartAt_model_space_eq_id, -extChartAt]
    have := hasStrictFDerivAt_writtenInExtChartAt hG (p₀, b₀)
    rw [e, e'] at this
    exact this
  have hDGv : ∀ v, DG (0, v) = (show EB →L[ℝ] EN from mfderiv IB IN (G p₀) b₀) v := by
    have h1 : HasStrictFDerivAt (fun v => ν (G p₀ (β.symm v)))
        (show EB →L[ℝ] EN from mfderiv IB IN (G p₀) b₀) (β b₀) := by
      have := hasStrictFDerivAt_writtenInExtChartAt (contMDiff_member hG p₀) b₀
      simpa [writtenInExtChartAt, comp_def, ← h₀, hβ, hν] using this
    have h2 : HasFDerivAt (fun v => ν (G p₀ (β.symm v)))
        (DG.comp (ContinuousLinearMap.inr ℝ P EB)) (β b₀) :=
      hWG.hasFDerivAt.comp (β b₀) (hasFDerivAt_prodMk_right p₀ (β b₀))
    exact fun v => DFunLike.congr_fun (h2.unique h1.hasFDerivAt) v
  set Dx : EA × EB →L[ℝ] EN :=
    LA.comp (ContinuousLinearMap.fst ℝ EA EB) -
      (DG.comp (ContinuousLinearMap.inr ℝ P EB)).comp (ContinuousLinearMap.snd ℝ EA EB) with hDx
  have hDxs : Surjective Dx := fun w => by
    obtain ⟨⟨u, v⟩, huv⟩ := hs₀ w
    refine ⟨(u, -v), ?_⟩
    rw [sumDeriv_apply] at huv
    simp only [hDx, sub_apply, ContinuousLinearMap.comp_apply, 
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, hDGv, map_neg, sub_neg_eq_add]
    exact huv
  let Dx' : (EA × EB) ≃L[ℝ] EN := (LinearEquiv.ofBijective Dx.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hDxs, hDxs⟩
    ).toContinuousLinearEquiv
  let Φ : P × EA × EB → P × EN := fun z => (z.1, ν (f (α.symm z.2.1)) - ν (G z.1 (β.symm z.2.2)))
  let Φ' : (P × EA × EB) ≃L[ℝ] P × EN :=
    (ContinuousLinearEquiv.refl ℝ P).skewProd Dx' (-(DG.comp (ContinuousLinearMap.inl ℝ P EB)))
  have hΦ : HasStrictFDerivAt Φ (Φ' : P × EA × EB →L[ℝ] P × EN) u₀ := by
    have h1 : HasStrictFDerivAt (fun z : P × EA × EB => ν (f (α.symm z.2.1)))
        _ u₀ := HasStrictFDerivAt.comp (f := fun z : P × EA × EB => z.2.1) u₀ hWA
          hasStrictFDerivAt_snd.fst
    have h2 : HasStrictFDerivAt (fun z : P × EA × EB => ν (G z.1 (β.symm z.2.2))) _ u₀ :=
      HasStrictFDerivAt.comp (f := fun z : P × EA × EB => (z.1, z.2.2)) u₀ hWG
        (hasStrictFDerivAt_fst.prodMk hasStrictFDerivAt_snd.snd)
    refine (hasStrictFDerivAt_fst.prodMk (h1.sub h2)).congr_fderiv
      (ContinuousLinearMap.ext fun z => Prod.ext rfl ?_)
    have hz : DG (z.1, z.2.2) = DG (z.1, 0) + DG (0, z.2.2) := by
      rw [← map_add]; simp
    simp only [Φ', Dx', hDx, hz, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.skewProd_apply, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      sub_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    abel
  have : CompleteSpace (P × EA × EB) := inferInstance
  set e := hΦ.toOpenPartialHomeomorph Φ with he
  have hu₀s : u₀ ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source
  have hΦ₀ : Φ u₀ = (p₀, 0) := by
    simp only [Φ, hu₀, hα, hβ, (extChartAt IA a₀).left_inv (mem_extChartAt_source a₀),
      (extChartAt IB b₀).left_inv (mem_extChartAt_source b₀), ← h₀, sub_self]
  -- the neighbourhood
  obtain ⟨P₁, hP₁, U₁, hU₁, hPU⟩ := mem_nhds_prod_iff.1 (e.open_source.mem_nhds hu₀s)
  let ψ : A × B → EA × EB := fun x => (α x.1, β x.2)
  have hψ : ContinuousAt ψ (a₀, b₀) :=
    (ContinuousAt.comp (g := α) (f := Prod.fst) (x := (a₀, b₀))
      (continuousAt_extChartAt a₀) continuousAt_fst).prodMk
      (ContinuousAt.comp (g := β) (f := Prod.snd) (x := (a₀, b₀))
        (continuousAt_extChartAt b₀) continuousAt_snd)
  obtain ⟨W, hWsub, hWo, hW₀⟩ := mem_nhds_iff.1 (inter_mem (inter_mem
    (prod_mem_nhds (extChartAt_source_mem_nhds (I := IA) a₀)
      (extChartAt_source_mem_nhds (I := IB) b₀)) (hψ.preimage_mem_nhds hU₁)) hU)
  refine ⟨W, hWo, hW₀, fun x hx => (hWsub hx).2, ?_⟩
  -- the crossing at a nearby parameter
  let x : P → A × B := fun p => (α.symm (e.symm (p, 0)).2.1, β.symm (e.symm (p, 0)).2.2)
  have hz : Tendsto (fun p : P => e.symm (p, (0 : EN))) (𝓝 p₀) (𝓝 u₀) := by
    have h1 : Tendsto (fun p : P => (p, (0 : EN))) (𝓝 p₀) (𝓝 (Φ u₀)) := by
      rw [hΦ₀]
      exact (continuous_id.prodMk continuous_const).tendsto p₀
    exact (e.tendsto_symm hu₀s).comp h1
  have hx : Tendsto x (𝓝 p₀) (𝓝 (a₀, b₀)) := by
    have ha : ContinuousAt (fun z : P × EA × EB => α.symm z.2.1) u₀ :=
      ContinuousAt.comp (g := α.symm) (f := fun z : P × EA × EB => z.2.1)
        (continuousAt_extChartAt_symm a₀) (by fun_prop)
    have hb : ContinuousAt (fun z : P × EA × EB => β.symm z.2.2) u₀ :=
      ContinuousAt.comp (g := β.symm) (f := fun z : P × EA × EB => z.2.2)
        (continuousAt_extChartAt_symm b₀) (by fun_prop)
    have := (ha.prodMk hb).tendsto.comp hz
    have e : (α.symm u₀.2.1, β.symm u₀.2.2) = (a₀, b₀) := by
      simp [hu₀, hα, hβ, (extChartAt IA a₀).left_inv (mem_extChartAt_source a₀),
        (extChartAt IB b₀).left_inv (mem_extChartAt_source b₀), -extChartAt]
    rwa [e] at this
  have htgt : ∀ᶠ p in 𝓝 p₀, (p, (0 : EN)) ∈ e.target :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hΦ₀ ▸ e.map_source hu₀s))
  have hpx : Tendsto (fun p => (p, x p)) (𝓝 p₀) (𝓝 (p₀, a₀, b₀)) := tendsto_id.prodMk_nhds hx
  have hGx : Tendsto (fun p => G p (x p).2) (𝓝 p₀) (𝓝 (f a₀)) := by
    rw [h₀]
    exact (hG.continuous.tendsto (p₀, b₀)).comp
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto (p₀, a₀, b₀) |>.comp
        hpx)
  have hfx : Tendsto (fun p => f (x p).1) (𝓝 p₀) (𝓝 (f a₀)) :=
    (hf.continuous.tendsto a₀).comp ((continuous_fst.tendsto (a₀, b₀)).comp hx)
  filter_upwards [htgt, hP₁, hx.eventually (hWo.mem_nhds hW₀),
    hGx.eventually (extChartAt_source_mem_nhds (I := IN) (f a₀)),
    hfx.eventually (extChartAt_source_mem_nhds (I := IN) (f a₀)),
    hpx.eventually (eventually_intersectionSign_eq hf hG h₀ hb₀ oA oB oN)]
    with p hpt hp hxW hGs hfs hsign
  have hright : Φ (e.symm (p, 0)) = (p, 0) := e.right_inv hpt
  have hfst : (e.symm (p, 0)).1 = p := (congrArg Prod.fst hright :)
  have hsnd : ν (f (x p).1) - ν (G p (x p).2) = 0 := by
    have := (congrArg Prod.snd hright :)
    simpa [Φ, x, hfst] using this
  have hcross : f (x p).1 = G p (x p).2 := ν.injOn hfs hGs (sub_eq_zero.1 hsnd)
  refine ⟨x p, hxW, hcross, fun y hy hy' => ?_, (hsign hcross).1.2, (hsign hcross).2⟩
  have hys : ∀ y ∈ W, f y.1 = G p y.2 → e.symm (p, 0) = (p, ψ y) := fun y hy hy' => by
    have hs : (p, ψ y) ∈ e.source := hPU (mk_mem_prod hp (hWsub hy).1.2)
    have h0 : Φ (p, ψ y) = (p, 0) := by
      simp only [Φ, ψ, hα, hβ, (extChartAt IA a₀).left_inv (hWsub hy).1.1.1,
        (extChartAt IB b₀).left_inv (hWsub hy).1.1.2, hy', sub_self]
    rw [← h0]
    exact e.left_inv hs
  have heq : ψ y = ψ (x p) :=
    (congrArg Prod.snd ((hys y hy hy').symm.trans (hys (x p) hxW hcross)) :)
  exact Prod.ext (α.injOn (hWsub hy).1.1.1 (hWsub hxW).1.1.1 (congrArg Prod.fst heq :))
    (β.injOn (hWsub hy).1.1.2 (hWsub hxW).1.1.2 (congrArg Prod.snd heq :))

/-- **Stability of signed crossings.** If the crossings of `f` and `G p` in the open set `Ω` lie
in one compact subset of `Ω` for `p` near `p₀` and are transverse at `p₀`, then for `p` near `p₀`
they are transverse, finitely many, and their signs have the sum at `p₀`. -/
theorem eventually_transverse_finite_finsum_eq [IA.Boundaryless] [IB.Boundaryless] [T2Space A]
    [T2Space B] [T2Space N] (hf : ContMDiff IA IN 1 f)
    (hG : ContMDiff (𝓘(ℝ, P).prod IB) IN 1 (uncurry G))
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {Ω K : Set (A × B)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hcross : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ Ω, f x.1 = G p x.2 → x ∈ K)
    (htr : ∀ x ∈ Ω, f x.1 = G p₀ x.2 → Surjective (sumDeriv IA IB IN f (G p₀) x.1 x.2))
    (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N) :
    ∀ᶠ p in 𝓝 p₀, (∀ x ∈ Ω, f x.1 = G p x.2 → Surjective (sumDeriv IA IB IN f (G p) x.1 x.2)) ∧
      {x ∈ Ω | f x.1 = G p x.2}.Finite ∧
      ∑ᶠ x ∈ Ω, intersectionSign oA oB oN f (G p) x.1 x.2 =
        ∑ᶠ x ∈ Ω, intersectionSign oA oB oN f (G p₀) x.1 x.2 := by
  set Z : P → Set (A × B) := fun p => {x ∈ Ω | f x.1 = G p x.2} with hZ
  have hcont : ∀ p, IsClosed {x : A × B | f x.1 = G p x.2} := fun p =>
    isClosed_eq (hf.continuous.comp continuous_fst)
      ((contMDiff_member hG p).continuous.comp continuous_snd)
  have hZK : Z p₀ = K ∩ {x | f x.1 = G p₀ x.2} :=
    Set.ext fun x => ⟨fun h => ⟨hcross.self_of_nhds x h.1 h.2, h.2⟩, fun h => ⟨hKΩ h.1, h.2⟩⟩
  have hZc : IsCompact (Z p₀) := hZK ▸ hK.inter_right (hcont p₀)
  -- finitely many crossings at the parameter `p₀`
  have hiso : ∀ z ∈ Z p₀, ∃ W : Set (A × B), IsOpen W ∧ z ∈ W ∧
      ∀ y ∈ W, f y.1 = G p₀ y.2 → y = z := fun z hz => by
    obtain ⟨W, hWo, hzW, -, hW⟩ := exists_mem_nhds_eventually_existsUnique hf hG hdim hz.2
      (htr z hz.1 hz.2) oA oB oN (univ_mem (f := 𝓝 (z.1, z.2)))
    obtain ⟨x, -, -, hu, -⟩ := hW.self_of_nhds
    exact ⟨W, hWo, hzW, fun y hy hy' => (hu y hy hy').trans (hu z hzW hz.2).symm⟩
  choose! W₀ hW₀o hzW₀ hW₀ using hiso
  have hZfin : (Z p₀).Finite := by
    obtain ⟨t, htZ, ht⟩ := hZc.elim_nhds_subcover W₀ fun z hz => (hW₀o z hz).mem_nhds (hzW₀ z hz)
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    rw [hW₀ z (htZ z hz) y hyz hy.2]
    exact hz
  obtain ⟨V, hV, hVd⟩ := hZfin.t2_separation
  have hloc : ∀ z ∈ Z p₀, ∃ W : Set (A × B), IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∩ V z ∧
      ∀ᶠ p in 𝓝 p₀, ∃ x ∈ W, f x.1 = G p x.2 ∧ (∀ y ∈ W, f y.1 = G p y.2 → y = x) ∧
        Surjective (sumDeriv IA IB IN f (G p) x.1 x.2) ∧
        intersectionSign oA oB oN f (G p) x.1 x.2 =
          intersectionSign oA oB oN f (G p₀) z.1 z.2 :=
    fun z hz => exists_mem_nhds_eventually_existsUnique hf hG hdim hz.2 (htr z hz.1 hz.2) oA oB oN
      (inter_mem (hΩ.mem_nhds hz.1) ((hV z).2.mem_nhds (hV z).1))
  choose! W hWo hzW hWs hW using hloc
  -- no crossing elsewhere
  set K' := K \ ⋃ z ∈ Z p₀, W z with hK'
  have hK'c : IsCompact K' := hK.diff (isOpen_biUnion hWo)
  have hne : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K', f x.1 ≠ G p x.2 := by
    refine hK'c.eventually_forall_of_forall_eventually fun x hx => ?_
    have hGc : Continuous fun q : P × A × B => G q.1 q.2.2 :=
      hG.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (isOpen_ne_fun (hf.continuous.comp (continuous_fst.comp continuous_snd)) hGc).mem_nhds
      fun h => hx.2 (mem_biUnion ⟨hKΩ hx.1, h⟩ (hzW x ⟨hKΩ hx.1, h⟩))
  filter_upwards [hne, hcross, (hZfin.eventually_all).2 hW] with p hp₁ hp₂ hp₃
  choose! ξ hξW hξc hξu hξs hξi using hp₃
  have hbij : BijOn ξ (Z p₀) (Z p) := by
    refine ⟨fun z hz => ⟨(hWs z hz (hξW z hz)).1, hξc z hz⟩, fun z hz z' hz' h => ?_,
      fun y hy => ?_⟩
    · by_contra hne'
      exact Set.disjoint_left.1 (hVd hz hz' hne') (hWs z hz (hξW z hz)).2
        (h ▸ (hWs z' hz' (hξW z' hz')).2)
    · by_cases h : y ∈ ⋃ z ∈ Z p₀, W z
      · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 h
        exact ⟨z, hz, (hξu z hz y hyz hy.2).symm⟩
      · exact absurd hy.2 (hp₁ y ⟨hp₂ y hy.1 hy.2, h⟩)
  refine ⟨fun x hx hxc => ?_, (show (Z p).Finite from hbij.image_eq ▸ hZfin.image ξ), ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hbij.surjOn (show x ∈ Z p from ⟨hx, hxc⟩)
    exact hξs z hz
  · have hsupp : ∀ q, ∑ᶠ x ∈ Z q, intersectionSign oA oB oN f (G q) x.1 x.2 =
        ∑ᶠ x ∈ Ω, intersectionSign oA oB oN f (G q) x.1 x.2 := fun q =>
      finsum_mem_inter_support_eq' _ _ _ fun x hx =>
        ⟨fun h => h.1, fun h => ⟨h, (intersectionSign_ne_zero_iff.1 hx).1⟩⟩
    rw [← hsupp, ← hsupp]
    exact (finsum_mem_eq_of_bijOn ξ hbij fun z hz => (hξi z hz).symm).symm

end Family

end Manifold
