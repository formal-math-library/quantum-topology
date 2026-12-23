/-
Coordinates along an embedded arc in a manifold.
-/
import Canon.Lemmas.TopologicalFour.Immersion.ArcField
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.LinearAlgebra.Orientation.Congr

/-!
# Charts along embedded arcs

An embedded arc of interior points of a manifold has, in any given neighbourhood of it, a
parametrised neighbourhood in which it is the segment `0 × [0, 1]` of `P × ℝ`: an injective local
diffeomorphism of a preconnected open set, which preserves orientation for some orientation of
`P × ℝ`.  It is a transversal at one end carried along the arc by the flow of a field with the
velocities of the arc.

## Main results

* `TopologicalFour.exists_arcChart`: the chart.
* `TopologicalFour.exists_orientation_preservesAt`: orientation on a preconnected parameter set.
-/

open Set Function Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ F] [IsManifold I ∞ M] in
/-- A parametrisation with bijective differentials on a preconnected open set preserves, for a
suitable orientation of the parameter space, the orientation of the manifold. -/
theorem exists_orientation_preservesAt [IsManifold I 1 M] (o : Manifold.Orientation I M)
    {q : E → M} {W : Set E} {z₀ : E} (hW : IsOpen W) (hWc : IsPreconnected W) (hz₀ : z₀ ∈ W)
    (hq : ContMDiffOn 𝓘(ℝ, E) I 1 q W)
    (hbij : ∀ z ∈ W, Bijective (mfderiv 𝓘(ℝ, E) I q z)) :
    ∃ oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      ∀ z ∈ W, (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o q z := by
  let A : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, E) I q z₀).toLinearMap (hbij z₀ hz₀)
  refine ⟨(_root_.Orientation.congr A).symm
    (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o.toFun (q z₀)), fun z hz => ?_⟩
  set o₁ := Orientation.ofModel 𝓘(ℝ, E) ((_root_.Orientation.congr A).symm
    (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o.toFun (q z₀)))
  have h₀ : o₁.PreservesAt o q z₀ :=
    ⟨A, fun v => rfl, (_root_.Orientation.congr A).apply_symm_apply _⟩
  have hat : ∀ y ∈ W, ContMDiffAt 𝓘(ℝ, E) I 1 q y := fun y hy => hq.contMDiffAt (hW.mem_nhds hy)
  have hu : IsOpen {y | y ∈ W ∧ o₁.PreservesAt o q y} := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [hW.mem_nhds hy.1, hy.2.eventually (hat y hy.1)] with w h1 h2 using ⟨h1, h2⟩
  have hv : IsOpen {y | y ∈ W ∧ o₁.PreservesAt (-o) q y} := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [hW.mem_nhds hy.1, hy.2.eventually (hat y hy.1)] with w h1 h2 using ⟨h1, h2⟩
  rcases Orientation.preservesAt_or_neg o₁ o (hbij z hz) with h | h
  · exact h
  obtain ⟨y, -, hy, hy'⟩ := hWc _ _ hu hv
    (fun y hy => (Orientation.preservesAt_or_neg o₁ o (hbij y hy)).imp (fun h => ⟨hy, h⟩)
      fun h => ⟨hy, h⟩) ⟨z₀, hz₀, hz₀, h₀⟩ ⟨z, hz, hz, h⟩
  exact absurd hy'.2 hy.2.not_neg

variable [T2Space M] [SigmaCompactSpace M] {γ : ℝ → M} {a b : ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **A chart along an embedded arc.**  An arc of interior points, embedded by `γ` on an interval
`[a, b]` around `[0, 1]`, is the segment `0 × [0, 1]` in an injective parametrisation of an open
neighbourhood inside any given one, with bijective differentials, by a preconnected open set of
`P × ℝ`. -/
theorem exists_arcChart (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hd : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0) (hinj : InjOn γ (Icc a b))
    (hint : ∀ t ∈ Icc a b, I.IsInteriorPoint (γ t)) (ha : a < 0) (hb : 1 < b)
    (hP : finrank ℝ P + 1 = finrank ℝ F) {O : Set M} (hO : IsOpen O)
    (hγO : MapsTo γ (Icc a b) O) :
    ∃ (q : P × ℝ → M) (W : Set (P × ℝ)), IsOpen W ∧ IsPreconnected W ∧
      ({0} : Set P) ×ˢ Icc (0 : ℝ) 1 ⊆ W ∧ ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ q W ∧ InjOn q W ∧
      (∀ z ∈ W, Bijective (mfderiv 𝓘(ℝ, P × ℝ) I q z)) ∧
      (∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, P × ℝ) I ∞ q z) ∧
      (∀ t, ((0 : P), t) ∈ W → t ∈ Ioo a b ∧ q (0, t) = γ t) ∧ q '' W ⊆ O := by
  have hab : Icc (0 : ℝ) 1 ⊆ Ioo a b := fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have h0 : (0 : ℝ) ∈ Ioo a b := hab (left_mem_Icc.2 zero_le_one)
  have h0I : (0 : ℝ) ∈ Icc a b := Ioo_subset_Icc_self h0
  obtain ⟨Θ, hΘ, hΘ0, hΘadd, hΘγ, -, -, -, -⟩ :=
    exists_flow_along_arc hγ hd hinj hint hO hγO h0
  -- the transversal at `γ 0`
  set x₀ := γ 0
  set e := extChartAt I x₀
  have hx₀ : e x₀ ∈ interior e.target := ModelWithCorners.isInteriorPoint_iff.1 (hint 0 h0I)
  let v₀ : F := mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)
  have hv₀ : v₀ ≠ 0 := hd 0 h0I
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (ℝ ∙ v₀)
  have hCdim : finrank ℝ C = finrank ℝ P := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [finrank_span_singleton hv₀] at h
    omega
  let L : P →L[ℝ] F := (C.subtype ∘ₗ
    (LinearEquiv.ofFinrankEq P C hCdim.symm).toLinearMap).toContinuousLinearMap
  have hLC : ∀ v, L v ∈ C := fun v => (LinearEquiv.ofFinrankEq P C hCdim.symm v).2
  have hLinj : Injective L := fun v w h =>
    (LinearEquiv.ofFinrankEq P C hCdim.symm).injective (Subtype.ext h)
  let q : P × ℝ → M := fun z => Θ z.2 (e.symm (e x₀ + L z.1))
  let V : Set P := (fun v => e x₀ + L v) ⁻¹' interior e.target
  have hV : IsOpen V := isOpen_interior.preimage (continuous_const.add L.continuous)
  have h0V : (0 : P) ∈ V := by simpa [V] using hx₀
  have hΘ' : ∀ t, ContMDiff I I ∞ (Θ t) := fun t =>
    hΘ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have htr : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (fun z : P × ℝ => e.symm (e x₀ + L z.1)) (V ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x₀).comp
      (contDiff_const.add (L.contDiff.comp contDiff_fst)).contMDiff.contMDiffOn
      fun z hz => show e x₀ + L z.1 ∈ e.target from interior_subset (s := e.target) hz.1
  have hq : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ q (V ×ˢ univ) :=
    hΘ.comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk htr)
  have hatq : ∀ z ∈ V ×ˢ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, P × ℝ) I ∞ q z := fun z hz =>
    hq.contMDiffAt ((hV.prod isOpen_univ).mem_nhds hz)
  have hcore : ∀ t ∈ Ioo a b, q (0, t) = γ t := fun t ht => by
    show Θ t (e.symm (e x₀ + L 0)) = γ t
    rw [map_zero, add_zero, e.left_inv (mem_extChartAt_source x₀)]
    exact hΘγ t ht
  -- the differential at the origin
  have hbij0 : Bijective (mfderiv 𝓘(ℝ, P × ℝ) I q (0, 0)) := by
    have hmd := (hatq (0, 0) ⟨h0V, trivial⟩).mdifferentiableAt (by simp)
    have hq0 : q (0, 0) = x₀ := hcore 0 h0
    have he : MDifferentiableAt I 𝓘(ℝ, F) e (q (0, 0)) :=
      mdifferentiableAt_extChartAt (by rw [hq0]; exact mem_chart_source H x₀)
    have hcomp := mfderiv_comp (0, 0) he hmd
    rw [mfderiv_eq_fderiv] at hcomp
    set G : P × ℝ → F := e ∘ q
    have hG : DifferentiableAt ℝ G (0, 0) := (he.comp _ hmd).differentiableAt
    have hG1 : ∀ v, fderiv ℝ G (0, 0) (v, 0) = L v := fun v => by
      have h1 : HasFDerivAt (fun w : P => G (w, 0))
          ((fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inl ℝ P ℝ)) 0 :=
        hG.hasFDerivAt.comp (0 : P) (f := fun w : P => (w, (0 : ℝ))) (hasFDerivAt_prodMk_left (0 : P) (0 : ℝ))
      have h2 : HasFDerivAt (fun w : P => e x₀ + L w) L 0 := L.hasFDerivAt.const_add (e x₀)
      have h3 : (fun w : P => G (w, 0)) =ᶠ[𝓝 0] fun w => e x₀ + L w := by
        filter_upwards [hV.mem_nhds h0V] with w hw
        show e (Θ 0 (e.symm (e x₀ + L w))) = _
        rw [hΘ0, e.right_inv (interior_subset hw)]
      exact congr($(h1.unique (h2.congr_of_eventuallyEq h3)) v)
    have hG2 : fderiv ℝ G (0, 0) (0, 1) = v₀ := by
      have h1 : HasDerivAt (fun t : ℝ => G (0, t)) (fderiv ℝ G (0, 0) (0, 1)) 0 :=
        hG.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (0 : P)).prodMk (hasDerivAt_id 0))
      have h3 : (fun t : ℝ => G (0, t)) =ᶠ[𝓝 0] e ∘ γ := by
        filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
        exact congrArg e (hcore t ht)
      have hc := mfderiv_comp (0 : ℝ) (g := e) (f := γ)
        (mdifferentiableAt_extChartAt (mem_chart_source H x₀)) (hγ.mdifferentiableAt (by simp))
      rw [← h1.deriv, h3.deriv_eq, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      refine (DFunLike.congr_fun hc (1 : ℝ)).trans ?_
      exact (SlideAlongArc.mfderiv_extChartAt_apply (mem_chart_source H x₀) _).trans
        (tangentCoordChange_self (I := I) (v := v₀) (mem_extChartAt_source x₀))
    have hGinj : Injective (fderiv ℝ G (0, 0) : P × ℝ →ₗ[ℝ] F) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨v, r⟩ hvr
      have hs : L v + r • v₀ = 0 := by
        rw [← hG1 v, ← hG2, ← map_smul, ← map_add]
        simpa using hvr
      have hmem : L v ∈ (ℝ ∙ v₀) := by
        rw [eq_neg_of_add_eq_zero_left hs]
        exact neg_mem (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v₀))
      have hLv : L v = 0 := Submodule.disjoint_def.1 hC.disjoint _ hmem (hLC v)
      rw [hLv, zero_add, smul_eq_zero] at hs
      exact Prod.ext (hLinj (hLv.trans (map_zero L).symm)) (hs.resolve_right hv₀)
    have hdim : finrank ℝ (P × ℝ) = finrank ℝ F := by rw [finrank_prod, finrank_self, hP]
    have hinj' : Injective (mfderiv 𝓘(ℝ, P × ℝ) I q (0, 0)) := fun v w h => hGinj <|
      (congr($hcomp v)).trans ((congrArg _ h).trans (congr($hcomp w)).symm)
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (mfderiv 𝓘(ℝ, P × ℝ) I q (0, 0)).toLinearMap)).1 hinj'⟩
  -- and along the whole core, by the flow
  have hbij : ∀ t : ℝ, Bijective (mfderiv 𝓘(ℝ, P × ℝ) I q (0, t)) := fun t => by
    let T : P × ℝ → P × ℝ := fun z => (z.1, z.2 - t)
    have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ (P × ℝ)) ((0 : P), t) :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub_const t)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hT0 : T (0, t) = (0, 0) := by simp [T]
    have heq : q = fun z => Θ t (q (T z)) := funext fun z => by
      show Θ z.2 _ = Θ t (Θ (z.2 - t) _)
      rw [← hΘadd, add_sub_cancel]
    have hmd : MDifferentiableAt 𝓘(ℝ, P × ℝ) I q (T (0, t)) := by
      rw [hT0]
      exact (hatq (0, 0) ⟨h0V, trivial⟩).mdifferentiableAt (by simp)
    have hflow : ∀ x, Bijective (mfderiv I I (Θ t) x) := fun x => by
      let D : M ≃ₘ⟮I, I⟯ M :=
        { toFun := Θ t
          invFun := Θ (-t)
          left_inv := fun y => by rw [← hΘadd, neg_add_cancel, hΘ0]
          right_inv := fun y => by rw [← hΘadd, add_neg_cancel, hΘ0]
          contMDiff_toFun := hΘ' t
          contMDiff_invFun := hΘ' (-t) }
      exact ((D.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective
    rw [heq, show (fun z => Θ t (q (T z))) = Θ t ∘ (q ∘ T) from rfl,
      mfderiv_comp _ ((hΘ' t).mdifferentiableAt (by simp))
        (hmd.comp _ hTd.differentiableAt.mdifferentiableAt),
      mfderiv_comp _ hmd hTd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv (f := T),
      hTd.fderiv]
    exact (hflow _).comp ((show Bijective (mfderiv 𝓘(ℝ, P × ℝ) I q (T (0, t))) by
      rw [hT0]; exact hbij0).comp bijective_id)
  -- the chart
  have hloc : ∀ t : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, P × ℝ) I ∞ q (0, t) := fun t =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (mem_of_superset ((hV.prod isOpen_univ).mem_nhds ⟨h0V, trivial⟩) hatq) (hbij t)
  let K : Set (P × ℝ) := ({0} : Set P) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hKinj : InjOn q K := by
    rintro ⟨_, s⟩ ⟨rfl, hs⟩ ⟨_, t⟩ ⟨rfl, ht⟩ h
    rw [hcore s (hab hs), hcore t (hab ht)] at h
    exact congrArg (Prod.mk (0 : P))
      (hinj (Ioo_subset_Icc_self (hab hs)) (Ioo_subset_Icc_self (hab ht)) h)
  obtain ⟨T, hT, hTinj⟩ := hKinj.exists_mem_nhdsSet hK
    (fun z hz => (hatq z ⟨hz.1 ▸ h0V, trivial⟩).continuousAt) fun z hz => by
      obtain ⟨v, t⟩ := z
      obtain rfl : v = 0 := hz.1
      obtain ⟨Φ, hzΦ, hΦ⟩ := hloc t
      exact ⟨Φ.source, Φ.open_source.mem_nhds hzΦ,
        fun x hx y hy e => Φ.injOn hx hy (by rwa [← hΦ hx, ← hΦ hy])⟩
  let W₁ : Set (P × ℝ) := {z | IsLocalDiffeomorphAt 𝓘(ℝ, P × ℝ) I ∞ q z}
  have hW₁ : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨Φ, hyΦ, hΦ⟩ := hy
    exact mem_of_superset (Φ.open_source.mem_nhds hyΦ) fun z hz => ⟨Φ, hz, hΦ⟩
  let W₀ : Set (P × ℝ) :=
    interior T ∩ W₁ ∩ ((V ×ˢ univ) ∩ q ⁻¹' O) ∩ Prod.snd ⁻¹' Ioo a b
  have hW₀ : IsOpen W₀ := ((isOpen_interior.inter hW₁).inter
    (hq.continuousOn.isOpen_inter_preimage (hV.prod isOpen_univ) hO)).inter
    (isOpen_Ioo.preimage continuous_snd)
  have hKW₀ : K ⊆ W₀ := by
    rintro ⟨v, t⟩ hz
    obtain rfl : v = 0 := hz.1
    refine ⟨⟨⟨subset_interior_iff_mem_nhdsSet.2 hT hz, hloc t⟩, ⟨h0V, trivial⟩, ?_⟩, hab hz.2⟩
    show q (0, t) ∈ O
    rw [hcore t (hab hz.2)]
    exact hγO (Ioo_subset_Icc_self (hab hz.2))
  obtain ⟨S, J, hS, hJ, hS0, hJ01, hSJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW₀ hKW₀
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hS 0 (hS0 rfl)
  obtain ⟨δ₀, hδ₀, hδ₀J⟩ := Metric.isOpen_iff.1 hJ 0 (hJ01 (left_mem_Icc.2 zero_le_one))
  obtain ⟨δ₁, hδ₁, hδ₁J⟩ := Metric.isOpen_iff.1 hJ 1 (hJ01 (right_mem_Icc.2 zero_le_one))
  let W : Set (P × ℝ) := Metric.ball 0 ρ ×ˢ Ioo (-δ₀) (1 + δ₁)
  have hWW₀ : W ⊆ W₀ := by
    rintro ⟨v, t⟩ ⟨hv, ht⟩
    refine hSJ ⟨hρS hv, ?_⟩
    rcases lt_or_ge t 0 with h | h
    · exact hδ₀J (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg] <;> linarith [ht.1])
    · rcases le_or_gt t 1 with h' | h'
      · exact hJ01 ⟨h, h'⟩
      · exact hδ₁J (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos] <;> linarith [ht.2])
  refine ⟨q, W, Metric.isOpen_ball.prod isOpen_Ioo,
    ((convex_ball 0 ρ).prod (convex_Ioo _ _)).isPreconnected, ?_,
    hq.mono (hWW₀.trans fun z hz => hz.1.2.1), hTinj.mono fun z hz => interior_subset (hWW₀ hz).1.1.1,
    fun z hz => ((hWW₀ hz).1.1.2.mfderivToContinuousLinearEquiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective,
    fun z hz => (hWW₀ hz).1.1.2, fun t ht => ⟨(hWW₀ ht).2, hcore t (hWW₀ ht).2⟩, ?_⟩
  · rintro ⟨v, t⟩ ⟨hv, ht⟩
    obtain rfl : v = 0 := hv
    exact ⟨Metric.mem_ball_self hρ, by linarith [ht.1], by linarith [ht.2]⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hWW₀ hz).1.2.2

end TopologicalFour
