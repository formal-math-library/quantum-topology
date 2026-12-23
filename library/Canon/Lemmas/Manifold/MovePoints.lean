/-
Moving finitely many points of a connected manifold by an orientation-preserving diffeomorphism.
-/
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Surface.PointPush.LocalPush
import Canon.Lemmas.Topology.PuncturedPreconnected
import Canon.Lemmas.FactorizationHomology.PuncturedConnected.Basic
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Moving points by diffeomorphisms

Let `M` be a finite-dimensional Hausdorff smooth manifold and `W` a connected open set of
interior points of `M`.  The diffeomorphisms of `M` that fix every point outside `W` act
transitively on `W`, and, when the dimension is at least two, on the families of finitely many
distinct points of `W`.  All the diffeomorphisms built here preserve every orientation of `M`
and are smoothly isotopic to the identity (`Manifold.IsSmoothlyIsotopicRefl`): they are composites
of pushes along a vector in a chart, and such a push is joined to the identity by the pushes
along the multiples of the vector.

## Main results

* `Manifold.eventually_exists_diffeomorph_apply_eq`: an interior point `a` can be moved to every
  point near it by a diffeomorphism that fixes the points outside a given neighbourhood of `a`.
* `Manifold.exists_diffeomorph_apply_eq_of_isPreconnected`: a point of a connected open set `W`
  of interior points can be moved to any other point of `W` by a diffeomorphism that fixes the
  points outside `W`.
* `Manifold.isPreconnected_diff_finite`: in dimension at least two, a connected open set of
  interior points stays connected when finitely many points are removed.
* `Manifold.exists_diffeomorph_apply_eq_of_finite`: in dimension at least two the moving
  diffeomorphism can be chosen to fix the points of a finite set.
* `Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected`,
  `Manifold.exists_diffeomorph_forall_apply_eq`: finitely many distinct points are moved to
  finitely many distinct points, in a prescribed way.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Moving one point -/

/-- **Local pushes with small support.**  Let `a` be an interior point of a finite-dimensional
Hausdorff manifold and `W` a neighbourhood of `a`.  Every point `b` close enough to `a` is the
image of `a` under a diffeomorphism of the manifold which fixes every point outside `W` and
preserves every orientation. -/
theorem eventually_exists_diffeomorph_apply_eq {a : M} (ha : I.IsInteriorPoint a) {W : Set M}
    (hW : W ∈ 𝓝 a) :
    ∀ᶠ b in 𝓝 a, ∃ φ : M ≃ₘ⟮I, I⟯ M, φ a = b ∧ (∀ x, x ∉ W → φ x = x) ∧
      (∀ o : Orientation I M, o.Preserves o φ) ∧
      IsSmoothlyIsotopicRefl φ := by
  classical
  set φ := extChartAt I a with hφ
  set c := φ a with hc
  have hnhds : φ.target ∈ 𝓝 c := by
    have h1 : φ.target ∈ 𝓝[range I] c := extChartAt_target_mem_nhdsWithin a
    have h2 : range I ∈ 𝓝 c := range_mem_nhds_isInteriorPoint ha
    rwa [nhdsWithin_eq_nhds.2 h2] at h1
  have hpre : φ.symm ⁻¹' W ∈ 𝓝 c := extChartAt_preimage_mem_nhds hW
  obtain ⟨R₀, hR₀, hR₀t⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hnhds hpre)
  set R : ℝ := R₀ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRsub : closedBall c R ⊆ φ.target ∩ φ.symm ⁻¹' W :=
    (closedBall_subset_ball (by rw [hRdef]; linarith)).trans hR₀t
  have hRt : closedBall c R ⊆ φ.target := fun y hy => (hRsub hy).1
  obtain ⟨ε, T, hε, hTs, hTs', hTid, hTtr, hT0⟩ :=
    BumpTranslation.exists_family c (r := R / 4) (by positivity)
  set K : Set E := closedBall c (R / 2) with hKdef
  have hKR : K ⊆ closedBall c R := closedBall_subset_closedBall (by linarith)
  have hKt : K ⊆ φ.target := hKR.trans hRt
  have hidK : ∀ v y, y ∉ K → T v y = y := by
    intro v y hy
    apply hTid v y
    intro h
    apply hy
    have h2 : (2 : ℝ) * (R / 4) = R / 2 := by ring
    rw [h2] at h
    exact ball_subset_closedBall h
  have hidK' : ∀ v y, y ∉ K → (T v).symm y = y := by
    intro v y hy
    rw [Homeomorph.symm_apply_eq]
    exact (hidK v y hy).symm
  have hmapK : ∀ v y, y ∈ K → T v y ∈ K := by
    intro v y hy
    by_contra h
    have h1 := hidK v _ h
    have h2 := (T v).injective h1
    rw [h2] at h
    exact h hy
  have hmapK' : ∀ v y, y ∈ K → (T v).symm y ∈ K := by
    intro v y hy
    by_contra h
    have h1 := hidK v _ h
    rw [Homeomorph.apply_symm_apply] at h1
    rw [← h1] at h
    exact h hy
  have hG : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × M => chartExtend I a K (fun y => T p.1 y) p.2) :=
    contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs hidK hmapK
  have hG' : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × M => chartExtend I a K (fun y => (T p.1).symm y) p.2) :=
    contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs' hidK' hmapK'
  have hGv : ∀ v, ContMDiff I I ∞ (chartExtend I a K (fun y => T v y)) := fun v =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hGv' : ∀ v, ContMDiff I I ∞ (chartExtend I a K (fun y => (T v).symm y)) := fun v =>
    hG'.comp (contMDiff_const.prodMk contMDiff_id)
  have hU : φ.source ∩ φ ⁻¹' ball c (min ε (R / 4)) ∈ 𝓝 a :=
    (isOpen_extChartAt_preimage' a isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source a, mem_ball_self (lt_min hε (by positivity))⟩
  filter_upwards [hU] with b hb
  obtain ⟨hbs, hbb⟩ := hb
  set v : E := φ b - c with hv
  have hvn : ‖v‖ < min ε (R / 4) := by
    rw [hv, ← dist_eq_norm]
    exact hbb
  let Φ : M ≃ₘ⟮I, I⟯ M :=
    { toFun := chartExtend I a K (fun y => T v y)
      invFun := chartExtend I a K (fun y => (T v).symm y)
      left_inv := chartExtend_chartExtend hKt (hmapK v) (fun y => (T v).symm_apply_apply y)
      right_inv := chartExtend_chartExtend hKt (hmapK' v) (fun y => (T v).apply_symm_apply y)
      contMDiff_toFun := hGv v
      contMDiff_invFun := hGv' v }
  have hΦ : ∀ x, Φ x = chartExtend I a K (fun y => T v y) x := fun x => rfl
  have hoff : ∀ x, x ∉ φ.symm '' K → Φ x = x := fun x hx => by
    rw [hΦ]
    exact chartExtend_of_notMem hx
  refine ⟨Φ, ?_, fun x hx => ?_, fun o => ?_, ?_⟩
  · rw [hΦ, chartExtend_of_mem_source (hidK v) (mem_extChartAt_source a)]
    have h1 : T v c = c + v :=
      hTtr v (hvn.le.trans (min_le_left _ _)) c (mem_closedBall_self (by positivity))
    have h2 : c + v = φ b := by rw [hv]; abel
    show φ.symm (T v c) = b
    rw [h1, h2]
    exact φ.left_inv hbs
  · apply hoff
    rintro ⟨y, hy, rfl⟩
    exact hx (hRsub (hKR hy)).2
  · exact Orientation.preserves_of_eq_off_chartBall o (ρ := R / 2) (R := R) (by positivity)
      (by linarith) hRt (f := Φ.toHomeomorph) (hGv v) (hGv' v) hoff
  · -- the pushes along the multiples of `v` join the identity to the push along `v`
    let Ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
      { toFun := chartExtend I a K (fun y => T (t • v) y)
        invFun := chartExtend I a K (fun y => (T (t • v)).symm y)
        left_inv := chartExtend_chartExtend hKt (hmapK _) (fun y => (T (t • v)).symm_apply_apply y)
        right_inv := chartExtend_chartExtend hKt (hmapK' _)
          (fun y => (T (t • v)).apply_symm_apply y)
        contMDiff_toFun := hGv _
        contMDiff_invFun := hGv' _ }
    refine IsSmoothlyIsotopicRefl.of_family (Ψ := Ψ) ?_ (fun x => ?_) fun x => ?_
    · exact hG.comp (((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)
    · show chartExtend I a K (fun y => T ((0 : ℝ) • v) y) x = x
      rw [zero_smul]
      simp only [hT0]
      unfold chartExtend
      split_ifs with h
      · exact φ.left_inv h.1
      · rfl
    · show chartExtend I a K (fun y => T ((1 : ℝ) • v) y) x = Φ x
      rw [one_smul]
      rfl

/-- **Homogeneity of a connected open set.**  Let `W` be a connected open set of interior points
of a finite-dimensional Hausdorff manifold.  For any two points `a` and `b` of `W` there is a
diffeomorphism of the manifold which maps `a` to `b`, fixes every point outside `W` and
preserves every orientation. -/
theorem exists_diffeomorph_apply_eq_of_isPreconnected {W : Set M} (hWo : IsOpen W)
    (hW : IsPreconnected W) (hWi : ∀ x ∈ W, I.IsInteriorPoint x) {a b : M} (ha : a ∈ W)
    (hb : b ∈ W) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, φ a = b ∧ (∀ x, x ∉ W → φ x = x) ∧
      (∀ o : Orientation I M, o.Preserves o φ) ∧
      IsSmoothlyIsotopicRefl φ := by
  refine hW.induction₂' (fun x y => ∃ φ : M ≃ₘ⟮I, I⟯ M, φ x = y ∧ (∀ z, z ∉ W → φ z = z) ∧
    (∀ o : Orientation I M, o.Preserves o φ) ∧ IsSmoothlyIsotopicRefl φ)
    (fun x hx => ?_) ?_ ha hb
  · have h := eventually_exists_diffeomorph_apply_eq (hWi x hx) (hWo.mem_nhds hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h] with y hy
    obtain ⟨φ, hφ, hφW, hφo, hφi⟩ := hy
    refine ⟨⟨φ, hφ, hφW, hφo, hφi⟩, φ.symm, ?_, fun z hz => ?_, fun o => ?_,
      hφi.symm⟩
    · rw [← hφ]
      exact φ.symm_apply_apply x
    · rw [← congrArg φ.symm (hφW z hz), φ.symm_apply_apply]
    · exact (hφo o).of_inverse φ.apply_symm_apply (φ.contMDiff.mdifferentiable (by simp))
        (φ.symm.contMDiff.mdifferentiable (by simp))
  · rintro x y z - - - ⟨φ, hφ, hφW, hφo, hφi⟩ ⟨ψ, hψ, hψW, hψo, hψi⟩
    refine ⟨φ.trans ψ, ?_, fun w hw => ?_, fun o => ?_, hφi.trans hψi⟩
    · show ψ (φ x) = z
      rw [hφ, hψ]
    · show ψ (φ w) = w
      rw [hφW w hw, hψW w hw]
    · exact (hψo o).comp (hφo o) (ψ.contMDiff.mdifferentiable (by simp))
        (φ.contMDiff.mdifferentiable (by simp))

/-! ### Removing finitely many points -/

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- In dimension at least two, an interior point `p` of a manifold has, inside every
neighbourhood, an open neighbourhood `N` such that `N` without `p` is preconnected: the image in
a chart of a small ball without its centre. -/
theorem exists_isOpen_isPreconnected_diff_singleton (hE : 1 < Module.rank ℝ E) {p : M}
    (hp : I.IsInteriorPoint p) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ N : Set M, IsOpen N ∧ p ∈ N ∧ N ⊆ O ∧ IsPreconnected (N \ {p}) := by
  have h1 : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) := by
    have h := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hp)] at h
  have h2 : (extChartAt I p).symm ⁻¹' O ∈ 𝓝 (extChartAt I p p) := extChartAt_preimage_mem_nhds hO
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
  refine ⟨(extChartAt I p).symm '' ball (extChartAt I p p) r, ?_,
    ⟨_, mem_ball_self hr, extChartAt_to_inv p⟩, ?_, ?_⟩
  · rw [(extChartAt I p).symm_image_eq_source_inter_preimage fun y hy => (hball hy).1]
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      isOpen_ball
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2
  · have h3 : (extChartAt I p).symm '' ball (extChartAt I p p) r \ {p} =
        (extChartAt I p).symm '' (ball (extChartAt I p p) r \ {extChartAt I p p}) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        refine ⟨y, ⟨hy, fun h => hx ?_⟩, rfl⟩
        rw [mem_singleton_iff] at h ⊢
        rw [h]
        exact extChartAt_to_inv p
      · rintro ⟨y, ⟨hy, hyp⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, fun h => hyp ?_⟩
        rw [mem_singleton_iff] at h ⊢
        have h4 := congrArg (extChartAt I p) h
        rwa [(extChartAt I p).right_inv (hball hy).1] at h4
    rw [h3]
    exact (Metric.isPreconnected_ball_diff_center hE _ _).image _
      ((continuousOn_extChartAt_symm p).mono fun y hy => (hball hy.1).1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **Finitely many points do not disconnect.**  In dimension at least two, a connected open set
of interior points of a Hausdorff manifold stays connected when finitely many points are
removed. -/
theorem isPreconnected_diff_finite (hE : 1 < Module.rank ℝ E) {W : Set M} (hWo : IsOpen W)
    (hW : IsPreconnected W) (hWi : ∀ x ∈ W, I.IsInteriorPoint x) {F : Set M} (hF : F.Finite) :
    IsPreconnected (W \ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using hW
  | @insert p F hpF hF ih =>
    have h1 : W \ insert p F = (W \ F) \ {p} := by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      tauto
    rw [h1]
    by_cases hpW : p ∈ W
    · have hO : W \ F ∈ 𝓝 p := (hWo.sdiff hF.isClosed).mem_nhds ⟨hpW, hpF⟩
      obtain ⟨N, hN, hpN, hNO, hN'⟩ :=
        exists_isOpen_isPreconnected_diff_singleton hE (hWi p hpW) hO
      exact ih.diff_singleton_of_isOpen hN hNO hpN hN'
    · have h2 : (W \ F) \ {p} = W \ F := by
        ext x
        simp only [mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
        rintro ⟨hx, -⟩ rfl
        exact hpW hx
      rw [h2]
      exact ih

/-! ### Moving finitely many points -/

/-- **Moving a point past a finite set.**  Let `W` be a connected open set of interior points
of a Hausdorff manifold of finite dimension at least two, `F` a finite set, and `a`, `b` two
points of `W` outside `F`.  There is a diffeomorphism of the manifold which maps `a` to `b`,
fixes every point outside `W` and every point of `F`, and preserves every orientation. -/
theorem exists_diffeomorph_apply_eq_of_finite (hE : 1 < finrank ℝ E) {W : Set M}
    (hWo : IsOpen W) (hW : IsPreconnected W) (hWi : ∀ x ∈ W, I.IsInteriorPoint x) {F : Set M}
    (hF : F.Finite) {a b : M} (ha : a ∈ W \ F) (hb : b ∈ W \ F) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, φ a = b ∧ (∀ x, x ∉ W → φ x = x) ∧ (∀ x ∈ F, φ x = x) ∧
      (∀ o : Orientation I M, o.Preserves o φ) ∧
      IsSmoothlyIsotopicRefl φ := by
  obtain ⟨φ, hφ, hφW, hφo, hφi⟩ := exists_diffeomorph_apply_eq_of_isPreconnected
    (hWo.sdiff hF.isClosed)
    (isPreconnected_diff_finite (one_lt_rank_of_one_lt_finrank hE) hWo hW hWi hF)
    (fun x hx => hWi x hx.1) ha hb
  exact ⟨φ, hφ, fun x hx => hφW x fun h => hx h.1, fun x hx => hφW x fun h => h.2 hx, hφo,
    hφi⟩

/-- **Moving finitely many points.**  Let `W` be a connected open set of interior points of a
Hausdorff manifold of finite dimension at least two, and let `x i` and `y i` be two families,
over the same finite index set, of distinct points of `W`.  There is a diffeomorphism of the
manifold which maps `x i` to `y i` for every `i`, fixes every point outside `W` and preserves
every orientation. -/
theorem exists_diffeomorph_forall_apply_eq_of_isPreconnected (hE : 1 < finrank ℝ E) {W : Set M}
    (hWo : IsOpen W) (hW : IsPreconnected W) (hWi : ∀ x ∈ W, I.IsInteriorPoint x) {ι : Type*}
    [Finite ι] {x y : ι → M} (hx : Injective x) (hy : Injective y) (hxW : ∀ i, x i ∈ W)
    (hyW : ∀ i, y i ∈ W) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ i, φ (x i) = y i) ∧ (∀ z, z ∉ W → φ z = z) ∧
      (∀ o : Orientation I M, o.Preserves o φ) ∧
      IsSmoothlyIsotopicRefl φ := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ i ∈ s, φ (x i) = y i) ∧
      (∀ z, z ∉ W → φ z = z) ∧ (∀ o : Orientation I M, o.Preserves o φ) ∧
      IsSmoothlyIsotopicRefl φ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl I M ∞, fun i hi => absurd hi (Finset.notMem_empty i),
        fun z _ => rfl, fun o => Orientation.Preserves.id o, IsSmoothlyIsotopicRefl.refl⟩
    | insert j s hj ih =>
      obtain ⟨φ, hφ, hφW, hφo, hφi⟩ := ih
      have hmem : φ (x j) ∈ W := by
        by_contra h
        have h1 : φ (x j) = x j := φ.injective (hφW _ h)
        rw [h1] at h
        exact h (hxW j)
      have hF : (y '' (s : Set ι)).Finite := s.finite_toSet.image y
      have haF : φ (x j) ∉ y '' (s : Set ι) := by
        rintro ⟨i, hi, hyi⟩
        have h1 : φ (x i) = φ (x j) := (hφ i hi).trans hyi
        exact hj (hx (φ.injective h1) ▸ hi)
      have hbF : y j ∉ y '' (s : Set ι) := by
        rintro ⟨i, hi, hyi⟩
        exact hj (hy hyi ▸ hi)
      obtain ⟨ψ, hψ, hψW, hψF, hψo, hψi⟩ := exists_diffeomorph_apply_eq_of_finite hE hWo hW hWi
        hF ⟨hmem, haF⟩ ⟨hyW j, hbF⟩
      refine ⟨φ.trans ψ, fun i hi => ?_, fun z hz => ?_, fun o => ?_,
        hφi.trans hψi⟩
      · show ψ (φ (x i)) = y i
        rcases Finset.mem_insert.1 hi with rfl | his
        · exact hψ
        · rw [hφ i his]
          exact hψF _ ⟨i, his, rfl⟩
      · show ψ (φ z) = z
        rw [hφW z hz, hψW z hz]
      · exact (hψo o).comp (hφo o) (ψ.contMDiff.mdifferentiable (by simp))
          (φ.contMDiff.mdifferentiable (by simp))
  obtain ⟨φ, hφ, hφW, hφo, hφi⟩ := key Finset.univ
  exact ⟨φ, fun i => hφ i (Finset.mem_univ i), hφW, hφo, hφi⟩

/-- **Moving finitely many points of a connected manifold.**  Let `M` be a connected Hausdorff
manifold without boundary, of finite dimension at least two, and let `x i` and `y i` be two
families, over the same finite index set, of distinct points of `M`.  There is a diffeomorphism
of `M` which maps `x i` to `y i` for every `i` and preserves every orientation. -/
theorem exists_diffeomorph_forall_apply_eq [PreconnectedSpace M] (hE : 1 < finrank ℝ E)
    (hM : ∀ x : M, I.IsInteriorPoint x) {ι : Type*} [Finite ι] {x y : ι → M} (hx : Injective x)
    (hy : Injective y) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, (∀ i, φ (x i) = y i) ∧ (∀ o : Orientation I M, o.Preserves o φ) ∧
      IsSmoothlyIsotopicRefl φ := by
  obtain ⟨φ, hφ, -, hφo, hφi⟩ := exists_diffeomorph_forall_apply_eq_of_isPreconnected hE
    isOpen_univ isPreconnected_univ (fun x _ => hM x) hx hy (fun i => mem_univ _)
    (fun i => mem_univ _)
  exact ⟨φ, hφ, hφo, hφi⟩

end Manifold
