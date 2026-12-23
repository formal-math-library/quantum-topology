/-
The intersection number of two maps with tubes is invariant when both are moved.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Homotopy
import Canon.Lemmas.Surface.CircleIntersection

/-!
# Intersection numbers of maps with tubes

Let `f` and `g` move by homotopies constant off compact sets, the end of the first and the start
of the second being cores of tubes, and let all intersections with the tubes stay in compact
sets.  Moving `f` against a generic pushoff of `g`, and `g` against a generic pushoff of `f`,
shows that transverse ends have the same intersection number.

## Main results

* `Manifold.intersectionNumber_eq_of_homotopic_cores`: both maps moving.
* `Manifold.intersectionNumber_eq_of_homotopic_cores_of_compactSpace`: compact sources.
-/

open Set Filter Module Metric Function MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}

omit [IsManifold IA ∞ A] in
/-- A smooth function with values in `[0, 1]` and compact support which is one near a given
compact set. -/
theorem exists_contMDiff_eventually_eq_one [IsManifold IA ∞ A] [T2Space A] {K : Set A}
    (hK : IsCompact K) :
    ∃ φ : A → ℝ, ContMDiff IA 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ a, φ a ∈ Icc (0 : ℝ) 1) ∧
      (∃ K', IsCompact K' ∧ ∀ a ∉ K', φ a = 0) ∧ ∀ a ∈ K, φ =ᶠ[𝓝 a] fun _ => 1 := by
  choose ψ _ using fun a : A =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := IA) a).mem_iff.1 (univ_mem (f := 𝓝 a))
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun a => interior {y | ψ a y = 1})
    fun a _ => interior_mem_nhds.2 (ψ a).eventuallyEq_one
  have h01 : ∀ a y, 0 ≤ 1 - ψ a y ∧ 1 - ψ a y ≤ 1 := fun a y =>
    ⟨by linarith [(ψ a).le_one (x := y)], by linarith [(ψ a).nonneg (x := y)]⟩
  refine ⟨fun y => 1 - ∏ a ∈ t, (1 - ψ a y),
    contMDiff_const.sub (contMDiff_finsetProd fun a _ => contMDiff_const.sub (ψ a).contMDiff),
    fun y => ⟨sub_nonneg.2 (Finset.prod_le_one (fun a _ => (h01 a y).1) fun a _ => (h01 a y).2),
      sub_le_self _ (Finset.prod_nonneg fun a _ => (h01 a y).1)⟩,
    ⟨⋃ a ∈ t, tsupport (ψ a), t.isCompact_biUnion fun a _ => (ψ a).hasCompactSupport,
      fun y hy => ?_⟩, fun y hy => ?_⟩
  · have h1 : ∀ a ∈ t, 1 - ψ a y = 1 := fun a ha => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (mem_biUnion ha h), sub_zero]
    simp [Finset.prod_eq_one h1]
  · obtain ⟨a, ha, hay⟩ := mem_iUnion₂.1 (ht hy)
    filter_upwards [mem_interior_iff_mem_nhds.1 hay] with z hz
    have h0 : ∏ b ∈ t, (1 - ψ b z) = 0 :=
      Finset.prod_eq_zero ha (by rw [show ψ a z = 1 from hz, sub_self])
    simp [h0]

omit [FiniteDimensional ℝ EN] in
/-- The intersection number depends on the first map only near the pairs, if no others appear. -/
theorem intersectionNumber_congr {f f' : A → N} {g : B → N} {U : Set A} (hU : IsOpen U)
    (heq : EqOn f f' U) (hf : ∀ a b, f a = g b → a ∈ U) (hf' : ∀ a b, f' a = g b → a ∈ U) :
    intersectionNumber oA oB oN f g = intersectionNumber oA oB oN f' g := by
  refine finsum_congr fun p => ?_
  by_cases hp : p.1 ∈ U
  · exact intersectionSign_congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hp) heq)
  · rw [intersectionSign_of_ne fun h => hp (hf _ _ h),
      intersectionSign_of_ne fun h => hp (hf' _ _ h)]

omit [FiniteDimensional ℝ EA] [NormedSpace ℝ EA] in
/-- What holds on a closed ball holds near every point of the open ball. -/
theorem eventually_norm_le {P : EA → Prop} {δ : ℝ} {w : EA} (hw : ‖w‖ < δ)
    (h : ∀ u, ‖u‖ ≤ δ → P u) : ∀ᶠ u in 𝓝 w, P u :=
  ((isOpen_lt continuous_norm continuous_const).eventually_mem
    (show w ∈ {u : EA | ‖u‖ < δ} from hw)).mono fun u hu => h u (le_of_lt hu)

/-- **Homotopy invariance for maps with tubes**: `F` is a tube of the end of the first homotopy
and `G` one of the start of the second; if all pairs stay in compact sets, transverse ends have
the same intersection number. -/
theorem intersectionNumber_eq_of_homotopic_cores [IA.Boundaryless] [IB.Boundaryless]
    [Nontrivial EA] [Nontrivial EB] [T2Space A] [T2Space B] [T2Space N]
    {F : A × EB → N} (hF : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, EB)) IN ∞ F)
    {G : B × EA → N} (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G)
    {Hf : ℝ × A → N} (hHf : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ Hf) {Kf : Set A}
    (hKf : IsCompact Kf) (hHKf : ∀ t, ∀ a ∉ Kf, Hf (t, a) = Hf (0, a))
    {Hg : ℝ × B → N} (hHg : ContMDiff (𝓘(ℝ, ℝ).prod IB) IN ∞ Hg) {Kg : Set B}
    (hKg : IsCompact Kg) (hHKg : ∀ t, ∀ b ∉ Kg, Hg (t, b) = Hg (0, b))
    (hf₁ : ∀ a, Hf (1, a) = F (a, 0)) (hg₀ : ∀ b, Hg (0, b) = G (b, 0))
    {LA : Set A} {LB : Set B} (hLA : IsCompact LA) (hLB : IsCompact LB) {δ : ℝ} (hδ : 0 < δ)
    (hLf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b w, ‖w‖ ≤ δ → Hf (t, a) = G (b, w) →
      a ∈ interior LA ∧ b ∈ interior LB)
    (hLg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b a v, ‖v‖ ≤ δ → Hg (t, b) = F (a, v) →
      b ∈ interior LB ∧ a ∈ interior LA)
    (hLFG : ∀ b a w v, ‖w‖ ≤ δ → ‖v‖ ≤ δ → G (b, w) = F (a, v) →
      b ∈ interior LB ∧ a ∈ interior LA)
    (htr₀ : Transverse IA IB IN (fun a => Hf (0, a)) fun b => Hg (0, b))
    (htr₁ : Transverse IA IB IN (fun a => Hf (1, a)) fun b => Hg (1, b)) :
    intersectionNumber oA oB oN (fun a => Hf (0, a)) (fun b => Hg (0, b)) =
      intersectionNumber oA oB oN (fun a => Hf (1, a)) fun b => Hg (1, b) := by
  let : MeasurableSpace EA := borel EA
  have : BorelSpace EA := ⟨rfl⟩
  let : MeasurableSpace EB := borel EB
  have : BorelSpace EB := ⟨rfl⟩
  have hf : ∀ t, ContMDiff IA IN ∞ fun a => Hf (t, a) := fun t =>
    hHf.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ∀ t, ContMDiff IB IN ∞ fun b => Hg (t, b) := fun t =>
    hHg.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hintA : ∀ {a}, a ∈ interior LA → a ∈ LA := fun h => interior_subset h
  have hintB : ∀ {b}, b ∈ interior LB → b ∈ LB := fun h => interior_subset h
  -- a generic pushoff of `g`
  obtain ⟨Z, hZ, hZtr⟩ := exists_null_forall_transverse (Measure.addHaar (G := EA)) oB oN hG
    (hf 1) hLA hLB δ
  have hw := eventually_intersectionNumber_pushoff_eq (oA := oA) (oB := oB) (oN := oN)
    (v₀ := 0) hG (hf 0) hLA hLB
    (by
      filter_upwards [closedBall_mem_nhds (0 : EA) hδ] with w hw a b h
      exact (hLf 0 h0 a b w (mem_closedBall_zero_iff.1 hw) h).imp hintA hintB)
    (fun a b h => hLf 0 h0 a b 0 (by simpa using hδ.le) h)
    (by simpa only [← hg₀] using htr₀)
  obtain ⟨ε, hε, hwε⟩ := Metric.eventually_nhds_iff_ball.1 hw
  obtain ⟨w, hwb, hwZ⟩ : ∃ w ∈ ball (0 : EA) (min ε δ), w ∉ Z := by
    by_contra hall
    push Not at hall
    exact (measure_ball_pos _ (0 : EA) (lt_min hε hδ)).ne' (measure_mono_null hall hZ)
  have hwδ : ‖w‖ < δ := (mem_ball_zero_iff.1 hwb).trans_le (min_le_right _ _)
  obtain ⟨hw₀, hweq⟩ := hwε w (ball_subset_ball (min_le_left _ _) hwb)
  have hw₁ : Transverse IA IB IN (fun a => Hf (1, a)) fun b => G (b, w) :=
    hZtr w hwδ.le hwZ fun a b h => (hLf 1 h1 a b w hwδ.le h).imp hintA hintB
  have hstep₁ := intersectionNumber_pushoff_eq_of_homotopy (oA := oA) (oB := oB) (oN := oN) hG
    hHf hKf hHKf hLA hLB
    (eventually_norm_le hwδ fun u hu t ht a b h => hLf t ht a b u hu h) hw₀ hw₁
  -- a generic pushoff of `f`
  have hsw₁ := htr₁.symm
  have hsw₂ := hw₁.symm
  simp only [hf₁] at hsw₁ hsw₂
  obtain ⟨Z', hZ', hZtr'⟩ := exists_null_forall_transverse (Measure.addHaar (G := EB)) oA oN hF
    (hg 0) hLB hLA δ
  have hv₁ := eventually_intersectionNumber_pushoff_eq (oA := oB) (oB := oA) (oN := oN)
    (v₀ := 0) hF (hg 1) hLB hLA
    (by
      filter_upwards [closedBall_mem_nhds (0 : EB) hδ] with v hv b a h
      exact (hLg 1 h1 b a v (mem_closedBall_zero_iff.1 hv) h).imp hintB hintA)
    (fun b a h => hLg 1 h1 b a 0 (by simpa using hδ.le) h) hsw₁
  have hv₂ := eventually_intersectionNumber_pushoff_eq (oA := oB) (oB := oA) (oN := oN)
    (v₀ := 0) hF (contMDiff_pushoff hG w) hLB hLA
    (by
      filter_upwards [closedBall_mem_nhds (0 : EB) hδ] with v hv b a h
      exact (hLFG b a w v hwδ.le (mem_closedBall_zero_iff.1 hv) h).imp hintB hintA)
    (fun b a h => hLFG b a w 0 hwδ.le (by simpa using hδ.le) h) hsw₂
  obtain ⟨ε', hε', hvε⟩ := Metric.eventually_nhds_iff_ball.1 (hv₁.and hv₂)
  obtain ⟨v, hvb, hvZ⟩ : ∃ v ∈ ball (0 : EB) (min ε' δ), v ∉ Z' := by
    by_contra hall
    push Not at hall
    exact (measure_ball_pos _ (0 : EB) (lt_min hε' hδ)).ne' (measure_mono_null hall hZ')
  have hvδ : ‖v‖ < δ := (mem_ball_zero_iff.1 hvb).trans_le (min_le_right _ _)
  obtain ⟨⟨hv1, hv1eq⟩, hv2, hv2eq⟩ := hvε v (ball_subset_ball (min_le_left _ _) hvb)
  have hv0 : Transverse IB IA IN (fun b => Hg (0, b)) fun a => F (a, v) :=
    hZtr' v hvδ.le hvZ fun b a h => (hLg 0 h0 b a v hvδ.le h).imp hintB hintA
  have hstep₂ := intersectionNumber_pushoff_eq_of_homotopy (oA := oB) (oB := oA) (oN := oN) hF
    hHg hKg hHKg hLB hLA
    (eventually_norm_le hvδ fun u hu t ht b a h => hLg t ht b a u hu h) hv0 hv1
  -- from the core of `g` to its pushoff
  obtain ⟨φ, hφ, hφ01, ⟨K', hK', hφK'⟩, hφ1⟩ :=
    exists_contMDiff_eventually_eq_one (IA := IB) hLB
  let Hw : ℝ × B → N := fun p => G (p.2, (p.1 * φ p.2) • w)
  have hcw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b, ‖(t * φ b) • w‖ ≤ δ := fun t ht b => by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 (hφ01 b).1)]
    exact (mul_le_of_le_one_left (norm_nonneg w)
      (mul_le_one₀ ht.2 (hφ01 b).1 (hφ01 b).2)).trans hwδ.le
  have hHw : ContMDiff (𝓘(ℝ, ℝ).prod IB) IN ∞ Hw :=
    hG.contMDiff.comp (contMDiff_snd.prodMk
      ((contMDiff_fst.mul (hφ.comp contMDiff_snd)).smul contMDiff_const))
  have hw0 : (fun b => Hw (0, b)) = fun b => Hg (0, b) := funext fun b => by simp [Hw, hg₀]
  set U := interior {b | φ b = 1}
  have hBU : LB ⊆ U := fun b hb => mem_interior_iff_mem_nhds.2 (hφ1 b hb)
  have hHwU : EqOn (fun b => Hw (1, b)) (fun b => G (b, w)) U := fun b hb => by
    simp [Hw, show φ b = 1 from interior_subset (s := {b | φ b = 1}) hb]
  have hw1U : ∀ b a, Hw (1, b) = F (a, v) → b ∈ U := fun b a h =>
    hBU (hintB (hLFG b a _ v (hcw 1 h1 b) hvδ.le h).1)
  have hw1 : Transverse IB IA IN (fun b => Hw (1, b)) fun a => F (a, v) := fun b a h => by
    have hb := hw1U b a h
    have e : (fun b => Hw (1, b)) =ᶠ[𝓝 b] fun b => G (b, w) :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hb) hHwU
    have hd := hv2 b a (e.eq_of_nhds.symm.trans h)
    unfold sumDeriv at hd ⊢
    rw [e.mfderiv_eq]
    exact hd
  have hstep₃ := intersectionNumber_pushoff_eq_of_homotopy (oA := oB) (oB := oA) (oN := oN) hF
    hHw hK' (fun t b hb => by simp [Hw, hφK' b hb]) hLB hLA
    (eventually_norm_le hvδ fun v' hv' t ht b a h => hLFG b a _ v' (hcw t ht b) hv' h)
    (hw0 ▸ hv0) hw1
  rw [hw0, intersectionNumber_congr isOpen_interior hHwU hw1U
    fun b a h => hBU (hintB (hLFG b a w v hwδ.le hvδ.le h).1)] at hstep₃
  -- the chain
  have hswap : ∀ g : B → N, intersectionNumber oA oB oN (fun a => Hf (1, a)) g =
      (-1) ^ (finrank ℝ EB * finrank ℝ EA) *
        intersectionNumber oB oA oN g fun a => F (a, 0) := fun g => by
    rw [intersectionNumber_swap oB oA oN g]
    simp only [hf₁]
  calc intersectionNumber oA oB oN (fun a => Hf (0, a)) (fun b => Hg (0, b))
      = intersectionNumber oA oB oN (fun a => Hf (0, a)) fun b => G (b, 0) := by simp only [hg₀]
    _ = intersectionNumber oA oB oN (fun a => Hf (1, a)) fun b => G (b, w) :=
        hweq.symm.trans hstep₁
    _ = intersectionNumber oA oB oN (fun a => Hf (1, a)) fun b => Hg (1, b) := by
        rw [hswap, hswap, ← hv2eq, ← hstep₃, hstep₂, hv1eq]

/-- **Homotopy invariance for closed sources**: maps of compact manifolds with tubes which move
by arbitrary homotopies keep the intersection number of their transverse ends. -/
theorem intersectionNumber_eq_of_homotopic_cores_of_compactSpace [IA.Boundaryless]
    [IB.Boundaryless] [Nontrivial EA] [Nontrivial EB] [CompactSpace A] [CompactSpace B]
    [T2Space A] [T2Space B] [T2Space N]
    {F : A × EB → N} (hF : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, EB)) IN ∞ F)
    {G : B × EA → N} (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G)
    {Hf : ℝ × A → N} (hHf : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ Hf)
    {Hg : ℝ × B → N} (hHg : ContMDiff (𝓘(ℝ, ℝ).prod IB) IN ∞ Hg)
    (hf₁ : ∀ a, Hf (1, a) = F (a, 0)) (hg₀ : ∀ b, Hg (0, b) = G (b, 0))
    (htr₀ : Transverse IA IB IN (fun a => Hf (0, a)) fun b => Hg (0, b))
    (htr₁ : Transverse IA IB IN (fun a => Hf (1, a)) fun b => Hg (1, b)) :
    intersectionNumber oA oB oN (fun a => Hf (0, a)) (fun b => Hg (0, b)) =
      intersectionNumber oA oB oN (fun a => Hf (1, a)) fun b => Hg (1, b) := by
  have hA : ∀ a : A, a ∈ interior (univ : Set A) := fun a => by simp
  have hB : ∀ b : B, b ∈ interior (univ : Set B) := fun b => by simp
  exact intersectionNumber_eq_of_homotopic_cores hF hG hHf isCompact_univ
    (fun _ a ha => absurd trivial ha) hHg isCompact_univ (fun _ b hb => absurd trivial hb) hf₁ hg₀
    isCompact_univ isCompact_univ one_pos (fun _ _ a b _ _ _ => ⟨hA a, hB b⟩)
    (fun _ _ b a _ _ _ => ⟨hB b, hA a⟩) (fun b a _ _ _ _ _ => ⟨hB b, hA a⟩) htr₀ htr₁

end Manifold
