/-
Balls and their volumes under almost isometric embeddings of open sets.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Geometrisation.DistanceLift
import Canon.Lemmas.Riemannian.Global.LocalComparison

/-!
# Balls under almost isometric embeddings

Let the smooth partial homeomorphism `Φ` between Riemannian manifolds `(H, g)` and `(M, h)` pull
`h` back to a form between `c² g` and `C² g`, as the embeddings of an exhaustion of a limit of
pointed manifolds do.

* `Riemannian.riemannianEDist_map_le`: a ball in the domain is mapped into the ball with `C` times
  the radius.
* `Riemannian.exists_preimage_of_riemannianEDist_lt`: its image contains the ball with `c` times
  the radius.
* `Riemannian.volumeMeasure_image_le`, `volumeMeasure_image_le_of_subset`,
  `mul_volumeMeasure_le_image`: the volume of the image of a
  compact set is at most `Cⁿ` and at least `cⁿ` times its volume.
* `Riemannian.volumeMeasure_ball_le_mul`, `mul_volumeMeasure_le_ball`: so the volumes of balls
  compare.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [IsManifold (𝓡 n) ∞ H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph H M} {p : H} {R : ℝ≥0∞}

/-- **Balls map into balls.** Where the pullback of `h` is at most `C² g`, the distance of the
images is at most `C` times the distance from the centre of a ball contained in the domain. -/
theorem riemannianEDist_map_le (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x ∈ Φ.source, ∀ v, Global.comapForm h Φ x v v ≤ C ^ 2 * g.inner x v v)
    (hsub : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ y, Manifold.riemannianEDist (𝓡 n) p y < R → y ∈ Φ.source)
    {q : H}
    (hq : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) p q < R) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) (Φ p) (Φ q)) ≤ ENNReal.ofReal C *
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) p q) := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  refine ENNReal.le_mul_of_forall_lt (Or.inr hq.ne_top) (Or.inl ENNReal.ofReal_ne_top)
    fun C' hC' d hd => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt (lt_min hd hq)
  have hmaps : MapsTo γ (Icc 0 1) Φ.source := fun t ht => by
    refine hsub _ (lt_of_le_of_lt ?_ (hlen.trans_le (min_le_right _ _)))
    exact (Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl
      ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)
  have hσ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 (Φ ∘ γ) (Icc 0 1) :=
    (hΦ.of_le (by simp)).comp hγ hmaps
  refine le_trans ?_ (mul_le_mul' hC'.le (hlen.le.trans (min_le_left _ _)))
  refine (Manifold.riemannianEDist_le_pathELength hσ (by simp [hγ0]) (by simp [hγ1])
    zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  have htI : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hx : γ t ∈ Φ.source := hmaps (mem_of_mem_nhds htI)
  have hd' : mfderiv 𝓘(ℝ) (𝓡 n) (Φ ∘ γ) t =
      (mfderiv (𝓡 n) (𝓡 n) Φ (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡 n) γ t) :=
    mfderiv_comp t ((hΦ.contMDiffAt (Φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hγ.contMDiffAt htI).mdifferentiableAt one_ne_zero)
  rw [enorm_tangentSpace_eq h, enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul hC, hd']
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (hle _ hx _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  rfl

/-- **Balls are covered.** Where the pullback of `h` is at least `c² g`, a point at distance less
than `c R` from the image of the centre is the image of a point at distance less than `R`, if the
closed ball of radius `R` lies in a compact subset of the domain. -/
theorem exists_preimage_of_riemannianEDist_lt [T2Space M]
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) {c : ℝ} (hc : 0 < c)
    (hle : ∀ x ∈ Φ.source, ∀ v, c ^ 2 * g.inner x v v ≤ Global.comapForm h Φ x v v)
    {K : Set H} (hK : IsCompact K) (hKΦ : K ⊆ Φ.source)
    (hsub : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ y, Manifold.riemannianEDist (𝓡 n) p y < R → y ∈ K)
    {z : M}
    (hz : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) (Φ p) z < ENNReal.ofReal c * R) :
    letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ q, Manifold.riemannianEDist (𝓡 n) p q < R ∧ Φ q = z := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hbij : ∀ x ∈ Φ.source, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) Φ x) := fun x hx => by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) Φ x
    have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv =>
      by_contra fun h0 => by
        have h1 := (mul_pos (pow_pos hc 2) (g.pos x v h0)).trans_le (hle x hx v)
        have h2 : Global.comapForm h Φ x v v = h.inner (Φ x) (L v) (L v) := rfl
        rw [hv] at h2
        have h3 : h.inner (Φ x) (0 : TangentSpace (𝓡 n) (Φ x)) 0 = 0 := by simp
        exact h1.ne' (h2.trans h3)
    exact ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩
  set B := {y | Manifold.riemannianEDist (𝓡 n) p y < R}
  set S := {z | Manifold.riemannianEDist (𝓡 n) (Φ p) z < ENNReal.ofReal c * R}
  have hpS : Φ p ∈ S := by
    refine (Manifold.riemannianEDist_self (x := Φ p)).trans_lt (lt_of_le_of_lt zero_le hz)
  have hpB : p ∈ B := by
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal c * R := lt_of_le_of_lt zero_le hz
    exact (Manifold.riemannianEDist_self (x := p)).trans_lt
      (pos_iff_ne_zero.2 fun hR => by simp [hR] at h0)
  have hS : IsPreconnected S := by
    refine isPreconnected_of_forall (Φ p) fun y hy => ?_
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hy
    refine ⟨γ '' Icc 0 1, ?_, ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩,
      ⟨1, right_mem_Icc.2 zero_le_one, hγ1⟩, isPreconnected_Icc.image γ hγ.continuousOn⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ((Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl
      ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen
  have hopen : IsOpen (Φ '' B) :=
    Φ.isOpen_image_of_subset_source (Manifold.isOpen_setOf_riemannianEDist_lt p R)
      fun y hy => hKΦ (hsub y hy)
  have hclosed : IsClosed (Φ '' K) :=
    (hK.image_of_continuousOn (Φ.continuousOn.mono hKΦ)).isClosed
  have hcover : S ⊆ Φ '' B ∪ (Φ '' K)ᶜ := by
    intro y hy
    rcases em (y ∈ Φ '' K) with ⟨q, hq, rfl⟩ | h'
    · left
      refine ⟨q, ?_, rfl⟩
      have h1 := Manifold.ofReal_mul_riemannianEDist_le_of_lift Φ.open_source (hΦ.of_le (by simp))
        Φ.injOn hbij hK hKΦ hc hsub (fun x hx v => ?_) (hKΦ hq) hy
      · exact (ENNReal.mul_lt_mul_iff_right hc' ENNReal.ofReal_ne_top).1 (h1.trans_lt hy)
      · rw [enorm_tangentSpace_eq g, enorm_tangentSpace_eq h, ← ENNReal.ofReal_mul hc.le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_
          (Real.sqrt_le_sqrt (hle x (hKΦ hx) v)))
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    · exact Or.inr h'
  have hdisj : Disjoint (Φ '' B) (Φ '' K)ᶜ :=
    disjoint_compl_right_iff_subset.2 (image_mono fun y hy => hsub y hy)
  exact hS.subset_left_of_subset_union hopen hclosed.isOpen_compl hdisj hcover
    ⟨Φ p, hpS, p, hpB, rfl⟩ hz

section Volume

variable [MeasurableSpace H] [BorelSpace H] [MeasurableSpace M] [BorelSpace M]

/-- A partial homeomorphism takes Borel subsets of its domain to Borel sets. -/
theorem measurableSet_image_of_subset_source {B : Set H} (hB : MeasurableSet B)
    (hBΦ : B ⊆ Φ.source) : MeasurableSet (Φ '' B) := by
  have hr : Measurable (Φ.target.domRestrict Φ.symm) :=
    Φ.continuousOn_symm.domRestrict.measurable
  have := Φ.open_target.measurableSet.subtype_image (hr hB)
  rw [Φ.image_eq_target_inter_inv_preimage hBΦ]
  convert! this using 1
  ext y
  simp [and_comm]

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] in
/-- The volume measure of the target, transported to the domain. -/
theorem map_restrict_volumeMeasure_apply {B : Set H} (hB : MeasurableSet B)
    (hBΦ : B ⊆ Φ.source) :
    ((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm B =
      Riemannian.volumeMeasure h (Φ '' B) := by
  rw [Measure.map_apply_of_aemeasurable
    (Φ.continuousOn_symm.aemeasurable Φ.open_target.measurableSet) hB,
    Measure.restrict_apply' Φ.open_target.measurableSet, inter_comm,
    Φ.image_eq_target_inter_inv_preimage hBΦ]

/-- A compact set in the domain is cut into pieces on which both volumes are integrals in one
chart. -/
theorem exists_pieces_of_isCompact [T2Space H] (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    {K : Set H} (hK : IsCompact K) (hKΦ : K ⊆ Φ.source) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → Set H), (∀ i, MeasurableSet (s i)) ∧
      (⋃ i, s i) = univ ∧ ∀ i A, MeasurableSet A → A ⊆ s i →
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin n)) H, ∃ P : Set (EuclideanSpace ℝ (Fin n)),
          MeasurableSet P ∧ P ⊆ e.target ∩ e.symm ⁻¹' Φ.source ∧
          (((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm).restrict K A =
            ∫⁻ y in P, gramDensity (chartMetric (Global.comapForm h Φ) e y) ∧
          (Riemannian.volumeMeasure g).restrict K A =
            ∫⁻ y in P, gramDensity (chartMetric g.inner e y) := by
  rcases isEmpty_or_nonempty H with _ | hne
  · exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, Subsingleton.elim _ _,
      fun i => i.elim⟩
  set W : H → Set H := fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
    (Φ.source ∩ Φ ⁻¹' (chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)).source) with hW
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover W fun x hx =>
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.inter
      (Φ.isOpen_inter_preimage (chartAt _ _).open_source)).mem_nhds
        ⟨mem_chart_source _ x, hKΦ hx, mem_chart_source _ (Φ x)⟩
  set k := Fintype.equivFin t
  refine ⟨Option (Fin (Fintype.card t)), inferInstance,
    fun i => i.elim Kᶜ fun j => W (k.symm j), ?_, eq_univ_of_forall fun x => ?_, ?_⟩
  · rintro (_ | j)
    · exact hK.measurableSet.compl
    · exact ((chartAt _ _).open_source.inter
        (Φ.isOpen_inter_preimage (chartAt _ _).open_source)).measurableSet
  · rcases em (x ∈ K) with hx | hx
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨some (k ⟨y, hy⟩), by simpa using hxy⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  rintro (_ | j) A hA hAs
  · have hAK : A ∩ K = ∅ := subset_empty_iff.1 fun x hx => hAs hx.1 hx.2
    obtain ⟨x⟩ := hne
    refine ⟨chartAt _ x, chart_mem_atlas _ _, ∅, MeasurableSet.empty, empty_subset _, ?_, ?_⟩ <;>
      simp [Measure.restrict_apply hA, hAK]
  set x := (k.symm j : H)
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  set e' := chartAt (EuclideanSpace ℝ (Fin n)) (Φ x)
  set B := A ∩ K
  have hB : MeasurableSet B := hA.inter hK.measurableSet
  have hBe : B ⊆ e.source := fun y hy => (hAs hy.1).1
  have hBe' : MapsTo Φ B e'.source := fun y hy => (hAs hy.1).2.2
  have hBΦ : B ⊆ Φ.source := inter_subset_right.trans hKΦ
  refine ⟨e, chart_mem_atlas _ _, e '' B, ?_, ?_, ?_, ?_⟩
  · rw [e.image_eq_target_inter_inv_preimage hBe, inter_comm]
    exact measurableSet_symm_preimage_inter_target hB e
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨e.map_source (hBe hy), show e.symm (e y) ∈ Φ.source by
      rw [e.left_inv (hBe hy)]; exact hBΦ hy⟩
  · rw [Measure.restrict_apply hA, map_restrict_volumeMeasure_apply hB hBΦ]
    exact Global.volumeMeasure_image_eq_lintegral hΦ (chart_mem_atlas _ _) (chart_mem_atlas _ _)
      hB hBe hBΦ hBe' (measurableSet_image_of_subset_source hB hBΦ)
  · rw [Measure.restrict_apply hA,
      volumeMeasure_apply_of_subset_source (chart_mem_atlas _ _) hB hBe]
    simp only [chartVolumeDensity_eq]
    rfl

/-- The volume of the image of a measurable part of a compact set is at most `Cⁿ` times its
volume. -/
theorem volumeMeasure_image_le_of_subset [T2Space H] (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) {C : ℝ}
    (hC : 0 ≤ C)
    (hle : ∀ x ∈ Φ.source, ∀ v, Global.comapForm h Φ x v v ≤ C ^ 2 * g.inner x v v)
    {A K : Set H} (hK : IsCompact K) (hKΦ : K ⊆ Φ.source) (hA : MeasurableSet A) (hAK : A ⊆ K) :
    Riemannian.volumeMeasure h (Φ '' A) ≤
      ENNReal.ofReal C ^ n * Riemannian.volumeMeasure g A := by
  obtain ⟨ι, _, s, hs, hcover, hloc⟩ := exists_pieces_of_isCompact (g := g) (h := h) hΦ hK hKΦ
  have hm : (((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm).restrict K ≤
      ENNReal.ofReal (√(C ^ 2) ^ n) • (Riemannian.volumeMeasure g).restrict K := by
    refine Global.measure_le_of_cover hs hcover fun i A hA hAs => ?_
    obtain ⟨e, he, P, hP, hPW, h1, h2⟩ := hloc i A hA hAs
    rw [Measure.smul_apply, smul_eq_mul, h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hP fun y hy => ?_
    exact Global.gramDensity_le_ofReal_mul (G := chartMetric g.inner e)
      (P := chartMetric (Global.comapForm h Φ) e y) (isMetricOn_chartMetric g he) (hPW hy).1
      (fun v w => h.symm (Φ (e.symm y)) _ _) (sq_nonneg C)
      (fun v => Global.inner_apply_self_nonneg (Φ (e.symm y))
        (mfderiv (𝓡 n) (𝓡 n) Φ (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v)))
      fun v => hle (e.symm y) (hPW hy).2 (mfderiv (𝓡 n) (𝓡 n) e.symm y v)
  have := hm A
  rwa [Measure.smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
    inter_eq_left.2 hAK, map_restrict_volumeMeasure_apply hA (hAK.trans hKΦ), Real.sqrt_sq hC,
    ENNReal.ofReal_pow hC] at this

/-- The volume of the image of a compact set is at most `Cⁿ` times its volume. -/
theorem volumeMeasure_image_le [T2Space H] (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) {C : ℝ}
    (hC : 0 ≤ C)
    (hle : ∀ x ∈ Φ.source, ∀ v, Global.comapForm h Φ x v v ≤ C ^ 2 * g.inner x v v)
    {K : Set H} (hK : IsCompact K) (hKΦ : K ⊆ Φ.source) :
    Riemannian.volumeMeasure h (Φ '' K) ≤
      ENNReal.ofReal C ^ n * Riemannian.volumeMeasure g K :=
  volumeMeasure_image_le_of_subset hΦ hC hle hK hKΦ hK.measurableSet subset_rfl

/-- The volume of the image of a compact set is at least `cⁿ` times its volume. -/
theorem mul_volumeMeasure_le_image [T2Space H] (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x ∈ Φ.source, ∀ v, c ^ 2 * g.inner x v v ≤ Global.comapForm h Φ x v v)
    {K : Set H} (hK : IsCompact K) (hKΦ : K ⊆ Φ.source) :
    ENNReal.ofReal c ^ n * Riemannian.volumeMeasure g K ≤
      Riemannian.volumeMeasure h (Φ '' K) := by
  obtain ⟨ι, _, s, hs, hcover, hloc⟩ := exists_pieces_of_isCompact (g := g) (h := h) hΦ hK hKΦ
  have hm : ENNReal.ofReal (√(c ^ 2) ^ n) • (Riemannian.volumeMeasure g).restrict K ≤
      (((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm).restrict K := by
    refine Global.measure_le_of_cover hs hcover fun i A hA hAs => ?_
    obtain ⟨e, he, P, hP, hPW, h1, h2⟩ := hloc i A hA hAs
    rw [Measure.smul_apply, smul_eq_mul, h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hP fun y hy => ?_
    exact Global.ofReal_mul_gramDensity_le (G := chartMetric g.inner e)
      (P := chartMetric (Global.comapForm h Φ) e y) (isMetricOn_chartMetric g he) (hPW hy).1
      (fun v w => h.symm (Φ (e.symm y)) _ _) (sq_nonneg c)
      fun v => hle (e.symm y) (hPW hy).2 (mfderiv (𝓡 n) (𝓡 n) e.symm y v)
  have := hm K
  rwa [Measure.smul_apply, Measure.restrict_apply_self, Measure.restrict_apply_self,
    map_restrict_volumeMeasure_apply hK.measurableSet hKΦ, Real.sqrt_sq hc,
    ENNReal.ofReal_pow hc] at this

/-- **Balls of the target are at most as large**: the ball of radius `c R` about the image of the
centre has volume at most `Cⁿ` times that of a compact set containing the ball of radius `R`. -/
theorem volumeMeasure_ball_le_mul [T2Space H] [T2Space M]
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hlow : ∀ x ∈ Φ.source, ∀ v, c ^ 2 * g.inner x v v ≤ Global.comapForm h Φ x v v)
    (hup : ∀ x ∈ Φ.source, ∀ v, Global.comapForm h Φ x v v ≤ C ^ 2 * g.inner x v v)
    {K : Set H} (hK : IsCompact K) (hKΦ : K ⊆ Φ.source) {r : ℝ} (hsub : ball g p r ⊆ K) :
    Riemannian.volumeMeasure h (ball h (Φ p) (c * r)) ≤
      ENNReal.ofReal C ^ n * Riemannian.volumeMeasure g K := by
  refine (measure_mono fun z hz => ?_).trans (volumeMeasure_image_le hΦ hC hup hK hKΦ)
  obtain ⟨q, hq, rfl⟩ := exists_preimage_of_riemannianEDist_lt hΦ hc hlow hK hKΦ
    (R := ENNReal.ofReal r) (fun y hy => hsub hy)
    (z := z) (by rw [← ENNReal.ofReal_mul hc.le]; exact hz)
  exact mem_image_of_mem _ (hsub hq)

/-- **Balls of the target are at least as large**: a compact set in the ball of radius `r` in the
domain has at most `c⁻ⁿ` times the volume of the ball of radius `C r` about the image of the
centre. -/
theorem mul_volumeMeasure_le_ball [T2Space H]
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 < C)
    (hlow : ∀ x ∈ Φ.source, ∀ v, c ^ 2 * g.inner x v v ≤ Global.comapForm h Φ x v v)
    (hup : ∀ x ∈ Φ.source, ∀ v, Global.comapForm h Φ x v v ≤ C ^ 2 * g.inner x v v)
    {r : ℝ} (hball : ball g p r ⊆ Φ.source) {K : Set H} (hK : IsCompact K) (hsub : K ⊆ ball g p r) :
    ENNReal.ofReal c ^ n * Riemannian.volumeMeasure g K ≤
      Riemannian.volumeMeasure h (ball h (Φ p) (C * r)) := by
  refine (mul_volumeMeasure_le_image hΦ hc hlow hK (hsub.trans hball)).trans (measure_mono ?_)
  rintro _ ⟨q, hq, rfl⟩
  refine (riemannianEDist_map_le hΦ hC.le hup (fun y hy => hball hy) (hsub hq)).trans_lt ?_
  rw [ENNReal.ofReal_mul hC.le]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hC).ne' ENNReal.ofReal_ne_top (hsub hq)

end Volume

end Riemannian
