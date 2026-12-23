import Canon.Other.Proofs.Lemmas.Manifold.PL
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Coordinates of piecewise-linear manifolds near a compact set

Charts, faded out piecewise linearly, give a piecewise-linear map from a piecewise-linear manifold
to a Euclidean space which is injective against a compact neighbourhood of a given compact set
and has affine inverses on finitely many pieces. When the model is a convex polyhedron, such as a
half-space, the image of this neighbourhood is a finite union of convex polyhedra.
-/

open Set Topology Metric
open scoped Manifold

namespace Canon

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The maximum of two real piecewise-affine functions is piecewise affine. -/
theorem IsPiecewiseAffineOn.max {f g : E → ℝ} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun y ↦ max (f y) (g y)) s := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    (hf.1.domRestrict.max hg.1.domRestrict), fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, A ∪ B, hA.union hB, fun y hy ↦ ?_⟩
  rcases max_choice (f y) (g y) with h | h <;> simp only [h]
  · obtain ⟨a, ha, hya⟩ := hUA y hy.1
    exact ⟨a, .inl ha, hya⟩
  · obtain ⟨b, hb, hyb⟩ := hVB y hy.2
    exact ⟨b, .inr hb, hyb⟩

/-- The minimum of two real piecewise-affine functions is piecewise affine. -/
theorem IsPiecewiseAffineOn.min {f g : E → ℝ} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun y ↦ min (f y) (g y)) s := by
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    (hf.1.domRestrict.min hg.1.domRestrict), fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, A ∪ B, hA.union hB, fun y hy ↦ ?_⟩
  rcases min_choice (f y) (g y) with h | h <;> simp only [h]
  · obtain ⟨a, ha, hya⟩ := hUA y hy.1
    exact ⟨a, .inl ha, hya⟩
  · obtain ⟨b, hb, hyb⟩ := hVB y hy.2
    exact ⟨b, .inr hb, hyb⟩

/-- A map into a finite power of the line is piecewise affine when its components are. -/
theorem isPiecewiseAffineOn_pi {ι : Type*} [Fintype ι] {f : E → ι → ℝ}
    (hf : ∀ i, IsPiecewiseAffineOn (fun y ↦ f y i) s) : IsPiecewiseAffineOn f s := by
  refine ⟨continuousOn_pi.2 fun i ↦ (hf i).1, fun x hx ↦ ?_⟩
  choose U hU A hA hUA using fun i ↦ (hf i).2 x hx
  refine ⟨⋂ i, U i, Filter.iInter_mem.2 hU,
    (fun a : ι → E →ᴬ[ℝ] ℝ ↦ ContinuousAffineMap.mk (AffineMap.pi fun i ↦ (a i : E →ᵃ[ℝ] ℝ))
      (continuous_pi fun i ↦ (a i).continuous)) '' Set.pi univ A,
    (Set.Finite.pi hA).image _, fun y hy ↦ ?_⟩
  choose a ha hya using fun i ↦ hUA i y (mem_iInter.1 hy i)
  exact ⟨_, mem_image_of_mem _ fun i _ ↦ ha i, funext hya⟩

end Affine

/-- The piecewise-linear cut-off on `ℝᵈ`: `1` on the unit cube, `0` outside its double. -/
noncomputable def cubeFade {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  max 0 (min 1 (2 - ‖u‖))

/-- The `j`-th coordinate faded out by `cubeFade`. -/
noncomputable def cubeCoord {d : ℕ} (j : Fin d) (u : Fin d → ℝ) : ℝ :=
  max (-cubeFade u) (min (cubeFade u) (u j))

/-- The cut-off and the faded coordinates together. -/
noncomputable def cubeChart {d : ℕ} (o : Option (Fin d)) (u : Fin d → ℝ) : ℝ :=
  o.elim (cubeFade u) fun j ↦ cubeCoord j u

/-- On the unit cube the cut-off is one. -/
theorem cubeChart_none {d : ℕ} {u : Fin d → ℝ} (hu : ‖u‖ ≤ 1) : cubeChart none u = 1 := by
  simp [cubeChart, cubeFade, min_eq_left (show (1 : ℝ) ≤ 2 - ‖u‖ by linarith)]

/-- The cut-off is one only on the unit cube. -/
theorem norm_le_one_of_cubeChart_none {d : ℕ} {u : Fin d → ℝ} (hu : cubeChart none u = 1) :
    ‖u‖ ≤ 1 := by
  by_contra! h
  have : cubeFade u < 1 := max_lt one_pos ((min_le_right _ _).trans_lt (by linarith))
  exact this.ne hu

/-- On the unit cube the faded coordinates are the coordinates. -/
theorem cubeChart_some {d : ℕ} (j : Fin d) {u : Fin d → ℝ} (hu : ‖u‖ ≤ 1) :
    cubeChart (some j) u = u j := by
  have h := abs_le.1 ((Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm u j).trans hu))
  have h1 : cubeFade u = 1 := cubeChart_none hu
  change max (-cubeFade u) (min (cubeFade u) (u j)) = u j
  rw [h1, min_eq_right h.2, max_eq_right h.1]

/-- Outside the double cube the cut-off and faded coordinates vanish. -/
theorem cubeChart_of_two_le {d : ℕ} (o : Option (Fin d)) {u : Fin d → ℝ} (hu : 2 ≤ ‖u‖) :
    cubeChart o u = 0 := by
  have h0 : cubeFade u = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  rcases o with - | j
  · exact h0
  · simp [cubeChart, cubeCoord, h0]

/-- The sup norm of a finite power of the line takes at each point the value of one of finitely
many linear functions. -/
theorem exists_finite_selection_norm (d : ℕ) :
    ∃ A : Set ((Fin d → ℝ) →ᴬ[ℝ] ℝ), A.Finite ∧ ∀ u, ∃ a ∈ A, ‖u‖ = a u := by
  let p : Fin d → (Fin d → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).toContinuousAffineMap
  refine ⟨insert (ContinuousAffineMap.const ℝ (Fin d → ℝ) (0 : ℝ)) (range p ∪ range fun j ↦ -p j),
    ((finite_range _).union (finite_range _)).insert _, fun u ↦ ?_⟩
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · exact ⟨_, mem_insert _ _, by simp [Subsingleton.elim u 0]⟩
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ |u j|) Finset.univ_nonempty
  have : ‖u‖ = |u j| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ hj i (Finset.mem_univ i))
    ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm u j))
  rcases abs_choice (u j) with h | h
  · exact ⟨_, mem_insert_of_mem _ (.inl ⟨j, rfl⟩), by simp [p, this, h]⟩
  · exact ⟨_, mem_insert_of_mem _ (.inr ⟨j, rfl⟩), by simp [p, this, h]⟩

/-- The cut-off and the faded coordinates are piecewise affine. -/
theorem isPiecewiseAffineOn_cubeChart {d : ℕ} (o : Option (Fin d)) (s : Set (Fin d → ℝ)) :
    IsPiecewiseAffineOn (cubeChart o) s := by
  let p : Fin d → (Fin d → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).toContinuousAffineMap
  have hnorm : IsPiecewiseAffineOn (fun u : Fin d → ℝ ↦ 2 - ‖u‖) s := by
    obtain ⟨A, hA, hAu⟩ := exists_finite_selection_norm d
    refine isPiecewiseAffineOn_of_selection (by fun_prop)
      ((fun a ↦ ContinuousAffineMap.const ℝ (Fin d → ℝ) (2 : ℝ) - a) '' A) (hA.image _) fun u _ ↦ ?_
    obtain ⟨a, ha, hua⟩ := hAu u
    exact ⟨_, mem_image_of_mem _ ha, by simp [hua]⟩
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : Fin d → ℝ ↦ c) s := fun c ↦
    (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ c) s).congr
      fun _ _ ↦ rfl
  have hfade : IsPiecewiseAffineOn (cubeFade (d := d)) s := (hc 0).max ((hc 1).min hnorm)
  rcases o with - | j
  · exact hfade
  have hneg : IsPiecewiseAffineOn (fun u ↦ -cubeFade u) s :=
    (isPiecewiseAffineOn_continuousAffineMap
      (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).comp hfade (mapsTo_univ _ _)
  exact hneg.max (hfade.min (isPiecewiseAffineOn_continuousAffineMap (p j) s))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsPLManifold I M]

omit [FiniteDimensional ℝ E] in
/-- The change between two charts of the atlas of a piecewise-linear manifold, read in the vector
space, is piecewise affine. -/
theorem isPiecewiseAffineOn_extend_transition {e c : OpenPartialHomeomorph M H}
    (he : e ∈ atlas H M) (hc : c ∈ atlas H M) :
    IsPiecewiseAffineOn (c.extend I ∘ (e.extend I).symm)
      ((e.extend I).target ∩ (e.extend I).symm ⁻¹' c.source) := by
  refine ((mem_plGroupoid_iff.1 ((plGroupoid I).compatible he hc)).1.mono ?_).congr ?_
  · rintro z ⟨hz, hzc⟩
    rw [OpenPartialHomeomorph.extend_target] at hz
    exact ⟨⟨hz.1, by simpa using hzc⟩, hz.2⟩
  · exact fun z _ ↦ by simp

/-- Around each point of a piecewise-linear manifold there are faded chart coordinates: functions
on the manifold, piecewise affine in every chart, which near the point are the chart followed by
an affine isomorphism, with values in the unit cube. -/
theorem exists_fadedCoordinates (x : M) :
    ∃ T : E ≃ᴬ[ℝ] (Fin (Module.finrank ℝ E) → ℝ),
      ∃ φ : M → Option (Fin (Module.finrank ℝ E)) → ℝ,
        Continuous φ ∧
        (∀ e ∈ atlas H M,
          IsPiecewiseAffineOn (φ ∘ (e.extend I).symm) (e.extend I).target) ∧
        IsCompact {y | y ∈ (chartAt H x).source ∧ ‖T (extChartAt I x y)‖ ≤ 1} ∧
        {y | y ∈ (chartAt H x).source ∧ ‖T (extChartAt I x y)‖ ≤ 1} ∈ 𝓝 x ∧
        range I ∩ T ⁻¹' closedBall 0 1 ⊆ (extChartAt I x).target ∧
        (∀ y, φ y none = 1 → y ∈ (chartAt H x).source ∧ ‖T (extChartAt I x y)‖ ≤ 1) ∧
        ∀ y ∈ (chartAt H x).source, ‖T (extChartAt I x y)‖ ≤ 1 →
          φ y none = 1 ∧ ∀ j, φ y (some j) = T (extChartAt I x y) j := by
  classical
  let d := Module.finrank ℝ E
  let b : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let p := extChartAt I x x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > (0 : ℝ), ∀ u : Fin d → ℝ, ‖u‖ ≤ δ → ‖b.symm u‖ < ε := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1
      (b.symm.continuous.continuousAt (x := (0 : Fin d → ℝ))) ε hε
    exact ⟨δ / 2, half_pos hδ, fun u hu ↦ by
      simpa using h (x := u) (by simpa using hu.trans_lt (half_lt_self hδ))⟩
  let T : E ≃ᴬ[ℝ] (Fin d → ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ E (-p)).trans
      ((b.trans (ContinuousLinearEquiv.smulLeft
        (Units.mk0 (2 / δ) (by positivity) : ℝˣ))).toContinuousAffineEquiv)
  have hcv : ∀ z, ContinuousAffineEquiv.constVAdd ℝ E (-p) z = -p + z := fun _ ↦ rfl
  have hT : ∀ z, T z = (2 / δ) • b (z - p) := fun z ↦ by
    simp [T, hcv, sub_eq_neg_add, Units.smul_def]
    
  have hTp : T p = 0 := by simp [hT]
  have htarget : range I ∩ T ⁻¹' closedBall 0 2 ⊆ (extChartAt I x).target := by
    rintro z ⟨hzI, hz⟩
    refine hball ⟨?_, hzI⟩
    rw [mem_preimage, mem_closedBall_zero_iff, hT, norm_smul, Real.norm_of_nonneg
      (by positivity)] at hz
    have : ‖b (z - p)‖ ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hz
      linarith
    simpa [dist_eq_norm, p] using hδb _ this
  let c := chartAt H x
  let S : ℝ → Set M := fun r ↦ (extChartAt I x).symm '' (range I ∩ T ⁻¹' closedBall 0 r)
  have hS : ∀ r ≤ (2 : ℝ), IsCompact (S r) ∧
      S r = {y | y ∈ c.source ∧ ‖T (extChartAt I x y)‖ ≤ r} := by
    intro r hr
    have hsub : range I ∩ T ⁻¹' closedBall 0 r ⊆ (extChartAt I x).target :=
      (inter_subset_inter_right _ (preimage_mono (closedBall_subset_closedBall hr))).trans htarget
    refine ⟨(((T.toHomeomorph.isCompact_preimage).2 (isCompact_closedBall _ _)).inter_left
      I.isClosed_range).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hsub), ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := (extChartAt I x).map_target (hsub hz)
      rw [extChartAt_source] at this
      refine ⟨this, ?_⟩
      rw [(extChartAt I x).right_inv (hsub hz)]
      simpa using hz.2
    · rintro ⟨hy, hyr⟩
      rw [← extChartAt_source I] at hy
      exact ⟨_, ⟨extChartAt_target_subset_range (I := I) x ((extChartAt I x).map_source hy),
        by simpa using hyr⟩, (extChartAt I x).left_inv hy⟩
  let φ : M → Option (Fin d) → ℝ := fun y o ↦
    if y ∈ c.source then cubeChart o (T (extChartAt I x y)) else 0
  have hzero : ∀ y, y ∉ S 2 → φ y = 0 := by
    intro y hy
    rw [(hS 2 le_rfl).2] at hy
    funext o
    by_cases hyc : y ∈ c.source
    · simp only [φ, if_pos hyc]
      exact cubeChart_of_two_le o (not_le.1 fun h ↦ hy ⟨hyc, h⟩).le
    · simp [φ, if_neg hyc]
  have hopen : IsOpen (S 2)ᶜ := (hS 2 le_rfl).1.isClosed.isOpen_compl
  have hPA : ∀ o, IsPiecewiseAffineOn (fun z ↦ cubeChart o (T z)) (univ : Set E) := fun o ↦
    (isPiecewiseAffineOn_cubeChart o univ).comp
      (isPiecewiseAffineOn_continuousAffineMap T.toContinuousAffineMap univ) (mapsTo_univ _ _)
  refine ⟨T, φ, continuous_pi fun o ↦ continuous_iff_continuousAt.2 fun y ↦ ?_, fun e he ↦ ?_,
    (hS 1 one_le_two).2 ▸ (hS 1 one_le_two).1, ?_,
    (inter_subset_inter_right _ (preimage_mono (closedBall_subset_closedBall one_le_two))).trans
      htarget, fun y hy ↦ ?_, fun y hy hy1 ↦ ?_⟩
  · by_cases hy : y ∈ S 2
    · rw [(hS 2 le_rfl).2] at hy
      refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (c.open_source.mem_nhds hy.1)
        fun z hz ↦ (if_pos hz).symm)
      exact ((hPA o).1.continuousAt Filter.univ_mem).comp
        (continuousAt_extChartAt' (by simpa using hy.1))
    · refine continuousAt_const.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hy)
        fun z hz ↦ (congrFun (hzero z hz) o).symm)
  · refine isPiecewiseAffineOn_pi fun o ↦ isPiecewiseAffineOn_of_locally fun z hz ↦ ?_
    have hcont := e.continuousOn_extend_symm (I := I)
    by_cases hy : (e.extend I).symm z ∈ S 2
    · rw [(hS 2 le_rfl).2] at hy
      obtain ⟨v, hv, hveq⟩ := continuousOn_iff'.1 hcont _ c.open_source
      refine ⟨v, hv, (hveq.subset ⟨hy.1, hz⟩).1, ?_⟩
      have hsub : (e.extend I).target ∩ v ⊆
          (e.extend I).target ∩ (e.extend I).symm ⁻¹' c.source :=
        fun w hw ↦ ⟨hw.1, (hveq.superset ⟨hw.2, hw.1⟩).1⟩
      refine (((hPA o).comp (isPiecewiseAffineOn_extend_transition he (chart_mem_atlas H x))
        (mapsTo_univ _ _)).congr ?_).mono hsub
      exact fun w hw ↦ if_pos hw.2
    · obtain ⟨v, hv, hveq⟩ := continuousOn_iff'.1 hcont _ hopen
      refine ⟨v, hv, (hveq.subset ⟨hy, hz⟩).1, ?_⟩
      refine (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ))
        _).congr fun w hw ↦ ?_
      exact congrFun (hzero _ (hveq.superset ⟨hw.2, hw.1⟩).1) o
  · have hnhds : {y | ‖T (extChartAt I x y)‖ ≤ 1} ∈ 𝓝 x := by
      have hc : ContinuousAt (fun y ↦ ‖T (extChartAt I x y)‖) x :=
        (T.continuous.continuousAt.comp (continuousAt_extChartAt x)).norm
      exact hc.preimage_mem_nhds
        (Iic_mem_nhds (by rw [show T (extChartAt I x x) = 0 from hTp]; simp))
    exact Filter.inter_mem (chart_source_mem_nhds H x) hnhds
  · by_cases hyc : y ∈ c.source
    · simp only [φ, if_pos hyc] at hy
      exact ⟨hyc, norm_le_one_of_cubeChart_none hy⟩
    · simp [φ, if_neg hyc] at hy
  · simp only [φ, c, if_pos hy]
    exact ⟨cubeChart_none hy1, fun j ↦ cubeChart_some j hy1⟩

/-- A compact set of a piecewise-linear manifold whose model is a convex polyhedron has a compact
neighbourhood `N` with a continuous map `Φ` to a finite power of the line, piecewise affine in
every chart, injective against `N`, such that `Φ '' N` is a union of finitely many convex
polyhedra on each of which the inverse of `Φ` is affine in some chart. -/
theorem exists_polyhedral_coordinates {LI : Finset (E →ᴬ[ℝ] ℝ)}
    (hI : range I = halfSpaceInter LI) {K : Set M} (hK : IsCompact K) :
    ∃ (ι : Type) (_ : Fintype ι) (Φ : M → ι → ℝ) (N : Set M),
      IsCompact N ∧ K ⊆ interior N ∧ Continuous Φ ∧
      (∀ e ∈ atlas H M, IsPiecewiseAffineOn (Φ ∘ (e.extend I).symm) (e.extend I).target) ∧
      (∀ y ∈ N, ∀ z, Φ y = Φ z → y = z) ∧
      ∃ P : Set (Finset ((ι → ℝ) →ᴬ[ℝ] ℝ)), P.Finite ∧
        Φ '' N = ⋃ Q ∈ P, halfSpaceInter Q ∧
        ∀ Q ∈ P, ∃ x : M, ∃ L : (ι → ℝ) →ᴬ[ℝ] E, ∀ y ∈ N, Φ y ∈ halfSpaceInter Q →
          y ∈ (chartAt H x).source ∧ L (Φ y) = extChartAt I x y := by
  classical
  choose T φ hφc hφe hcomp hnhds htgt hone hcore using fun x : M ↦
    exists_fadedCoordinates (I := I) x
  let core : M → Set M := fun x ↦
    {y | y ∈ (chartAt H x).source ∧ ‖T x (extChartAt I x y)‖ ≤ 1}
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x ↦ interior (core x))
    fun x _ ↦ interior_mem_nhds.2 (hnhds x)
  let d := Module.finrank ℝ E
  let e : Fin t.card ≃ t := t.equivFin.symm
  let ι := Fin t.card × Option (Fin d)
  let Φ : M → ι → ℝ := fun y i ↦ φ (e i.1) y i.2
  let N : Set M := ⋃ x ∈ t, core x
  have hΦe : ∀ e' ∈ atlas H M,
      IsPiecewiseAffineOn (Φ ∘ (e'.extend I).symm) (e'.extend I).target := fun e' he' ↦
    isPiecewiseAffineOn_pi fun i ↦ by
      exact ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin d) ↦ ℝ)
          i.2).toContinuousAffineMap univ).comp (hφe (e i.1) e' he') (mapsTo_univ _ _))
  -- the affine inverse on the core of each centre
  let L : ∀ x ∈ t, (ι → ℝ) →ᴬ[ℝ] E := fun x hx ↦
    (T x).symm.toContinuousAffineMap.comp (ContinuousLinearMap.pi fun j : Fin d ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ)
        (e.symm ⟨x, hx⟩, some j)).toContinuousAffineMap
  have hL : ∀ x (hx : x ∈ t), ∀ y ∈ core x, L x hx (Φ y) = extChartAt I x y := by
    intro x hx y hy
    have : (fun j ↦ Φ y (e.symm ⟨x, hx⟩, some j)) = T x (extChartAt I x y) := by
      funext j
      simp only [Φ, Equiv.apply_symm_apply]
      exact (hcore x y hy.1 hy.2).2 j
    change (T x).symm (fun j ↦ Φ y (e.symm ⟨x, hx⟩, some j)) = _
    rw [this, ContinuousAffineEquiv.symm_apply_apply]
  have hinj : ∀ y ∈ N, ∀ z, Φ y = Φ z → y = z := by
    intro y hy z hyz
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    have hz : z ∈ core x := hone x z <| by
      have := congrFun hyz (e.symm ⟨x, hx⟩, none)
      simp only [Φ, Equiv.apply_symm_apply] at this
      exact this ▸ (hcore x y hy.1 hy.2).1
    refine (extChartAt I x).injOn (by simpa using hy.1) (by simpa using hz.1) ?_
    rw [← hL x hx y hy, ← hL x hx z hz, hyz]
  -- inequalities for the part of the model over each core
  let cube : M → Finset (E →ᴬ[ℝ] ℝ) := fun x ↦ LI ∪
    ((Finset.univ.image fun j : Fin d ↦ ContinuousAffineMap.const ℝ E (1 : ℝ) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).toContinuousAffineMap.comp
        (T x).toContinuousAffineMap) ∪
    Finset.univ.image fun j : Fin d ↦ ContinuousAffineMap.const ℝ E (1 : ℝ) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).toContinuousAffineMap.comp
        (T x).toContinuousAffineMap)
  have hcube : ∀ x, halfSpaceInter (cube x) = range I ∩ T x ⁻¹' closedBall 0 1 := by
    intro x
    ext z
    simp [cube, hI, halfSpaceInter, or_imp, forall_and, pi_norm_le_iff_of_nonneg zero_le_one,
      Real.norm_eq_abs, abs_le, neg_le_iff_add_nonneg', d, and_comm]
  have hpieces : ∀ x : M, ∃ P : Set (Finset (E →ᴬ[ℝ] ℝ)), P.Finite ∧
      (∀ z ∈ halfSpaceInter (cube x), ∃ Q ∈ P, z ∈ halfSpaceInter Q) ∧
      ∀ Q ∈ P, ∃ g : E →ᴬ[ℝ] (ι → ℝ), EqOn (Φ ∘ (extChartAt I x).symm) g
        (halfSpaceInter (cube x) ∩ halfSpaceInter Q) := fun x ↦
    ((hΦe _ (chart_mem_atlas H x)).mono ((hcube x).subset.trans (htgt x))
      ).exists_polyhedral_cover (convex_halfSpaceInter _) <| hcube x ▸
        ((T x).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)).inter_left
          I.isClosed_range
  choose P hPfin hPcov g hg using hpieces
  -- the polyhedron of each piece: points sent by the inverse into the piece and fixed by `g ∘ L`
  let poly : ∀ x ∈ t, ∀ Q ∈ P x, Finset ((ι → ℝ) →ᴬ[ℝ] ℝ) := fun x hx Q hQ ↦
    let w : ι → (ι → ℝ) →ᴬ[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).toContinuousAffineMap.comp
        ((g x Q hQ).comp (L x hx) - ContinuousAffineMap.id ℝ (ι → ℝ))
    ((cube x ∪ Q).image fun ℓ ↦ ℓ.comp (L x hx)) ∪
      (Finset.univ.image w ∪ Finset.univ.image fun i ↦ -w i)
  have hpoly : ∀ x (hx : x ∈ t) Q (hQ : Q ∈ P x) v, v ∈ halfSpaceInter (poly x hx Q hQ) ↔
      L x hx v ∈ halfSpaceInter (cube x) ∩ halfSpaceInter Q ∧ g x Q hQ (L x hx v) = v := by
    intro x hx Q hQ v
    simp only [poly, halfSpaceInter_union, mem_inter_iff]
    refine and_congr ?_ ?_
    · simp [halfSpaceInter, or_imp, forall_and]
    · simp [halfSpaceInter, le_antisymm_iff, Pi.le_def, and_comm]
  have himage : ∀ x (hx : x ∈ t) Q (hQ : Q ∈ P x),
      halfSpaceInter (poly x hx Q hQ) ⊆ Φ '' core x := by
    intro x hx Q hQ v hv
    obtain ⟨hv1, hv2⟩ := (hpoly x hx Q hQ v).1 hv
    have hmem := hcube x ▸ hv1.1
    have ht' := htgt x hmem
    refine ⟨(extChartAt I x).symm (L x hx v), ⟨?_, ?_⟩, ?_⟩
    · simpa using (extChartAt I x).map_target ht'
    · rw [(extChartAt I x).right_inv ht']
      simpa using hmem.2
    · exact ((hg x Q hQ) hv1).trans hv2
  refine ⟨ι, inferInstance, Φ, N, t.isCompact_biUnion fun x _ ↦ hcomp x, fun y hy ↦ ?_,
    continuous_pi fun i ↦ (continuous_apply i.2).comp (hφc _), hΦe, hinj,
    ⋃ x : t, ⋃ Q : P x.1, {poly x.1 x.2 Q.1 Q.2}, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht hy)
    exact interior_mono (subset_iUnion₂ (s := fun z (_ : z ∈ t) ↦ core z) x hx) hy
  · exact finite_iUnion fun x ↦
      have := (hPfin x.1).to_subtype
      finite_iUnion fun _ ↦ finite_singleton _
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
      have hys : y ∈ (extChartAt I x).source := by simpa using hy.1
      have hz : extChartAt I x y ∈ halfSpaceInter (cube x) := by
        rw [hcube]
        exact ⟨extChartAt_target_subset_range (I := I) x ((extChartAt I x).map_source hys),
          by simpa using hy.2⟩
      obtain ⟨Q, hQ, hzQ⟩ := hPcov x _ hz
      refine mem_iUnion₂.2 ⟨_, mem_iUnion₂.2 ⟨⟨x, hx⟩, ⟨Q, hQ⟩, rfl⟩, ?_⟩
      rw [hpoly, hL x hx y hy]
      refine ⟨⟨hz, hzQ⟩, ?_⟩
      rw [← hg x Q hQ ⟨hz, hzQ⟩, Function.comp_apply, (extChartAt I x).left_inv hys]
    · rintro v hv
      obtain ⟨_, hQ', hv⟩ := mem_iUnion₂.1 hv
      obtain ⟨x, Q, rfl⟩ := mem_iUnion₂.1 hQ'
      exact image_mono (subset_iUnion₂ (s := fun z (_ : z ∈ t) ↦ core z) x.1 x.2)
        (himage x.1 x.2 Q.1 Q.2 hv)
  · rintro _ hQ'
    obtain ⟨x, Q, rfl⟩ := mem_iUnion₂.1 hQ'
    refine ⟨x, L x.1 x.2, fun y hy hyQ ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := himage x.1 x.2 Q.1 Q.2 hyQ
    obtain rfl := hinj y hy z hzy.symm
    exact ⟨hz.1, hL x.1 x.2 y hz⟩

/-- The closed Euclidean half-space is a convex polyhedron. -/
theorem exists_range_modelEuclideanHalfSpace_eq (n : ℕ) [NeZero n] :
    ∃ L : Finset (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ), range (𝓡∂ n) = halfSpaceInter L :=
  ⟨{(EuclideanSpace.proj (0 : Fin n)).toContinuousAffineMap}, by
    ext y
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [halfSpaceInter]⟩

end Canon
