/-
The surfaces of a rigid current near closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentDirection
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.EndParts
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingPoint
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitGraph

/-!
# The surfaces of a rigid current

The surfaces of a rigid current are its curve and the cylinders over the closed orbits of
multiplicity one. They are disjoint, and their linearised equations are bounded. A function on the
product with compact support sees the translation of the curve.

## Main results

* `SeibergWitten.VortexSurface.IsCurrentGraphs.iUnion_image_eq`: the points of the surfaces.
* `SeibergWitten.VortexSurface.IsCurrentGraphs.pairwise_disjoint`: the surfaces are disjoint.
* `SeibergWitten.VortexSurface.IsCurrentGraphs.exists_norm_graphPart_le`: the equations are bounded.
* `SeibergWitten.VortexSurface.IsCurrentGraphs.exists_isTestField`: a weight for the translation.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold Manifold3 Set
open MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Orbit

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}
  {C : NormalGraph α J X E} {T : LinearTube e} {A : ℝ → ℂ →L[ℝ] ℂ} {p q : C.curve.Domain}

/-- The cylinder over a closed orbit. -/
theorem IsOrbitGraph.image_eq (h : IsOrbitGraph C T A p q) :
    C.map '' C.curve.interior = univ ×ˢ T.orbit := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_univ _, ⟨_, rfl, (congrArg Prod.snd (h.map_eq z hz)).symm⟩⟩
  · rintro ⟨s, _⟩ ⟨-, ⟨t, w⟩, rfl : w = 0, rfl⟩
    have hτ := T.period_pos.ne'
    set ζ : ℂ := ⟨s / T.period, t / T.period⟩
    have h1 : chartAt ℂ p p + exp (-(2 * Real.pi * ((1 : ℤˣ) : ℤ) * ζ)) ∈ (chartAt ℂ p).target :=
      h.chart_eq.2 ▸ mem_univ _
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h1
    have h2 : endMap C.curve p 1 ζ ∈ C.curve.interior := by
      have h2 := (chartAt ℂ p).map_target h1
      rw [h.chart_eq.1] at h2
      have h3 := endMap_eq C.curve p 1 ζ
      refine fun h4 => ?_
      rw [h.punctures_eq, h3] at h4
      rcases h4 with h4 | h4
      · have h5 := ((chartAt ℂ p).right_inv h1).symm.trans (congrArg (chartAt ℂ p) h4)
        simp [exp_ne_zero] at h5
      · exact h2 h4
    refine ⟨_, h2, (h.map_eq _ h2).trans ?_⟩
    rw [hn]
    have h0 (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
    refine Prod.ext ?_ ((T.eq_iff _ _ (h0 _) (h0 t)).2 ⟨rfl, n, ?_⟩)
    · simp [ζ, mul_div_cancel₀ _ hτ]
    · simp [ζ]
      field_simp
      ring

end Orbit

section Current

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y} {ι : Type*}
  {T : ι → LinearTube e} {d : OrientationData α J} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ}
  {p m : Set Y →₀ ℕ} {D : RigidCurrent d α' X E T B η l p m} {n : ℕ}
  {G : Fin (n + 1) → NormalGraph α J X E} {i : Fin n → ι}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Closed orbits with disjoint tubes. -/
theorem disjoint_orbit
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {i j : ι} (hij : i ≠ j) : Disjoint (T i).orbit (T j).orbit :=
  have h1 (i : ι) : (T i).orbit ⊆ (T i).image (T i).radius := image_mono fun x hx => by
    have hx : x.2 = 0 := hx
    simpa [hx] using (T i).radius_pos
  (hTd hij).mono (h1 i) (h1 j)

/-- The curve of a current and the cylinders over its orbits are disjoint. -/
theorem pairwise_disjoint_image (h0 : (G 0).map '' (G 0).curve.interior = D.graphCurve.image)
    {A : Fin n → ℝ → ℂ →L[ℝ] ℂ} (hG : ∀ j, ∃ p q, IsOrbitGraph (G j.succ) (T (i j)) (A j) p q)
    (hi : Function.Injective i) (hr : ∀ j, D.rest (T (i j)).orbit ≠ 0)
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) :
    Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
      ((G j).map '' (G j).curve.interior) := by
  have h1 (j : Fin n) : (G j.succ).map '' (G j.succ).curve.interior = univ ×ˢ (T (i j)).orbit := by
    obtain ⟨p, q, h1⟩ := hG j
    exact h1.image_eq
  have h2 (j : Fin n) : Disjoint ((G 0).map '' (G 0).curve.interior)
      ((G j.succ).map '' (G j.succ).curve.interior) := by
    rw [h1, h0]
    exact D.disjoint _ (Finsupp.mem_support_iff.2 (hr j))
  intro j j' hj
  induction j using Fin.cases with
  | zero =>
    induction j' using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j' => exact h2 j'
  | succ j =>
    induction j' using Fin.cases with
    | zero => exact (h2 j).symm
    | succ j' =>
      rw [h1, h1]
      exact disjoint_prod.2 (.inr (disjoint_orbit hTd fun h3 => hj (congrArg _ (hi h3))))

variable (h : IsCurrentGraphs D G i) (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hX : IsInvariantStructure X)

include h hα hJ hX

theorem IsCurrentGraphs.image_zero :
    (G 0).map '' (G 0).curve.interior = D.graphCurve.image := by
  rw [h.zero_eq hα hJ hX]
  exact D.image_graph

/-- The points of the surfaces of a current. -/
theorem IsCurrentGraphs.iUnion_image_eq : ⋃ j, (G j).map '' (G j).curve.interior =
    D.graphCurve.image ∪ {x | ∃ i t, D.rest (T i).orbit = 1 ∧ x.2 = T i (t, 0)} := by
  have h0 (j : Fin n) : (G j.succ).map '' (G j.succ).curve.interior = univ ×ˢ (T (i j)).orbit := by
    obtain ⟨p, q, h1⟩ := h.exists_isOrbitGraph j
    exact h1.image_eq
  ext x
  rw [mem_iUnion, Fin.exists_fin_succ, h.image_zero hα hJ hX]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    rw [h0] at hj
    obtain ⟨-, ⟨t, w⟩, rfl : w = 0, hw⟩ := hj
    exact ⟨i j, t, (h.mem_range_iff _).1 ⟨j, rfl⟩, hw.symm⟩
  · rintro ⟨i', t, hi', ht⟩
    obtain ⟨j, rfl⟩ := (h.mem_range_iff i').2 hi'
    exact ⟨j, (h0 j).ge ⟨mem_univ _, _, rfl, ht.symm⟩⟩

/-- The surfaces of a current are disjoint. -/
theorem IsCurrentGraphs.pairwise_disjoint
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) :
    Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
      ((G j).map '' (G j).curve.interior) :=
  pairwise_disjoint_image (h.image_zero hα hJ hX) h.exists_isOrbitGraph h.injective
    (fun j => by simp [(h.mem_range_iff _).1 ⟨j, rfl⟩]) hTd

end Current

/-- The part of the product off cylinders over closed orbits. -/
theorem isOpen_iInter_orbit {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Finite ι] {T : ι → LinearTube e}
    (s : Set ι) : IsOpen (⋂ i ∈ s, ((univ : Set ℝ) ×ˢ (T i).orbit)ᶜ) :=
  (toFinite s).isOpen_biInter fun i _ => by
    have h1 : (T i).orbit = T i '' {p | ‖p.2‖ ≤ 0} := by simp [LinearTube.orbit]
    exact (isClosed_univ.prod (h1 ▸ (T i).isClosed_image_le (T i).radius_pos)).isOpen_compl

/-- A function with compact support that is positive at a point. -/
theorem exists_isTestField_pos {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω) {p : ℝ × Y} (hp : p ∈ Ω) :
    ∃ χ : ℝ → Y → ℝ, IsTestField Ω χ ∧ (∀ t y, 0 ≤ χ t y) ∧ 0 < χ p.1 p.2 := by
  obtain ⟨V, hV, hpV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure isCompact_singleton hΩ
    (singleton_subset_iff.2 hp)
  obtain ⟨f, hf, hfs, hf0⟩ := hV.exists_contMDiff_support_eq (𝓘(ℝ, ℝ).prod (𝓡 3))
  refine ⟨fun t y => f (t, y), ⟨hfs, ?_, ?_⟩, fun t y => hf0 _, (hf0 p).lt_of_ne' ?_⟩
  · exact hVc.of_isClosed_subset (isClosed_tsupport _) (closure_mono hf.subset)
  · exact (closure_mono hf.subset).trans hVΩ
  · exact hf.ge (hpV rfl)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}

include hP hα hn

/-- The part of the equation that is not complex linear is bounded at an end. -/
private theorem exists_eventually_norm_graphPart_le (hJ : IsCompatibleStructure α J) (δ : ℝ)
    {C : NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : ι} {m : ℕ} {θ a : ℝ}
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {p : C.curve.Domain}
    (h : HasTubeEnd C (T i) (m * (T i).period) θ a u p) : ∃ K, ∀ᶠ z in 𝓝[≠] p,
      ‖graphPart α J (leftMul (P.isLocalFrameOn 0) v) R.addition C.curve C.frame C.field C.function
        δ z‖ ≤ K := by
  have hB : Continuous (framedLoop (m * (T i).period) θ u fun t => R.flow i (1, t)) := by
    have h1 := (R.contDiff_flow i).continuous
    have h2 := hu.continuous
    have h3 := hu.continuous_deriv (by simp)
    unfold framedLoop
    fun_prop
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-(1 / 2) : ℝ) (1 / 2))
    hB.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num))
  refine ⟨K + ‖(δ * (m * (T i).period) : ℂ)‖ + 1, ?_⟩
  filter_upwards [h.eventually_norm_graphPart_sub_le hP hα hn hJ δ one_pos] with z hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := hz w
  have h2 := hK _ (im_endCoordinate_mem C.curve p (C.side p) z)
  set A := framedLoop (m * (T i).period) θ u (fun t => R.flow i (1, t))
    (endCoordinate C.curve p (C.side p) z).im
  have h3 := (A.le_of_opNorm_le h2 w)
  have h4 := (A.le_of_opNorm_le h2 (I * w))
  rw [norm_mul, norm_I, one_mul] at h4
  have h5 := norm_sub_norm_le (endTurn C.curve p (C.side p) (C.turn p) z * graphPart α J (leftMul
    (P.isLocalFrameOn 0) v) R.addition C.curve C.frame C.field C.function δ z w)
      (1 / 2 * (A w + I * A (I * w)) + δ * (m * (T i).period) * w)
  rw [norm_mul, norm_endTurn, one_mul] at h5
  have h8 := norm_add_le (1 / 2 * (A w + I * A (I * w))) (δ * (m * (T i).period) * w)
  rw [norm_mul _ w] at h8
  have h6 : ‖1 / 2 * (A w + I * A (I * w))‖ ≤ K * ‖w‖ := by
    rw [norm_mul]
    have h7 := norm_add_le (A w) (I * A (I * w))
    rw [norm_mul, norm_I, one_mul] at h7
    norm_num
    linarith
  linarith

/-- **The part of the equation that is not complex linear** is bounded on the surfaces of a
current. -/
theorem IsCurrentGraphs.exists_norm_graphPart_le (hJ : IsRegularStructure α J) (δ : ℝ)
    {k : Fin R.card} {n : ℕ}
    {G : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι}
    (h : IsCurrentGraphs (R.current k) G i) (j : Fin (n + 1)) :
    ∃ K, ∀ z ∈ (G j).curve.interior, ‖graphPart α J (leftMul (P.isLocalFrameOn 0) v) R.addition
      (G j).curve (G j).frame (G j).field (G j).function δ z‖ ≤ K := by
  have hX := isInvariantStructure_leftMul hP.isReebFrame
  refine VortexSurface.exists_norm_graphPart_le hP.isReebFrame.contMDiff (G j) δ ?_
  induction j using Fin.cases with
  | zero =>
    rw [h.zero_eq hα hJ.1 hX]
    intro p hp
    obtain ⟨a, ha⟩ := exists_hasTubeEnd hP hα hn hJ R hX k hp
    exact exists_eventually_norm_graphPart_le hP hα hn hJ.1 δ ((R.current k).twist_spec p hp).1 ha
  | succ j =>
    intro p hp
    obtain ⟨q, q', h1⟩ := h.exists_isOrbitGraph j
    exact exists_eventually_norm_graphPart_le hP hα hn hJ.1 δ (m := 1) (u := 1) contDiff_const
      (by simpa using h1.hasTubeEnd p hp)

variable [Finite ι]

/-- A weight that sees the translation of a current. -/
theorem IsCurrentGraphs.exists_isTestField (hJ : IsRegularStructure α J) (hL : L < L₁)
    {k : Fin R.card} {n : ℕ}
    {G : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι}
    (h : IsCurrentGraphs (R.current k) G i) {u : (y : Y) → TangentSpace (𝓡 3) y} {m : ι → ℕ}
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ p, IsSectionAt (P.isLocalFrameOn 0) u v T m
      (R.current k).graphCurve.image σ p) :
    let Ω : Set (ℝ × Y) := ⋂ i ∈ {i | 1 < (R.current k).rest (T i).orbit}, (univ ×ˢ (T i).orbit)ᶜ
    ∃ χ : ℝ → Y → ℝ, IsTestField Ω χ ∧ (∀ t y, 0 ≤ χ t y) ∧
      (∃ t y, σ t y = 0 ∧ 0 < χ t y ∧ deriv (fun s => σ s y) t ≠ 0) ∧
      ∃ z ∈ (G 0).curve.interior, 0 < χ ((G 0).map z).1 ((G 0).map z).2 ∧ ∀ b,
        curveDeriv (moved R.addition (G 0).curve
          (frameSection α J (G 0).curve (G 0).frame (G 0).function ())) z b ≠ (1, 0) := by
  intro Ω
  have hX := isInvariantStructure_leftMul hP.isReebFrame
  obtain ⟨z, hz, hz1⟩ := VortexPosition.exists_forall_curveDeriv_ne hα hn hP hL hJ R k
  obtain ⟨z', hz', rfl⟩ := (R.current k).bijOn.surjOn hz
  have hΩ : IsOpen Ω := isOpen_iInter_orbit _
  have hzΩ : (R.current k).graphCurve.map ((R.current k).chart z') ∈ Ω := by
    refine mem_iInter₂.2 fun i hi h1 => disjoint_left.1 ((R.current k).disjoint _
      (Finsupp.mem_support_iff.2 (zero_lt_one.trans hi).ne')) ⟨_, hz, rfl⟩ h1
  obtain ⟨χ, hχ, hχ0, hχz⟩ := exists_isTestField_pos hΩ hzΩ
  obtain ⟨-, hT2, -, -, hC, -⟩ := (R.current k).isTamedCurve
  refine ⟨χ, hχ, hχ0, ⟨_, _, ?_, hχz, deriv_ne_zero_of_isSectionAt hP.isReebFrame.dotProduct_self hσ
    hz hC ((R.current k).injective_curveDeriv _ hz) hz1⟩, ?_⟩
  · exact (hσ _).eventually_eq_zero_iff.self_of_nhds.2 (.inl ⟨_, hz, rfl⟩)
  · rw [h.zero_eq hα hJ.1 hX]
    refine ⟨z', hz', ?_, fun b => ?_⟩
    · exact hχz.trans_eq (by rw [(R.current k).isCarried.map_apply z' hz']; rfl)
    · have : T1Space ((R.current k).graph R.addition (R.current k).function).Domain :=
        inferInstanceAs (T1Space (R.current k).curve.Domain)
      have h1 := (R.current k).isCarried.curveDeriv_eq hC ⟨hz',
        ((R.current k).toNormalGraph hα hJ.1 hX).injective_curveDeriv hz'⟩ b
      exact h1.trans_ne (hz1 _)

end SeibergWitten.VortexSurface
