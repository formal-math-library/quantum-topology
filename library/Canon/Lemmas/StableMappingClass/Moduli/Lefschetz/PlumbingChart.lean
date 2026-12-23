/-
Coordinates `u v = t` near a node of a family of curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology.LefschetzFamily
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Plumbing charts

Near a critical point of a Lefschetz fibration two functions `u`, `v` with values in the unit disc
and the projection to the base are coordinates on a bidisc bundle, in which the fibre at `b` is the
curve `u v = t(b)`.

## Main definitions

* `StableMappingClass.Moduli.PlumbingChart`: the two functions, the function `t` and the points
  with given coordinates.
* `StableMappingClass.Moduli.PlumbingChart.swap`: the same with `u` and `v` exchanged.

## Main results

* `StableMappingClass.Moduli.exists_plumbingChart`
* `StableMappingClass.Moduli.PlumbingChart.isCompact_piece`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Two functions on an open set which with the projection `π` are coordinates on a neighbourhood of
a node over `b₀`, with product a function of the base. -/
structure PlumbingChart (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] {E P : Type*}
    [TopologicalSpace E] [ChartedSpace V E] [NormedAddCommGroup P] (π : E → P) (b₀ : P) where
  /-- The open set. -/
  source : Set E
  /-- The two functions. -/
  coord : Bool → E → ℂ
  /-- Their product, as a function of the base. -/
  smoothing : P → ℂ
  /-- The point over `b` with given values of the two functions. -/
  point : (Bool → ℂ) → P → E
  /-- How near to `b₀`. -/
  radius : ℝ
  radius_pos : 0 < radius
  isOpen_source : IsOpen source
  mdifferentiableOn_coord : ∀ β, MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) (coord β) source
  mul_coord : ∀ y ∈ source, coord false y * coord true y = smoothing (π y)
  smoothing_centre : smoothing b₀ = 0
  continuousOn_smoothing : ContinuousOn smoothing (ball b₀ radius)
  point_mem : ∀ u b, ‖u‖ ≤ 1 → b ∈ ball b₀ radius → u false * u true = smoothing b →
    point u b ∈ source ∧ (∀ β, coord β (point u b) = u β) ∧ π (point u b) = b
  continuousOn_point : ContinuousOn (uncurry point)
    {p | ‖p.1‖ ≤ 1 ∧ p.2 ∈ ball b₀ radius ∧ p.1 false * p.1 true = smoothing p.2}
  ext : ∀ y ∈ source, ∀ y' ∈ source, (∀ β, coord β y = coord β y') → π y = π y' → y = y'

variable {d : ℕ} {E : Type*} [TopologicalSpace E] [ChartedSpace (Fin (d + 1) → ℂ) E]
  {π : E → Fin d → ℂ}

/-- **Plumbing charts exist** near a critical point, on a small set. -/
theorem exists_plumbingChart {e : OpenPartialHomeomorph E (Fin (d + 1) → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω E)
    {c : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)} {k : Fin d}
    (hmaps : MapsTo π e.source c.source) (hec : ∀ y ∈ e.source, ∀ j, c (π y) j =
      if j = k then e y k.castSucc * e y (Fin.last d) else e y j.castSucc)
    {q : E} (hq : q ∈ e.source) (hq₀ : e q k.castSucc = 0) (hq₁ : e q (Fin.last d) = 0)
    {O : Set E} (hO : O ∈ 𝓝 q) :
    ∃ Γ : PlumbingChart (Fin (d + 1) → ℂ) π (π q), Γ.source ⊆ e.source ∩ O ∧ q ∈ Γ.source ∧
      ∃ R : ℂ, R ≠ 0 ∧ ∀ y, Γ.coord false y = e y k.castSucc / R ∧
        Γ.coord true y = e y (Fin.last d) / R := by
  have hnhds : e.target ∩ e.symm ⁻¹' interior O ∈ 𝓝 (e q) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hq)) ((e.tendsto_symm hq).eventually
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hO)))
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  have hcq : c (π q) k = 0 := by rw [hec q hq, if_pos rfl, hq₀, zero_mul]
  obtain ⟨δ, hδ, hδc⟩ := Metric.mem_nhds_iff.1 (inter_mem (c.open_source.mem_nhds (hmaps hq))
    ((c.continuousAt (hmaps hq)).preimage_mem_nhds (closedBall_mem_nhds _ hR)))
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  let vec : (Bool → ℂ) → (Fin d → ℂ) → Fin (d + 1) → ℂ := fun u b =>
    Fin.snoc (α := fun _ => ℂ) (update (c b) k (R * u false)) (R * u true)
  have hvec : ∀ u b j, vec u b j.castSucc = if j = k then R * u false else c b j := fun u b j => by
    simp only [vec, Fin.snoc_castSucc, update_apply]
  have hvecl : ∀ u b, vec u b (Fin.last d) = R * u true := fun u b => by
    simp only [vec, Fin.snoc_last]
  have hmem : ∀ u b, ‖u‖ ≤ 1 → b ∈ ball (π q) δ → vec u b ∈ closedBall (e q) R := by
    intro u b hu hb
    have hRu : ∀ β, ‖(R : ℂ) * u β‖ ≤ R := fun β => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le ((norm_le_pi_norm u β).trans hu)
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hR.le]
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Pi.sub_apply, hvecl, hq₁, sub_zero]
      exact hRu true
    · rw [Pi.sub_apply, hvec]
      split_ifs with hj
      · rw [hj, hq₀, sub_zero]
        exact hRu false
      · have h := hec q hq j
        rw [if_neg hj] at h
        rw [← h, ← Pi.sub_apply]
        exact (norm_le_pi_norm _ j).trans (mem_closedBall_iff_norm.1 (hδc hb).2)
  have hd : MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) e e.source :=
    (contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp)
  have hdj : ∀ j, MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (fun y => e y j / R) e.source :=
    fun j => by
      have h : Differentiable ℂ fun w : Fin (d + 1) → ℂ => w j / R := by
        simp only [div_eq_mul_inv]
        fun_prop
      exact h.mdifferentiable.comp_mdifferentiableOn hd
  have hpt : ∀ u b, ‖u‖ ≤ 1 → b ∈ ball (π q) δ → u false * u true = c b k / R ^ 2 →
      e.symm (vec u b) ∈ e.source ∩ interior O ∧ e (e.symm (vec u b)) = vec u b ∧
        π (e.symm (vec u b)) = b := by
    intro u b hu hb hub
    obtain ⟨h1, h2⟩ := hsub (hmem u b hu hb)
    refine ⟨⟨e.map_target h1, h2⟩, e.right_inv h1, c.injOn (hmaps (e.map_target h1)) (hδc hb).1 ?_⟩
    funext j
    rw [hec _ (e.map_target h1), e.right_inv h1, hvec, hvecl, hvec, if_pos rfl]
    split_ifs with hj
    · rw [hj]
      rw [eq_div_iff (pow_ne_zero 2 hR0)] at hub
      rw [← hub]
      ring
    · rfl
  refine ⟨⟨e.source ∩ interior O, fun β y => e y (bif β then Fin.last d else k.castSucc) / R,
    fun b => c b k / R ^ 2, fun u b => e.symm (vec u b), δ, hδ, e.open_source.inter isOpen_interior,
    fun β => (hdj _).mono inter_subset_left, fun y hy => ?_, ?_, ?_, fun u b hu hb hub => ?_, ?_,
    fun y hy y' hy' h hπ => ?_⟩, inter_subset_inter_right _ interior_subset,
    ⟨hq, mem_interior_iff_mem_nhds.2 hO⟩, R, hR0, fun y => ⟨rfl, rfl⟩⟩
  · change e y k.castSucc / R * (e y (Fin.last d) / R) = _
    rw [hec y hy.1, if_pos rfl, div_mul_div_comm, sq]
  · rw [hcq, zero_div]
  · exact ((continuous_apply k).comp_continuousOn (c.continuousOn.mono fun b hb =>
      (hδc hb).1)).div_const _
  · obtain ⟨h1, h2, h3⟩ := hpt u b hu hb hub
    refine ⟨h1, fun β => ?_, h3⟩
    rw [h2, div_eq_iff hR0]
    cases β
    · exact (hvec u b k).trans (by rw [if_pos rfl, mul_comm])
    · exact (hvecl u b).trans (mul_comm _ _)
  · have hv : ContinuousOn (uncurry vec) (univ ×ˢ ball (π q) δ) := by
      refine continuousOn_pi.2 fun j => ?_
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ((by fun_prop : Continuous fun p : (Bool → ℂ) × (Fin d → ℂ) =>
          R * p.1 true).continuousOn).congr fun p _ => hvecl p.1 p.2
      · by_cases hj : j = k
        · exact ((by fun_prop : Continuous fun p : (Bool → ℂ) × (Fin d → ℂ) =>
            R * p.1 false).continuousOn).congr fun p _ => (hvec p.1 p.2 j).trans (if_pos hj)
        · exact ((continuous_apply j).comp_continuousOn (c.continuousOn.comp continuousOn_snd
            fun p hp => (hδc hp.2).1)).congr fun p _ => (hvec p.1 p.2 j).trans (if_neg hj)
    exact e.continuousOn_symm.comp (hv.mono fun p hp => ⟨mem_univ _, hp.2.1⟩)
      fun p hp => (hsub (hmem p.1 p.2 hp.1 hp.2.1)).1
  · refine e.injOn hy.1 hy'.1 (funext fun j => ?_)
    have h' := fun β => (div_left_inj' hR0).1 (h β)
    refine Fin.lastCases (h' true) (fun j => ?_) j
    by_cases hj : j = k
    · rw [hj]
      exact h' false
    · have h1 := hec y hy.1 j
      have h2 := hec y' hy'.1 j
      rw [if_neg hj] at h1 h2
      rw [← h1, ← h2, hπ]

namespace PlumbingChart

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {E P : Type*} [TopologicalSpace E]
  [ChartedSpace V E] [NormedAddCommGroup P] {π : E → P} {b₀ : P} (Γ : PlumbingChart V π b₀)

/-- The chart with the two functions exchanged. -/
def swap : PlumbingChart V π b₀ where
  source := Γ.source
  coord β := Γ.coord !β
  smoothing := Γ.smoothing
  point u b := Γ.point (fun β => u !β) b
  radius := Γ.radius
  radius_pos := Γ.radius_pos
  isOpen_source := Γ.isOpen_source
  mdifferentiableOn_coord β := Γ.mdifferentiableOn_coord !β
  mul_coord y hy := (mul_comm _ _).trans (Γ.mul_coord y hy)
  smoothing_centre := Γ.smoothing_centre
  continuousOn_smoothing := Γ.continuousOn_smoothing
  point_mem u b hu hb hub := by
    have hu' : ‖fun β => u !β‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun β => (norm_le_pi_norm u !β).trans hu
    obtain ⟨h1, h2, h3⟩ := Γ.point_mem (fun β => u !β) b hu' hb ((mul_comm _ _).trans hub)
    exact ⟨h1, fun β => (h2 !β).trans (congrArg u (Bool.not_not β)), h3⟩
  continuousOn_point := by
    refine Γ.continuousOn_point.comp (f := fun p : (Bool → ℂ) × P => (fun β => p.1 !β, p.2))
      (by fun_prop) fun p hp => ⟨?_, hp.2.1, (mul_comm _ _).trans hp.2.2⟩
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun β => (norm_le_pi_norm p.1 !β).trans hp.1
  ext y hy y' hy' h hπ := Γ.ext y hy y' hy'
    (fun β => by simpa using h !β) hπ

/-- The values of the two functions. -/
def val (y : E) : Bool → ℂ :=
  fun β => Γ.coord β y

/-- A point of the chart with small values is the point with these values. -/
theorem point_val {y : E} (hy : y ∈ Γ.source) (h : ‖Γ.val y‖ ≤ 1) (hb : π y ∈ ball b₀ Γ.radius) :
    Γ.point (Γ.val y) (π y) = y := by
  obtain ⟨h1, h2, h3⟩ := Γ.point_mem (Γ.val y) (π y) h hb (Γ.mul_coord y hy)
  exact Γ.ext _ h1 _ hy h2 h3

/-- The two functions are continuous. -/
theorem continuousOn_val : ContinuousOn Γ.val Γ.source :=
  continuousOn_pi.2 fun β => (Γ.mdifferentiableOn_coord β).continuousOn

/-- The points with values in an open set, over an open set, form an open set. -/
theorem isOpen_piece (hπ : Continuous π) {A : Set (Bool → ℂ)} (hA : IsOpen A) {B : Set P}
    (hB : IsOpen B) : IsOpen {y ∈ Γ.source | Γ.val y ∈ A ∧ π y ∈ B} :=
  (Γ.continuousOn_val.prodMk hπ.continuousOn).isOpen_inter_preimage Γ.isOpen_source (hA.prod hB)

/-- The points with values in a closed set in the unit bidisc, over a small closed ball, form a
compact set. -/
theorem isCompact_piece [ProperSpace P] {A : Set (Bool → ℂ)} (hA : IsClosed A)
    (hA₁ : ∀ u ∈ A, ‖u‖ ≤ 1) {δ : ℝ} (hδ : δ < Γ.radius) :
    IsCompact {y ∈ Γ.source | Γ.val y ∈ A ∧ π y ∈ closedBall b₀ δ} := by
  have hsub : closedBall b₀ δ ⊆ ball b₀ Γ.radius := closedBall_subset_ball hδ
  have hAc : IsCompact A := (isCompact_closedBall (0 : Bool → ℂ) 1).of_isClosed_subset hA
    fun u hu => mem_closedBall_zero_iff.2 (hA₁ u hu)
  have hT : IsCompact {p : (Bool → ℂ) × P | p ∈ A ×ˢ closedBall b₀ δ ∧
      p.1 false * p.1 true - Γ.smoothing p.2 ∈ ({0} : Set ℂ)} := by
    have hc : ContinuousOn (fun p : (Bool → ℂ) × P => p.1 false * p.1 true - Γ.smoothing p.2)
        (A ×ˢ closedBall b₀ δ) :=
      (by fun_prop : Continuous fun p : (Bool → ℂ) × P => p.1 false * p.1 true).continuousOn.sub
        (Γ.continuousOn_smoothing.comp continuousOn_snd fun p hp => hsub hp.2)
    exact (hAc.prod (isCompact_closedBall _ _)).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (hA.prod isClosed_closedBall) isClosed_singleton)
      fun p hp => hp.1
  have hmem : ∀ p : (Bool → ℂ) × P, p ∈ A ×ˢ closedBall b₀ δ ∧
      p.1 false * p.1 true - Γ.smoothing p.2 ∈ ({0} : Set ℂ) →
      ‖p.1‖ ≤ 1 ∧ p.2 ∈ ball b₀ Γ.radius ∧ p.1 false * p.1 true = Γ.smoothing p.2 :=
    fun p hp => ⟨hA₁ _ hp.1.1, hsub hp.1.2, sub_eq_zero.1 hp.2⟩
  convert hT.image_of_continuousOn (Γ.continuousOn_point.mono hmem) using 1
  ext y
  constructor
  · rintro ⟨hy, hA, hb⟩
    exact ⟨(Γ.val y, π y), ⟨⟨hA, hb⟩, sub_eq_zero.2 (Γ.mul_coord y hy)⟩,
      Γ.point_val hy (hA₁ _ hA) (hsub hb)⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    obtain ⟨h4, h5, h6⟩ := Γ.point_mem p.1 p.2 h1 h2 h3
    refine ⟨h4, ?_, ?_⟩
    · rw [show Γ.val (uncurry Γ.point p) = p.1 from funext h5]
      exact hp.1.1
    · rw [show π (uncurry Γ.point p) = p.2 from h6]
      exact hp.1.2

end PlumbingChart

end StableMappingClass.Moduli
