/-
Existence of squared heights over compact parts of the base of an `I`-bundle.
-/
import Canon.Lemmas.Skein.SignedHeight.Chart
import Canon.Lemmas.Skein.SignedHeight.BallChart
import Canon.Lemmas.Skein.SignedHeight.Basic
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# Existence of squared heights

Let `M` be an oriented three-manifold which is a smooth `I`-bundle over the surface `F`, with
projection `p` and zero section `s`.  Over every compact set `K` of interior points of the
surface there is a squared height (`Skein.SignedHeight.IsSqHeight`) which vanishes on the zero
section: cover `K` by the domains of finitely many fibre charts, choose smooth weights supported
in these domains whose sum is positive on `K`, and take the squared height
`Skein.SignedHeight.sqHeight` of these data.

## Main results

* `Skein.SignedHeight.exists_bump_of_isFibreChart`: a bump function in the domain of a fibre
  chart.
* `Skein.SignedHeight.exists_isBumpAtlas`: fibre charts with weights covering a compact set.
* `Skein.SignedHeight.IsBumpAtlas.isSqHeight`: the squared height of fibre charts with weights
  is a squared height where some weight is positive.
* `Skein.SignedHeight.exists_isSqHeight`: squared heights exist over compact sets of interior
  points of the base of an `I`-bundle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Skein.SignedHeight

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

/-- **A bump in a fibre chart.**  Around a point of the base of a fibre chart there is a smooth
nonnegative function on the surface which is positive at the point and supported in the domain
of the chart. -/
theorem exists_bump_of_isFibreChart [T2Space F]
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) (hps : IsSectioned I J p s) {y : F} (hy : y ∈ e.source) :
    ∃ ρ : F → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ z, 0 ≤ ρ z) ∧ tsupport ρ ⊆ e.source ∧ 0 < ρ y := by
  let f : ContDiffBump (e y) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set C : Set F := e.symm '' closedBall (e y) 2 with hC
  have hCc : IsClosed C := (h.isCompact_symm_image (isCompact_closedBall _ _)).isClosed
  have hCs : C ⊆ e.source := by
    rintro _ ⟨v, -, rfl⟩
    exact e.map_target (by rw [h.target_eq]; trivial)
  set ρ : F → ℝ := e.source.indicator fun z => f (e z) with hρ
  have hsupp : Function.support ρ ⊆ C := by
    intro z hz
    have hzs : z ∈ e.source := by
      by_contra hzs
      exact hz (indicator_of_notMem hzs _)
    have hfz : f (e z) ≠ 0 := by
      have : ρ z = f (e z) := indicator_of_mem hzs _
      rw [← this]; exact hz
    have hball : e z ∈ ball (e y) 2 := by
      have := f.support_eq ▸ (Function.mem_support.2 hfz)
      exact this
    exact ⟨e z, ball_subset_closedBall hball, e.left_inv hzs⟩
  refine ⟨ρ, fun z => ?_, fun z => ?_, (closure_minimal hsupp hCc).trans hCs, ?_⟩
  · by_cases hz : z ∈ e.source
    · have h1 : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun z => f (e z)) z :=
        f.contDiff.contMDiff.contMDiffAt.comp z
          ((h.contMDiffOn_chart hps).contMDiffAt (e.open_source.mem_nhds hz))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hz] with z' hz'
      exact indicator_of_mem hz' _
    · have hzC : z ∈ Cᶜ := fun hzC => hz (hCs hzC)
      refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hCc.isOpen_compl.mem_nhds hzC] with z' hz'
      by_contra hne
      exact hz' (hsupp hne)
  · by_cases hz : z ∈ e.source
    · rw [hρ, indicator_of_mem hz]; exact f.nonneg
    · rw [hρ, indicator_of_notMem hz]
  · rw [hρ, indicator_of_mem hy]
    have : f (e y) = 1 := f.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    rw [this]; exact one_pos

/-- **Fibre charts with weights over a compact part of the surface.**  A compact set of interior
points of the surface is covered by the sets where the weights of finitely many fibre charts
are positive. -/
theorem exists_isBumpAtlas [T2Space F] (hp : IsFibred o p) (hps : IsSectioned I J p s)
    {K : Set F} (hK : IsCompact K) (hKint : ∀ y ∈ K, J.IsInteriorPoint y) :
    ∃ (n : ℕ) (e : Fin n → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : Fin n → EuclideanSpace ℝ (Fin 3) → M) (ρ : Fin n → F → ℝ),
      IsBumpAtlas J o p e ψ ρ ∧ K ⊆ covered ρ := by
  have hex : ∀ y : K, ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (ρ : F → ℝ), IsFibreChart o p e ψ ∧
        ContMDiff J 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ z, 0 ≤ ρ z) ∧ tsupport ρ ⊆ e.source ∧ 0 < ρ y := by
    intro y
    obtain ⟨e, ψ, hfc, hy⟩ := hp (s y) (hps.isInteriorPoint_section (hKint y y.2))
    rw [hps.proj_section] at hy
    obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_bump_of_isFibreChart hfc hps hy
    exact ⟨e, ψ, ρ, hfc, h1, h2, h3, h4⟩
  choose e ψ ρ hfc hsm hnn hsupp hpos using hex
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K => {z | 0 < ρ y z})
    (fun y => isOpen_lt continuous_const (hsm y).continuous)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hpos ⟨z, hz⟩⟩)
  refine ⟨t.card, fun a => e (t.equivFin.symm a), fun a => ψ (t.equivFin.symm a),
    fun a => ρ (t.equivFin.symm a), ⟨fun a => hfc _, fun a => hsm _, fun a => hnn _,
      fun a => hsupp _⟩, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.1 (ht hz)
  obtain ⟨hyt, hyz⟩ := mem_iUnion.1 hy
  have h1 : ρ (t.equivFin.symm (t.equivFin ⟨y, hyt⟩)) z ≤
      ∑ a, ρ (t.equivFin.symm a) z :=
    Finset.single_le_sum (f := fun a => ρ (t.equivFin.symm a) z) (fun a _ => hnn _ z)
      (Finset.mem_univ _)
  rw [Equiv.symm_apply_apply] at h1
  exact lt_of_lt_of_le hyz h1

variable {n : ℕ} {e : Fin n → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : Fin n → EuclideanSpace ℝ (Fin 3) → M} {ρ : Fin n → F → ℝ}

omit [TopologicalSpace M] [TopologicalSpace F] in
/-- The relative height of a point of the section vanishes. -/
theorem relHeight_section {ψ : EuclideanSpace ℝ (Fin 3) → M} (hs : ∀ y, p (s y) = y) (y : F) :
    relHeight ψ p s (s y) = 0 := by
  rw [relHeight, hs, sub_self]

omit [TopologicalSpace M] in
/-- The squared height vanishes on the section. -/
theorem sqHeight_section (hs : ∀ y, p (s y) = y) (y : F) : sqHeight p s e ψ ρ (s y) = 0 := by
  rw [sqHeight]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [relHeight_section hs, mul_zero, zero_mul]

/-- **The squared height of finitely many fibre charts with weights** is a squared height over
the part of the surface where some weight is positive. -/
theorem IsBumpAtlas.isSqHeight (h : IsBumpAtlas J o p e ψ ρ) (hps : IsSectioned I J p s) :
    IsSqHeight J o p (covered ρ) (sqHeight p s e ψ ρ) := by
  have hchart : ∀ e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsSmoothChart J e₀ → e₀.target = univ → e₀.source ⊆ covered ρ →
      ∃ ψ₀, IsFlatChart J o p (sqHeight p s e ψ ρ) e₀ ψ₀ := by
    intro e₀ he₀ htar hsub
    obtain ⟨ψ₀, hfc, hright⟩ := h.exists_isFibreChart_chartMap hps he₀ hsub htar
    refine ⟨ψ₀, hfc, he₀.1, hfc.contMDiff_symm hps.contMDiff_proj, fun q => ?_⟩
    rw [h.sqHeight_eq_chartMap_sq hps he₀ (hfc.proj_mem_source q), hright]
  refine ⟨h.isOpen_covered, fun y hy => ?_, fun e₀ h1 h2 htar hsub => hchart e₀ ⟨h1, h2⟩ htar hsub⟩
  obtain ⟨a, ha⟩ := exists_pos_of_mem_covered hy
  have hya : y ∈ (e a).source := h.mem_source_of_ne_zero ha.ne'
  have hV : IsOpen (e a '' (covered ρ ∩ (e a).source)) :=
    (e a).isOpen_image_of_subset_source (h.isOpen_covered.inter (e a).open_source)
      inter_subset_right
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV (e a y) ⟨y, ⟨hy, hya⟩, rfl⟩
  have hsrc : (ballChart (e a) (e a y) r).source ⊆ covered ρ := by
    intro z hz
    rw [ballChart_source _ _ hr] at hz
    obtain ⟨z', hz', hzz'⟩ := hball hz.2
    rw [← (e a).injOn hz'.2 hz.1 hzz']
    exact hz'.1
  obtain ⟨ψ₀, hψ₀⟩ := hchart (ballChart (e a) (e a y) r) ((h.isSmoothChart hps a).ballChart _ hr)
    (ballChart_target hr (by rw [(h.isFibreChart a).target_eq]; exact subset_univ _)) hsrc
  refine ⟨_, ψ₀, hψ₀, ?_, hsrc⟩
  rw [ballChart_source _ _ hr]
  exact ⟨hya, mem_ball_self hr⟩

/-- **Existence of squared heights.**  Let `M` be an oriented three-manifold which is a smooth
`I`-bundle over the surface `F` with projection `p` and zero section `s`.  Every compact set of
interior points of the surface lies in an open set over which there is a squared height
vanishing on the zero section. -/
theorem exists_isSqHeight [T2Space F] [IsManifold J ∞ F] (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M)
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {K : Set F} (hK : IsCompact K)
    (hKint : ∀ y ∈ K, J.IsInteriorPoint y) :
    ∃ (W : Set F) (Q : M → ℝ), K ⊆ W ∧ IsSqHeight J o p W Q ∧ ∀ y ∈ W, Q (s y) = 0 := by
  obtain ⟨n, e, ψ, ρ, hatlas, hKρ⟩ := exists_isBumpAtlas
    (isFibred_of_isIBundleWithZeroSection hE hE' hps o) hps.isSectioned hK hKint
  exact ⟨covered ρ, sqHeight p s e ψ ρ, hKρ, hatlas.isSqHeight hps.isSectioned,
    fun y _ => sqHeight_section hps.proj_section y⟩

end Skein.SignedHeight
