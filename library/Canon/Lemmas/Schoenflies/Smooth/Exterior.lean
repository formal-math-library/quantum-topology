/-
The unbounded side of a smoothly bicollared sphere.
-/
import Canon.Lemmas.Schoenflies.Smooth.Push
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The unbounded side of a smoothly bicollared sphere

A smooth bicollar of a sphere in an inner product space `E` is given here as a chart `W` of the
punctured space `E ∖ 0` into `E`, smooth both ways: the sphere is the image of the unit sphere and
the collar lines are the images of the rays.  Suppose that the complement of the band
`W {1 / 2 < ‖z‖ < 2}` is the union of two disjoint closed sets `A ⊇ W {0 < ‖z‖ ≤ 1 / 2}` and
`B ⊇ W {2 ≤ ‖z‖}` with `A` bounded.  Brown's trick, with diffeomorphisms, pushes `B` to infinity
and gives a chart of the punctured space which agrees with `W` on the punctured ball of radius
`10 / 9`, whose image is the union of `B` with the image of `W`, and which sends far points far.

* `Schoenflies.exists_radialChart`: radial charts of shells from a pair of inverse profiles.
* `Schoenflies.exists_funnel`: the radial charts compressing the punctured space into the
  punctured ball of radius `2`.
* `Schoenflies.exists_smooth_chart_compl`: the conclusion of Brown's trick as a chart.
* `Schoenflies.exists_smooth_exterior`: the exterior chart.
-/

open Set Metric Topology
open scoped ContDiff

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial charts.  Let `μ : I → J` and `ν : J → I` be inverse smooth bijections between open
sets of positive numbers.  Then `z ↦ (μ ‖z‖ / ‖z‖) • z` is an open partial homeomorphism of the
inner product space `E`, smooth both ways, from the shell of the points with norm in `I` onto
the shell of the points with norm in `J`, with inverse `z ↦ (ν ‖z‖ / ‖z‖) • z`. -/
theorem exists_radialChart {μ ν : ℝ → ℝ} {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hI0 : I ⊆ Ioi 0) (hJ0 : J ⊆ Ioi 0) (hμ : ContDiffOn ℝ ∞ μ I) (hν : ContDiffOn ℝ ∞ ν J)
    (hμJ : MapsTo μ I J) (hνI : MapsTo ν J I) (hνμ : ∀ s ∈ I, ν (μ s) = s)
    (hμν : ∀ t ∈ J, μ (ν t) = t) :
    ∃ g : OpenPartialHomeomorph E E, g.source = {z | ‖z‖ ∈ I} ∧ g.target = {z | ‖z‖ ∈ J} ∧
      IsSmoothPartial g ∧ (∀ z, g z = (μ ‖z‖ / ‖z‖) • z) ∧
      (∀ z, g.symm z = (ν ‖z‖ / ‖z‖) • z) ∧ (∀ z, ‖z‖ ∈ I → ‖g z‖ = μ ‖z‖) ∧
      ∀ z, ‖z‖ ∈ J → ‖g.symm z‖ = ν ‖z‖ := by
  have hnorm : ∀ (κ : ℝ → ℝ) (z : E), 0 < ‖z‖ → 0 < κ ‖z‖ → ‖(κ ‖z‖ / ‖z‖) • z‖ = κ ‖z‖ := by
    intro κ z hz hκ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ hz), div_mul_cancel₀ _ hz.ne']
  have hinv : ∀ (κ κ' : ℝ → ℝ) (z : E), 0 < ‖z‖ → 0 < κ ‖z‖ → κ' (κ ‖z‖) = ‖z‖ →
      (κ' ‖(κ ‖z‖ / ‖z‖) • z‖ / ‖(κ ‖z‖ / ‖z‖) • z‖) • (κ ‖z‖ / ‖z‖) • z = z := by
    intro κ κ' z hz hκ h
    rw [hnorm κ z hz hκ, h, smul_smul, div_mul_div_cancel₀ hκ.ne', div_self hz.ne', one_smul]
  have hsmooth : ∀ (κ : ℝ → ℝ) (K : Set ℝ), IsOpen K → K ⊆ Ioi 0 → ContDiffOn ℝ ∞ κ K →
      ∀ z : E, ‖z‖ ∈ K → ContDiffAt ℝ ∞ (fun z : E => (κ ‖z‖ / ‖z‖) • z) z := by
    intro κ K hK hK0 hκ z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hK0 hz)
    have h1 : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) z := contDiffAt_norm ℝ hz0
    have h2 : ContDiffAt ℝ ∞ (fun z : E => κ ‖z‖) z :=
      ContDiffAt.comp z (hκ.contDiffAt (hK.mem_nhds hz)) h1
    exact (h2.div h1 (norm_ne_zero_iff.2 hz0)).smul contDiffAt_id
  let g : OpenPartialHomeomorph E E :=
    { toFun := fun z => (μ ‖z‖ / ‖z‖) • z
      invFun := fun z => (ν ‖z‖ / ‖z‖) • z
      source := {z | ‖z‖ ∈ I}
      target := {z | ‖z‖ ∈ J}
      map_source' := fun z hz => by
        show ‖(μ ‖z‖ / ‖z‖) • z‖ ∈ J
        rw [hnorm μ z (hI0 hz) (hJ0 (hμJ hz))]
        exact hμJ hz
      map_target' := fun z hz => by
        show ‖(ν ‖z‖ / ‖z‖) • z‖ ∈ I
        rw [hnorm ν z (hJ0 hz) (hI0 (hνI hz))]
        exact hνI hz
      left_inv' := fun z hz => hinv μ ν z (hI0 hz) (hJ0 (hμJ hz)) (hνμ _ hz)
      right_inv' := fun z hz => hinv ν μ z (hJ0 hz) (hI0 (hνI hz)) (hμν _ hz)
      open_source := hI.preimage continuous_norm
      open_target := hJ.preimage continuous_norm
      continuousOn_toFun := fun z hz =>
        (hsmooth μ I hI hI0 hμ z hz).continuousAt.continuousWithinAt
      continuousOn_invFun := fun z hz =>
        (hsmooth ν J hJ hJ0 hν z hz).continuousAt.continuousWithinAt }
  exact ⟨g, rfl, rfl, ⟨fun z hz => hsmooth μ I hI hI0 hμ z hz,
    fun z hz => hsmooth ν J hJ hJ0 hν z hz⟩, fun _ => rfl, fun _ => rfl,
    fun z hz => hnorm μ z (hI0 hz) (hJ0 (hμJ hz)), fun z hz => hnorm ν z (hJ0 hz) (hI0 (hνI hz))⟩

/-- The funnel charts.  There are two radial charts `K` and `G` of the punctured inner product
space onto the punctured open ball of radius `2`, smooth both ways: `G` is the identity on the
punctured closed ball of radius `10 / 9`, while `K` reverses the radial order, with a profile `κ`
with values in `(0, 2)` such that `K` maps the punctured open and closed balls of radius `ρ` onto
the shells `κ ρ < ‖w‖ < 2` and `κ ρ ≤ ‖w‖ < 2`; moreover `κ (1 / 2) = 4 / 3` and `κ ρ` is as close
to `2` as we wish for small `ρ`. -/
theorem exists_funnel :
    ∃ (K G : OpenPartialHomeomorph E E) (κ : ℝ → ℝ),
      K.source = {0}ᶜ ∧ IsSmoothPartial K ∧ G.source = {0}ᶜ ∧ IsSmoothPartial G ∧
      K.target = {w | w ≠ 0 ∧ ‖w‖ < 2} ∧ G.target = {w | w ≠ 0 ∧ ‖w‖ < 2} ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ 10 / 9 → G z = z) ∧
      (∀ ρ, 0 < ρ → K '' (ball 0 ρ \ {0}) = {w | κ ρ < ‖w‖ ∧ ‖w‖ < 2}) ∧
      (∀ ρ, 0 < ρ → K '' (closedBall 0 ρ \ {0}) = {w | κ ρ ≤ ‖w‖ ∧ ‖w‖ < 2}) ∧
      (∀ ρ, 0 < ρ → 0 < κ ρ) ∧ (∀ ρ, 0 < ρ → κ ρ < 2) ∧ κ (1 / 2) = 4 / 3 ∧
      ∀ δ, 0 < δ → ∃ ρ, 0 < ρ ∧ 2 - δ ≤ κ ρ := by
  obtain ⟨Φ, hmono, -, h0, h1, hs0, hs1⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1 / 2) (b := 9 / 10) (α₀ := 1 / 2) (β₀ := 1 / 2) (α₁ := 1) (β₁ := 0) (by norm_num)
    (by norm_num) one_pos (by norm_num)
  have hΦc : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hΦsc : ContDiff ℝ ∞ Φ.symm := Φ.symm.contMDiff.contDiff
  have hΦ0 : Φ 0 = 1 / 2 := by
    rw [h0 0 (by norm_num)]
    norm_num
  have hΦpos : ∀ s, 0 < s → 1 / 2 < Φ s := fun s hs => by
    rw [← hΦ0]
    exact hmono hs
  have hsmono : StrictMono Φ.symm := by
    intro s t hst
    by_contra hle
    have := hmono.monotone (not_lt.1 hle)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at this
    exact absurd hst (not_lt.2 this)
  have hΦs0 : Φ.symm (1 / 2) = 0 := by
    rw [hs0 _ (by norm_num)]
    norm_num
  have hΦspos : ∀ t, 1 / 2 < t → 0 < Φ.symm t := fun t ht => by
    rw [← hΦs0]
    exact hsmono ht
  have hIoo : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 2 → 1 / 2 < t⁻¹ := by
    intro t ht
    rw [one_div, inv_lt_inv₀ (by norm_num) ht.1]
    exact ht.2
  have hinvIoo : ∀ u : ℝ, 1 / 2 < u → u⁻¹ ∈ Ioo (0 : ℝ) 2 := by
    intro u hu
    have hu0 : 0 < u := by linarith
    refine ⟨inv_pos.2 hu0, ?_⟩
    rw [inv_lt_comm₀ hu0 (by norm_num)]
    simpa [one_div] using hu
  have hsetS : {z : E | ‖z‖ ∈ Ioi (0 : ℝ)} = {0}ᶜ := by
    ext z
    simp
  have hsetT : {z : E | ‖z‖ ∈ Ioo (0 : ℝ) 2} = {w | w ≠ 0 ∧ ‖w‖ < 2} := by
    ext z
    simp
  -- the order reversing chart
  obtain ⟨K, hKs, hKt, hKsm, -, -, hKn, -⟩ := exists_radialChart (E := E)
    (μ := fun s => (Φ s)⁻¹) (ν := fun t => Φ.symm t⁻¹) (I := Ioi 0) (J := Ioo 0 2)
    isOpen_Ioi isOpen_Ioo subset_rfl (fun t ht => ht.1)
    (hΦc.contDiffOn.inv fun s hs => (by linarith [hΦpos s hs] : Φ s ≠ 0))
    (hΦsc.comp_contDiffOn (contDiffOn_id.inv fun t ht => ht.1.ne'))
    (fun s hs => hinvIoo _ (hΦpos s hs)) (fun t ht => hΦspos _ (hIoo t ht))
    (fun s _ => by simp) (fun t _ => by simp)
  -- the order preserving chart
  obtain ⟨G, hGs, hGt, hGsm, hGa, -, -, -⟩ := exists_radialChart (E := E)
    (μ := fun s => (Φ s⁻¹)⁻¹) (ν := fun t => (Φ.symm t⁻¹)⁻¹) (I := Ioi 0) (J := Ioo 0 2)
    isOpen_Ioi isOpen_Ioo subset_rfl (fun t ht => ht.1)
    ((hΦc.comp_contDiffOn (contDiffOn_id.inv fun s hs => ne_of_gt hs)).inv fun s hs =>
      (by linarith [hΦpos s⁻¹ (inv_pos.2 hs)] : Φ s⁻¹ ≠ 0))
    ((hΦsc.comp_contDiffOn (contDiffOn_id.inv fun t ht => ht.1.ne')).inv fun t ht =>
      (hΦspos _ (hIoo t ht)).ne')
    (fun s hs => hinvIoo _ (hΦpos _ (inv_pos.2 hs)))
    (fun t ht => inv_pos.2 (hΦspos _ (hIoo t ht)))
    (fun s _ => by simp) (fun t _ => by simp)
  rw [hsetS] at hKs hGs
  rw [hsetT] at hKt hGt
  have hKn' : ∀ z : E, z ≠ 0 → ‖K z‖ = (Φ ‖z‖)⁻¹ := fun z hz => hKn z (norm_pos_iff.2 hz)
  have hKlt : ∀ z : E, z ≠ 0 → ‖K z‖ < 2 := fun z hz => by
    have : K z ∈ K.target := K.map_source (by rw [hKs]; exact hz)
    rw [hKt] at this
    exact this.2
  have hκpos : ∀ ρ : ℝ, 0 < ρ → 0 < (Φ ρ)⁻¹ := fun ρ hρ => inv_pos.2 (by linarith [hΦpos ρ hρ])
  have hlt : ∀ s t : ℝ, 0 < s → 0 < t → ((Φ s)⁻¹ < (Φ t)⁻¹ ↔ t < s) := by
    intro s t hs ht
    rw [inv_lt_inv₀ (by linarith [hΦpos s hs]) (by linarith [hΦpos t ht])]
    exact hmono.lt_iff_lt
  have hle : ∀ s t : ℝ, 0 < s → 0 < t → ((Φ s)⁻¹ ≤ (Φ t)⁻¹ ↔ t ≤ s) := by
    intro s t hs ht
    rw [inv_le_inv₀ (by linarith [hΦpos s hs]) (by linarith [hΦpos t ht])]
    exact hmono.le_iff_le
  refine ⟨K, G, fun s => (Φ s)⁻¹, hKs, hKsm, hGs, hGsm, hKt, hGt, ?_, ?_, ?_, hκpos, ?_, ?_, ?_⟩
  · intro z hz hz2
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h9 : 9 / 10 ≤ ‖z‖⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hz0]
      norm_num
      linarith
    rw [hGa z, h1 _ h9, one_mul, add_zero, inv_inv, div_self hz0.ne', one_smul]
  · intro ρ hρ
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      have hz0' : z ≠ 0 := hz0
      have hzn : ‖z‖ < ρ := by simpa using hz
      refine ⟨?_, hKlt z hz0'⟩
      rw [hKn' z hz0']
      exact (hlt ρ ‖z‖ hρ (norm_pos_iff.2 hz0')).2 hzn
    · rintro ⟨hw1, hw2⟩
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((hκpos ρ hρ).trans hw1)
      have hwt : w ∈ K.target := by
        rw [hKt]
        exact ⟨hw0, hw2⟩
      have hzs : K.symm w ∈ K.source := K.map_target hwt
      have hz0 : K.symm w ≠ 0 := by
        rw [hKs] at hzs
        exact hzs
      refine ⟨K.symm w, ⟨?_, hz0⟩, K.right_inv hwt⟩
      have hn := hKn' _ hz0
      rw [K.right_inv hwt] at hn
      rw [hn] at hw1
      rw [mem_ball, dist_zero_right]
      exact (hlt ρ _ hρ (norm_pos_iff.2 hz0)).1 hw1
  · intro ρ hρ
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      have hz0' : z ≠ 0 := hz0
      have hzn : ‖z‖ ≤ ρ := by simpa using hz
      refine ⟨?_, hKlt z hz0'⟩
      rw [hKn' z hz0']
      exact (hle ρ ‖z‖ hρ (norm_pos_iff.2 hz0')).2 hzn
    · rintro ⟨hw1, hw2⟩
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((hκpos ρ hρ).trans_le hw1)
      have hwt : w ∈ K.target := by
        rw [hKt]
        exact ⟨hw0, hw2⟩
      have hzs : K.symm w ∈ K.source := K.map_target hwt
      have hz0 : K.symm w ≠ 0 := by
        rw [hKs] at hzs
        exact hzs
      refine ⟨K.symm w, ⟨?_, hz0⟩, K.right_inv hwt⟩
      have hn := hKn' _ hz0
      rw [K.right_inv hwt] at hn
      rw [hn] at hw1
      rw [mem_closedBall, dist_zero_right]
      exact (hle ρ _ hρ (norm_pos_iff.2 hz0)).1 hw1
  · intro ρ hρ
    have h2 := hΦpos ρ hρ
    show (Φ ρ)⁻¹ < 2
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    simpa [one_div] using h2
  · show (Φ (1 / 2))⁻¹ = 4 / 3
    rw [h0 _ le_rfl]
    norm_num
  · intro δ hδ
    refine ⟨min (1 / 2) (δ / 2), lt_min (by norm_num) (by linarith), ?_⟩
    have hρ1 : min (1 / 2) (δ / 2) ≤ 1 / 2 := min_le_left _ _
    have hρ2 : min (1 / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    have hρ0 : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (by linarith)
    show 2 - δ ≤ (Φ (min (1 / 2) (δ / 2)))⁻¹
    rw [h0 _ hρ1]
    generalize min (1 / 2) (δ / 2) = ρ at hρ1 hρ2 hρ0
    have hpos : 0 < 1 / 2 * ρ + 1 / 2 := by linarith
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    nlinarith [mul_pos hδ hρ0]

variable [ProperSpace E] [Nontrivial E]

/-- The conclusion of Brown's trick as a chart.  Under the hypotheses of
`Schoenflies.exists_diffeo_compl_of_chart` there is an open partial homeomorphism of `E`, smooth
both ways, from the complement of the closed set `B` onto `E`, which is the identity off `B` and
the image under the chart `Ψ` of the punctured ball of radius `ρ`. -/
theorem exists_smooth_chart_compl {Ψ : OpenPartialHomeomorph E E} {B : Set E}
    (hΨ : Ψ.source = {0}ᶜ) (hΨs : IsSmoothPartial Ψ) (hB : IsClosed B)
    (hdisj : Disjoint B Ψ.target)
    (hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})))
    (hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})))
    (hnhds : ∀ U : Set E, IsOpen U → B ⊆ U → ∃ ρ : ℝ, 0 < ρ ∧ Ψ '' (ball 0 ρ \ {0}) ⊆ U)
    (hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : OpenPartialHomeomorph E E, F.source = Bᶜ ∧ F.target = univ ∧ IsSmoothPartial F ∧
      ∀ y, y ∉ B ∪ Ψ '' (ball 0 ρ \ {0}) → F y = y := by
  obtain ⟨Φ, F₀, hF, hFs, hΦs, hid⟩ :=
    exists_diffeo_compl_of_chart hΨ hΨs hB hdisj hclosed hopen hnhds hcobdd hρ
  let F : OpenPartialHomeomorph E E :=
    { toFun := F₀
      invFun := fun z => ((Φ.symm z : ↥Bᶜ) : E)
      source := Bᶜ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun z _ => (Φ.symm z).2
      left_inv' := fun y hy => by
        rw [← hF ⟨y, hy⟩, Φ.symm_apply_apply]
      right_inv' := fun z _ => by
        rw [← hF (Φ.symm z), Φ.apply_symm_apply]
      open_source := hB.isOpen_compl
      open_target := isOpen_univ
      continuousOn_toFun := fun y hy => (hFs y hy).continuousAt.continuousWithinAt
      continuousOn_invFun := hΦs.continuous.continuousOn }
  refine ⟨F, rfl, rfl, ⟨fun y hy => hFs y hy, fun z _ => hΦs.contDiffAt⟩, fun y hy => ?_⟩
  have hyB : y ∈ Bᶜ := fun h => hy (Or.inl h)
  have := hid ⟨y, hyB⟩ hy
  rw [hF ⟨y, hyB⟩] at this
  exact this

/-- **The exterior chart of a smoothly bicollared sphere.**  Let `W` be a chart of the punctured
inner product space `E ∖ 0` into `E`, smooth both ways, such that the complement of the band
`W {1 / 2 < ‖z‖ < 2}` is the union of two disjoint closed sets `A ⊇ W {0 < ‖z‖ ≤ 1 / 2}` and
`B ⊇ W {2 ≤ ‖z‖}`, with `A` bounded.  Then there is a chart `e` of the punctured space, smooth
both ways, which agrees with `W` on the punctured closed ball of radius `10 / 9`, whose image is
the union of `B` with the image of `W`, and which sends far points far. -/
theorem exists_smooth_exterior {W : OpenPartialHomeomorph E E} (hW : W.source = {0}ᶜ)
    (hWs : IsSmoothPartial W) {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hcover : A ∪ B = (W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})ᶜ)
    (hWA : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 / 2 → W z ∈ A) (hWB : ∀ z, 2 ≤ ‖z‖ → W z ∈ B)
    (hbdd : Bornology.IsBounded A) :
    ∃ e : OpenPartialHomeomorph E E, e.source = {0}ᶜ ∧ IsSmoothPartial e ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ 10 / 9 → e z = W z) ∧ e.target = B ∪ W.target ∧
      ∀ R : ℝ, ∃ R' : ℝ, ∀ z, R' ≤ ‖z‖ → R ≤ ‖e z‖ := by
  obtain ⟨K, G, κ, hKs, hKsm, hGs, hGsm, hKt, hGt, hGid, hKball, hKcball, hκpos, hκlt, hκhalf,
    hκlim⟩ := exists_funnel (E := E)
  -- the chart and the two sides
  have hmemW : ∀ z, z ≠ 0 → z ∈ W.source := fun z hz => by
    rw [hW]
    exact hz
  have hinj : ∀ z z', z ≠ 0 → z' ≠ 0 → W z = W z' → z = z' := fun z z' hz hz' h =>
    W.injOn (hmemW z hz) (hmemW z' hz') h
  have hband : ∀ z, 1 / 2 < ‖z‖ → ‖z‖ < 2 → W z ∉ A ∪ B := by
    intro z h1 h2
    rw [hcover]
    exact fun h => h ⟨z, ⟨h1, h2⟩, rfl⟩
  have hWnB : ∀ z, z ≠ 0 → ‖z‖ < 2 → W z ∉ B := by
    intro z hz h2 hB'
    rcases le_or_gt ‖z‖ (1 / 2) with h1 | h1
    · exact Set.disjoint_left.1 hAB (hWA z hz h1) hB'
    · exact hband z h1 h2 (Or.inr hB')
  have hcov : ∀ y, y ∉ A → y ∉ B → ∃ z, 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 ∧ W z = y := by
    intro y hyA hyB
    by_contra hcon
    have : y ∈ A ∪ B := by
      rw [hcover]
      rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact hcon ⟨z, h1, h2, rfl⟩
    exact this.elim hyA hyB
  have hcovT : ∀ y, y ∉ W.target → y ∉ B → y ∈ A := by
    intro y hyW hyB
    by_contra hyA
    obtain ⟨z, h1, -, rfl⟩ := hcov y hyA hyB
    exact hyW (W.map_source (hmemW z (norm_pos_iff.1 (by linarith))))
  have hshell : ∀ a b : ℝ, IsCompact {w : E | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
    intro a b
    have : {w : E | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} = closedBall 0 b ∩ {w | a ≤ ‖w‖} := by
      ext w
      simp [and_comm]
    rw [this]
    exact (isCompact_closedBall 0 b).inter_right (isClosed_le continuous_const continuous_norm)
  have hcompact : ∀ a b : ℝ, 0 < a → IsCompact (W '' {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}) := by
    intro a b ha
    refine (hshell a b).image_of_continuousOn (W.continuousOn.mono ?_)
    intro w hw
    exact hmemW w (norm_pos_iff.1 (ha.trans_le hw.1))
  -- the chart of Brown's trick
  set Ψ : OpenPartialHomeomorph E E := K.trans W with hΨdef
  have hKne : ∀ z, z ≠ 0 → K z ≠ 0 := fun z hz => by
    have : K z ∈ K.target := K.map_source (by rw [hKs]; exact hz)
    rw [hKt] at this
    exact this.1
  have hΨs : Ψ.source = {0}ᶜ := by
    rw [hΨdef, OpenPartialHomeomorph.trans_source, hKs, hW]
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_preimage,
      and_iff_left_iff_imp]
    exact hKne z
  have hΨsm : IsSmoothPartial Ψ := hKsm.trans hWs
  have hΨimg : ∀ S : Set E, Ψ '' S = W '' (K '' S) := fun S => by
    rw [hΨdef, OpenPartialHomeomorph.coe_trans, image_comp]
  have hdisj : Disjoint B Ψ.target := by
    rw [Set.disjoint_left]
    intro y hyB hyt
    rw [hΨdef, OpenPartialHomeomorph.trans_target] at hyt
    have h1 : W.symm y ∈ K.target := hyt.2
    rw [hKt] at h1
    have h2 := hWnB _ h1.1 h1.2
    rw [W.right_inv hyt.1] at h2
    exact h2 hyB
  have hclosed : ∀ ρ : ℝ, 0 < ρ → IsClosed (B ∪ Ψ '' (closedBall 0 ρ \ {0})) := by
    intro ρ hρ
    have h : B ∪ Ψ '' (closedBall 0 ρ \ {0}) = B ∪ W '' {w | κ ρ ≤ ‖w‖ ∧ ‖w‖ ≤ 2} := by
      rw [hΨimg, hKcball ρ hρ]
      ext y
      constructor
      · rintro (h | ⟨w, ⟨h1, h2⟩, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨w, ⟨h1, h2.le⟩, rfl⟩
      · rintro (h | ⟨w, ⟨h1, h2⟩, rfl⟩)
        · exact Or.inl h
        · rcases h2.lt_or_eq with h3 | h3
          · exact Or.inr ⟨w, ⟨h1, h3⟩, rfl⟩
          · exact Or.inl (hWB w h3.ge)
    rw [h]
    exact hB.union (hcompact _ _ (hκpos ρ hρ)).isClosed
  have hopen : ∀ ρ : ℝ, 0 < ρ → IsOpen (B ∪ Ψ '' (ball 0 ρ \ {0})) := by
    intro ρ hρ
    have h : B ∪ Ψ '' (ball 0 ρ \ {0}) =
        (Aᶜ \ W '' {w | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ κ ρ}) ∪ W '' {w | κ ρ < ‖w‖ ∧ ‖w‖ < 2} := by
      rw [hΨimg, hKball ρ hρ]
      ext y
      constructor
      · rintro (h | h)
        · refine Or.inl ⟨fun hA' => Set.disjoint_left.1 hAB hA' h, ?_⟩
          rintro ⟨w, ⟨h1, h2⟩, rfl⟩
          exact hWnB w (norm_pos_iff.1 (by linarith)) (h2.trans_lt (hκlt ρ hρ)) h
        · exact Or.inr h
      · rintro (⟨hyA, hy⟩ | h)
        · by_cases hyB : y ∈ B
          · exact Or.inl hyB
          · obtain ⟨w, h1, h2, rfl⟩ := hcov y hyA hyB
            refine Or.inr ⟨w, ⟨?_, h2⟩, rfl⟩
            by_contra hlt
            exact hy ⟨w, ⟨h1.le, not_lt.1 hlt⟩, rfl⟩
        · exact Or.inr h
    rw [h]
    refine (hA.isOpen_compl.sdiff (hcompact _ _ (by norm_num)).isClosed).union ?_
    refine W.isOpen_image_of_subset_source ?_ ?_
    · exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    · intro w hw
      exact hmemW w (norm_pos_iff.1 ((hκpos ρ hρ).trans hw.1))
  have hnhds : ∀ U : Set E, IsOpen U → B ⊆ U →
      ∃ ρ : ℝ, 0 < ρ ∧ Ψ '' (ball 0 ρ \ {0}) ⊆ U := by
    intro U hU hBU
    have hV : IsOpen (W.source ∩ W ⁻¹' U) :=
      W.continuousOn.isOpen_inter_preimage W.open_source hU
    have hKV : sphere (0 : E) 2 ⊆ W.source ∩ W ⁻¹' U := by
      intro w hw
      have hw2 : ‖w‖ = 2 := by simpa using hw
      exact ⟨hmemW w (norm_pos_iff.1 (by rw [hw2]; norm_num)), hBU (hWB w hw2.ge)⟩
    obtain ⟨δ, hδ, hδV⟩ := (isCompact_sphere (0 : E) 2).exists_thickening_subset_open hV hKV
    obtain ⟨ρ, hρ, hρδ⟩ := hκlim δ hδ
    refine ⟨ρ, hρ, ?_⟩
    rw [hΨimg, hKball ρ hρ]
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    have hw0 : 0 < ‖w‖ := (hκpos ρ hρ).trans h1
    have hmem : w ∈ Metric.thickening δ (sphere (0 : E) 2) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(2 / ‖w‖) • w, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          div_mul_cancel₀ _ hw0.ne']
      · rw [dist_eq_norm]
        have h3 : w - (2 / ‖w‖) • w = (1 - 2 / ‖w‖) • w := by
          rw [sub_smul, one_smul]
        have h4 : (1 - 2 / ‖w‖) * ‖w‖ = ‖w‖ - 2 := by
          field_simp
        rw [h3, norm_smul, Real.norm_eq_abs]
        calc |1 - 2 / ‖w‖| * ‖w‖ = |(1 - 2 / ‖w‖) * ‖w‖| := by rw [abs_mul, abs_norm]
          _ = |‖w‖ - 2| := by rw [h4]
          _ = 2 - ‖w‖ := by
            rw [abs_of_neg (by linarith)]
            ring
          _ < δ := by linarith
    exact (hδV hmem).2
  have hcobdd : ∃ R : ℝ, ∀ y : E, R ≤ ‖y‖ → y ∈ B := by
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : E)
    obtain ⟨r', hr'⟩ := (hcompact (1 / 2) 2 (by norm_num)).isBounded.subset_closedBall (0 : E)
    refine ⟨max r r' + 1, fun y hy => ?_⟩
    have hyA : y ∉ A := by
      intro h
      have := hr h
      rw [mem_closedBall, dist_zero_right] at this
      linarith [le_max_left r r']
    by_contra hyB
    obtain ⟨w, h1, h2, rfl⟩ := hcov y hyA hyB
    have := hr' ⟨w, ⟨h1.le, h2.le⟩, rfl⟩
    rw [mem_closedBall, dist_zero_right] at this
    linarith [le_max_right r r']
  -- Brown's trick
  obtain ⟨F, hFs, hFt, hFsm, hFid⟩ := exists_smooth_chart_compl hΨs hΨsm hB hdisj hclosed hopen
    hnhds hcobdd (ρ := 1 / 2) (by norm_num)
  have hFidW : ∀ w, w ≠ 0 → ‖w‖ ≤ 4 / 3 → F (W w) = W w := by
    intro w hw hw2
    refine hFid _ ?_
    rintro (h | h)
    · exact hWnB w hw (by linarith) h
    · rw [hΨimg, hKball _ (by norm_num), hκhalf] at h
      obtain ⟨w', ⟨h1, h2⟩, h3⟩ := h
      have := hinj w' w (norm_pos_iff.1 (by linarith)) hw h3
      rw [this] at h1
      linarith
  have hFidA : ∀ y, y ∈ A → y ∉ W.target → F y = y := by
    intro y hyA hyW
    refine hFid _ ?_
    rintro (h | h)
    · exact Set.disjoint_left.1 hAB hyA h
    · rw [hΨimg] at h
      obtain ⟨w, ⟨z, hz, rfl⟩, rfl⟩ := h
      exact hyW (W.map_source (hmemW _ (hKne z hz.2)))
  -- the exterior chart
  set e : OpenPartialHomeomorph E E := G.trans (W.trans F) with hedef
  have hez : ∀ z, e z = F (W (G z)) := fun z => rfl
  have hGt' : ∀ z, z ≠ 0 → G z ≠ 0 ∧ ‖G z‖ < 2 := fun z hz => by
    have : G z ∈ G.target := G.map_source (by rw [hGs]; exact hz)
    rw [hGt] at this
    exact this
  have hesrc : e.source = {0}ᶜ := by
    ext z
    rw [hedef, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, hGs, hW,
      hFs]
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · intro hz
      exact ⟨hz, (hGt' z hz).1, hWnB _ (hGt' z hz).1 (hGt' z hz).2⟩
  have hesm : IsSmoothPartial e := hGsm.trans (hWs.trans hFsm)
  have heW : ∀ z, z ≠ 0 → ‖z‖ ≤ 10 / 9 → e z = W z := by
    intro z hz hz2
    rw [hez, hGid z hz hz2]
    exact hFidW z hz (by linarith)
  have hmemt : ∀ y, y ∈ e.target ↔ F.symm y ∈ W.target ∧ W.symm (F.symm y) ∈ G.target := by
    intro y
    rw [hedef, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target, hFt]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨mem_univ _, h1⟩, h2⟩
  have hFsymm : ∀ y, F.symm y ∈ F.source ∧ F (F.symm y) = y := fun y =>
    ⟨F.map_target (by rw [hFt]; exact mem_univ y), F.right_inv (by rw [hFt]; exact mem_univ y)⟩
  have hetgt : e.target = B ∪ W.target := by
    ext y
    rw [hmemt]
    obtain ⟨hxs, hxy⟩ := hFsymm y
    have hxB : F.symm y ∉ B := by
      rw [hFs] at hxs
      exact hxs
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hy
      have hyB : y ∉ B := fun h => hy (Or.inl h)
      have hyW : y ∉ W.target := fun h => hy (Or.inr h)
      have hFy : F y = y := hFidA y (hcovT y hyW hyB) hyW
      have hys : y ∈ F.source := by
        rw [hFs]
        exact hyB
      have : y = F.symm y := F.injOn hys hxs (by rw [hFy, hxy])
      rw [← this] at h1
      exact hyW h1
    · intro hy
      by_cases hxW : F.symm y ∈ W.target
      · refine ⟨hxW, ?_⟩
        rw [hGt]
        have hws : W.symm (F.symm y) ∈ W.source := W.map_target hxW
        have hw0 : W.symm (F.symm y) ≠ 0 := by
          rw [hW] at hws
          exact hws
        refine ⟨hw0, ?_⟩
        by_contra hge
        have := hWB _ (not_lt.1 hge)
        rw [W.right_inv hxW] at this
        exact hxB this
      · exfalso
        have hFx : F (F.symm y) = F.symm y := hFidA _ (hcovT _ hxW hxB) hxW
        rw [hxy] at hFx
        rw [← hFx] at hxW hxB
        exact hy.elim hxB hxW
  refine ⟨e, hesrc, hesm, heW, hetgt, fun R => ?_⟩
  -- far points go far
  have hmems : ∀ z, z ≠ 0 → z ∈ e.source := fun z hz => by
    rw [hesrc]
    exact hz
  have hcl : IsClosed (B ∪ W '' {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}) :=
    hB.union (hcompact 1 2 one_pos).isClosed
  have hsubt : B ∪ W '' {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} ⊆ e.target := by
    rw [hetgt]
    rintro y (h | ⟨w, ⟨h1, -⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (W.map_source (hmemW w (norm_pos_iff.1 (by linarith))))
  have hout : ∀ z, 1 ≤ ‖z‖ → e z ∈ B ∪ W '' {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hzt : e z ∈ e.target := e.map_source (hmems z hz0)
    rw [hetgt] at hzt
    rcases hzt with h | h
    · exact Or.inl h
    · have hws : W.symm (e z) ∈ W.source := W.map_target h
      have hw0 : W.symm (e z) ≠ 0 := by
        rw [hW] at hws
        exact hws
      have hWw : W (W.symm (e z)) = e z := W.right_inv h
      by_cases h2 : ‖W.symm (e z)‖ ≤ 2
      · refine Or.inr ⟨W.symm (e z), ⟨?_, h2⟩, hWw⟩
        by_contra hlt
        have h3 : e (W.symm (e z)) = e z := by
          rw [heW _ hw0 (by linarith), hWw]
        have h4 := e.injOn (hmems _ hw0) (hmems z hz0) h3
        rw [h4] at hlt
        exact hlt hz
      · refine Or.inl ?_
        rw [← hWw]
        exact hWB _ (by linarith)
  have hK₀ : IsCompact (closedBall (0 : E) R ∩ (B ∪ W '' {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2})) :=
    (isCompact_closedBall 0 R).inter_right hcl
  have hK₁ : IsCompact (e.symm '' (closedBall (0 : E) R ∩ (B ∪ W '' {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}))) :=
    hK₀.image_of_continuousOn (e.continuousOn_symm.mono (inter_subset_right.trans hsubt))
  obtain ⟨R', hR'⟩ := hK₁.isBounded.subset_closedBall (0 : E)
  refine ⟨max R' 1 + 1, fun z hz => ?_⟩
  by_contra hlt
  have hz1 : 1 ≤ ‖z‖ := by linarith [le_max_right R' 1]
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hmem : e.symm (e z) ∈ closedBall (0 : E) R' :=
    hR' ⟨e z, ⟨mem_closedBall_zero_iff.2 (not_le.1 hlt).le, hout z hz1⟩, rfl⟩
  rw [e.left_inv (hmems z hz0), mem_closedBall_zero_iff] at hmem
  linarith [le_max_left R' 1]

end Schoenflies
