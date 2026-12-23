import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureBall
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureTurns
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LinkExteriorClasses
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses

/-!
# Loops parallel to the dotted components

A dotted component moved along the normal field of its disc links the components as it does
itself, with framing zero. Lifted to a radius above one half it bounds an annulus and a parallel
disc near the pushed discs, so a cochain closed there gives it the value zero.

## Main results

* `Canon.SpatialFramedLink.exists_parallelLoop`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Real

namespace Canon

open DiscTube

/-- A loop that extends over a closed disc is killed by a closed cochain. -/
theorem IsClosedOn.apply_circleEdge_eq_zero_of_disc {X : Type} [TopologicalSpace X]
    {u : SingularSimplex X 1 → ℝ} (hu : IsClosedOn u univ)
    (f : C(closedBall (0 : ℂ) 1, X)) (q : C(Circle, closedBall (0 : ℂ) 1)) :
    u (circleEdge (f.comp q)) = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  rw [circleEdge_eq_pathSimplex (f.comp q) ((circlePath.map q.continuous).map f.continuous)
    fun t => rfl]
  exact hu.apply_map_eq_zero f _

/-- The linking matrix on a tube: the numbers of a parallel with framing zero. -/
theorem Link.IsDiscTubes.exists_parallel_linkingMatrix {F : SpatialFramedLink}
    {S : Finset (Fin F.numComponents)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ}
    (hd : F.toLink.IsSpanningDiscs S Δ) (h : F.toLink.IsDiscTubes S Δ δ)
    {i} (hi : i ∈ S) (h0 : F.framingNumber i = 0) {t : ℝ} (ht : t ≠ 0) (htδ : |t| ≤ δ) :
    ∃ c : ℝ → ℂ, Continuous c ∧ Periodic c 1 ∧ (∀ s, ‖c s‖ = 1) ∧
      (∀ s, thicken (Δ i) (c s, 0) = F.curve i s) ∧
      ∃ hl : ∀ l, AreDisjointLoops (fun s => thicken (Δ i) (c s, t)) (F.curve l),
        ∀ l, Canon.linkingNumber (hl l) = F.linkingMatrix i l := by
  obtain ⟨c, hc, hcp, hc1, hcL, hl, hli, hll⟩ := h.exists_parallel hd hi ht htδ
  refine ⟨c, hc, hcp, hc1, hcL, hl, fun l => ?_⟩
  by_cases e : i = l
  · subst e
    simp [SpatialFramedLink.linkingMatrix, h0, hli]
  · rw [SpatialFramedLink.linkingMatrix, dif_neg e]
    exact hll l (F.toLink.areDisjointLoops e) (Ne.symm e)

namespace SpatialFramedLink

/-- Near a dotted component a parallel loop, pushed to a radius above one half, has the value
zero under cochains closed near the pushed discs. -/
theorem exists_parallelLoop {F : SpatialFramedLink}
    {S : Finset (Fin F.numComponents)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    (hΔ : F.toLink.IsSpanningDiscs S Δ) {i : Fin F.numComponents} (hi : i ∈ S)
    (h0 : F.framingNumber i = 0) {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hiO : range (F.curve i) ⊆ O) {ε ρ : ℝ} (hε : 0 < ε) (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), Continuous γ ∧ Periodic γ 1 ∧ (∀ t, γ t ∈ O) ∧
      ∃ hγ : ∀ l, AreDisjointLoops γ (F.curve l),
        (∀ l, Canon.linkingNumber (hγ l) = F.linkingMatrix i l) ∧
        ∀ G : SingularSimplex ↥(F.toLink.dottedBall S Δ) 1 → ℝ,
          IsClosedOn G {x | x.1 ∈ thickening ε (F.toLink.pushedDiscs S Δ)} →
          ∀ p : C(Circle, ↥(F.toLink.dottedBall S Δ)),
            (∀ t : ℝ, (p (Circle.exp (2 * π * t))).1 = ρ • (toSphereThree (γ t)).1) →
              G (circleEdge p) = 0 := by
  obtain ⟨δ, h⟩ := hΔ.eventually_isDiscTubes.exists
  have hT := (h.smooth i hi).continuous
  have hST : Continuous fun q : ℂ × ℝ => (toSphereThree (thicken (Δ i) q)).1 :=
    continuous_subtype_val.comp (continuous_toSphereThree.comp hT)
  have hnear : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1,
      (dist (toSphereThree (thicken (Δ i) (z, η))).1 (toSphereThree (thicken (Δ i) (z, 0))).1 < ε) ∧
      (‖z‖ = 1 → thicken (Δ i) (z, η) ∈ O) := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
    refine Filter.Eventually.and ?_ ?_
    · have hc : ContinuousAt (fun q : ℝ × ℂ => dist (toSphereThree (thicken (Δ i) (q.2, q.1))).1
          (toSphereThree (thicken (Δ i) (q.2, 0))).1) (0, z) :=
        (Continuous.dist (hST.comp (continuous_snd.prodMk continuous_fst))
          (hST.comp (continuous_snd.prodMk continuous_const))).continuousAt
      exact hc.eventually (Iio_mem_nhds (by simpa using hε))
    · by_cases hz1 : ‖z‖ = 1
      · have hzO : thicken (Δ i) (z, 0) ∈ O := hiO (by
          rw [thicken_zero, ← hΔ.boundary i hi]
          exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz1))
        filter_upwards [(hT.comp
          (continuous_snd.prodMk continuous_fst)).continuousAt.preimage_mem_nhds
          (x := ((0 : ℝ), z)) (hO.mem_nhds hzO)] with q hq using fun _ => hq
      · filter_upwards [((isClosed_eq (continuous_snd.norm) continuous_const).isOpen_compl.mem_nhds
          (x := ((0 : ℝ), z)) hz1)] with q hq using fun h' => absurd h' hq
  obtain ⟨η, ⟨hη0, hηδ⟩, hη⟩ := (((eventually_mem_set.2
    (Ioo_mem_nhdsGT h.pos)) : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 δ).and
      (nhdsWithin_le_nhds hnear)).exists
  have hη' : |η| ≤ δ := by rw [abs_of_pos hη0]; exact hηδ.le
  obtain ⟨c, hc, hcp, hc1, -, hl, hlk⟩ :=
    h.exists_parallel_linkingMatrix hΔ hi h0 hη0.ne' hη'
  refine ⟨fun s => thicken (Δ i) (c s, η), hT.comp (hc.prodMk continuous_const),
    fun s => by simp only [hcp s],
    fun s => (hη (c s) (mem_closedBall_zero_iff.2 (hc1 s).le)).2 (hc1 s), hl, hlk,
    fun G hG p hp => ?_⟩
  -- the annulus and the parallel disc
  let Z : closedBall (0 : ℂ) 1 → ℂ := fun w => (2 * (max 1 (2 * ‖(w : ℂ)‖))⁻¹) • (w : ℂ)
  let R : closedBall (0 : ℂ) 1 → ℝ := fun w =>
    1 / 2 + max 0 (2 * ‖(w : ℂ)‖ - 1) * (ρ - 1 / 2)
  have hm : ∀ w : closedBall (0 : ℂ) 1, (0 : ℝ) < max 1 (2 * ‖(w : ℂ)‖) :=
    fun w => lt_max_of_lt_left one_pos
  have hZc : Continuous Z := (continuous_const.mul (Continuous.inv₀ (by fun_prop)
    fun w => (hm w).ne')).smul continuous_subtype_val
  have hZ : ∀ w, ‖Z w‖ = 2 * ‖(w : ℂ)‖ / max 1 (2 * ‖(w : ℂ)‖) := fun w => by
    show ‖(_ : ℝ) • (w : ℂ)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 (hm w).le))]
    ring
  have hR : ∀ w, R w ∈ Icc (1 / 2) ρ := fun w => by
    have h1 : max 0 (2 * ‖(w : ℂ)‖ - 1) ≤ 1 :=
      max_le zero_le_one (by linarith [mem_closedBall_zero_iff.1 w.2])
    simp only [R, mem_Icc]
    constructor <;>
      nlinarith [le_max_left 0 (2 * ‖(w : ℂ)‖ - 1), h1, hρ.1]
  have hgap : ∀ w, gap (Z w) (R w) = 0 := fun w => by
    rw [gap, hZ]
    rcases le_total (2 * ‖(w : ℂ)‖) 1 with h1 | h1
    · rw [max_eq_left h1, div_one]
      simp [R, h1]
    · rw [max_eq_right h1, div_self (by linarith), sub_self]
      exact max_eq_left (by linarith [(hR w).1])
  have hdom : ∀ w, ((Z w, η), R w) ∈ domain δ := fun w =>
    ⟨by simpa [abs_of_pos hη0] using hηδ, by simpa [hgap w] using h.pos⟩
  have hR1 : ∀ w, R w ≤ 1 := fun w => ((hR w).2).trans hρ.2.le
  let f : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 4) := fun w => ballTube (Δ i) ((Z w, η), R w)
  have hfD : ∀ w, f w ∈ F.toLink.dottedBall S Δ := fun w => by
    refine ⟨?_, fun hm' => hη0.ne' ?_⟩
    · rw [mem_ball_zero_iff, norm_ballTube _ (radius_pos_of_mem h.lt (hdom w)).le]
      exact (hR w).2.trans_lt hρ.2
    · exact (transverse_eq_zero_iff.1
        ((h.mem_pushedDiscs_iff hΔ hi (hdom w) (hR1 w)).1 hm')).1
  have hfε : ∀ w, f w ∈ thickening ε (F.toLink.pushedDiscs S Δ) := fun w => by
    have hw : Z w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hZ, div_le_one (hm w)]
      exact le_max_right _ _
    refine mem_thickening_iff.2 ⟨ballTube (Δ i) ((Z w, 0), R w),
      (h.mem_pushedDiscs_iff hΔ hi ⟨by simpa using h.pos, by simpa [hgap w] using h.pos⟩
        (hR1 w)).2 (by simp [hgap w]), ?_⟩
    have h0R : (0 : ℝ) ≤ R w := by linarith [(hR w).1]
    simp only [f, ballTube]
    rw [dist_smul₀, Real.norm_of_nonneg h0R]
    exact (mul_le_of_le_one_left dist_nonneg (hR1 w)).trans_lt (hη _ hw).1
  have hfc : Continuous f := ((show Continuous R by fun_prop).smul
    (hST.comp (hZc.prodMk continuous_const)))
  let Ω : Set ↥(F.toLink.dottedBall S Δ) :=
    {x | x.1 ∈ thickening ε (F.toLink.pushedDiscs S Δ)}
  let f' : C(closedBall (0 : ℂ) 1, ↥Ω) :=
    ⟨fun w => ⟨⟨f w, hfD w⟩, hfε w⟩, (hfc.subtype_mk _).subtype_mk _⟩
  obtain ⟨q, hq⟩ := exists_circleMap_of_periodic
    (f := fun s => (⟨c s, mem_closedBall_zero_iff.2 (hc1 s).le⟩ : closedBall (0 : ℂ) 1))
    (hc.subtype_mk _) fun s => Subtype.ext (hcp s)
  have hpe : p = (subtypeInclusion Ω).comp (f'.comp q) := by
    ext z : 1
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    rw [show a = 2 * π * (a / (2 * π)) by field_simp]
    refine Subtype.ext ((hp _).trans ?_)
    show _ = f (q _)
    rw [hq]
    simp [f, ballTube, Z, R, hc1]
    norm_num
  rw [hpe]
  exact (hG.comp_of_range_subset (subtypeInclusion Ω) (Subtype.range_coe).le
    ).apply_circleEdge_eq_zero_of_disc f' q

end SpatialFramedLink

end Canon

end
