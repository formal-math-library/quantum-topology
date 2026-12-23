/-
At the seam of a band the disc lies below the band.
-/
import Canon.Lemmas.StatementNotions.StateSurface.Pocket

/-!
# At the seam the disc lies below the band

The discs of a state surface meet the plane over a box in the two corner segments, the seams of
the band, and lie below the plane elsewhere. Near an inner point of a seam a disc is a half disc, so
it lies either in the pocket between the plane and the band or outside of it. At the end of the
seam on the overcrossing arc the rim leaves the box, where there is no pocket. So the discs avoid
the pocket along the whole seam up to its end on the undercrossing arc.

## Main results

* `StatementNotions.StateSurfaceGuts.eventually_notMem_pocket`
-/

open Set Filter Topology Metric Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped ContDiff

noncomputable section

namespace StatementNotions.StateSurfaceGuts

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ} {m : ℕ}
  {Δ : Fin m → closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}

/-- Near each of its rim points a disc of a family contains a connected piece of its inside which is
all there is of the family near the point below the plane. -/
theorem exists_connected_piece (hemb : ∀ j, IsEmbedding (Δ j))
    (hdis : Pairwise fun j k => Disjoint (range (Δ j)) (range (Δ k)))
    (hh : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ⋃ j, range (Δ j)) {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : O ∈ 𝓝 x) :
    ∃ S ⊆ O ∩ {p | p 2 < 0} ∩ ⋃ j, range (Δ j), IsPreconnected S ∧
      ∀ᶠ p in 𝓝 x, p ∈ ⋃ j, range (Δ j) → p 2 < 0 → p ∈ S := by
  obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
  have hcd : ∀ k, IsClosed (range (Δ k)) := fun k => (isCompact_range (hemb k).continuous).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((hemb j).continuous.continuousAt hO)
  let V : Set (closedBall (0 : ℂ) 1) := {w | (w : ℂ) ∈ ball (z : ℂ) ε ∩ ball 0 1}
  have hV : IsPreconnected V := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have : Subtype.val '' V = ball (z : ℂ) ε ∩ ball 0 1 := by
      ext w
      exact ⟨fun ⟨v, hv, hw⟩ => hw ▸ hv, fun hw => ⟨⟨w, ball_subset_closedBall hw.2⟩, hw, rfl⟩⟩
    rw [this]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  refine ⟨Δ j '' V, ?_, hV.image _ (hemb j).continuous.continuousOn, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨hball hw.1, (hh j w).1.lt_of_ne fun h0 => ?_⟩, mem_iUnion.2 ⟨j, w, rfl⟩⟩
    exact (mem_ball_zero_iff.1 hw.2).ne ((hh j w).2.1 h0)
  · obtain ⟨N, hN, hNV⟩ := (hemb j).isInducing.nhds_eq_comap z ▸ (ball_mem_nhds z hε)
    have hK : IsClosed (⋃ k, ⋃ _ : k ≠ j, range (Δ k)) := isClosed_iUnion_of_finite fun k =>
      isClosed_iUnion_of_finite fun _ => hcd k
    have hxK : Δ j z ∉ ⋃ k, ⋃ _ : k ≠ j, range (Δ k) := fun h => by
      simp only [mem_iUnion] at h
      obtain ⟨k, hk, hz⟩ := h
      exact disjoint_left.1 (hdis hk) hz (mem_range_self z)
    filter_upwards [hN, hK.isOpen_compl.mem_nhds hxK] with p hpN hpK hp hp2
    obtain ⟨k, w, rfl⟩ := mem_iUnion.1 hp
    obtain rfl : k = j := by
      by_contra hne
      exact hpK (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hne, mem_range_self w⟩⟩)
    refine ⟨w, ⟨hNV hpN, mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h0 => ?_)⟩, rfl⟩
    exact hp2.ne ((hh k w).2.2 h0)

/-- The inside of a disc comes near each point of its rim. -/
theorem frequently_mem_disc (hemb : ∀ j, IsEmbedding (Δ j))
    (hh : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ⋃ j, range (Δ j)) : ∃ᶠ p in 𝓝 x, p ∈ ⋃ j, range (Δ j) ∧ p 2 < 0 := by
  obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
  have hz : z ∈ closure {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} := by
    rw [closure_subtype]
    have : Subtype.val '' {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} = ball 0 1 := by
      ext w
      exact ⟨fun ⟨v, hv, hw⟩ => hw ▸ mem_ball_zero_iff.2 hv,
        fun hw => ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩⟩
    rw [this, closure_ball _ one_ne_zero]
    exact z.2
  refine ((hemb j).continuous.tendsto z).frequently ((mem_closure_iff_frequently.1 hz).mono
    fun w hw => ⟨mem_iUnion.2 ⟨j, w, rfl⟩, (hh j w).1.lt_of_ne fun h0 => ?_⟩)
  exact (show ‖(w : ℂ)‖ < 1 from hw).ne ((hh j w).2.1 h0)

/-- The point of the seam with the coordinate `w`. -/
def seam (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  slicePoint φ ((1, 0), w)

/-- Near an inner point of a seam the discs are in the pocket or outside of it. -/
theorem seam_dichotomy (h : IsFinBox φ a b) (hemb : ∀ j, IsEmbedding (Δ j))
    (hdis : Pairwise fun j k => Disjoint (range (Δ j)) (range (Δ k)))
    (hh : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    (hband : (⋃ j, range (Δ j)) ∩ band φ a b ⊆ {p | p 2 = 0}) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioc (0 : ℝ) 2)
    (hseam : seam φ w₀ ∈ ⋃ j, range (Δ j)) :
    (∀ᶠ p in 𝓝 (seam φ w₀), p ∈ ⋃ j, range (Δ j) → p ∉ slicePoint φ '' pocket a b) ∨
      ∀ᶠ p in 𝓝 (seam φ w₀), p ∈ ⋃ j, range (Δ j) → p 2 < 0 → p ∈ slicePoint φ '' pocket a b := by
  have hab : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < a s ∧ b (-s) < 0 := fun s hs =>
    ⟨(h.signs s ⟨by linarith [hs.1], hs.2⟩).1,
      (h.signs (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2⟩
  have ha := h.continuous_over
  have hb := h.continuous_under
  obtain ⟨B, hB, hBφ, -⟩ := exists_wideChart h.contDiff h.injOn h.det_ne_zero isOpen_univ
    (subset_univ _)
  let Ψ : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) (EuclideanSpace ℝ (Fin 3)) :=
    sliceHomeo.transOpenPartialHomeomorph
      ((B.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph liftHomeo)
  have hΨ : ∀ p, Ψ p = slicePoint φ p := fun p => by rw [← hBφ]; rfl
  have hΨs : ∀ p, p ∈ Ψ.source ↔ (p.2 / 2, p.2 / 2 - p.1.1) ∈ B.source := fun p => by
    simp [Ψ, sliceHomeo]
  have h0 : ((1, 0), w₀) ∈ Ψ.source := (hΨs _).2 (hB (mem_square_of_slice (s := 1)
    ⟨zero_le_one, le_rfl⟩ (by linarith [hw₀.1]) (by linarith [hw₀.2])))
  let U : Set ((ℝ × ℝ) × ℝ) := Ψ.source ∩ ({p | 0 < p.1.1} ∩ {p | 0 < p.2})
  have hU : IsOpen U := Ψ.open_source.inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have hUO : Ψ '' U ∈ 𝓝 (seam φ w₀) := by
    rw [seam, ← hΨ]
    exact (Ψ.isOpen_image_of_subset_source hU inter_subset_left).mem_nhds
      ⟨_, ⟨h0, show (0 : ℝ) < 1 from one_pos, hw₀.1⟩, rfl⟩
  obtain ⟨S, hS, hSc, hSn⟩ := exists_connected_piece hemb hdis hh hseam hUO
  -- the piece in coordinates
  let P₁ : Set ((ℝ × ℝ) × ℝ) :=
    {p | p.1.1 < 1} ∩ {p | p.2 * (a p.1.1 - b (-p.1.1)) < 2 * p.1.1 * (p.1.2 - b (-p.1.1))}
  let P₂ : Set ((ℝ × ℝ) × ℝ) :=
    {p | 1 < p.1.1} ∪ {p | 2 * p.1.1 * (p.1.2 - b (-p.1.1)) < p.2 * (a p.1.1 - b (-p.1.1))}
  have hP₁ : IsOpen P₁ := (isOpen_lt (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (by fun_prop))
  have hP₂ : IsOpen P₂ := (isOpen_lt (by fun_prop) (by fun_prop)).union
    (isOpen_lt (by fun_prop) (by fun_prop))
  have hP : Disjoint P₁ P₂ := disjoint_left.2 fun p h1 h2 => h2.elim
    (fun h2 => (show p.1.1 < 1 from h1.1).asymm h2) fun h2 => (show p.2 * (a p.1.1 - b (-p.1.1)) <
      2 * p.1.1 * (p.1.2 - b (-p.1.1)) from h1.2).asymm h2
  have hle : ∀ p : (ℝ × ℝ) × ℝ, p.1.1 ∈ Ioo (0 : ℝ) 1 → p.1.2 < 0 →
      p.2 * (a p.1.1 - b (-p.1.1)) ≤ 2 * p.1.1 * (p.1.2 - b (-p.1.1)) → p.2 ≤ 2 * p.1.1 :=
    fun p hs hz hp => by
      have h1 := hab _ hs
      refine le_of_mul_le_mul_right (hp.trans ?_) (show 0 < a p.1.1 - b (-p.1.1) by linarith)
      nlinarith [hs.1]
  have hSU : ∀ x ∈ S, ∃ p ∈ U, slicePoint φ p = x ∧ Ψ.symm x = p := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := (hS hx).1.1
    exact ⟨p, hp, (hΨ p).symm, Ψ.left_inv hp.1⟩
  have hS' : IsPreconnected (Ψ.symm '' S) := hSc.image _ (Ψ.continuousOn_symm.mono fun x hx => by
    obtain ⟨p, hp, rfl, -⟩ := hSU x hx
    exact hΨ p ▸ Ψ.map_source hp.1)
  have hsub : Ψ.symm '' S ⊆ P₁ ∪ P₂ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl, he⟩ := hSU x hx
    rw [he]
    have hz : p.1.2 < 0 := (slicePoint_two p).symm.trans_lt (hS hx).1.2
    rcases lt_trichotomy p.1.1 1 with h1 | h1 | h1
    · rcases lt_trichotomy (p.2 * (a p.1.1 - b (-p.1.1))) (2 * p.1.1 * (p.1.2 - b (-p.1.1)))
        with h2 | h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · have hs : p.1.1 ∈ Ioo (0 : ℝ) 1 := ⟨hp.2.1, h1⟩
        have := hband ⟨(hS hx).2, slicePoint_mem_band hs
          ⟨le_of_lt hp.2.2, hle p hs hz h2.le⟩ h2⟩
        exact absurd ((slicePoint_two p).symm.trans this) hz.ne
      · exact Or.inr (Or.inr h2)
    · refine Or.inr (Or.inr ?_)
      show 2 * p.1.1 * (p.1.2 - b (-p.1.1)) < p.2 * (a p.1.1 - b (-p.1.1))
      rw [h1, h.over_one, h.under_neg_one]
      linarith
    · exact Or.inr (Or.inl h1)
  rcases hS'.subset_or_subset hP₁ hP₂ hP hsub with hs | hs
  · refine Or.inr (hSn.mono fun x hx hxK hx2 => ?_)
    have hxS := hx hxK hx2
    obtain ⟨p, hp, rfl, he⟩ := hSU x hxS
    have h1 : p ∈ P₁ := he ▸ hs ⟨_, hxS, rfl⟩
    rw [slicePoint_two] at hx2
    have hs1 : p.1.1 ∈ Ioo (0 : ℝ) 1 := ⟨hp.2.1, h1.1⟩
    exact ⟨p, ⟨hs1, hx2, ⟨le_of_lt hp.2.2, hle p hs1 hx2 (le_of_lt h1.2)⟩, le_of_lt h1.2⟩, rfl⟩
  · refine Or.inl (hSn.mono fun x hx hxK => ?_)
    rintro ⟨q, hq, rfl⟩
    have hxS := hx hxK ((slicePoint_two q).trans_lt hq.2.1)
    obtain ⟨p, hp, hpq, he⟩ := hSU _ hxS
    have hqs : q ∈ Ψ.source := (hΨs _).2 (hB (mem_square_of_slice (Ioo_subset_Icc_self hq.1)
      (by linarith [hq.1.2, hq.2.2.1.1]) hq.2.2.1.2))
    obtain rfl : p = q := Ψ.injOn hp.1 hqs (by rw [hΨ, hΨ, hpq])
    have h1 : p ∈ P₂ := he ▸ hs ⟨_, hxS, rfl⟩
    exact h1.elim (fun h2 => lt_asymm hq.1.2 h2) fun h2 => not_lt.2 hq.2.2.2 h2

/-- At the end of the seam on the overcrossing arc a disc comes out of the box. -/
theorem seam_end (h : IsFinBox φ a b) (hemb : ∀ j, IsEmbedding (Δ j))
    (hh : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    (hrim : ∀ q ∈ square, lift (φ q) 0 ∈ ⋃ j, range (Δ j) → q ∈ cornerSegments)
    (hseam : seam φ 2 ∈ ⋃ j, range (Δ j)) :
    ¬ ∀ᶠ p in 𝓝 (seam φ 2), p ∈ ⋃ j, range (Δ j) → p 2 < 0 → p ∈ slicePoint φ '' pocket a b := by
  intro hev
  obtain ⟨B, hB, hBφ, -⟩ := exists_wideChart h.contDiff h.injOn h.det_ne_zero isOpen_univ
    (subset_univ _)
  let W : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 2 * (B.symm (vertProj x)).1
  have hWseam : ∀ w ∈ Icc (0 : ℝ) 2, vertProj (seam φ w) ∈ B.target ∧ W (seam φ w) = w := by
    intro w hw
    have hsq := mem_square_of_slice (s := 1) ⟨zero_le_one, le_rfl⟩ (by linarith [hw.1])
      (by linarith [hw.2] : w ≤ 2 * 1)
    have he : vertProj (seam φ w) = B (w / 2, w / 2 - 1) := by
      rw [seam, slicePoint, vertProj_lift, hBφ]
    refine ⟨he ▸ B.map_source (hB hsq), ?_⟩
    simp only [W, he, B.left_inv (hB hsq)]
    ring
  have hWc : ContinuousOn W (vertProj ⁻¹' B.target) := continuousOn_const.mul
    (B.continuousOn_symm.comp continuous_vertProj.continuousOn fun _ h => h).fst
  -- near the end the rims are seams
  have hrims : ∀ᶠ x in 𝓝 (seam φ 2), x ∈ ⋃ j, range (Δ j) → x 2 = 0 →
      ∃ w ∈ Icc (0 : ℝ) 2, x = seam φ w := by
    have hsq : (1, (0 : ℝ)) ∈ square := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have he : vertProj (seam φ 2) = B (1, 0) := by
      rw [seam, slicePoint, vertProj_lift, hBφ]
      norm_num
    have hcont : ContinuousAt (fun x => B.symm (vertProj x)) (seam φ 2) := by
      refine ContinuousAt.comp ?_ continuous_vertProj.continuousAt
      rw [he]
      exact B.continuousAt_symm (B.map_source (hB hsq))
    have hpos : ∀ᶠ x in 𝓝 (seam φ 2), 0 < (B.symm (vertProj x)).1 - (B.symm (vertProj x)).2 := by
      refine (hcont.fst.sub hcont.snd).eventually (lt_mem_nhds ?_)
      simp only [Pi.sub_apply, he, B.left_inv (hB hsq)]
      norm_num
    have hcl : IsClosed (vertProj ⁻¹' (φ '' square)) :=
      ((isCompact_Icc.prod isCompact_Icc).image h.contDiff.continuous).isClosed.preimage
        continuous_vertProj
    filter_upwards [hev.eventually_nhds, hpos] with x hx hxs hxK hx2
    have hxsq : vertProj x ∈ φ '' square := by
      by_contra hn
      obtain ⟨p, ⟨hpK, hp2⟩, hp, hpn⟩ := ((frequently_mem_disc hemb hh hxK).and_eventually
        (hx.and (hcl.isOpen_compl.mem_nhds hn))).exists
      obtain ⟨q, hq, rfl⟩ := hp hpK hp2
      refine hpn ⟨_, mem_square_of_slice (Ioo_subset_Icc_self hq.1)
        (by linarith [hq.1.2, hq.2.2.1.1]) hq.2.2.1.2, ?_⟩
      rw [slicePoint, vertProj_lift]
    obtain ⟨q, hq, hqx⟩ := hxsq
    have hxe : x = lift (φ q) 0 := by
      rw [hqx, ← hx2]
      exact (liftHomeo.apply_symm_apply x).symm
    obtain ⟨σ, u, hσ, hu, rfl⟩ := hrim q hq (hxe ▸ hxK)
    have hBq : B.symm (vertProj x) = ((1 - u) * σ, -(u * σ)) := by
      rw [← hqx, ← hBφ, B.left_inv (hB hq)]
    rw [hBq] at hxs
    obtain rfl : σ = 1 := hσ.resolve_right fun h1 => by
      rw [h1] at hxs
      simp only [] at hxs
      linarith
    refine ⟨2 * (1 - u), ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    rw [hxe, seam, slicePoint]
    congr 2
    refine Prod.ext ?_ ?_ <;> simp only [] <;> ring
  -- the rim near the end
  obtain ⟨j, z, hz⟩ := mem_iUnion.1 hseam
  have hz1 : ‖(z : ℂ)‖ = 1 := (hh j z).2.1 (by rw [hz, seam, slicePoint_two])
  have hmem : ∀ θ : ℝ, (Circle.exp θ : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun θ => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul, hz1]
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => Δ j ⟨Circle.exp θ * z, hmem θ⟩
  have hc : Continuous c := (hemb j).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hc0 : c 0 = seam φ 2 := by
    simp only [c, Circle.exp_zero, Circle.coe_one, one_mul]
    exact hz
  have hcK : ∀ θ, c θ ∈ ⋃ j, range (Δ j) ∧ c θ 2 = 0 := fun θ =>
    ⟨mem_iUnion.2 ⟨j, mem_range_self _⟩, (hh j _).2.2 (by simp [hz1])⟩
  have hev' : ∀ᶠ θ in 𝓝 (0 : ℝ), ∃ w ∈ Icc (0 : ℝ) 2, c θ = seam φ w :=
    ((hc.tendsto' 0 _ hc0).eventually hrims).mono fun θ hθ => hθ (hcK θ).1 (hcK θ).2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev'
  set δ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hin : ∀ θ ∈ Icc (-δ) δ, ∃ w ∈ Icc (0 : ℝ) 2, c θ = seam φ w := fun θ hθ => hball (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hθ).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)))
  have hWcon : ContinuousOn (W ∘ c) (Icc (-δ) δ) := hWc.comp hc.continuousOn fun θ hθ => by
    obtain ⟨w, hw, he⟩ := hin θ hθ
    rw [he]
    exact (hWseam w hw).1
  have hWinj : InjOn (W ∘ c) (Icc (-δ) δ) := fun θ hθ θ' hθ' he => by
    obtain ⟨w, hw, hcw⟩ := hin θ hθ
    obtain ⟨w', hw', hcw'⟩ := hin θ' hθ'
    have hww : w = w' := by
      have := he
      rwa [Function.comp_apply, Function.comp_apply, hcw, hcw', (hWseam w hw).2,
        (hWseam w' hw').2] at this
    have h1 := (hemb j).injective (hcw.trans (hww ▸ hcw'.symm))
    have h2 : Circle.exp θ = Circle.exp θ' := Subtype.ext (mul_right_cancel₀
      (norm_ne_zero_iff.1 (hz1.symm ▸ one_ne_zero)) (congrArg Subtype.val h1))
    have hπ : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
    rw [← Circle.arg_exp (x := θ) (by linarith [hθ.1]) (by linarith [hθ.2]),
      ← Circle.arg_exp (x := θ') (by linarith [hθ'.1]) (by linarith [hθ'.2]), h2]
  have hmax : ∀ θ ∈ Icc (-δ) δ, (W ∘ c) θ ≤ (W ∘ c) 0 := fun θ hθ => by
    obtain ⟨w, hw, hcw⟩ := hin θ hθ
    rw [Function.comp_apply, Function.comp_apply, hcw, hc0, (hWseam w hw).2,
      (hWseam 2 ⟨zero_le_two, le_rfl⟩).2]
    exact hw.2
  have m0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ0.le⟩
  have m1 : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have m2 : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  rcases hWcon.strictMonoOn_of_injOn_Icc' (by linarith) hWinj with hm | hm
  · exact absurd (hm m0 m1 hδ0) (not_lt.2 (hmax _ m1))
  · exact absurd (hm m2 m0 (by linarith)) (not_lt.2 (hmax _ m2))

/-- **At the seam the discs avoid the pocket.** Discs below the plane which meet it over the box in
the corner segments only, and the band in the plane only, do not reach the pocket near the seam, but
for its end on the undercrossing arc. -/
theorem eventually_notMem_pocket (h : IsFinBox φ a b) (hemb : ∀ j, IsEmbedding (Δ j))
    (hdis : Pairwise fun j k => Disjoint (range (Δ j)) (range (Δ k)))
    (hh : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1))
    (hband : (⋃ j, range (Δ j)) ∩ band φ a b ⊆ {p | p 2 = 0})
    (hrim : ∀ q ∈ square, lift (φ q) 0 ∈ ⋃ j, range (Δ j) → q ∈ cornerSegments)
    (hseam : ∀ w ∈ Ioc (0 : ℝ) 2, seam φ w ∈ ⋃ j, range (Δ j)) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 2) :
    ∀ᶠ p in 𝓝 (seam φ w), p ∈ ⋃ j, range (Δ j) → p ∉ slicePoint φ '' pocket a b := by
  have hs : Continuous (seam φ) :=
    (continuous_slicePoint h.contDiff.continuous).comp (by fun_prop)
  let A : Set ℝ := {w | ∀ᶠ p in 𝓝 (seam φ w), p ∈ ⋃ j, range (Δ j) →
    p ∉ slicePoint φ '' pocket a b}
  let A' : Set ℝ := {w | ∀ᶠ p in 𝓝 (seam φ w), p ∈ ⋃ j, range (Δ j) → p 2 < 0 →
    p ∈ slicePoint φ '' pocket a b}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds.preimage hs
  have hA' : IsOpen A' := isOpen_setOfPred_eventually_nhds.preimage hs
  have hsub : Ioc (0 : ℝ) 2 ⊆ A ∪ A' := fun v hv =>
    seam_dichotomy h hemb hdis hh hband hv (hseam v hv)
  have h2 : (2 : ℝ) ∈ Ioc (0 : ℝ) 2 := ⟨two_pos, le_rfl⟩
  have hnA' := seam_end h hemb hh hrim (hseam 2 h2)
  by_contra hn
  have hwA' : w ∈ A' := (hsub hw).resolve_left hn
  obtain ⟨v, hv, hvA, hvA'⟩ := isPreconnected_Ioc A A' hA hA' hsub
    ⟨2, h2, (hsub h2).resolve_right hnA'⟩ ⟨w, hw, hwA'⟩
  obtain ⟨p, ⟨hpK, hp2⟩, hp, hp'⟩ := ((frequently_mem_disc hemb hh (hseam v hv)).and_eventually
    (Filter.Eventually.and hvA hvA')).exists
  exact hp hpK (hp' hpK hp2)

end StatementNotions.StateSurfaceGuts

end
