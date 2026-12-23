/-
Disjoint framed surfaces in the four-ball on an unlinked framed link.
-/
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.RadialChart
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.PushedComponent

/-!
# Disjoint pushed surfaces

The components of a link of `ℝ³` with pairwise linking numbers zero and a tube whose parallels
have linking number zero with their components bound disjoint compact connected orientable
surfaces in the four-ball.  They meet the boundary sphere only in the components, and have
disjoint product neighbourhoods that are the tube on the sphere.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_pushedFramedSurfaces`: the surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Knot TopologicalFour.InfiniteCyclic

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {g : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) g}

/-- A continuous motion that starts as the identity keeps a compact set away from a closed set
disjoint from it for a short time. -/
theorem exists_pos_motion_avoid {E : Type*} [TopologicalSpace E] {f : E × ℝ → E}
    (hf : Continuous f) (hf0 : ∀ y, f (y, 0) = y) {G C : Set E} (hG : IsCompact G)
    (hC : IsClosed C) (hGC : Disjoint G C) :
    ∃ η > 0, ∀ y ∈ G, ∀ s : ℝ, |s| ≤ η → f (y, s) ∉ C := by
  obtain ⟨A, B, -, hB, hA, h0, hAB⟩ := generalized_tube_lemma hG
    (isCompact_singleton (x := (0 : ℝ))) (hC.isOpen_compl.preimage hf) (by
      rintro ⟨y, s⟩ ⟨hy, rfl : s = 0⟩
      show f (y, 0) ∉ C
      rw [hf0]
      exact disjoint_left.1 hGC hy)
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB 0 (h0 rfl)
  refine ⟨η / 2, by positivity, fun y hy s hs => hAB ⟨hA hy, hηB ?_⟩⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  linarith

/-- The image of a relatively open part of the half-space of radii at most one is relatively
open in the ball. -/
theorem radialChart_image_inter {Q O : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (hO : IsOpen O)
    (hQ : Q = O ∩ {q | q.2 ≤ 1}) (hQs : Q ⊆ radialChart.source) :
    ∃ O', IsOpen O' ∧ radialChart '' Q = O' ∩ closedBall 0 1 := by
  refine ⟨radialChart '' (radialChart.source ∩ O),
    radialChart.isOpen_image_of_subset_source (radialChart.open_source.inter hO) inter_subset_left,
    Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hs : q ∈ univ ×ˢ Ioi (0 : ℝ) := hQs hq
    rw [hQ] at hq
    refine ⟨⟨q, ⟨hs, hq.1⟩, rfl⟩, ?_⟩
    rw [mem_closedBall_zero_iff, norm_radialChart q.1 (le_of_lt hs.2)]
    exact hq.2
  · rintro _ ⟨⟨q, ⟨hs, hq⟩, rfl⟩, hn⟩
    have hs' : q ∈ univ ×ˢ Ioi (0 : ℝ) := hs
    rw [mem_closedBall_zero_iff, norm_radialChart q.1 (le_of_lt hs'.2)] at hn
    exact ⟨q, hQ ▸ ⟨hq, hn⟩, rfl⟩

/-- **Disjoint framed surfaces in the four-ball.**  The components of a link of `ℝ³` with
pairwise linking numbers zero and with a tube whose parallels do not link their components bound
surfaces of type `(h, 1, 0)` in `ℝ³` which, pushed into the four-ball along product
neighbourhoods `ν i`, are pairwise disjoint, meet the sphere only in the components, and there
carry the given tube. -/
theorem exists_pushedFramedSurfaces (T : Tube L)
    (hself : ∀ i, linkingIntegral (L i) (fun t => T i (t, 1)) = 0)
    (hpair : ∀ i j, i ≠ j → linkingIntegral (L i) (L j) = 0) :
    ∃ (ε : ℝ) (S : Fin g → Set (EuclideanSpace ℝ (Fin 3)))
      (ν : Fin g → EuclideanSpace ℝ (Fin 3) × ℂ → EuclideanSpace ℝ (Fin 4)), 0 < ε ∧
      (∀ i, (∃ h, Surface.IsOfType (S i) h 1 0) ∧ range (L i) ⊆ S i ∧ IsCompact (S i) ∧
        ContinuousOn (ν i) (S i ×ˢ closedBall 0 ε) ∧ InjOn (ν i) (S i ×ˢ closedBall 0 ε) ∧
        MapsTo (ν i) (S i ×ˢ closedBall 0 ε) (closedBall 0 1) ∧
        (∀ y ∈ S i, ∀ z ∈ closedBall (0 : ℂ) ε, ‖ν i (y, z)‖ = 1 ↔ y ∈ range (L i)) ∧
        (∀ t, ∀ z ∈ closedBall (0 : ℂ) ε,
          ν i (L i t, z) = (stereoInv (T i (t, z)) : EuclideanSpace ℝ (Fin 4))) ∧
        ∃ O, IsOpen O ∧ ν i '' (S i ×ˢ ball 0 ε) = O ∩ closedBall 0 1) ∧
      Pairwise fun i j => Disjoint (ν i '' (S i ×ˢ closedBall 0 ε))
        (ν j '' (S j ×ˢ closedBall 0 ε)) := by
  classical
  choose σ ψ c θ G hσ hψ hψT hc hGsub hG htype hsurf havoid hray using fun i =>
    exists_avoidingSpan T i (hself i) fun j hj => hpair i j (Ne.symm hj)
  choose ε₀ f hε₀ hf hf0 hfi hfT using fun i => exists_bicollar (T.componentTube i) (hσ i) (hψ i)
    (hψT i) (hc i) (hG i) (hGsub i) (hray i)
  -- the bicollars avoid the other tubes for a short time
  have hη : ∀ i, ∃ η > 0, ∀ y ∈ G i, ∀ s : ℝ, |s| ≤ η →
      f i (y, s) ∉ ⋃ j, ⋃ (_ : j ≠ i), T j '' (univ ×ˢ closedBall (0 : ℂ) (1 / 4)) := by
    intro i
    refine exists_pos_motion_avoid (hf i) (hf0 i) (hG i) (isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ =>
        (T.isCompact_image_prod j (isCompact_closedBall _ _)).isClosed) ?_
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨j, hj, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩⟩ := mem_iUnion₂.1 hy'
    exact havoid i j hj t w (by rw [mem_closedBall_zero_iff] at hw; linarith) hy
  choose η hη hηa using hη
  set d : ℝ := 8 * ((g : ℝ) + 2) with hd
  have hd16 : 16 ≤ d := by
    have : (0 : ℝ) ≤ g := g.cast_nonneg
    linarith
  set l : ℝ := 1 / d with hl
  have hlpos : 0 < l := by positivity
  have hl8 : l ≤ 1 / 8 := by
    rw [hl, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set ρ : Fin g → ℝ := fun i => 1 / 4 + ((i : ℝ) + 1) * (4 * l) with hρdef
  have hρ : ∀ i, l ≤ ρ i ∧ ρ i + l < 1 := by
    intro i
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have h2 : (g : ℝ) * (4 * l) ≤ 1 / 2 := by
      rw [hl, show (g : ℝ) * (4 * (1 / d)) = 4 * g / d by ring, div_le_iff₀ (by linarith)]
      linarith
    have h3 : 0 ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [hρdef]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ε ≤ 1 / 32 ∧ ε < l ∧ ∀ i, ε ≤ ε₀ i ∧ ε ≤ η i := by
    rcases isEmpty_or_nonempty (Fin g) with h | h
    · exact ⟨min (1 / 32) (l / 2), by positivity, min_le_left _ _,
        (min_le_right _ _).trans_lt (half_lt_self hlpos), fun i => h.elim i⟩
    · obtain ⟨k, -, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin g))
        (fun i => min (ε₀ i) (η i)) Finset.univ_nonempty
      refine ⟨min (min (1 / 32) (l / 2)) (min (ε₀ k) (η k)), ?_, ?_, ?_, fun i => ?_⟩
      · exact lt_min (by positivity) (lt_min (hε₀ k) (hη k))
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hlpos)
      · have h1 := (min_le_right (min (1 / 32) (l / 2)) (min (ε₀ k) (η k))).trans
          (hk i (Finset.mem_univ i))
        exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩
  choose P hPc hPi hPr hPe hPcases O hO hPO using fun i =>
    exists_push (T.componentTube i) (θ := θ i) (hG i) (hray i) (hsurf i) (hf i)
      ((hfi i).mono (Set.prod_mono Subset.rfl (Icc_subset_Icc
        (neg_le_neg (hεb.2.2 i).1) (hεb.2.2 i).1))) (hfT i) hεb.2.1 (hρ i).1 (hρ i).2 hl8 hεb.1 hε
  have hsrc : ∀ i, MapsTo (P i) (G i ×ˢ closedBall 0 ε) radialChart.source := fun i q hq =>
    ⟨mem_univ _, (hPr i q.1 hq.1 q.2 hq.2).1⟩
  have hnorm : ∀ i, ∀ y ∈ G i, ∀ z ∈ closedBall (0 : ℂ) ε,
      ‖radialChart (P i (y, z))‖ = (P i (y, z)).2 := fun i y hy z hz =>
    norm_radialChart _ (hPr i y hy z hz).1.le
  refine ⟨ε, G, fun i => radialChart ∘ P i, hε, fun i => ⟨(htype i).1, ?_, hG i,
    radialChart.continuousOn.comp (hPc i) (hsrc i),
    radialChart.injOn.comp (hPi i) (hsrc i), ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [← T.core i t]
    exact (hray i t 0 (by simp)).2 ⟨0, le_rfl, by simp⟩
  · rintro ⟨y, z⟩ ⟨hy, hz⟩
    rw [mem_closedBall_zero_iff]
    show ‖radialChart (P i (y, z))‖ ≤ 1
    rw [hnorm i y hy z hz]
    exact (hPr i y hy z hz).2.1
  · intro y hy z hz
    show ‖radialChart (P i (y, z))‖ = 1 ↔ _
    rw [hnorm i y hy z hz]
    exact (hPr i y hy z hz).2.2
  · intro t z hz
    show radialChart (P i (L i t, z)) = _
    rw [show P i (L i t, z) = (T i (t, z), 1) from hPe i t z hz, radialChart_apply, one_smul]
  · obtain ⟨O', hO', heq⟩ := radialChart_image_inter (hO i) (hPO i) (by
      rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      exact hsrc i ⟨hy, ball_subset_closedBall hz⟩)
    exact ⟨O', hO', by rw [image_comp, heq]⟩
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩ ⟨⟨y', z'⟩, ⟨hy', hz'⟩, h⟩
    have hP : P j (y', z') = P i (y, z) :=
      radialChart.injOn (hsrc j ⟨hy', hz'⟩) (hsrc i ⟨hy, hz⟩) h
    -- a point in the solid torus of one component is not moved there from the other surface
    have hexcl : ∀ a b, a ≠ b → ∀ x : EuclideanSpace ℝ (Fin 3),
        x ∈ T a '' (univ ×ˢ closedBall (0 : ℂ) (1 / 4)) →
          x ∉ f b '' (G b ×ˢ Icc (-ε) ε) := by
      rintro a b hab x hxa ⟨⟨y₀, s⟩, ⟨hy₀, hs⟩, rfl⟩
      exact hηa b y₀ hy₀ s ((abs_le.2 ⟨hs.1, hs.2⟩).trans (hεb.2.2 b).2)
        (mem_iUnion₂.2 ⟨a, hab, hxa⟩)
    rcases hPcases i y hy z hz with h1 | ⟨h1, h1'⟩
    · rcases hPcases j y' hy' z' hz' with h2 | ⟨h2, -⟩
      · rw [hP] at h2
        obtain ⟨p, -, hp⟩ := h1
        obtain ⟨q, -, hq⟩ := h2
        exact hij (T.injective (s := p.1) (w := p.2) (t := q.1) (w' := q.2)
          (hp.trans hq.symm)).1
      · rw [hP] at h2
        exact hexcl i j hij _ h1 h2
    · rcases hPcases j y' hy' z' hz' with h2 | ⟨-, h2'⟩
      · rw [hP] at h2
        exact hexcl j i (Ne.symm hij) _ h2 h1
      · rw [hP] at h2'
        have h3 : |ρ i - ρ j| ≤ 2 * ε := by
          calc |ρ i - ρ j| ≤ |ρ i - (P i (y, z)).2| + |(P i (y, z)).2 - ρ j| := abs_sub_le _ _ _
            _ ≤ 2 * ε := by rw [abs_sub_comm (ρ i)]; linarith
        have h4 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
          have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
          exact_mod_cast this
        rw [show ρ i - ρ j = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (4 * l) by simp [hρdef]; ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * l)] at h3
        nlinarith [hεb.2.1]

end TopologicalFour.SolvableAlgebraic
