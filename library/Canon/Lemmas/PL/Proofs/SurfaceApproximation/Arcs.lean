/-
Polygonal arcs near disjoint arcs of a polyhedron.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.EdgeArc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.PolygonPath
import Mathlib.Topology.Perfect

/-!
# Polygonal arcs near disjoint arcs of a polyhedron

Finitely many arcs of a polyhedron meet in common ends only.  Then there are polygonal arcs with the
same ends, near them, which meet in common ends only, and arcs that are polygonal already are kept.
Near their ends the new arcs are straight, and there they reach the old ones where these leave a
small ball for the last time.

## Main results

* `PL.exists_polygonal_arcs`
-/

open Set Filter Metric Topology Geometry Canon
open Jordan (IsArc)
open NormalSurfaces.Conjugacy (InSegments inSegments_segment)

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : SimplicialComplex ℝ E}

/-- A polygonal arc contains with a point near its end all points near the end on the same ray. -/
theorem eventually_radial [FiniteDimensional ℝ E] (hL : L.faces.Finite) {A : Set E} {a b : E}
    (hA : IsArc A a b) (hs : InSegments L A) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ A, dist y a ≤ ρ → ∀ s : ℝ, 0 ≤ s → s * dist y a ≤ ρ →
      a + s • (y - a) ∈ A := by
  classical
  obtain ⟨S, hS, hAS⟩ := hs
  obtain ⟨K', hK', -, hseg⟩ := NormalSurfaces.Conjugacy.exists_subdivision_edges hL S hS
  obtain ⟨γ, hγ, hi, rfl, rfl, rfl⟩ := hA
  obtain ⟨P, hP, hP0, -⟩ := NormalSurfaces.Conjugacy.exists_bijOn_Icc hK' zero_lt_one hγ hi
    (hAS.trans (iUnion₂_subset hseg))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨U, hU, B, hB, hUB⟩ := hP.isPiecewiseAffineOn.2 0 h0
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  have hb : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  obtain ⟨b', hb', u, hu⟩ := BordismPresentation.StringNets.exists_affine_germ_right hb
    (hP.isPiecewiseAffineOn.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
    (hB.toFinset.image ContinuousAffineMap.toAffineMap) fun s hs => by
      obtain ⟨g, hg, hsg⟩ := hUB s (hεU ⟨by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
        linarith [hs.2, min_le_left (ε / 2) 1], hs.1, hs.2.trans (min_le_right _ _)⟩)
      exact ⟨g, Finset.mem_image_of_mem _ (hB.mem_toFinset.2 hg), hsg⟩
  have hb1 : b' ≤ 1 := hb'.2.trans (min_le_right _ _)
  have hPu : ∀ s ∈ Icc 0 b', P s = γ 0 + s • u := fun s hs => by rw [hu s hs, hP0, sub_zero]
  have hune : 0 < ‖u‖ := norm_pos_iff.2 fun h => hb'.1.ne' <|
    hP.bijOn.injOn ⟨hb'.1.le, hb1⟩ h0 (by rw [hPu b' (right_mem_Icc.2 hb'.1.le), h, hP0]; simp)
  have hfar : γ 0 ∉ P '' Icc b' 1 := by
    rintro ⟨t, ht, h⟩
    have := hP.bijOn.injOn ⟨hb'.1.le.trans ht.1, ht.2⟩ h0 (h.trans hP0.symm)
    exact absurd (this ▸ ht.1) (not_le.2 hb'.1)
  have hcomp : IsClosed (P '' Icc b' 1) := (isCompact_Icc.image_of_continuousOn
    (hP.isPiecewiseAffineOn.1.mono (Icc_subset_Icc_left hb'.1.le))).isClosed
  obtain ⟨r, hr, hrP⟩ := Metric.isOpen_iff.1 hcomp.isOpen_compl _ hfar
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT (mul_pos hb'.1 hune)] with ρ hρr hρu y hy hyρ s
    hs hsρ
  obtain ⟨t, ht, rfl⟩ := hP.bijOn.surjOn hy
  have htb : t < b' := not_le.1 fun h => hrP (mem_ball.2 (hyρ.trans_lt hρr.2)) ⟨t, ⟨h, ht.2⟩, rfl⟩
  have hPt := hPu t ⟨ht.1, htb.le⟩
  rw [hPt, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, ← mul_assoc]
    at hsρ
  have hst : s * t ≤ b' := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.1 h) hune
    linarith [hρu.2]
  rw [hPt, add_sub_cancel_left, smul_smul, ← hPu _ ⟨mul_nonneg hs ht.1, hst⟩]
  exact hP.bijOn.mapsTo ⟨mul_nonneg hs ht.1, hst.trans hb1⟩

omit [NormedSpace ℝ E] in
/-- An arc that starts on a ball and meets it nowhere else starts on its sphere. -/
theorem le_dist_of_inter_eq {T : Set E} {a y z : E} {ρ : ℝ} (hT : IsArc T y z)
    (h : T ∩ closedBall a ρ = {y}) : ∀ x ∈ T, ρ ≤ dist x a := by
  intro x hx
  by_contra! hlt
  obtain rfl : x = y := h.subset ⟨hx, hlt.le⟩
  obtain ⟨w, ⟨hw, hwT⟩, hwx⟩ := preperfect_iff_nhds.1 (IsPreconnected.preperfect_of_nontrivial
    ⟨_, hT.left_mem, _, hT.right_mem, hT.ne⟩ hT.isPreconnected) x hx _
    (isOpen_ball.mem_nhds (mem_ball.2 hlt))
  exact hwx (h.subset ⟨hwT, ball_subset_closedBall hw⟩)

omit [NormedSpace ℝ E] in
/-- The part of an arc between the balls of one radius around its ends. -/
theorem exists_middle_part {A : Set E} {a b : E} (hA : IsArc A a b) {ρ : ℝ} (hρ : 0 < ρ)
    (hab : 2 * ρ < dist a b) :
    ∃ (T : Set E) (y z : E), T ⊆ A ∧ IsArc T y z ∧ dist y a = ρ ∧ dist z b = ρ ∧
      ∀ x ∈ T, ρ ≤ dist x a ∧ ρ ≤ dist x b := by
  have hfar : ∀ x, dist x a ≤ ρ → dist x b ≤ ρ → False := fun x h h' => by
    linarith [dist_triangle_left a b x]
  obtain ⟨y, ⟨-, hy⟩, hy'⟩ := hA.symm.exists_first_mem (isClosed_closedBall (x := a) (ε := ρ))
    ⟨a, hA.left_mem, mem_closedBall_self hρ.le⟩
  obtain ⟨A', hA', harc, hinter⟩ := hy'.resolve_left fun h =>
    hfar y hy (by rw [h, dist_self]; exact hρ.le)
  obtain ⟨z, ⟨-, hz⟩, hz'⟩ := harc.symm.exists_first_mem (isClosed_closedBall (x := b) (ε := ρ))
    ⟨b, harc.left_mem, mem_closedBall_self hρ.le⟩
  obtain ⟨T, hT, hTarc, hTinter⟩ := hz'.resolve_left fun h => hfar y hy (h ▸ hz)
  have h₁ := le_dist_of_inter_eq harc.symm hinter
  have h₂ := le_dist_of_inter_eq hTarc.symm hTinter
  exact ⟨T, y, z, hT.trans hA', hTarc, le_antisymm hy (h₁ y harc.right_mem),
    le_antisymm hz (h₂ z hTarc.right_mem), fun x hx => ⟨h₁ x (hT hx), h₂ x hx⟩⟩

/-- **Polygonal arcs near disjoint arcs.** -/
theorem exists_polygonal_arcs [FiniteDimensional ℝ E] (hL : L.faces.Finite) {ι : Type*} [Finite ι]
    {Γ : ι → Set E} {p : ι → Bool → E} (hΓ : ∀ i, IsArc (Γ i) (p i false) (p i true))
    (hΓL : ∀ i, Γ i ⊆ L.space) (hd : ∀ i j, i ≠ j → Γ i ∩ Γ j ⊆ range (p i) ∩ range (p j))
    {O : ι → Set E} (hO : ∀ i, IsOpen (O i)) (hΓO : ∀ i, Γ i ⊆ O i) :
    ∃ A : ι → Set E, (∀ i, IsArc (A i) (p i false) (p i true) ∧ A i ⊆ L.space ∩ O i ∧
      InSegments L (A i) ∧ (InSegments L (Γ i) → A i = Γ i)) ∧
      ∀ i j, i ≠ j → A i ∩ A j ⊆ range (p i) ∩ range (p j) := by
  classical
  have hpΓ : ∀ i b, p i b ∈ Γ i := fun i b => by
    cases b
    exacts [(hΓ i).left_mem, (hΓ i).right_mem]
  -- the radius of the balls around the ends
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ i, InSegments L (Γ i) → ∀ b, ∀ y ∈ Γ i, dist y (p i b) ≤ ρ → ∀ s : ℝ, 0 ≤ s →
        s * dist y (p i b) ≤ ρ → p i b + s • (y - p i b) ∈ Γ i) ∧
      (∀ i b j c, p i b ≠ p j c → 2 * ρ < dist (p i b) (p j c)) ∧
      (∀ i b j, p i b ∉ Γ j → ∀ y ∈ Γ j, ρ < dist y (p i b)) ∧
      ∀ i b, ∀ y ∈ L.space, dist y (p i b) ≤ ρ → segment ℝ (p i b) y ⊆ L.space ∩ O i := by
    simp only [eventually_and, eventually_all]
    refine ⟨fun i hi b => ?_, fun i b j c h => ?_, fun i b j h => ?_, fun i b => ?_⟩
    · cases b
      exacts [eventually_radial hL (hΓ i) hi, eventually_radial hL (hΓ i).symm hi]
    · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 h))] with ρ hρ
      linarith [hρ.2]
    · obtain ⟨r, hr, hrΓ⟩ := Metric.isOpen_iff.1 (hΓ j).isCompact.isClosed.isOpen_compl _ h
      filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ y hy
      by_contra! hle
      exact hrΓ (mem_ball.2 (hle.trans_lt hρ.2)) hy
    · obtain ⟨r, hr, -, hrL⟩ := NormalSurfaces.Conjugacy.exists_ball_segment_subset hL
        (hΓL i (hpΓ i b)) (hO i) (hΓO i (hpΓ i b))
      filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ y hy hle
      exact hrL y ⟨hy, mem_ball.2 (hle.trans_lt hρ.2)⟩
  obtain ⟨ρ, ⟨hrad, hsep, hoff, hseg⟩, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hρ : 0 < ρ := hρ
  -- the middle parts and the ends of the arcs in the balls
  choose T y z hTΓ hTarc hy hz hTd using fun i =>
    exists_middle_part (hΓ i) hρ (hsep i false i true (hΓ i).ne)
  let Y : ι → Bool → E := fun i b => cond b (z i) (y i)
  have hY : ∀ i b, dist (Y i b) (p i b) = ρ := fun i b => by
    cases b
    exacts [hy i, hz i]
  have hYT : ∀ i b, Y i b ∈ T i := fun i b => by
    cases b
    exacts [(hTarc i).left_mem, (hTarc i).right_mem]
  have hTd' : ∀ i, ∀ x ∈ T i, ∀ b, ρ ≤ dist x (p i b) := fun i x hx b => by
    cases b
    exacts [(hTd i x hx).1, (hTd i x hx).2]
  have hTr : ∀ i, ∀ x ∈ T i, x ∉ range (p i) := by
    rintro i _ hx ⟨b, rfl⟩
    have := hTd' i _ hx b
    rw [dist_self] at this
    exact hρ.not_ge this
  -- points of the segment from an end to the middle part
  have hspoke : ∀ i b, ∀ x ∈ segment ℝ (p i b) (Y i b), dist x (p i b) ≤ ρ ∧
      x = p i b + (dist x (p i b) / ρ) • (Y i b - p i b) := by
    rintro i b _ hx
    rw [segment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have : dist (p i b + s • (Y i b - p i b)) (p i b) = s * ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, ← dist_eq_norm,
        hY]
    rw [this, mul_div_cancel_right₀ _ hρ.ne']
    exact ⟨mul_le_of_le_one_left hρ.le hs.2, rfl⟩
  let S : ι → Set E := fun i => ⋃ b, segment ℝ (p i b) (Y i b)
  have hSS : ∀ i j, i ≠ j → S i ∩ S j ⊆ range (p i) ∩ range (p j) := by
    rintro i j hij x ⟨hx, hx'⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    obtain ⟨c, hc⟩ := mem_iUnion.1 hx'
    obtain ⟨h₁, h₁'⟩ := hspoke i b x hb
    obtain ⟨h₂, h₂'⟩ := hspoke j c x hc
    have hpp : p i b = p j c := by
      by_contra h
      linarith [hsep i b j c h, dist_triangle_left (p i b) (p j c) x]
    rw [hpp] at h₁'
    by_cases h0 : dist x (p j c) = 0
    · exact ⟨⟨b, hpp.trans (dist_eq_zero.1 h0).symm⟩, c, (dist_eq_zero.1 h0).symm⟩
    · have := smul_right_injective E (div_ne_zero h0 hρ.ne')
        (add_left_cancel (h₁'.symm.trans h₂'))
      have hYY : Y i b = Y j c := sub_left_injective this
      exact absurd (hd i j hij ⟨hTΓ i (hYT i b), hYY ▸ hTΓ j (hYT j c)⟩).1 (hTr i _ (hYT i b))
  have hSΓ : ∀ i j, i ≠ j → InSegments L (Γ j) → S i ∩ Γ j ⊆ range (p i) ∩ range (p j) := by
    rintro i j hij hj x ⟨hx, hx'⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    obtain ⟨h₁, h₁'⟩ := hspoke i b x hb
    have hpj : p i b ∈ Γ j := by
      by_contra h
      exact absurd (hoff i b j h x hx') (not_lt.2 h₁)
    obtain ⟨c, hc⟩ := (hd i j hij ⟨hpΓ i b, hpj⟩).2
    by_cases h0 : dist x (p i b) = 0
    · exact ⟨⟨b, (dist_eq_zero.1 h0).symm⟩, c, hc.trans (dist_eq_zero.1 h0).symm⟩
    · have := hrad j hj c x hx' (hc ▸ h₁) (ρ / dist x (p i b)) (div_nonneg hρ.le dist_nonneg)
        (by rw [hc, div_mul_cancel₀ _ h0])
      rw [hc, show x - p i b = (dist x (p i b) / ρ) • (Y i b - p i b) from
        sub_eq_iff_eq_add'.2 h₁', smul_smul, div_mul_div_cancel₀' hρ.ne', div_self h0, one_smul,
        add_sub_cancel] at this
      exact absurd (hd i j hij ⟨hTΓ i (hYT i b), this⟩).1 (hTr i _ (hYT i b))
  have hTS : ∀ i j, i ≠ j → ∀ x ∈ T i, x ∉ S j := by
    rintro i j hij x hx hxS
    obtain ⟨c, hc⟩ := mem_iUnion.1 hxS
    obtain ⟨h₂, h₂'⟩ := hspoke j c x hc
    have hpi : p j c ∈ Γ i := by
      by_contra h
      exact absurd (hoff j c i h x (hTΓ i hx)) (not_lt.2 h₂)
    obtain ⟨b, hb⟩ := (hd i j hij ⟨hpi, hpΓ j c⟩).1
    rw [le_antisymm h₂ (hb ▸ hTd' i x hx b), div_self hρ.ne', one_smul, add_sub_cancel] at h₂'
    exact hTr i x hx (hd i j hij ⟨hTΓ i hx, h₂' ▸ hTΓ j (hYT j c)⟩).1
  have hTΓ' : ∀ i j, i ≠ j → ∀ x ∈ T i, x ∉ Γ j := fun i j hij x hx h =>
    hTr i x hx (hd i j hij ⟨hTΓ i hx, h⟩).1
  let C : ι → Set E := fun i => if InSegments L (Γ i) then Γ i else S i
  have hCclosed : ∀ i, IsClosed (C i) := fun i => by
    by_cases hi : InSegments L (Γ i)
    · simpa only [C, if_pos hi] using (hΓ i).isCompact.isClosed
    · simp only [C, if_neg hi]
      exact isClosed_iUnion_of_finite fun b => by
        rw [← convexHull_pair]
        exact ((finite_singleton _).insert _).isClosed_convexHull ℝ
  have hCC : ∀ i j, i ≠ j → C i ∩ C j ⊆ range (p i) ∩ range (p j) := fun i j hij => by
    by_cases hi : InSegments L (Γ i) <;> by_cases hj : InSegments L (Γ j) <;>
      simp only [C, hi, hj, if_true, if_false]
    · exact hd i j hij
    · rw [inter_comm, inter_comm (range (p i))]
      exact hSΓ j i hij.symm hi
    · exact hSΓ i j hij hj
    · exact hSS i j hij
  have hTC : ∀ i j, i ≠ j → Disjoint (T i) (C j) := fun i j hij => disjoint_left.2 fun x hx => by
    by_cases hj : InSegments L (Γ j) <;> simp only [C, hj, if_true, if_false]
    exacts [hTΓ' i j hij x hx, hTS i j hij x hx]
  -- thin neighbourhoods of the middle parts
  have hthin : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ i j, i ≠ j → Disjoint (thickening δ (T i)) (thickening δ (C j)) ∧
        Disjoint (thickening δ (T i)) (thickening δ (T j))) ∧ ∀ i, thickening δ (T i) ⊆ O i := by
    have key : ∀ {A B : Set E}, IsCompact A → IsClosed B → Disjoint A B →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint (thickening δ A) (thickening δ B) := fun hA hB h => by
      obtain ⟨δ, hδ, hd⟩ := h.exists_thickenings hA hB
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact hd.mono (thickening_mono hε.2.le _) (thickening_mono hε.2.le _)
    simp only [eventually_and, eventually_all]
    refine ⟨fun i j hij => ⟨key (hTarc i).isCompact (hCclosed j) (hTC i j hij),
      key (hTarc i).isCompact (hTarc j).isCompact.isClosed (disjoint_left.2 fun x hx h =>
        hTΓ' i j hij x hx (hTΓ j h))⟩, fun i => ?_⟩
    obtain ⟨δ, hδ, hd⟩ := (hTarc i).isCompact.exists_thickening_subset_open (hO i)
      ((hTΓ i).trans (hΓO i))
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    exact (thickening_mono hε.2.le _).trans hd
  obtain ⟨δ, ⟨hδd, hδO⟩, hδ⟩ := (hthin.and self_mem_nhdsWithin).exists
  have hB : ∀ i, ∃ B ⊆ L.space ∩ thickening δ (T i), IsArc B (y i) (z i) ∧ InSegments L B :=
    fun i => NormalSurfaces.Conjugacy.exists_polygonal_arc_of_isPreconnected hL isOpen_thickening
      (subset_inter ((hTΓ i).trans (hΓL i)) (self_subset_thickening hδ _)) (hTarc i).isPreconnected
      (hTarc i).left_mem (hTarc i).right_mem (hTarc i).ne
  choose B hBL hBarc hBs using hB
  have hA : ∀ i, ∃ A, IsArc A (p i false) (p i true) ∧ A ⊆ L.space ∩ O i ∧ InSegments L A ∧
      (InSegments L (Γ i) → A = Γ i) ∧ A ⊆ C i ∪ thickening δ (T i) := by
    intro i
    by_cases hi : InSegments L (Γ i)
    · exact ⟨Γ i, hΓ i, subset_inter (hΓL i) (hΓO i), hi, fun _ => rfl, by simp [C, hi]⟩
    have hne : ∀ b, p i b ≠ Y i b := fun b h => hρ.ne' (by rw [← hY i b, ← h, dist_self])
    have hs : ∀ b, segment ℝ (p i b) (Y i b) ⊆ L.space ∩ O i := fun b =>
      hseg i b _ (hΓL i (hTΓ i (hYT i b))) (hY i b).le
    obtain ⟨A', hA', hA'arc⟩ := (Jordan.isArc_segment (hne false)).exists_subset_union (hBarc i)
      fun h => hTr i _ (hTarc i).right_mem ⟨false, h⟩
    obtain ⟨A, hA, hAarc⟩ := hA'arc.exists_subset_union (Jordan.isArc_segment (hne true)).symm
      (hΓ i).ne
    replace hA := hA.trans (union_subset_union_left _ hA')
    refine ⟨A, hAarc, hA.trans (union_subset (union_subset (hs false) ((hBL i).trans
      (inter_subset_inter_right _ (hδO i)))) (hs true)),
      (((inSegments_segment ((hs false).trans inter_subset_left)).union (hBs i)).union
        (inSegments_segment ((hs true).trans inter_subset_left))).mono hA, fun h => absurd h hi, ?_⟩
    have hS : ∀ b, segment ℝ (p i b) (Y i b) ⊆ S i ∪ thickening δ (T i) := fun b =>
      (subset_iUnion (fun b => segment ℝ (p i b) (Y i b)) b).trans subset_union_left
    simp only [C, if_neg hi]
    exact hA.trans (union_subset (union_subset (hS false) ((hBL i).trans
      (inter_subset_right.trans subset_union_right))) (hS true))
  choose A hA₁ hA₂ hA₃ hA₄ hA₅ using hA
  refine ⟨A, fun i => ⟨hA₁ i, hA₂ i, hA₃ i, hA₄ i⟩, fun i j hij x hx => ?_⟩
  rcases hA₅ i hx.1 with h | h <;> rcases hA₅ j hx.2 with h' | h'
  · exact hCC i j hij ⟨h, h'⟩
  · exact ((hδd j i hij.symm).1.notMem_of_mem_left h' (self_subset_thickening hδ _ h)).elim
  · exact ((hδd i j hij).1.notMem_of_mem_left h (self_subset_thickening hδ _ h')).elim
  · exact ((hδd i j hij).2.notMem_of_mem_left h h').elim

end PL
