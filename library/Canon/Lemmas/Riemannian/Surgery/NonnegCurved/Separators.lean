/-
Small separating sets in non-negatively curved spaces.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Hinge
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SupportFunctions
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.ConvexExhaustion

/-!
# Small separating sets

In an unbounded non-negatively curved space a small set that separates and lies away from a fixed
wide set bounds a bounded side, the one away from the wide set. The exhaustion function rises
along a ray out of that side, so a point of it deeper than the width of the set forces all minima
of the exhaustion function into it.

If the metric is then enlarged, as by going back in time along a Ricci flow, two small separators
are close to one another: in the larger metric both bounded sides contain the minimum, and in the
smaller one both are thin. This is what bounds the curvature of a limit at earlier times.

* `LocalModels.IsNonnegCurved.isBounded_of_separated`: the bounded side.
* `LocalModels.IsNonnegCurved.isMinimum_mem_of_deep`: the minima are in it.
* `LocalModels.IsNonnegCurved.dist_le_of_two_separators`: two small separators are close.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

variable {X : Type*} [MetricSpace X] {S A B : Set X}

/-- A segment between the two sides of a separating set meets it. -/
theorem IsSeg.exists_mem_of_separated (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : A ∪ B = Sᶜ) {γ : ℝ → X} {x y : X} (hγ : IsSeg γ x y) (hx : x ∉ B) (hy : y ∈ B) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
  by_contra! h
  have hsub : γ '' Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hcov]
    exact h t ht
  have hsub' := (isPreconnected_Icc.image γ hγ.continuousOn).subset_right_of_subset_union hA hB hAB
    hsub ⟨y, ⟨1, right_mem_Icc.2 zero_le_one, hγ.2.1⟩, hy⟩
  exact hx (hsub' ⟨0, left_mem_Icc.2 zero_le_one, hγ.1⟩)

/-- A ball of a geodesic space that misses a separating set is on one side of it. -/
theorem IsNonnegCurved.closedBall_subset_of_separated (hX : IsNonnegCurved X) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = Sᶜ) {m : X} {ρ : ℝ}
    (hS : Disjoint (closedBall m ρ) S) (hm : m ∈ A) : closedBall m ρ ⊆ A := by
  intro p hp
  by_contra hpA
  have hpB : p ∈ B := (hcov.ge (disjoint_left.1 hS hp)).resolve_left hpA
  obtain ⟨γ, hγ⟩ := hX.exists_seg m p
  obtain ⟨t, ht, hts⟩ := hγ.exists_mem_of_separated hA hB hAB hcov (disjoint_left.1 hAB hm) hpB
  refine disjoint_left.1 hS ?_ hts
  rw [mem_closedBall, dist_comm, hγ.dist_left ht]
  rw [mem_closedBall, dist_comm] at hp
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hp

/-- **The bounded side.** Let `T` be a bounded connected set with an involution moving each point
by at least `s`, inside a ball that misses the separating set `S`, and let `S` be narrower than
`s`. Then the side away from that ball is bounded. -/
theorem IsNonnegCurved.isBounded_of_separated (hX : IsNonnegCurved X) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = Sᶜ) (hS : Bornology.IsBounded S)
    {T : Set X} (hT : IsConnected T) {ι : X → X} (hι : ContinuousOn ι T) (hmaps : MapsTo ι T T)
    (hinv : ∀ p ∈ T, ι (ι p) = p) {s : ℝ} (hs : ∀ p ∈ T, s ≤ dist p (ι p)) {m : X} {ρ : ℝ}
    (hTm : T ⊆ closedBall m ρ) (hmS : Disjoint (closedBall m ρ) S) (hm : m ∈ A)
    (hsmall : diam S < s) : Bornology.IsBounded B := by
  by_contra hub
  rw [isBounded_iff_subset_closedBall m] at hub
  push Not at hub
  choose z hzB hzd using fun n : ℕ => not_subset.1 (hub n)
  simp only [mem_closedBall, not_le] at hzd
  refine hsmall.not_ge (hX.le_diam_of_separated hS hT (isBounded_closedBall.subset hTm) hι hmaps
    hinv hs (z := z) (o := m) (tendsto_atTop_mono (fun n => by rw [dist_comm]; exact (hzd n).le)
      tendsto_natCast_atTop_atTop) fun n p hp γ hγ => ?_)
  exact hγ.exists_mem_of_separated hB hA hAB.symm (union_comm A B ▸ hcov)
    (disjoint_right.1 hAB (hzB n))
    (hX.closedBall_subset_of_separated hA hB hAB hcov hmS hm (hTm hp))

variable [ProperSpace X] [NoncompactSpace X]

/-- **Depth.** From a point of a bounded side deeper than the width of the separating set a ray of
steepest ascent leaves, so every minimum of the exhaustion function is on that side. -/
theorem IsNonnegCurved.isMinimum_mem_of_deep (hX : IsNonnegCurved X) (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcov : A ∪ B = Sᶜ) (hS : Bornology.IsBounded S)
    (hBb : Bornology.IsBounded B) {o m : X} (hmin : ∀ x, farFunction o m ≤ farFunction o x)
    {b : X} (hb : b ∈ B) (hdeep : diam S < infDist b S) : m ∈ B := by
  by_contra hm
  -- the exit of the ray
  obtain ⟨σ, hσ0, hσ, hf⟩ := hX.exists_farFunction_ray o b
  obtain ⟨t, ht, htS⟩ : ∃ t ≥ (0 : ℝ), σ t ∈ S := by
    by_contra! h
    have hsub : σ '' Ici (0 : ℝ) ⊆ A ∪ B := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hcov]
      exact h t ht
    have hc : ContinuousOn σ (Ici (0 : ℝ)) :=
      (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu v hv => by
        rw [hσ u hu v hv, Real.dist_eq, NNReal.coe_one, one_mul]).continuousOn
    have hray := (isPreconnected_Ici.image σ hc).subset_right_of_subset_union hA hB hAB hsub
      ⟨b, ⟨0, self_mem_Ici, hσ0⟩, hb⟩
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall b).1 hBb
    have hR' : (0 : ℝ) ≤ |R| + 1 := by positivity
    have := mem_closedBall.1 (hR (hray ⟨|R| + 1, hR', rfl⟩))
    rw [← hσ0, hσ _ hR' 0 le_rfl, sub_zero, abs_of_nonneg hR'] at this
    linarith [le_abs_self R]
  -- the crossing of the segment from the minimum
  obtain ⟨p, hpS, hp⟩ : ∃ p ∈ S, farFunction o p ≤ farFunction o b := by
    obtain ⟨γ, hγ⟩ := hX.exists_seg m b
    obtain ⟨u, hu, huS⟩ := hγ.exists_mem_of_separated hA hB hAB hcov hm hb
    refine ⟨γ u, huS, (hX.farFunction_le o hγ hu).trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left (hmin b) (sub_nonneg.2 hu.2)]
  have h1 := infDist_le_dist_of_mem htS (x := b)
  rw [← hσ0, hσ 0 le_rfl t ht, zero_sub, abs_neg, abs_of_nonneg ht, hσ0] at h1
  have h2 := farFunction_le_add o (σ t) p
  rw [hf t ht] at h2
  linarith [dist_le_diam_of_mem hS htS hpS]

/-- **Two small separators are close.** Let `e` be a homeomorphism from the space `X'` that does
not increase distances, `X` having a wide set near a minimum `m` of its exhaustion function. If
each of two points is within `η` of a set of width at most `η` in `X'` that separates, with a point
deeper than this width on both sides, and both points are away from `m`, then their images are
within `6 η`. -/
theorem IsNonnegCurved.dist_le_of_two_separators {X' : Type*} [MetricSpace X'] [ProperSpace X']
    [NoncompactSpace X'] (hX : IsNonnegCurved X) (hX' : IsNonnegCurved X') (e : X' ≃ₜ X)
    (hle : ∀ a b, dist (e a) (e b) ≤ dist a b) {o m : X}
    (hmin : ∀ x, farFunction o m ≤ farFunction o x) {T : Set X} (hT : IsConnected T) {ι : X → X}
    (hι : ContinuousOn ι T) (hmaps : MapsTo ι T T) (hinv : ∀ p ∈ T, ι (ι p) = p) {s : ℝ}
    (hs : ∀ p ∈ T, s ≤ dist p (ι p)) {ρ : ℝ} (hTm : T ⊆ closedBall m ρ) {η : ℝ} (hη : η < s)
    {x₁ x₂ : X'}
    (hsep : ∀ x ∈ ({x₁, x₂} : Set X'), ρ + 2 * η < dist m (e x) ∧ ∃ S A B : Set X',
      IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧ Bornology.IsBounded S ∧ S.Nonempty ∧
      diam S ≤ η ∧ infDist x S ≤ η ∧ (∃ a ∈ A, diam S < infDist a S) ∧
      ∃ b ∈ B, diam S < infDist b S) :
    dist (e x₁) (e x₂) ≤ 6 * η := by
  have : Nonempty X' := ⟨x₁⟩
  set o' := x₁
  obtain ⟨m', hm'⟩ : ∃ m', ∀ x, farFunction o' m' ≤ farFunction o' x := by
    have hc : Tendsto (farFunction o') (cocompact X') atTop :=
      tendsto_atTop.2 fun C => mem_cocompact.2
        ⟨_, hX'.isCompact_setOf_farFunction_le o' C, fun x (hx : ¬farFunction o' x ≤ C) =>
          le_of_not_ge hx⟩
    exact (lipschitzWith_farFunction o').continuous.exists_forall_le hc
  suffices h : ∀ x ∈ ({x₁, x₂} : Set X'), dist (e x) (e m') ≤ 3 * η by
    linarith [dist_triangle_right (e x₁) (e x₂) (e m'), h x₁ (mem_insert _ _),
      h x₂ (mem_insert_of_mem _ rfl)]
  intro x hx
  obtain ⟨hfar, S, A, B, hA, hB, hAB, hcov, hS, hSne, hdS, hxS, hdA, hdB⟩ := hsep x hx
  have hη0 : 0 ≤ η := diam_nonneg.trans hdS
  have hSc : IsClosed S := by
    rw [← isOpen_compl_iff, ← hcov]
    exact hA.union hB
  have hSk : IsCompact S := isCompact_of_isClosed_isBounded hSc hS
  have hSb : Bornology.IsBounded (e '' S) := (hSk.image e.continuous).isBounded
  have hdS' : diam (e '' S) ≤ η := diam_le_of_forall_dist_le hη0 <| by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hle a b).trans ((dist_le_diam_of_mem hS ha hb).trans hdS)
  obtain ⟨q, hqS, hq⟩ := hSk.exists_infDist_eq_dist hSne x
  have hxq : dist (e x) (e q) ≤ η := (hle x q).trans (hq ▸ hxS)
  have hmS : Disjoint (closedBall m ρ) (e '' S) := by
    refine disjoint_left.2 fun p hp ⟨a, ha, hap⟩ => hfar.not_ge ?_
    have h1 := mem_closedBall.1 hp
    have h2 : dist (e a) (e q) ≤ η :=
      (dist_le_diam_of_mem hSb (mem_image_of_mem _ ha) (mem_image_of_mem _ hqS)).trans hdS'
    rw [← hap, dist_comm] at h1
    linarith [dist_triangle4 m (e a) (e q) (e x), dist_comm (e x) (e q)]
  have hm : m ∈ e '' A ∪ e '' B := by
    rw [← image_union, hcov, e.image_compl]
    exact disjoint_left.1 hmS (mem_closedBall_self ((dist_nonneg).trans
      (mem_closedBall.1 (hTm hT.nonempty.some_mem))))
  -- name the sides
  obtain ⟨A, B, hA, hB, hAB, hcov, ⟨b, hbB, hbd⟩, hmA⟩ : ∃ A B : Set X', IsOpen A ∧ IsOpen B ∧
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ (∃ b ∈ B, diam S < infDist b S) ∧ m ∈ e '' A := by
    rcases hm with hm | hm
    · exact ⟨A, B, hA, hB, hAB, hcov, hdB, hm⟩
    · exact ⟨B, A, hB, hA, hAB.symm, union_comm A B ▸ hcov, hdA, hm⟩
  have hA' : IsOpen (e '' A) := e.isOpen_image.2 hA
  have hB' : IsOpen (e '' B) := e.isOpen_image.2 hB
  have hAB' : Disjoint (e '' A) (e '' B) := disjoint_image_of_injective e.injective hAB
  have hcov' : e '' A ∪ e '' B = (e '' S)ᶜ := by rw [← image_union, hcov, e.image_compl]
  have hBb' : Bornology.IsBounded (e '' B) :=
    hX.isBounded_of_separated hA' hB' hAB' hcov' hSb hT hι hmaps hinv hs hTm hmS hmA
      (hdS'.trans_lt hη)
  have hBb : Bornology.IsBounded B :=
    (e.isCompact_preimage.2 hBb'.isCompact_closure).isBounded.subset fun p hp =>
      subset_closure (mem_image_of_mem e hp)
  have hm'B := hX'.isMinimum_mem_of_deep hA hB hAB hcov hS hBb hm' hbB hbd
  have hthin : infDist (e m') (e '' S) ≤ η := by
    by_contra! hlt
    exact disjoint_left.1 hAB' hmA (hX.isMinimum_mem_of_deep hA' hB' hAB' hcov' hSb hBb' hmin
      (mem_image_of_mem e hm'B) (hdS'.trans_lt hlt))
  obtain ⟨_, ⟨a, ha, rfl⟩, hae⟩ :=
    (hSk.image e.continuous).exists_infDist_eq_dist (hSne.image e) (e m')
  have h3 : dist (e q) (e a) ≤ η :=
    (dist_le_diam_of_mem hSb (mem_image_of_mem _ hqS) (mem_image_of_mem _ ha)).trans hdS'
  linarith [dist_triangle4 (e x) (e q) (e a) (e m'), dist_comm (e a) (e m')]

end LocalModels
