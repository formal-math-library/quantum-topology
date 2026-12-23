import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Stabiliser

/-!
# A margin around the horoballs of a truncation

The closed horoballs of a truncation are disjoint and locally finite, so slightly larger horoballs
still meet only along the lattices of translations.

## Main results

* `Canon.IsHoroballTruncationBy.eq_of_mem_closed`
* `Canon.IsHoroballTruncationBy.exists_margin`
-/

noncomputable section

open Set Topology Filter Metric
open scoped MatrixGroups

namespace Canon

namespace UpperHalfSpace3

/-- The point above or below `p` at height `t`. -/
def atHeight (p : UpperHalfSpace3) (t : ℝ) (ht : 0 < t) : UpperHalfSpace3 := ⟨p.base, t, ht⟩

/-- Raising a point to a height at most `1 + η` times its own moves it by at most `η`. -/
theorem dist_atHeight_le (p : UpperHalfSpace3) {t η : ℝ} (ht : 0 < t) (h1 : p.height ≤ t)
    (h2 : t ≤ (1 + η) * p.height) : dist p (atHeight p t ht) ≤ η := by
  have hp := p.height_pos
  have hd : dist p.toEuclidean (atHeight p t ht).toEuclidean = t - p.height := by
    rw [← sq_eq_sq₀ dist_nonneg (by linarith), sq_dist_toEuclidean]
    simp [atHeight]
    ring
  have hsqrt : p.height ≤ √(p.height * t) := by
    rw [Real.le_sqrt hp.le (by positivity)]
    nlinarith
  have hb : Real.sinh (dist p (atHeight p t ht) / 2) ≤ η / 2 := by
    rw [sinh_half_dist, hd]
    show (t - p.height) / (2 * √(p.height * t)) ≤ η / 2
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith [Real.self_le_sinh_iff.2 (show 0 ≤ dist p (atHeight p t ht) / 2 by positivity)]

/-- Every bounded set of hyperbolic space lies in a compact preconnected one. -/
theorem exists_isCompact_isPreconnected_superset (p : UpperHalfSpace3) (r : ℝ) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ closedBall p r ⊆ K := by
  obtain ⟨R, hR⟩ := ((isCompact_closedBall p r).image continuous_toEuclidean).isBounded
    |>.subset_closedBall 0
  set c := p.height / Real.exp r
  have hc : 0 < c := div_pos p.height_pos (Real.exp_pos r)
  set C : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 R ∩ {v | c ≤ v 2}
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
  have hconv : Convex ℝ C :=
    (convex_closedBall _ _).inter (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ c)
  have hsub : C ⊆ range toEuclidean := fun v hv => by
    rw [range_toEuclidean]
    exact hc.trans_le hv.2
  refine ⟨toEuclidean ⁻¹' C, isOpenEmbedding_toEuclidean.isEmbedding.isInducing.isCompact_iff.2 ?_,
    isOpenEmbedding_toEuclidean.isEmbedding.isInducing.isPreconnected_image.1 ?_,
    fun q hq => ⟨hR (mem_image_of_mem _ hq), ?_⟩⟩
  · rwa [image_preimage_eq_inter_range, inter_eq_left.2 hsub]
  · rw [image_preimage_eq_inter_range, inter_eq_left.2 hsub]
    exact hconv.isPreconnected
  · show c ≤ (toEuclidean q) 2
    rw [div_le_iff₀ (Real.exp_pos r)]
    calc p.height ≤ Real.exp (dist q p) * q.height := height_le_exp_dist q p
      _ ≤ Real.exp r * q.height :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hq) q.height_pos.le
      _ = (toEuclidean q) 2 * Real.exp r := by simp [toEuclidean, mul_comm]

/-- Elements of a group of isometries preserve distances. -/
theorem dist_isometry_smul {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (γ : Γ)
    (p q : UpperHalfSpace3) : dist (γ • p) (γ • q) = dist p q :=
  γ.1.isometry.dist_eq p q

end UpperHalfSpace3

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M]

/-- The closed horoball `g i • {height ≥ h i}`. -/
def closedHoroball (g : ι → SL(2, ℂ)) (h : ι → ℝ) (i : ι) : Set UpperHalfSpace3 :=
  {p | h i ≤ ((g i)⁻¹ • p).height}

/-- A closed horoball is closed. -/
theorem isClosed_closedHoroball (g : ι → SL(2, ℂ)) (h : ι → ℝ) (i : ι) :
    IsClosed (closedHoroball g h i) :=
  isClosed_le continuous_const (continuous_height.comp (continuous_const_smul _))

/-- A closed horoball lies in the closure of the open one. -/
theorem closedHoroball_subset_closure (g : ι → SL(2, ℂ)) (h : ι → ℝ) (i : ι) :
    closedHoroball g h i ⊆ closure (horoball g h i) := by
  intro p hp
  set q := (g i)⁻¹ • p
  let f : ℝ → UpperHalfSpace3 := fun t =>
    g i • ⟨q.base, q.height + max t 0, add_pos_of_pos_of_nonneg q.height_pos (le_max_right _ _)⟩
  have hf : Continuous f :=
    (continuous_const_smul _).comp
      (continuous_mk continuous_const (continuous_const.add (continuous_id.max continuous_const)) _)
  have hf0 : f 0 = p := by
    have h0 : f 0 = g i • q := congrArg (g i • ·) (UpperHalfSpace3.ext rfl (by simp))
    rw [h0, smul_inv_smul]
  refine mem_closure_of_tendsto (hf0 ▸ (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_nhdsWithin_of_forall fun t ht => mem_horoball.2 ?_)
  rw [inv_smul_smul]
  show h i < q.height + max t 0
  have : h i ≤ q.height := hp
  rw [max_eq_left (mem_Ioi.1 ht).le]
  linarith [mem_Ioi.1 ht]

namespace IsHoroballTruncationBy

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

/-- Translations at one cusp add. -/
theorem translation_mul (i : ι) (m n m' n' : ℤ) :
    H.translation i m n * H.translation i m' n' = H.translation i (m + m') (n + n') := by
  refine H.isUniformizingGroup.eq_of_smul_eq (p := H.spherePoint i 0) ?_
  rw [mul_smul, H.translation_spherePoint, H.translation_spherePoint, H.translation_spherePoint]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- The opposite translation is the inverse. -/
theorem translation_inv (i : ι) (m n : ℤ) :
    (H.translation i m n)⁻¹ = H.translation i (-m) (-n) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [translation_mul, add_neg_cancel, add_neg_cancel]
  refine H.isUniformizingGroup.eq_of_smul_eq (p := H.spherePoint i 0) ?_
  rw [one_smul, H.translation_spherePoint]
  congr 1
  ext <;> simp

/-- A lattice translation keeps the closed horoball of its cusp. -/
theorem translation_smul_mem_closed {i : ι} (m n : ℤ) {p : UpperHalfSpace3} :
    H.translation i m n • p ∈ closedHoroball g h i ↔ p ∈ closedHoroball g h i := by
  simp only [closedHoroball, mem_ofPred_eq, H.height_translation_smul]

include H in
/-- Two translates of closed horoballs that meet belong to one cusp and differ by a translation. -/
theorem eq_of_mem_closed {i k : ι} {γ : Γ} {p : UpperHalfSpace3}
    (hi : p ∈ closedHoroball g h i) (hk : γ • p ∈ closedHoroball g h k) :
    i = k ∧ ∃ m n : ℤ, γ = H.translation i m n := by
  have key : ∀ q, q ∈ horoball g h i → γ • q ∈ horoball g h k →
      i = k ∧ ∃ m n : ℤ, γ = H.translation i m n := fun q hq hq' => by
    obtain ⟨rfl, heq⟩ := H.eq_of_mem (γ := 1) (δ := γ) (p := q) (by rwa [one_smul]) hq'
    rw [inv_one, mul_one] at heq
    exact ⟨rfl, H.exists_eq_translation heq⟩
  have hopen : ∀ l, IsOpen (horoball g h l) := fun l => by
    rw [show horoball g h l = {q | h l < ((g l)⁻¹ • q).height} from ext fun _ => mem_horoball]
    exact isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))
  rcases (show h i ≤ _ from hi).lt_or_eq with hlt | heq
  · obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (closedHoroball_subset_closure g h k hk)
      ((fun q => γ⁻¹ • q) ⁻¹' horoball g h i) ((hopen i).preimage (continuous_const_smul _))
      (by simpa [mem_horoball] using hlt)
    exact key _ hq (by rwa [smul_inv_smul])
  rcases (show h k ≤ _ from hk).lt_or_eq with hlt | heq'
  · obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (closedHoroball_subset_closure g h i hi)
      ((fun q => γ • q) ⁻¹' horoball g h k) ((hopen k).preimage (continuous_const_smul _))
      (by simpa [mem_horoball] using hlt)
    exact key _ hq' hq
  obtain ⟨x, rfl⟩ := H.exists_eq_spherePoint i heq.symm
  obtain ⟨y, hy⟩ := H.exists_eq_spherePoint k heq'.symm
  exact H.eq_of_smul_spherePoint hy

/-- The part of a horosphere over one parallelogram of its lattice. -/
def parallelogram (i : ι) : Set UpperHalfSpace3 := H.spherePoint i '' (Icc 0 1 ×ˢ Icc 0 1)

/-- A parallelogram is compact. -/
theorem isCompact_parallelogram (i : ι) : IsCompact (H.parallelogram i) :=
  (isCompact_Icc.prod isCompact_Icc).image (H.continuous_spherePoint i)

/-- A parallelogram lies on its horosphere. -/
theorem parallelogram_subset_closed (i : ι) : H.parallelogram i ⊆ closedHoroball g h i := by
  rintro _ ⟨x, -, rfl⟩
  simp [closedHoroball, spherePoint]

/-- A point of a horosphere is a translate of one in the parallelogram. -/
theorem exists_translation_mem_parallelogram {i : ι} {p : UpperHalfSpace3}
    (hp : ((g i)⁻¹ • p).height = h i) :
    ∃ m n : ℤ, H.translation i m n • p ∈ H.parallelogram i := by
  obtain ⟨x, rfl⟩ := H.exists_eq_spherePoint i hp
  refine ⟨-⌊x.1⌋, -⌊x.2⌋, _, ⟨?_, ?_⟩, (H.translation_spherePoint _ _ _ _).symm⟩
  · simp [Int.floor_le, (Int.lt_floor_add_one x.1).le, add_comm]
  · simp [Int.floor_le, (Int.lt_floor_add_one x.2).le, add_comm]

include H in
/-- Slightly larger horoballs still meet only when they differ by a lattice translation. -/
theorem exists_margin [Finite ι] : ∃ η > (0 : ℝ), ∀ h' : ι → ℝ,
    (∀ i, h i ≤ (1 + η) * h' i) → ∀ i k (γ δ : Γ) (p : UpperHalfSpace3),
      γ • p ∈ horoball g h' i → δ • p ∈ horoball g h' k →
      i = k ∧ ∃ m n : ℤ, δ = H.translation i m n * γ := by
  have := H.isUniformizingGroup.properlyDiscontinuous
  have hK : ∀ i, ∃ K, IsCompact K ∧ IsPreconnected K ∧ cthickening 1 (H.parallelogram i) ⊆ K := by
    intro i
    obtain ⟨r, hr⟩ := ((H.isCompact_parallelogram i).isBounded.cthickening
      (δ := 1)).subset_closedBall
      default
    obtain ⟨K, h1, h2, h3⟩ := exists_isCompact_isPreconnected_superset default r
    exact ⟨K, h1, h2, hr.trans h3⟩
  choose K hKc hKp hK using hK
  -- finitely many translates come near a parallelogram
  let F : Set (ι × ι × Γ) := ⋃ (i : ι) (k : ι), (fun γ => (i, k, γ)) ''
    {γ : Γ | (((fun p => γ • p) '' K i) ∩ H.parallelogram k).Nonempty ∧
      ¬(i = k ∧ ∃ m n : ℤ, γ = H.translation i m n)}
  have hF : F.Finite := finite_iUnion fun i => finite_iUnion fun k =>
    ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (hKc i) (H.isCompact_parallelogram k)).subset
      fun γ hγ => hγ.1).image _
  have hsep : ∀ x ∈ F, ∃ δ > (0 : ℝ), ∀ p ∈ H.parallelogram x.1, ∀ q ∈ closedHoroball g h x.2.1,
      δ ≤ dist (x.2.2 • p) q := by
    rintro ⟨i, k, γ⟩ hx
    simp only [F, mem_iUnion, mem_image] at hx
    obtain ⟨_, _, _, hγ, heq⟩ := hx
    cases heq
    obtain ⟨δ, hδ, hd⟩ := Disjoint.exists_cthickenings
      (s := (fun p => γ • p) '' H.parallelogram i) (t := closedHoroball g h k)
      (Set.disjoint_left.2 fun _ ⟨p, hp, e⟩ hq =>
        hγ.2 (H.eq_of_mem_closed (H.parallelogram_subset_closed i hp)
          (show γ • p ∈ closedHoroball g h k by rw [show γ • p = _ from e]; exact hq)))
      ((H.isCompact_parallelogram i).image (continuous_const_smul _))
      (isClosed_closedHoroball g h k)
    refine ⟨δ, hδ, fun p hp q hq => le_of_not_gt fun hlt => ?_⟩
    exact Set.disjoint_left.1 hd (mem_cthickening_of_dist_le q (γ • p) δ _ ⟨p, hp, rfl⟩
      (by rw [dist_comm]; exact hlt.le)) (self_subset_cthickening _ hq)
  obtain ⟨δ₀, hδ₀, hδ⟩ : ∃ δ₀ > (0 : ℝ), ∀ x ∈ F, ∀ p ∈ H.parallelogram x.1,
      ∀ q ∈ closedHoroball g h x.2.1, δ₀ ≤ dist (x.2.2 • p) q := by
    choose! d hd hd' using hsep
    obtain ⟨c, hc, hcle⟩ : ∃ c > (0 : ℝ), ∀ x ∈ F, c ≤ d x := by
      rcases F.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨x, hx, hmin⟩ := Set.exists_min_image F d hF hne
        exact ⟨d x, hd x hx, hmin⟩
    exact ⟨c, hc, fun x hx p hp q hq => (hcle x hx).trans (hd' x hx p hp q hq)⟩
  set η := min δ₀ 1 / 4 with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, hη0, fun h' hh' => ?_⟩
  -- a point near a parallelogram and near another closed horoball
  have hnear : ∀ i k (γ : Γ), ∀ x ∈ H.parallelogram i, ∀ q, dist x q ≤ 2 * η →
      γ • q ∈ closedHoroball g h k → i = k ∧ ∃ m n : ℤ, γ = H.translation i m n := by
    intro i k γ x hx q hxq hq
    by_cases hgx : γ • x ∈ closedHoroball g h k
    · exact H.eq_of_mem_closed (H.parallelogram_subset_closed i hx) hgx
    have hxK : x ∈ K i := hK i (self_subset_cthickening _ hx)
    have hqK : q ∈ K i := hK i (mem_cthickening_of_dist_le q x 1 _ hx
      (by rw [dist_comm]; exact hxq.trans (by linarith [min_le_right δ₀ 1])))
    have hf : Continuous fun p : UpperHalfSpace3 => ((g k)⁻¹ • γ • p).height :=
      continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul _))
    obtain ⟨q', hq', hq'h⟩ := (hKp i).intermediate_value hxK hqK hf.continuousOn
      ⟨(not_le.1 hgx).le, hq⟩
    obtain ⟨m, n, hmn⟩ := H.exists_translation_mem_parallelogram hq'h
    by_contra hnot
    have hmem : (i, k, H.translation k m n * γ) ∈ F := by
      simp only [F, mem_iUnion]
      refine ⟨i, k, _, ⟨⟨_, ⟨q', hq', rfl⟩,
        show (H.translation k m n * γ) • q' ∈ _ by rwa [mul_smul]⟩, ?_⟩, rfl⟩
      rintro ⟨rfl, m', n', hT⟩
      refine hnot ⟨rfl, -m + m', -n + n', ?_⟩
      rw [← H.translation_mul, ← hT, ← H.translation_inv, inv_mul_cancel_left]
    have h1 := hδ _ hmem x hx (H.translation k m n • γ • q)
      ((H.translation_smul_mem_closed m n).2 hq)
    rw [mul_smul, dist_isometry_smul, dist_isometry_smul] at h1
    linarith [min_le_left δ₀ 1, hη]
  -- projection to the horosphere
  have hproj : ∀ i p, p ∈ horoball g h' i → p ∉ closedHoroball g h i →
      ∃ q, ((g i)⁻¹ • q).height = h i ∧ dist p q ≤ η := by
    intro i p hp hp'
    rw [mem_horoball] at hp
    refine ⟨g i • atHeight ((g i)⁻¹ • p) (h i) (H.height_pos i), by rw [inv_smul_smul]; rfl, ?_⟩
    rw [← dist_smul (g i)⁻¹, inv_smul_smul]
    refine dist_atHeight_le _ _ (not_le.1 hp').le ((hh' i).trans ?_)
    exact mul_le_mul_of_nonneg_left hp.le (by linarith)
  have hone : ∀ i k (γ : Γ) p, p ∈ horoball g h' i → p ∉ closedHoroball g h i →
      γ • p ∈ horoball g h' k → i = k ∧ ∃ m n : ℤ, γ = H.translation i m n := by
    intro i k γ p hp hp' hk
    obtain ⟨q, hq, hpq⟩ := hproj i p hp hp'
    obtain ⟨m, n, hmn⟩ := H.exists_translation_mem_parallelogram hq
    obtain ⟨q', hq', hd⟩ : ∃ q', q' ∈ closedHoroball g h k ∧ dist (γ • p) q' ≤ η := by
      by_cases hc : γ • p ∈ closedHoroball g h k
      · exact ⟨_, hc, by simp [hη0.le]⟩
      · obtain ⟨q', h1, h2⟩ := hproj k _ hk hc
        exact ⟨q', le_of_eq h1.symm, h2⟩
    set T := H.translation i m n with hT
    have hdq : dist (T • q) (T • γ⁻¹ • q') ≤ 2 * η := by
      rw [dist_isometry_smul]
      calc dist q (γ⁻¹ • q') ≤ dist q p + dist p (γ⁻¹ • q') := dist_triangle _ _ _
        _ ≤ η + η := add_le_add (by rwa [dist_comm]) (by
            rwa [← dist_isometry_smul γ, smul_inv_smul])
        _ = 2 * η := by ring
    obtain ⟨rfl, m', n', heq⟩ := hnear i k (γ * T⁻¹) (T • q) hmn (T • γ⁻¹ • q') hdq
      (by rwa [mul_smul, inv_smul_smul, smul_inv_smul])
    exact ⟨rfl, m' + m, n' + n, by rw [← H.translation_mul, ← heq, inv_mul_cancel_right]⟩
  intro i k γ δ p hi hk
  have hk' : (δ * γ⁻¹) • γ • p ∈ horoball g h' k := by rwa [mul_smul, inv_smul_smul]
  have main : i = k ∧ ∃ m n : ℤ, δ * γ⁻¹ = H.translation i m n := by
    by_cases hc : γ • p ∈ closedHoroball g h i
    · by_cases hc' : (δ * γ⁻¹) • γ • p ∈ closedHoroball g h k
      · exact H.eq_of_mem_closed hc hc'
      · obtain ⟨rfl, m, n, heq⟩ := hone k i (δ * γ⁻¹)⁻¹ _ hk' hc'
          (by rwa [inv_smul_smul])
        exact ⟨rfl, -m, -n, by rw [← H.translation_inv, ← heq, inv_inv]⟩
    · exact hone i k _ _ hi hc hk'
  obtain ⟨rfl, m, n, heq⟩ := main
  exact ⟨rfl, m, n, by rw [← heq, inv_mul_cancel_right]⟩

end IsHoroballTruncationBy

end Canon

end
