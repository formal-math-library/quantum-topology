import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Canon.Other.Proofs.Lemmas.Topology.CompactImage
import Canon.Other.Proofs.Manifold.Hyperbolic.Basic

/-!
# Parabolic isometries and horoball cusps

A group acting freely and properly discontinuously moves the points of a compact set by a
positive amount. Hence, if horoballs with disjoint or equal translates cover its quotient outside
a compact set, each parabolic element keeps a translate of one of them.
-/

noncomputable section

namespace Canon.UpperHalfSpace3

open Metric Set
open scoped MatrixGroups

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- Non-identity elements of a free properly discontinuous group move the points of a compact
set by a positive amount that is bounded below. -/
theorem exists_le_dist_smul_of_isCompact [ProperlyDiscontinuousSMul Γ UpperHalfSpace3]
    (hfree : ∀ (γ : Γ) (p : UpperHalfSpace3), γ • p = p → γ = 1)
    {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ p ∈ K, ∀ γ : Γ, γ ≠ 1 → ε ≤ dist (γ • p) p := by
  have hcs : ContinuousConstSMul Γ UpperHalfSpace3 := ⟨fun γ => γ.1.continuous⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => hp.elim⟩
  have hK' : IsCompact (cthickening 1 K) := hK.cthickening
  have hfin : Set.Finite {γ : Γ | ((fun p => γ • p) '' cthickening 1 K ∩
      cthickening 1 K).Nonempty} := finite_disjoint_inter_image hK' hK'
  have hmin : ∀ γ : Γ, ∃ ε > (0 : ℝ), γ ≠ 1 → ∀ p ∈ K, ε ≤ dist (γ • p) p := by
    intro γ
    by_cases hγ : γ = 1
    · exact ⟨1, one_pos, fun h => absurd hγ h⟩
    have hc : Continuous fun p : UpperHalfSpace3 => dist (γ • p) p :=
      (continuous_const_smul γ).dist continuous_id
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨_, dist_pos.2 fun h => hγ (hfree γ q h), fun _ p hp => hmin hp⟩
  choose f hf0 hf using hmin
  classical
  obtain ⟨γ₀, hγ₀, hle⟩ := (hfin.toFinset ∪ {1}).exists_min_image f ⟨1, by simp⟩
  refine ⟨min 1 (f γ₀), lt_min one_pos (hf0 γ₀), fun p hp γ hγ => ?_⟩
  rcases le_or_gt 1 (dist (γ • p) p) with h | h
  · exact (min_le_left _ _).trans h
  refine (min_le_right _ _).trans ((hle γ ?_).trans (hf γ hγ p hp))
  refine Finset.mem_union_left _ (hfin.mem_toFinset.2 ⟨γ • p, ⟨p, ?_, rfl⟩, ?_⟩)
  · exact self_subset_cthickening K hp
  · exact mem_cthickening_of_dist_le _ p 1 K hp h.le

/-- A compact subset of the quotient is covered by the image of a compact set. -/
theorem exists_isCompact_image_mk
    {K : Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)} (hK : IsCompact K) :
    ∃ L : Set UpperHalfSpace3, IsCompact L ∧
      K ⊆ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) '' L := by
  have hcs : ContinuousConstSMul Γ UpperHalfSpace3 := ⟨fun γ => γ.1.continuous⟩
  exact exists_isCompact_subset_image isOpenMap_quotient_mk'_mul hK
    fun x _ => Quotient.mk_surjective x

/-- A point between the heights `h` and `exp ε * h` is within `ε` of the point below it at height
`h`, as distances along a vertical line are logarithms of ratios of heights. -/
theorem dist_vertical_le {p : UpperHalfSpace3} {h ε : ℝ} (hh : 0 < h) (hp : h ≤ p.height)
    (hε : p.height ≤ Real.exp ε * h) : dist p ⟨p.base, h, hh⟩ ≤ ε := by
  have ht := p.height_pos
  have hε0 : 0 ≤ ε := by
    rw [← Real.one_le_exp_iff]
    exact le_of_mul_le_mul_right (by linarith) hh
  rw [← abs_of_nonneg hε0, ← abs_of_nonneg (dist_nonneg (x := p)), ← Real.cosh_le_cosh]
  have hd := sq_dist_toEuclidean_eq p ⟨p.base, h, hh⟩
  rw [sq_dist_toEuclidean] at hd
  simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, add_zero, zero_add] at hd
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a → a ≤ Real.exp ε * b →
      1 + (a - b) ^ 2 / (2 * a * b) ≤ Real.cosh ε := fun a b ha hb hba hab => by
    rw [Real.cosh_eq, Real.exp_neg, ← sub_nonneg]
    have hE := Real.exp_pos ε
    have : (0 : ℝ) ≤ (Real.exp ε * b - a) * (Real.exp ε * a - b) :=
      mul_nonneg (by linarith) (by nlinarith)
    rw [show (Real.exp ε + (Real.exp ε)⁻¹) / 2 - (1 + (a - b) ^ 2 / (2 * a * b)) =
      ((Real.exp ε * b - a) * (Real.exp ε * a - b)) / (2 * a * b * Real.exp ε) by field_simp; ring]
    positivity
  have := key p.height h ht hh hp hε
  refine le_trans (le_of_eq ?_) this
  field_simp at hd ⊢
  nlinarith

variable [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] {ι : Type*}
  {B : ι → Set UpperHalfSpace3}

omit [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] in
/-- A point of a horosphere lies in no translate of the horoballs, as translates that meet are
equal. -/
theorem smul_horosphere_notMem
    (hB : ∀ i, ∃ (g : SL(2, ℂ)) (h : ℝ), 0 < h ∧ B i = (fun p => g • p) '' {p | h < p.height})
    (heq : ∀ i j (γ : Γ), (((fun p => γ • p) '' B i) ∩ B j).Nonempty →
      i = j ∧ (fun p => γ • p) '' B i = B j)
    {i : ι} {g : SL(2, ℂ)} {h : ℝ} (hh : 0 < h)
    (hBi : B i = (fun p => g • p) '' {p | h < p.height}) (z : ℂ) (j : ι) (δ : Γ) :
    δ • g • (⟨z, h, hh⟩ : UpperHalfSpace3) ∉ B j := by
  intro hj
  obtain ⟨g', h', -, hBj⟩ := hB j
  have ho : IsOpen (B j) := by
    rw [hBj]
    exact (Homeomorph.smul g').isOpenMap _ (isOpen_lt continuous_const continuous_height)
  let f : {s : ℝ // 0 < s} → UpperHalfSpace3 := fun s =>
    δ • g • (⟨z, s.1, s.2⟩ : UpperHalfSpace3)
  have hc : Continuous f := δ.1.continuous.comp
    ((continuous_const_smul g).comp
      (continuous_mk continuous_const continuous_subtype_val fun s => s.2))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (ho.preimage hc) ⟨h, hh⟩ hj
  have hs : f ⟨h + r / 2, by linarith⟩ ∈ B j := hball (by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith)
  have hi : g • (⟨z, h + r / 2, by linarith⟩ : UpperHalfSpace3) ∈ B i := by
    rw [hBi]
    exact ⟨_, by simp [hr], rfl⟩
  rw [← (heq i j δ ⟨_, ⟨_, hi, rfl⟩, hs⟩).2] at hj
  obtain ⟨x, hx, hxy⟩ := hj
  rw [MulAction.injective δ hxy, hBi] at hx
  obtain ⟨w, hw, hwz⟩ := hx
  rw [MulAction.injective g hwz] at hw
  exact lt_irrefl h hw

/-- If the quotient is covered by a compact set and the images of horoballs `B i` whose translates
are equal or disjoint, then a fixed-point-free element of arbitrarily small displacement keeps a
translate of one of the horoballs. -/
theorem exists_image_eq_of_parabolic_of_isCompact
    (hfree : ∀ (γ : Γ) (p : UpperHalfSpace3), γ • p = p → γ = 1)
    (hB : ∀ i, ∃ (g : SL(2, ℂ)) (h : ℝ), 0 < h ∧ B i = (fun p => g • p) '' {p | h < p.height})
    (heq : ∀ i j (γ : Γ), (((fun p => γ • p) '' B i) ∩ B j).Nonempty →
      i = j ∧ (fun p => γ • p) '' B i = B j)
    {K : Set (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)} (hK : IsCompact K)
    (hcover : ∀ p : UpperHalfSpace3,
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p ∈ K ∨ ∃ i, ∃ δ : Γ, δ • p ∈ B i)
    {γ : Γ} (hγ : ∀ p : UpperHalfSpace3, γ • p ≠ p)
    (hsmall : ∀ ε > (0 : ℝ), ∃ p : UpperHalfSpace3, dist (γ • p) p < ε) :
    ∃ (i : ι) (δ : Γ), (fun p => (δ * γ * δ⁻¹) • p) '' B i = B i := by
  have hiso : IsIsometricSMul Γ UpperHalfSpace3 := ⟨fun γ => γ.1.isometry⟩
  obtain ⟨L, hL, hKL⟩ := exists_isCompact_image_mk hK
  obtain ⟨ε, hε, hmove⟩ := exists_le_dist_smul_of_isCompact hfree (hL.cthickening (r := 1))
  have hne : ∀ δ : Γ, δ * γ * δ⁻¹ ≠ 1 := fun δ h => hγ default (by
    rw [show γ = 1 by simpa [mul_inv_eq_one] using h, one_smul])
  have hconj : ∀ (δ : Γ) (p : UpperHalfSpace3),
      dist ((δ * γ * δ⁻¹) • δ • p) (δ • p) = dist (γ • p) p := fun δ p => by
    rw [mul_smul, mul_smul, inv_smul_smul, dist_smul]
  have hfar : ∀ q k : UpperHalfSpace3, k ∈ L → dist q k ≤ 1 → ∀ δ : Γ,
      ε ≤ dist ((δ * γ * δ⁻¹) • q) q := fun q k hk hqk δ =>
    hmove q (mem_cthickening_of_dist_le q k 1 L hk hqk) _ (hne δ)
  obtain ⟨p, hp⟩ := hsmall (min ε 1) (lt_min hε one_pos)
  rcases hcover p with h | ⟨i, δ, hδ⟩
  · obtain ⟨k, hk, he⟩ := hKL h
    obtain ⟨δ, hδ⟩ := Quotient.exact he
    change δ • p = k at hδ
    have := hfar (δ • p) k hk (by rw [hδ, dist_self]; exact zero_le_one) δ
    rw [hconj] at this
    linarith [min_le_left ε 1]
  refine ⟨i, δ, (heq i i _ ⟨(δ * γ * δ⁻¹) • δ • p, ⟨δ • p, hδ, rfl⟩, ?_⟩).2⟩
  by_contra hout
  obtain ⟨g, h, hh, hBi⟩ := hB i
  have hmem : ∀ x, x ∈ B i ↔ h < (g⁻¹ • x).height := fun x => by
    rw [hBi]
    exact ⟨fun ⟨a, ha, he⟩ => by rw [← he, inv_smul_smul]; exact ha,
      fun ha => ⟨_, ha, smul_inv_smul g x⟩⟩
  rw [hmem] at hδ hout
  set a := g⁻¹ • δ • p with ha
  have hlt : dist a (g⁻¹ • (δ * γ * δ⁻¹) • δ • p) < min ε 1 := by
    rw [dist_smul, dist_comm, hconj]; exact hp
  set b := g⁻¹ • (δ * γ * δ⁻¹) • δ • p with hb
  have hab : a.height ≤ Real.exp 1 * h := by
    refine (height_le_exp_dist b a).trans (mul_le_mul ?_ (not_lt.1 hout) b.height_pos.le
      (Real.exp_pos 1).le)
    rw [dist_comm, Real.exp_le_exp]
    exact (hlt.trans_le (min_le_right _ _)).le
  let y : UpperHalfSpace3 := g • ⟨a.base, h, hh⟩
  have hy : dist (δ • p) y ≤ 1 := by
    rw [show δ • p = g • a from (smul_inv_smul g _).symm, dist_smul]
    exact dist_vertical_le hh hδ.le hab
  have hyout : ∀ (j : ι) (δ' : Γ), δ' • y ∉ B j := fun j δ' =>
    smul_horosphere_notMem hB heq hh hBi a.base j δ'
  rcases hcover y with h' | ⟨j, δ', hj⟩
  · obtain ⟨k, hk, he⟩ := hKL h'
    obtain ⟨δ', hδ'⟩ := Quotient.exact he
    change δ' • y = k at hδ'
    have := hfar (δ' • δ • p) k hk (by rw [← hδ', dist_smul]; exact hy) (δ' * δ)
    rw [show δ' • δ • p = (δ' * δ) • p from (mul_smul _ _ _).symm, hconj] at this
    linarith [min_le_left ε 1]
  · exact hyout j δ' hj

end Canon.UpperHalfSpace3

namespace Canon.IsUniformizingGroup

open UpperHalfSpace3

/-- For a compact manifold a compact set meets every orbit. -/
theorem exists_isCompact_cover {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {N : Type*}
    [TopologicalSpace N] [CompactSpace N] (hΔ : IsUniformizingGroup Δ N) :
    ∃ L : Set UpperHalfSpace3, IsCompact L ∧ ∀ p, ∃ δ : Δ, δ • p ∈ L := by
  obtain ⟨φ⟩ := hΔ.nonempty_homeomorph
  have : CompactSpace (MulAction.orbitRel.Quotient Δ UpperHalfSpace3) := φ.compactSpace
  obtain ⟨L, hL, hcov⟩ := exists_isCompact_image_mk (Γ := Δ) isCompact_univ
  refine ⟨L, hL, fun p => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hcov (Set.mem_univ (Quotient.mk _ p))
  obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hqp)
  exact ⟨δ, (show δ • p = q from hδ) ▸ hq⟩

end Canon.IsUniformizingGroup


end
