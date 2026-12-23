import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Margin
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCover
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology

/-!
# Core covers exist

The translates of the closed horoballs of cusp data are locally finite and keep a positive
distance from one another, and the closed core is compact modulo the group; so finitely many
small balls give a core cover.

## Main results

* `Canon.IsCuspData.exists_finite_translates`
* `Canon.IsCuspData.exists_separation`
* `Canon.IsCuspData.exists_isCoreCover`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- Powers of a translation in the frame `g` translate by the multiples. -/
theorem zpow_smul_of_translation {g : SL(2, ℂ)} {w : ℂ} {γ : Γ}
    (hγ : ∀ p : UpperHalfSpace3, γ • g • p = g • translationMatrix w • p) (a : ℤ)
    (p : UpperHalfSpace3) : (γ ^ a) • g • p = g • translationMatrix (a * w) • p := by
  have hcomp : ∀ (u v : ℂ) (p : UpperHalfSpace3),
      translationMatrix u • translationMatrix v • p = translationMatrix (v + u) • p :=
    fun u v p => by
    refine UpperHalfSpace3.ext ?_ (by simp)
    simp only [translationMatrix_smul_base]
    ring
  induction a using Int.induction_on generalizing p with
  | zero =>
    rw [zpow_zero, one_smul]
    exact congrArg (g • ·) (UpperHalfSpace3.ext (by simp) (by simp))
  | succ n ih =>
    rw [zpow_add_one, mul_smul, hγ, ih, hcomp]
    push_cast
    ring_nf
  | pred n ih =>
    have hp : γ⁻¹ • g • p = g • translationMatrix (-w) • p := by
      rw [inv_smul_eq_iff, hγ, hcomp, neg_add_cancel]
      exact congrArg (g • ·) (UpperHalfSpace3.ext (by simp) (by simp))
    rw [zpow_sub_one, mul_smul, hp, ih, hcomp]
    push_cast
    ring_nf

namespace IsCuspData

variable (hD : IsCuspData Γ g h m l τ)

include hD

/-- The lattice of a cusp translates in its frame. -/
theorem lattice_smul (i : ι) (a b : ℤ) (p : UpperHalfSpace3) :
    (g i)⁻¹ • (m i ^ a * l i ^ b) • p = translationMatrix (b * τ i + a * 1) • (g i)⁻¹ • p := by
  conv_lhs => rw [← smul_inv_smul (g i) p, mul_smul,
    zpow_smul_of_translation (hD.longitude_smul i), zpow_smul_of_translation (hD.meridian_smul i),
    inv_smul_smul]
  refine UpperHalfSpace3.ext ?_ (by simp)
  simp only [translationMatrix_smul_base]
  ring

/-- The lattice of a cusp keeps heights in its frame. -/
theorem height_lattice_smul (i : ι) (a b : ℤ) (p : UpperHalfSpace3) :
    ((g i)⁻¹ • (m i ^ a * l i ^ b) • p).height = ((g i)⁻¹ • p).height := by
  rw [hD.lattice_smul, translationMatrix_smul_height]

/-- Translates of closed horoballs that meet are equal. -/
theorem eq_of_height_le_height {i j : ι} {γ δ : Γ} {p : UpperHalfSpace3}
    (hi : h i ≤ ((g i)⁻¹ • γ • p).height) (hj : h j ≤ ((g j)⁻¹ • δ • p).height) :
    i = j ∧ ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height := by
  obtain ⟨rfl, a, b, hab⟩ := hD.eq_of_height_le i j (δ * γ⁻¹) (γ • p) hi
    (by rwa [mul_smul, inv_smul_smul])
  refine ⟨rfl, fun w => ?_⟩
  rw [← hD.height_lattice_smul i a b (γ • w), ← hab, mul_smul, inv_smul_smul]

omit hD in
/-- The part of a horosphere over one parallelogram of the lattice of the cusp. -/
def horosphereCell (g : ι → SL(2, ℂ)) (τ : ι → ℂ) (i : ι) (t : ℝ) (ht : 0 < t) :
    Set UpperHalfSpace3 :=
  (fun x : ℝ × ℝ => g i • (⟨(x.1 : ℂ) + x.2 * τ i, t, ht⟩ : UpperHalfSpace3)) ''
    (Icc 0 1 ×ˢ Icc 0 1)

omit hD in
/-- A cell of a horosphere is compact. -/
theorem isCompact_horosphereCell (i : ι) (t : ℝ) (ht : 0 < t) :
    IsCompact (horosphereCell g τ i t ht) :=
  (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_const_smul _).comp (continuous_mk (by fun_prop) continuous_const _))

omit hD in
/-- A cell of a horosphere is at its height. -/
theorem height_of_mem_horosphereCell {i : ι} {t : ℝ} {ht : 0 < t} {p : UpperHalfSpace3}
    (hp : p ∈ horosphereCell g τ i t ht) : ((g i)⁻¹ • p).height = t := by
  obtain ⟨x, -, rfl⟩ := hp
  rw [inv_smul_smul]

/-- The lattice moves every point of a horosphere into its cell. -/
theorem exists_lattice_smul_mem (i : ι) {p : UpperHalfSpace3} {t : ℝ} (ht : 0 < t)
    (hp : ((g i)⁻¹ • p).height = t) :
    ∃ a b : ℤ, (m i ^ a * l i ^ b) • p ∈ horosphereCell g τ i t ht := by
  set w := ((g i)⁻¹ • p).base
  set y := w.im / (τ i).im with hy
  set x := w.re - y * (τ i).re with hx
  have hw : w = (x : ℂ) + y * τ i := by
    apply Complex.ext <;> simp [hx, hy, div_mul_cancel₀ _ (hD.tau_im_ne_zero i)]
  refine ⟨-⌊x⌋, -⌊y⌋, (Int.fract x, Int.fract y),
    ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
      Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, ?_⟩
  show g i • _ = _
  rw [smul_eq_iff_eq_inv_smul, hD.lattice_smul]
  refine UpperHalfSpace3.ext ?_ (by rw [translationMatrix_smul_height, hp])
  rw [translationMatrix_smul_base, show ((g i)⁻¹ • p).base = (x : ℂ) + y * τ i from hw]
  simp only [Int.fract]
  push_cast
  ring

/-- Only finitely many translates of the closed horoballs meet a compact set. -/
theorem exists_finite_translates [Finite ι] {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    ∃ T : Set (ι × Γ), T.Finite ∧ ∀ (i : ι) (γ : Γ) (p : UpperHalfSpace3), p ∈ K →
      h i ≤ ((g i)⁻¹ • γ • p).height → ∃ δ, (i, δ) ∈ T ∧
        ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height := by
  have := hD.properlyDiscontinuous
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall default
  obtain ⟨L, hL, hLc, hKL⟩ := exists_isCompact_isPreconnected_superset default (max R 0)
  have hne : default ∈ L := hKL (mem_closedBall_self (le_max_right _ _))
  -- at most one translate contains all of the connected set
  let all : Set (ι × Γ) := {x | ∀ q ∈ L, h x.1 ≤ ((g x.1)⁻¹ • x.2 • q).height}
  obtain ⟨T₁, hT₁, hall⟩ : ∃ T₁ : Set (ι × Γ), T₁.Finite ∧ ∀ x ∈ all, ∃ δ, (x.1, δ) ∈ T₁ ∧
      ∀ w : UpperHalfSpace3, ((g x.1)⁻¹ • x.2 • w).height = ((g x.1)⁻¹ • δ • w).height := by
    rcases all.eq_empty_or_nonempty with he | ⟨y, hy⟩
    · exact ⟨∅, finite_empty, by simp [he]⟩
    · refine ⟨{y}, finite_singleton y, fun x hx => ?_⟩
      obtain ⟨heq, hw⟩ := hD.eq_of_height_le_height (hx _ hne) (hy _ hne)
      exact ⟨y.2, by rw [heq]; exact mem_singleton y, hw⟩
  let T₂ : Set (ι × Γ) := ⋃ i, Prod.mk i ''
    {δ : Γ | (((fun q => δ • q) '' L) ∩ horosphereCell g τ i (h i) (hD.height_pos i)).Nonempty}
  have hT₂ : T₂.Finite := finite_iUnion fun i => Finite.image _
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image hL (isCompact_horosphereCell i _ _))
  refine ⟨T₁ ∪ T₂, hT₁.union hT₂, fun i γ p hp hle => ?_⟩
  by_cases hin : (i, γ) ∈ all
  · obtain ⟨δ, hδ, hw⟩ := hall _ hin
    exact ⟨δ, .inl hδ, hw⟩
  · simp only [all, mem_ofPred_eq, not_forall, not_le] at hin
    obtain ⟨q, hq, hqh⟩ := hin
    have hf : Continuous fun q : UpperHalfSpace3 => ((g i)⁻¹ • γ • q).height :=
      continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul _))
    obtain ⟨q', hq', hh⟩ := hLc.intermediate_value hq
      (hKL (closedBall_subset_closedBall (le_max_left _ _) (hR hp))) hf.continuousOn ⟨hqh.le, hle⟩
    obtain ⟨a, b, hab⟩ := hD.exists_lattice_smul_mem i (hD.height_pos i) hh
    refine ⟨m i ^ a * l i ^ b * γ, .inr (mem_iUnion.2 ⟨i, _, ⟨_, ⟨q', hq', rfl⟩, ?_⟩, rfl⟩),
      fun w => by rw [mul_smul, hD.height_lattice_smul]⟩
    show (m i ^ a * l i ^ b * γ) • q' ∈ _
    rwa [mul_smul]

/-- The translates of the closed horoballs keep a positive distance from one another. -/
theorem exists_separation [Finite ι] :
    ∃ ε > (0 : ℝ), ∀ (i j : ι) (γ δ : Γ) (p q : UpperHalfSpace3),
      h i ≤ ((g i)⁻¹ • γ • p).height → h j ≤ ((g j)⁻¹ • δ • q).height → dist p q ≤ ε →
      i = j ∧ ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height := by
  -- first the distance from a point of a horosphere cell to the other translates
  have hcell : ∀ i, ∃ d > (0 : ℝ), ∀ q ∈ horosphereCell g τ i (h i) (hD.height_pos i),
      ∀ (j : ι) (δ : Γ) (p : UpperHalfSpace3), dist p q < d → h j ≤ ((g j)⁻¹ • δ • p).height →
      i = j ∧ ∀ w : UpperHalfSpace3, ((g i)⁻¹ • w).height = ((g i)⁻¹ • δ • w).height := by
    intro i
    set P := horosphereCell g τ i (h i) (hD.height_pos i)
    have hP : IsCompact P := isCompact_horosphereCell i _ _
    obtain ⟨T, hT, hTmem⟩ := hD.exists_finite_translates (hP.cthickening (r := 1))
    let other : Set (ι × Γ) := {x ∈ T | ¬(i = x.1 ∧
      ∀ w : UpperHalfSpace3, ((g i)⁻¹ • w).height = ((g i)⁻¹ • x.2 • w).height)}
    have hC : IsClosed (⋃ x ∈ other,
        {p : UpperHalfSpace3 | h x.1 ≤ ((g x.1)⁻¹ • x.2 • p).height}) :=
      (hT.subset (sep_subset _ _)).isClosed_biUnion fun x _ => isClosed_le continuous_const
        (continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul _)))
    obtain ⟨d, hd, hdC⟩ := hP.exists_thickening_subset_open hC.isOpen_compl fun q hq hmem => by
      simp only [mem_iUnion, exists_prop] at hmem
      obtain ⟨x, hx, hxq⟩ := hmem
      obtain ⟨heq, hw⟩ := hD.eq_of_height_le_height (γ := 1)
        (show h i ≤ ((g i)⁻¹ • (1 : Γ) • q).height by
          rw [one_smul, height_of_mem_horosphereCell hq]) hxq
      exact hx.2 ⟨heq, fun w => by simpa using hw w⟩
    refine ⟨min d 1, lt_min hd one_pos, fun q hq j δ p hpq hp => ?_⟩
    obtain ⟨δ', hδ', hw⟩ := hTmem j δ p (mem_cthickening_of_dist_le p q 1 _ hq
      (hpq.le.trans (min_le_right _ _))) hp
    by_contra hne
    refine hdC (mem_thickening_iff.2 ⟨q, hq, hpq.trans_le (min_le_left _ _)⟩)
      (mem_biUnion (show (j, δ') ∈ other from ⟨hδ', ?_⟩) ?_)
    · rintro ⟨rfl : i = j, hw'⟩
      exact hne ⟨rfl, fun w => (hw' w).trans (hw w).symm⟩
    · show h j ≤ _
      rw [← hw]
      exact hp
  choose d hd hd' using hcell
  obtain ⟨d₀, hd₀, hd₀'⟩ : ∃ d₀ > (0 : ℝ), ∀ i, d₀ ≤ d i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, hι.elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min d
      exact ⟨d i, hd i, hi⟩
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > (0 : ℝ), ε + (Real.exp ε - 1) < d₀ := by
    have hc : ContinuousAt (fun ε => ε + (Real.exp ε - 1)) 0 := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc d₀ hd₀
    refine ⟨δ / 2, half_pos hδ, lt_of_abs_lt ?_⟩
    simpa [Real.dist_eq] using hball (x := δ / 2) (by simp [abs_of_pos hδ, hδ])
  refine ⟨ε, hε, fun i j γ δ p q hp hq hpq => ?_⟩
  rcases le_or_gt (h i) ((g i)⁻¹ • γ • q).height with hqi | hqi
  · exact hD.eq_of_height_le_height hqi hq
  -- `q` moves up to a point of the horosphere by less than `d₀`
  set u := (g i)⁻¹ • γ • q
  set q' := atHeight u (h i) (hD.height_pos i)
  have hpu : dist ((g i)⁻¹ • γ • p) u ≤ ε := by rwa [dist_smul, dist_isometry_smul]
  have hexp : h i ≤ (1 + (Real.exp ε - 1)) * u.height := by
    rw [add_sub_cancel]
    refine hp.trans ((height_le_exp_dist u _).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by rwa [dist_comm])) u.height_pos.le
  have hdu : dist u q' ≤ Real.exp ε - 1 := dist_atHeight_le u _ hqi.le hexp
  obtain ⟨a, b, hab⟩ := hD.exists_lattice_smul_mem i (p := g i • q') (hD.height_pos i)
    (by rw [inv_smul_smul]; rfl)
  set lam := m i ^ a * l i ^ b
  obtain ⟨rfl, hw⟩ := hd' i _ hab j (δ * γ⁻¹ * lam⁻¹) (lam • γ • q)
    (by
      rw [dist_isometry_smul, ← dist_smul (g i)⁻¹, inv_smul_smul]
      exact (hdu.trans_lt (by linarith [hd₀' i])))
    (by rwa [mul_smul, inv_smul_smul, mul_smul, inv_smul_smul])
  refine ⟨rfl, fun w => ?_⟩
  have h := hw (lam • γ • w)
  rwa [mul_smul (δ * γ⁻¹), inv_smul_smul, mul_smul δ, inv_smul_smul,
    hD.height_lattice_smul] at h

/-- The closed core is compact modulo the group. -/
theorem exists_isCompact_closedCoreRegion :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧ K ⊆ closedCoreRegion Γ g h ∧
      ∀ p ∈ closedCoreRegion Γ g h, ∃ γ : Γ, γ • p ∈ K := by
  obtain ⟨K, hK, hcov⟩ := hD.exists_isCompact
  have hclosed : IsClosed (closedCoreRegion Γ g h) := by
    simp only [closedCoreRegion, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun γ => isClosed_le
      (continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul _)))
      continuous_const
  refine ⟨K ∩ closedCoreRegion Γ g h, hK.inter_right hclosed, inter_subset_right, fun p hp => ?_⟩
  obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hcov p
  · exact ⟨γ, hγ, fun i δ => by rw [← mul_smul]; exact hp i (δ * γ)⟩
  · exact absurd (hp i γ) (not_le.2 hi)

/-- Cusp data have a core cover. -/
theorem exists_isCoreCover [Finite ι] :
    ∃ (n : ℕ) (c : Fin n → UpperHalfSpace3) (r : ℝ), IsCoreCover Γ g h c r := by
  obtain ⟨ε, hε, hsep⟩ := hD.exists_separation
  obtain ⟨K, hK, -, hcov⟩ := hD.exists_isCompact_closedCoreRegion
  obtain ⟨t, -, ht, hKt⟩ := finite_cover_balls_of_compact hK (div_pos hε four_pos)
  obtain ⟨n, c, hc⟩ := ht.fin_embedding
  refine ⟨n, c, ε / 4, div_pos hε four_pos, fun p hp => ?_,
    fun i j γ δ p q hp hq hpq => hsep i j γ δ p q hp hq (hpq.trans_eq (by ring))⟩
  obtain ⟨γ, hγ⟩ := hcov p hp
  obtain ⟨z, hz, hball⟩ := mem_iUnion₂.1 (hKt hγ)
  obtain ⟨v, rfl⟩ := hc.symm ▸ hz
  refine ⟨(γ⁻¹, v), ?_⟩
  show dist p (γ⁻¹ • c v) < ε / 4
  rw [← dist_isometry_smul γ, smul_inv_smul]
  exact hball

end IsCuspData

end Canon

end
