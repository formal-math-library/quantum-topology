import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Mathlib.Analysis.Convex.Topology

/-!
# The geometry of a core cover

A hyperbolic ball is a Euclidean ball, and a ball of a core cover sees at most one horoball, so
intersections of cells are convex in suitable coordinates. Each ball meets finitely many others.

## Main results

* `Canon.IsCoreCover.exists_convex_iInter_cell`
* `Canon.IsCoreCover.convex_iInter_cell_endStrip`
* `Canon.CoreCover.finite_setOf_meets`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups ComplexConjugate

namespace Canon

open UpperHalfSpace3 CoreCover

/-- A hyperbolic ball is a Euclidean ball with a higher centre. -/
theorem UpperHalfSpace3.toEuclidean_image_ball (p : UpperHalfSpace3) {r : ℝ} (hr : 0 ≤ r) :
    toEuclidean '' ball p r = ball (!₂[p.base.re, p.base.im, p.height * Real.cosh r] :
      EuclideanSpace ℝ (Fin 3)) (p.height * Real.sinh r) := by
  have hp := p.height_pos
  have hs : 0 ≤ p.height * Real.sinh r := mul_nonneg hp.le (Real.sinh_nonneg_iff.2 hr)
  have key : ∀ v : EuclideanSpace ℝ (Fin 3),
      dist v !₂[p.base.re, p.base.im, p.height * Real.cosh r] ^ 2 =
        (v 0 - p.base.re) ^ 2 + (v 1 - p.base.im) ^ 2 + (v 2 - p.height * Real.cosh r) ^ 2 :=
    fun v => by simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]
  ext v
  rw [mem_ball, ← sq_lt_sq₀ dist_nonneg hs, key]
  have hcs : p.height ^ 2 * Real.cosh r ^ 2 - (p.height * Real.sinh r) ^ 2 = p.height ^ 2 := by
    linear_combination p.height ^ 2 * Real.cosh_sq_sub_sinh_sq r
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hlt : Real.cosh (dist q p) < Real.cosh r :=
      Real.cosh_lt_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr])
    have hd := sq_dist_toEuclidean_eq q p
    rw [sq_dist_toEuclidean] at hd
    show (q.base.re - p.base.re) ^ 2 + (q.base.im - p.base.im) ^ 2 +
      (q.height - p.height * Real.cosh r) ^ 2 < _
    nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos q.height_pos hp)]
  · intro hv
    have hv2 : 0 < v 2 := by
      by_contra hle
      nlinarith [mul_nonneg (mul_nonneg hp.le (Real.cosh_pos r).le) (neg_nonneg.2 (not_lt.1 hle)),
        sq_nonneg (v 0 - p.base.re), sq_nonneg (v 1 - p.base.im), sq_nonneg (v 2), pow_pos hp 2]
    obtain ⟨q, rfl⟩ : v ∈ range toEuclidean := by rwa [range_toEuclidean]
    refine ⟨q, ?_, rfl⟩
    have hd := sq_dist_toEuclidean_eq q p
    rw [sq_dist_toEuclidean] at hd
    change (q.base.re - p.base.re) ^ 2 + (q.base.im - p.base.im) ^ 2 +
      (q.height - p.height * Real.cosh r) ^ 2 < _ at hv
    have hlt : Real.cosh (dist q p) < Real.cosh r := lt_of_not_ge fun hge => by
      nlinarith [mul_le_mul_of_nonneg_left hge (mul_pos q.height_pos hp).le]
    rwa [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at hlt

/-- A hyperbolic ball is convex in coordinates. -/
theorem UpperHalfSpace3.convex_toEuclidean_image_ball (p : UpperHalfSpace3) (r : ℝ) :
    Convex ℝ (toEuclidean '' ball p r) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [ball_eq_empty.2 hr.le, convex_empty]
  · rw [toEuclidean_image_ball p hr]
    exact convex_ball _ _

/-- Moving a point along its vertical line moves it by the logarithm of the ratio of the
heights. -/
theorem UpperHalfSpace3.dist_atHeight (u : UpperHalfSpace3) {t : ℝ} (ht : 0 < t) :
    dist u (atHeight u t ht) = |Real.log (t / u.height)| := by
  have hu := u.height_pos
  refine Real.cosh_strictMonoOn.injOn dist_nonneg (mem_Ici.2 (abs_nonneg _)) ?_
  rw [cosh_dist, Real.cosh_abs, Real.cosh_log (div_pos ht hu), sq_dist_toEuclidean]
  simp only [atHeight]
  field_simp
  ring

/-- A set that is convex in the coordinates of a frame is preconnected. -/
theorem UpperHalfSpace3.isPreconnected_of_convex (A : SL(2, ℂ)) {S : Set UpperHalfSpace3}
    (hS : Convex ℝ ((fun p => (A • p).toEuclidean) '' S)) : IsPreconnected S :=
  (isInducing_toEuclidean.comp (Homeomorph.smul A).isInducing).isPreconnected_image.1
    hS.isPreconnected

/-- Some Poincaré extension has the heights of a given isometry in a given frame. -/
theorem UpperHalfSpace3.exists_height_smul_eq (g : SL(2, ℂ))
    (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ∃ A : SL(2, ℂ), ∀ w : UpperHalfSpace3, (g⁻¹ • γ w).height = (A • w).height := by
  obtain ⟨A, ε, hA⟩ := exists_matrix_smul γ
  cases ε
  · exact ⟨g⁻¹ * A, fun w => by rw [hA, cond_false, mul_smul]⟩
  · refine ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (g⁻¹ * A), fun w => ?_⟩
    have h : ∀ q : UpperHalfSpace3, (conjugation q).height = q.height := fun _ => rfl
    have hinv : conjugation (conjugation w) = w :=
      UpperHalfSpace3.ext (Complex.conj_conj _) rfl
    rw [hA, cond_true, ← mul_smul, ← h ((g⁻¹ * A) • conjugation w), conjugation_smul, hinv]

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- The core region is invariant. -/
theorem smul_mem_coreRegion_iff (γ : Γ) {p : UpperHalfSpace3} :
    γ • p ∈ coreRegion Γ g h ↔ p ∈ coreRegion Γ g h :=
  ⟨fun hp i δ => by simpa [mul_smul] using hp i (δ * γ⁻¹),
    fun hp i δ => by rw [← mul_smul]; exact hp i (δ * γ)⟩

/-- The core region lies in the closed core. -/
theorem coreRegion_subset_closedCoreRegion : coreRegion Γ g h ⊆ closedCoreRegion Γ g h :=
  fun _ hp i γ => (hp i γ).le

/-- The cells are equivariant. -/
theorem CoreCover.smul_mem_cell_iff (γ : Γ) (x : Γ × V) {p : UpperHalfSpace3} :
    γ • p ∈ cell g h c r (γ * x.1, x.2) ↔ p ∈ cell g h c r x := by
  simp only [cell, mem_inter_iff, mem_ball, mul_smul, dist_isometry_smul, smul_mem_coreRegion_iff]

/-- Meeting is invariant. -/
theorem CoreCover.meets_translate_iff (γ : Γ) {n : ℕ} (s : Fin (n + 1) → Γ × V) :
    Meets g h c r (translate γ s) ↔ Meets g h c r s := by
  simp only [Meets]
  refine ⟨fun ⟨p, hp⟩ => ⟨γ⁻¹ • p, mem_iInter.2 fun j => (smul_mem_cell_iff γ _).1 ?_⟩,
    fun ⟨p, hp⟩ => ⟨γ • p, mem_iInter.2 fun j => (smul_mem_cell_iff γ _).2 (mem_iInter.1 hp j)⟩⟩
  rw [smul_inv_smul]
  exact mem_iInter.1 hp j

/-- The core region is open. -/
theorem IsCuspData.isOpen_coreRegion [Finite ι] {m l : ι → Γ} {τ : ι → ℂ}
    (hD : IsCuspData Γ g h m l τ) : IsOpen (coreRegion Γ g h) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨T, hT, hTmem⟩ := hD.exists_finite_translates (isCompact_closedBall p 1)
  have hU : IsOpen (⋂ x ∈ T, {q : UpperHalfSpace3 | ((g x.1)⁻¹ • x.2 • q).height < h x.1}) :=
    hT.isOpen_biInter fun x _ => isOpen_lt
      (continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul _)))
      continuous_const
  filter_upwards [closedBall_mem_nhds p one_pos,
    hU.mem_nhds (mem_iInter₂.2 fun x _ => hp x.1 x.2)] with q hq hqU i γ
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨δ, hδ, hw⟩ := hTmem i γ q hq hle
  rw [hw] at hle
  exact (mem_iInter₂.1 hqU _ hδ).not_ge hle

namespace IsCoreCover

variable (hC : IsCoreCover Γ g h c r)

/-- The cells are open. -/
theorem isOpen_cell [Finite ι] {m l : ι → Γ} {τ : ι → ℂ} (hD : IsCuspData Γ g h m l τ)
    (x : Γ × V) : IsOpen (cell g h c r x) :=
  isOpen_ball.inter hD.isOpen_coreRegion

include hC

/-- The cells cover the core region. -/
theorem coreRegion_subset_iUnion_cell :
    coreRegion Γ g h ⊆ ⋃ x : Γ × V, cell g h c r x := fun p hp => by
  obtain ⟨x, hx⟩ := hC.exists_mem_ball p (coreRegion_subset_closedCoreRegion hp)
  exact mem_iUnion.2 ⟨x, hx, hp⟩

/-- The strip below a horoball lies in the core region. -/
theorem endStrip_subset_coreRegion (i : ι) : endStrip g h r i ⊆ coreRegion Γ g h := by
  rintro p ⟨hp1, hp2⟩ j δ
  refine lt_of_not_ge fun hle => ?_
  set u := (g i)⁻¹ • p
  have hu := u.height_pos
  have hh : 0 < h i := hu.trans hp2
  -- the point straight above at height `h i` is closer than `4 r`
  set q := atHeight u (h i) hh
  have hd : dist p (g i • q) ≤ 4 * r := by
    rw [← dist_smul (g i)⁻¹, inv_smul_smul]
    refine le_trans ?_ (show r ≤ 4 * r by linarith [hC.radius_pos])
    have hlog : Real.log (h i / u.height) < r := by
      rw [Real.log_lt_iff_lt_exp (div_pos hh hu), div_lt_iff₀ hu]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos r)] at hp1
      linarith
    have hd' : dist u q = Real.log (h i / u.height) :=
      (dist_atHeight u hh).trans (abs_of_nonneg (Real.log_nonneg ((one_le_div hu).2 hp2.le)))
    exact hd'.trans_lt hlog |>.le
  obtain ⟨rfl, hw⟩ := hC.eq_of_dist_le i j 1 δ (g i • q) p
    (by rw [one_smul, inv_smul_smul]; exact le_rfl) hle (by rwa [dist_comm])
  have := hw p
  rw [one_smul] at this
  rw [← this] at hle
  exact hp2.not_ge hle

/-- In the coordinates of the frame of a horoball, a strip cut down to some balls is convex. -/
theorem convex_iInter_cell_endStrip {κ : Type*} [Nonempty κ] (x : κ → Γ × V) (i : ι) :
    Convex ℝ ((fun p => ((g i)⁻¹ • p).toEuclidean) '' ((⋂ j, cell g h c r (x j)) ∩
      endStrip g h r i)) := by
  have heq : (fun p => ((g i)⁻¹ • p).toEuclidean) '' ((⋂ j, cell g h c r (x j)) ∩
      endStrip g h r i) = (⋂ j, toEuclidean '' ball ((g i)⁻¹ • ((x j).1 • c (x j).2)) r) ∩
        ({v | h i * Real.exp (-r) < v 2} ∩ {v | v 2 < h i}) := by
    ext v
    constructor
    · rintro ⟨p, ⟨hp, hp1, hp2⟩, rfl⟩
      refine ⟨mem_iInter.2 fun j => mem_image_of_mem _ ?_, hp1, hp2⟩
      rw [mem_ball, dist_smul]
      exact (mem_iInter.1 hp j).1
    · rintro ⟨hv, hv1, hv2⟩
      obtain ⟨q, -, rfl⟩ := mem_iInter.1 hv (Classical.arbitrary κ)
      have hs : g i • q ∈ endStrip g h r i := by
        rw [endStrip, mem_ofPred_eq, inv_smul_smul]
        exact ⟨hv1, hv2⟩
      refine ⟨g i • q, ⟨mem_iInter.2 fun j => ⟨?_, hC.endStrip_subset_coreRegion i hs⟩, hs⟩,
        congrArg toEuclidean (inv_smul_smul (g i) q)⟩
      obtain ⟨q', hq', he⟩ := mem_iInter.1 hv j
      rw [toEuclidean_injective he] at hq'
      rw [mem_ball, ← dist_smul (g i)⁻¹, inv_smul_smul]
      exact hq'
  rw [heq]
  exact (convex_iInter fun j => convex_toEuclidean_image_ball _ _).inter
    ((convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).inter
      (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _))

/-- Intersections of cells are convex after one Poincaré extension. -/
theorem exists_convex_iInter_cell {κ : Type*} [Nonempty κ] (x : κ → Γ × V) :
    ∃ A : SL(2, ℂ), Convex ℝ ((fun p => (A • p).toEuclidean) '' ⋂ j, cell g h c r (x j)) := by
  set j₀ := Classical.arbitrary κ
  obtain ⟨A, H, hH, hmem⟩ : ∃ (A : SL(2, ℂ)) (H : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ H ∧
      ∀ p ∈ ball ((x j₀).1 • c (x j₀).2) r, p ∈ coreRegion Γ g h ↔ (A • p).toEuclidean ∈ H := by
    by_cases hmeet : ∃ (i : ι) (γ : Γ), ∃ q ∈ ball ((x j₀).1 • c (x j₀).2) r,
        h i ≤ ((g i)⁻¹ • γ • q).height
    · obtain ⟨i, γ, q, hq, hle⟩ := hmeet
      obtain ⟨A, hA⟩ := exists_height_smul_eq (g i) γ.1
      refine ⟨A, {v | v 2 < h i}, convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _,
        fun p hp => ⟨fun hpc => (hA p).symm.trans_lt (hpc i γ), fun hlt j δ => ?_⟩⟩
      refine lt_of_not_ge fun hle' => ?_
      have hd : dist q p ≤ 4 * r := by
        linarith [dist_triangle_right q p ((x j₀).1 • c (x j₀).2), mem_ball.1 hp, mem_ball.1 hq,
          hC.radius_pos]
      obtain ⟨rfl, hw⟩ := hC.eq_of_dist_le i j γ δ q p hle hle' hd
      rw [← hw p] at hle'
      exact ((hA p).trans_lt hlt).not_ge hle'
    · simp only [not_exists, not_and, not_le] at hmeet
      exact ⟨1, univ, convex_univ, fun p hp => iff_of_true (fun i γ => hmeet i γ p hp) trivial⟩
  refine ⟨A, ?_⟩
  have heq : (fun p => (A • p).toEuclidean) '' ⋂ j, cell g h c r (x j) =
      (⋂ j, toEuclidean '' ball (A • ((x j).1 • c (x j).2)) r) ∩ H := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_iInter] at hp
      refine ⟨mem_iInter.2 fun j => mem_image_of_mem _ ?_, (hmem p (hp j₀).1).1 (hp j₀).2⟩
      rw [mem_ball, dist_smul]
      exact (hp j).1
    · rintro ⟨hv, hvH⟩
      obtain ⟨q, -, rfl⟩ := mem_iInter.1 hv j₀
      have hball : ∀ j, A⁻¹ • q ∈ ball ((x j).1 • c (x j).2) r := fun j => by
        obtain ⟨q', hq', he⟩ := mem_iInter.1 hv j
        rw [toEuclidean_injective he] at hq'
        rwa [mem_ball, ← dist_smul A, smul_inv_smul]
      exact ⟨A⁻¹ • q, mem_iInter.2 fun j => ⟨hball j,
        (hmem _ (hball j₀)).2 (by rwa [smul_inv_smul])⟩, congrArg toEuclidean (smul_inv_smul A q)⟩
  rw [heq]
  exact (convex_iInter fun j => convex_toEuclidean_image_ball _ _).inter hH

/-- Intersections of cells are preconnected. -/
theorem isPreconnected_iInter_cell {κ : Type*} [Nonempty κ] (x : κ → Γ × V) :
    IsPreconnected (⋂ j, cell g h c r (x j)) := by
  obtain ⟨A, hA⟩ := hC.exists_convex_iInter_cell x
  exact isPreconnected_of_convex A hA

/-- Cells are preconnected. -/
theorem isPreconnected_cell (x : Γ × V) : IsPreconnected (cell g h c r x) := by
  simpa [iInter_const] using hC.isPreconnected_iInter_cell fun _ : Unit => x

/-- A cell cut down to a strip is preconnected. -/
theorem isPreconnected_cell_endStrip (x : Γ × V) (i : ι) :
    IsPreconnected (cell g h c r x ∩ endStrip g h r i) := by
  have := isPreconnected_of_convex _ (hC.convex_iInter_cell_endStrip (fun _ : Unit => x) i)
  rwa [iInter_const] at this

end IsCoreCover

namespace CoreCover

/-- Up to translation only finitely many tuples of cells meet. -/
theorem finite_setOf_meets [Finite V] (hΓ : ProperlyDiscontinuousSMul Γ UpperHalfSpace3) (n : ℕ) :
    {s : Fin (n + 1) → Γ × V | Meets g h c r s ∧ (s 0).1 = 1}.Finite := by
  have := hΓ
  let N : Set (Γ × V) := {x | ∃ w, dist (x.1 • c x.2) (c w) ≤ 2 * r}
  have hN : N.Finite := by
    refine ((finite_iUnion fun v => finite_iUnion fun w =>
      ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
        (isCompact_singleton (x := c v)) (isCompact_closedBall (c w) (2 * r))).image
          fun γ => (γ, v))) : (⋃ (v : V) (w : V), (fun γ : Γ => (γ, v)) ''
        {γ | (((fun q => γ • q) '' {c v}) ∩ closedBall (c w) (2 * r)).Nonempty}).Finite).subset ?_
    rintro ⟨γ, v⟩ ⟨w, hw⟩
    exact mem_iUnion₂.2 ⟨v, w, γ, ⟨γ • c v, ⟨c v, rfl, rfl⟩, hw⟩, rfl⟩
  refine (Finite.pi fun _ => hN).subset fun s hs j _ => ⟨(s 0).2, ?_⟩
  obtain ⟨⟨p, hp⟩, hs0⟩ := hs
  rw [mem_iInter] at hp
  have h0 := mem_ball.1 (hp 0).1
  rw [hs0, one_smul] at h0
  linarith [dist_triangle_left ((s j).1 • c (s j).2) (c (s 0).2) p, mem_ball.1 (hp j).1]

end CoreCover

end Canon

end
