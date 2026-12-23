/-
Cells of the lifted circle in the unrolled plane.
-/
import Canon.Lemmas.Jordan.CellFilling
import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Returns
import Canon.Lemmas.Surface.MinimalCrossings
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Adjacent
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.CutChart

/-!
# Cells in the plane of the cut level

In the plane of a level unrolled along a circle `c₂`, let a line be the lift of a circle `c`.  A
cell between an arc of the line and a level segment, free of centres and of the line, maps onto a
bigon of `c` and `c₂`.  If the line is closed and its curve holds the centres of both classes or
of neither, then the image of the inside, or of what is outside all its translates, is a part of
the level less `c` away from the curve `γ`, so `c` separates the level.

## Main results

* `Manifold3.SeifertIsotopy.UnrolledPosition.noFreeReturn`
* `Manifold3.SeifertIsotopy.UnrolledPosition.not_enclosed_iff`
-/

open Set Function Topology Jordan Metric
open scoped Pointwise Real

noncomputable section

namespace Manifold3.SeifertIsotopy

theorem isCentre_iff_mem_holes {z : ℂ} : IsCentre z ↔ (z.re, z.im) ∈ cutData.holes := by
  rw [holes_cutData]
  constructor
  · rintro ⟨h, n, hn⟩
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
    refine ⟨k, n, Prod.ext ?_ hn⟩
    refine mul_left_cancel₀ Real.pi_ne_zero (hk.trans ?_)
    ring
  · rintro ⟨k, n, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨Real.cos_eq_zero_iff.2 ⟨k, by rw [e1]; ring⟩, n, e2⟩

/-- Every centre is a centre of a row. -/
theorem exists_rowCentre_eq {z : ℂ} (hz : IsCentre z) : ∃ r c j, z = rowCentre r c j := by
  obtain ⟨hc, n, hn⟩ := hz
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  have hk' : z.re = (k : ℝ) + 1 / 2 := mul_left_cancel₀ Real.pi_ne_zero (hk.trans (by ring))
  rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨n, false, j, Complex.ext ?_ (by simpa [rowCentre] using hn)⟩
    simp [rowCentre, hk', hj]
    ring
  · refine ⟨n, true, j, Complex.ext ?_ (by simpa [rowCentre] using hn)⟩
    simp [rowCentre, hk', hj]
    ring

theorem isClosed_image_gridShift (S : Set (ℤ × ℤ)) : IsClosed (gridShift '' S) := by
  refine Metric.isClosed_of_pairwise_le_dist one_pos ?_
  rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩ hne
  have hvw : v.1 ≠ w.1 ∨ v.2 ≠ w.2 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hne (congrArg gridShift (Prod.ext h.1 h.2))
  rw [Complex.dist_eq]
  rcases hvw with h | h
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, gridShift_re, gridShift_re, ← mul_sub, abs_mul, ← Int.cast_sub,
      ← Int.cast_abs]
    have : (1 : ℝ) ≤ (|v.1 - w.1| : ℤ) := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
    push_cast at this ⊢
    rw [abs_two]
    linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, gridShift_im, gridShift_im, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)

variable {M : Type} [TopologicalSpace M] {L γ c c₂ : Set M} {Ψ : ℝ × ℝ → M} {ℓ : ℝ → ℂ}

section Chart

variable (hP : UnrolledPosition L (L \ γ) c₂ cutData Ψ)
include hP

theorem UnrolledPosition.map_mem {z : ℂ} (hz : ¬ IsCentre z) : Ψ (z.re, z.im) ∈ L \ γ :=
  hP.image_eq.subset (mem_image_of_mem Ψ fun h => hz (isCentre_iff_mem_holes.2 h))

theorem UnrolledPosition.continuousOn_complex :
    ContinuousOn (fun z : ℂ => Ψ (z.re, z.im)) {z | ¬ IsCentre z} :=
  hP.continuousOn.comp (by fun_prop) fun _ hz h => hz (isCentre_iff_mem_holes.2 h)

theorem UnrolledPosition.exists_isOpen_image {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ z ∈ U, ¬ IsCentre z) :
    ∃ O, IsOpen O ∧ (fun z : ℂ => Ψ (z.re, z.im)) '' U = O ∩ L := by
  obtain ⟨O, hO, e⟩ := hP.isOpen_image (Complex.equivRealProdCLM '' U)
    (by rintro _ ⟨z, hz, rfl⟩ h; exact hUc z hz (isCentre_iff_mem_holes.2 h))
    (Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hU)
  exact ⟨O, hO, by rw [← e, image_image]; rfl⟩

theorem UnrolledPosition.apply_eq_apply_iff {z z' : ℂ} (hz : ¬ IsCentre z) (hz' : ¬ IsCentre z') :
    Ψ (z.re, z.im) = Ψ (z'.re, z'.im) ↔ ∃ w, z' = z + gridShift w := by
  rw [hP.apply_eq_iff _ _ (fun h => hz (isCentre_iff_mem_holes.2 h))
    fun h => hz' (isCentre_iff_mem_holes.2 h), mem_lattice_cutData_iff]
  constructor
  · rintro ⟨i, j, e⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at e
    exact ⟨(i, j), Complex.ext (by simp [e.1]) (by simp [e.2])⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.1, w.2, Prod.ext (by simp) (by simp)⟩

/-- **No free return without a bigon.** -/
theorem UnrolledPosition.noFreeReturn (hoff : ∀ t, ¬ IsCentre (ℓ t))
    (hline : ∀ z, ¬ IsCentre z → (IsLinePoint ℓ z ↔ Ψ (z.re, z.im) ∈ c))
    (hb : ¬ Surface.HasBigon (L \ γ) c c₂) : NoFreeReturn ℓ := by
  intro r k A p q hA hAline happ hins hseg
  refine hb ?_
  set J := A ∪ levelSegment k p q with hJdef
  obtain ⟨k', hk'⟩ : ∃ k' : ℤ, k = k' := by
    rcases hA.edge with e | e
    · exact ⟨r, e⟩
    · exact ⟨r + 1, by push_cast; exact e⟩
  have hsegc : ∀ z ∈ levelSegment k p q, ¬ IsCentre z := by
    rintro z hz ⟨-, n, hn⟩
    rw [(mem_levelSegment.1 hz).1, hk'] at hn
    have : ((2 * k' : ℤ) : ℝ) = (2 * n + 1 : ℤ) := by push_cast; linarith
    rw [Int.cast_inj] at this
    omega
  have hcell : ∀ z ∈ cell J, ¬ IsCentre z := by
    rintro z (hz | hz | hz)
    · exact (hins z hz).1
    · obtain ⟨t, w, rfl⟩ := hAline z hz
      exact fun h => hoff t (isCentre_add_gridShift.1 h)
    · exact hsegc z hz
  -- the boundary circle, upper half onto the arc
  obtain ⟨α, hαc, hαi, hαA, hα0, hα1⟩ := hA.isArc
  let β : ℝ → ℂ := fun t => ⟨p + t * (q - p), k⟩
  let τ : Circle → ℝ := fun u => (1 - (u : ℂ).re) / 2
  have hτI : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u => by
    have := abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans (Circle.norm_coe u).le)
    constructor <;> simp only [τ] <;> linarith
  have hτ01 : ∀ u : Circle, (u : ℂ).im = 0 → τ u = 0 ∨ τ u = 1 := fun u hu => by
    have h1 : (u : ℂ).re * (u : ℂ).re = 1 := by
      have := Complex.normSq_apply (u : ℂ)
      rw [Circle.normSq_coe, hu, mul_zero, add_zero] at this
      exact this.symm
    rcases mul_self_eq_one_iff.1 h1 with e | e
    · left; simp [τ, e]
    · right; simp [τ, e]
  let κ : Circle → ℂ := fun u => if 0 ≤ (u : ℂ).im then α (τ u) else β (τ u)
  have hαβ : ∀ t, (t = 0 ∨ t = 1) → α t = β t := by
    rintro t (rfl | rfl)
    · simp [β, hα0]
    · simp [β, hα1]
  have hκc : Continuous κ := by
    refine continuous_if (fun u hu => ?_) ?_ ?_
    · have hu' : (u : ℂ).im = 0 := by
        have := frontier_le_subset_eq (f := fun _ : Circle => (0 : ℝ))
          (g := fun u : Circle => (u : ℂ).im) continuous_const (by fun_prop) hu
        exact (this : (0 : ℝ) = (u : ℂ).im).symm
      exact hαβ _ (hτ01 u hu')
    · exact (hαc.comp_continuous (by fun_prop) hτI).continuousOn
    · exact (Complex.equivRealProdCLM.symm.continuous.comp (f := fun u : Circle =>
        (p + τ u * (q - p), k)) (by fun_prop)).continuousOn
  have hβseg : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ levelSegment k p q := fun t ht =>
    mem_levelSegment.2 ⟨rfl, by simp [β]; nlinarith [ht.1, hA.lt],
      by simp [β]; nlinarith [ht.2, hA.lt]⟩
  have hmeet : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ levelSegment k p q → t = 0 ∨ t = 1 := by
    intro t ht hm
    have h1 : α t ∈ A := hαA ▸ mem_image_of_mem α ht
    rcases (hA.subset h1).resolve_left (hA.not_mem_openStrip (mem_levelSegment.1 hm).1) with e | e
    · exact Or.inl (hαi ht ⟨le_rfl, zero_le_one⟩ (e.trans hα0.symm))
    · exact Or.inr (hαi ht ⟨zero_le_one, le_rfl⟩ (e.trans hα1.symm))
  have hβi : ∀ t u, β t = β u → t = u := fun t u e => by
    have : t * (q - p) = u * (q - p) := by simpa [β] using congrArg Complex.re e
    exact mul_right_cancel₀ (sub_ne_zero.2 hA.lt.ne') this
  have hκi : Injective κ := by
    have hsame : ∀ u v : Circle, τ u = τ v → (0 ≤ (u : ℂ).im ↔ 0 ≤ (v : ℂ).im) → u = v := by
      intro u v e hiff
      have hre : (u : ℂ).re = (v : ℂ).re := by simp only [τ] at e; linarith
      refine Circle.ext (Complex.ext hre ?_)
      have hu := Complex.normSq_apply (u : ℂ)
      have hv := Complex.normSq_apply (v : ℂ)
      rw [Circle.normSq_coe] at hu hv
      rcases mul_self_eq_mul_self_iff.1 (show (u : ℂ).im * (u : ℂ).im = (v : ℂ).im * (v : ℂ).im by
        rw [hre] at hu; linarith) with e' | e'
      · exact e'
      · by_cases h0 : 0 ≤ (u : ℂ).im
        · linarith [hiff.1 h0]
        · exact absurd (hiff.2 (by linarith [not_le.1 h0])) h0
    have hcross : ∀ u v : Circle, 0 ≤ (u : ℂ).im → ¬ 0 ≤ (v : ℂ).im → α (τ u) ≠ β (τ v) := by
      intro u v hu hv e
      have h := hmeet _ (hτI u) (e ▸ hβseg _ (hτI v))
      have e' : τ v = τ u := hβi _ _ (e.symm.trans (hαβ _ h))
      have : (v : ℂ).re * (v : ℂ).re = 1 := by
        rcases h with h | h <;> rw [h] at e' <;> simp only [τ] at e' <;> nlinarith
      have hn := Complex.normSq_apply (v : ℂ)
      rw [Circle.normSq_coe] at hn
      exact hv (le_of_eq (mul_self_eq_zero.1 (show (v : ℂ).im * (v : ℂ).im = 0 by linarith)).symm)
    intro u v e
    simp only [κ] at e
    by_cases hu : 0 ≤ (u : ℂ).im <;> by_cases hv : 0 ≤ (v : ℂ).im <;>
      simp only [hu, hv, if_true, if_false] at e
    · exact hsame u v (hαi (hτI u) (hτI v) e) (iff_of_true hu hv)
    · exact absurd e (hcross u v hu hv)
    · exact absurd e.symm (hcross v u hv hu)
    · exact hsame u v (hβi _ _ e) (iff_of_false hu hv)
  have hrange : range κ = J := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      simp only [κ]
      split_ifs
      · exact Or.inl (hαA ▸ mem_image_of_mem α (hτI u))
      · exact Or.inr (hβseg _ (hτI u))
    · have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
          ∃ u : Circle, τ u = t ∧ (u : ℂ).im = ε * √(1 - (1 - 2 * t) ^ 2) := by
        intro t ht ε hε
        have h0 : (0 : ℝ) ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith [ht.1, ht.2]
        refine ⟨⟨⟨1 - 2 * t, ε * √(1 - (1 - 2 * t) ^ 2)⟩, mem_sphere_zero_iff_norm.2 ?_⟩, ?_, rfl⟩
        · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk,
            mul_mul_mul_comm, Real.mul_self_sqrt h0]
          rcases hε with rfl | rfl <;> ring
        · show (1 - (1 - 2 * t)) / 2 = t
          ring
      rintro z (hz | hz)
      · obtain ⟨t, ht, rfl⟩ := hαA.symm ▸ hz
        obtain ⟨u, hu, hi⟩ := hpt t ht 1 (Or.inl rfl)
        refine ⟨u, ?_⟩
        simp only [κ, if_pos (show 0 ≤ (u : ℂ).im by rw [hi]; positivity), hu]
      · obtain ⟨h1, h2, h3⟩ := mem_levelSegment.1 hz
        obtain ⟨u, hu, hi⟩ := hpt ((z.re - p) / (q - p))
          ⟨div_nonneg (by linarith) (by linarith [hA.lt]),
            (div_le_one (by linarith [hA.lt])).2 (by linarith)⟩ (-1) (Or.inr rfl)
        refine ⟨u, ?_⟩
        have hz' : β ((z.re - p) / (q - p)) = z := by
          refine Complex.ext ?_ h1.symm
          simp only [β, div_mul_cancel₀ _ (sub_ne_zero.2 hA.lt.ne')]
          ring
        by_cases h0 : 0 ≤ (u : ℂ).im
        · have hu0 : (u : ℂ).im = 0 := le_antisymm (by
            rw [hi]; nlinarith [Real.sqrt_nonneg (1 - (1 - 2 * ((z.re - p) / (q - p))) ^ 2)]) h0
          simp only [κ, if_pos h0]
          rw [hαβ _ (hτ01 u hu0), hu, hz']
        · simp only [κ, if_neg h0, hu, hz']
  -- the disc
  obtain ⟨H, hHc, hHi, hHimg, hHκ⟩ := schoenflies (γ := fun ζ : Circle => (ζ : ℂ)) (γ' := κ)
    continuous_subtype_val Circle.coe_injective hκc hκi
  have hball : cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [range_coe_circle, cell, inside_sphere one_pos]
    exact ball_union_sphere
  rw [hball] at hHc hHi hHimg
  rw [hrange] at hHimg
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, H z ∈ cell J := fun z hz =>
    hHimg.subset (mem_image_of_mem H hz)
  have hopen : ∀ z ∈ ball (0 : ℂ) 1, H z ∈ inside J := fun z hz => by
    refine (hmem z (ball_subset_closedBall hz)).resolve_right fun hJ => ?_
    obtain ⟨u, hu⟩ := hrange.symm ▸ hJ
    rw [← hHκ u] at hu
    have := hHi (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le) (ball_subset_closedBall hz) hu
    rw [← this, mem_ball_zero_iff, Circle.norm_coe] at hz
    exact lt_irrefl _ hz
  have hlevel : ∀ z ∈ levelSegment k p q, Ψ (z.re, z.im) ∈ c₂ := fun z hz =>
    (hP.preimage_level _ fun h => hsegc z hz (isCentre_iff_mem_holes.2 h)).2
      ⟨k', (mem_levelSegment.1 hz).1.trans hk'⟩
  have hstrip : ∀ z, ¬ IsCentre z → z ∈ openStrip r → Ψ (z.re, z.im) ∉ c₂ := by
    intro z hz hzs h
    obtain ⟨n, hn⟩ := (hP.preimage_level _ fun h => hz (isCentre_iff_mem_holes.2 h)).1 h
    rcases hzs with ⟨h1, h2⟩
    rw [show z.im = n from hn] at h1 h2
    have h1' : r < n := by exact_mod_cast h1
    have h2' : n < r + 1 := by exact_mod_cast h2
    omega
  refine ⟨fun z => Ψ ((H z).re, (H z).im), hP.continuousOn_complex.comp hHc
    fun z hz => hcell _ (hmem z hz), fun z hz z' hz' e => ?_,
    fun z hz => hP.map_mem (hcell _ (hmem z hz)), fun z hz him => ?_, fun z hz him => ?_,
    fun z hz => ?_, fun z hz him => ?_⟩
  · obtain ⟨w, hw⟩ := (hP.apply_eq_apply_iff (hcell _ (hmem z hz)) (hcell _ (hmem z' hz'))).1 e
    have := happ _ (hmem z hz) w (hw ▸ hmem z' hz')
    rw [this, gridShift_zero, add_zero] at hw
    exact hHi hz hz' hw.symm
  · let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    have hu : H z = α (τ u) := (hHκ u).trans (if_pos him)
    have hz' := hcell _ (hmem z (mem_closedBall_zero_iff.2 hz.le))
    exact (hline _ hz').1 (hAline _ (hu ▸ hαA ▸ mem_image_of_mem α (hτI u)))
  · let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    refine hlevel _ ?_
    rw [show H z = κ u from hHκ u]
    by_cases h0 : 0 ≤ (u : ℂ).im
    · simp only [κ, if_pos h0]
      rw [hαβ _ (hτ01 u (le_antisymm him h0))]
      exact hβseg _ (hτI u)
    · simp only [κ, if_neg h0]
      exact hβseg _ (hτI u)
  · have hzi := hopen z hz
    rintro (h | h)
    · exact (hins _ hzi).2 ((hline _ (hins _ hzi).1).2 h)
    · exact hstrip _ (hins _ hzi).1 (hA.inside_subset hzi) h
  · let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    have hu : H z = κ u := hHκ u
    have hne : τ u ≠ 0 ∧ τ u ≠ 1 := by
      have hn := Complex.normSq_apply (u : ℂ)
      rw [Circle.normSq_coe] at hn
      have h2 : 0 < (u : ℂ).im * (u : ℂ).im := mul_self_pos.2 him
      constructor <;> intro e <;> simp only [τ] at e <;> nlinarith
    rintro ⟨h1, h2⟩
    have hzc := hcell _ (hmem z (mem_closedBall_zero_iff.2 hz.le))
    by_cases h0 : 0 ≤ (u : ℂ).im
    · simp only [hu] at h2 hzc
      simp only [κ, if_pos h0] at h2 hzc
      refine hstrip _ hzc ?_ h2
      refine (hA.subset (hαA ▸ mem_image_of_mem α (hτI u))).resolve_right ?_
      rintro (e | e)
      · exact hne.1 (hαi (hτI u) ⟨le_rfl, zero_le_one⟩ (e.trans hα0.symm))
      · exact hne.2 (hαi (hτI u) ⟨zero_le_one, le_rfl⟩ (e.trans hα1.symm))
    · simp only [hu] at h1 hzc
      simp only [κ, if_neg h0] at h1 hzc
      refine hseg (p + τ u * (q - p)) ?_ ((hline _ hzc).2 h1)
      have ht := hτI u
      have t0 : 0 < τ u := lt_of_le_of_ne ht.1 hne.1.symm
      have t1 : τ u < 1 := lt_of_le_of_ne ht.2 hne.2
      constructor <;> nlinarith [hA.lt]

/-- **The curve of a closed line encloses one class of centres.** -/
theorem UnrolledPosition.not_enclosed_iff [T2Space M] (hoff : ∀ t, ¬ IsCentre (ℓ t))
    (hline : ∀ z, ¬ IsCentre z → (IsLinePoint ℓ z ↔ Ψ (z.re, z.im) ∈ c))
    (hsimple : ∀ t u w, ℓ t = ℓ u + gridShift w → ∃ n : ℤ, t = u + n)
    (hper : Periodic ℓ 1) (hγ : γ.Nonempty) (hsub : γ ⊆ L) (hc : c ⊆ L \ γ)
    (hconn : IsPreconnected (L \ c)) (hJ : IsJordanCurve (range ℓ)) :
    ¬((∃ r j, rowCentre r false j ∈ inside (range ℓ)) ↔
      ∃ r j, rowCentre r true j ∈ inside (range ℓ)) := by
  intro hiff
  set J := range ℓ with hJdef
  let Φ : ℂ → M := fun z => Ψ (z.re, z.im)
  -- translated cells are apart
  have happ : ∀ z ∈ cell J, ∀ w, z + gridShift w ∈ cell J → w = 0 := by
    intro z hz w hw
    by_contra hne
    have hv : gridShift w ≠ 0 := fun e => hne (gridShift_injective (e.trans gridShift_zero.symm))
    refine (hJ.disjoint_cell_translate hv ?_).le_bot ⟨hw, z, hz, rfl⟩
    rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨_, ⟨u, rfl⟩, e⟩
    obtain ⟨n, rfl⟩ := hsimple t u w e.symm
    have h1 := hper.int_mul n u
    rw [mul_one] at h1
    rw [h1] at e
    exact hv (by simpa using e)
  have hlineJ : ∀ z ∈ inside J, ¬ IsLinePoint ℓ z := by
    rintro z hz ⟨t, w, rfl⟩
    obtain rfl := happ (ℓ t) (Or.inr (mem_range_self t)) w (Or.inl hz)
    rw [gridShift_zero, add_zero] at hz
    exact hz.1 (mem_range_self t)
  have hJc : ∀ z ∈ J, ¬ IsCentre z ∧ Φ z ∈ c := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hoff t, (hline _ (hoff t)).1 ⟨t, 0, by simp⟩⟩
  obtain ⟨y, hy⟩ := hγ
  have hyLc : y ∈ L \ c := ⟨hsub hy, fun h => (hc h).2 hy⟩
  by_cases hin : ∃ r j, rowCentre r false j ∈ inside J
  · -- both classes are enclosed: look outside all the cells
    obtain ⟨r₀, j₀, h₀⟩ := hin
    obtain ⟨r₁, j₁, h₁⟩ := hiff.1 ⟨r₀, j₀, h₀⟩
    let T : Set ℂ := range gridShift + cell J
    let T' : Set ℂ := gridShift '' {w | w ≠ 0} + cell J
    have hTc : IsClosed T :=
      (image_univ (f := gridShift) ▸ isClosed_image_gridShift univ).add_right_of_isCompact
        hJ.isCompact_cell
    have hT'c : IsClosed T' :=
      (isClosed_image_gridShift _).add_right_of_isCompact hJ.isCompact_cell
    -- every centre has a ball in the translated insides
    obtain ⟨δ, hδ, hcentre⟩ : ∃ δ > 0, ∀ z, IsCentre z → ∀ z', dist z' z < δ →
        ∃ w, ∃ i ∈ inside J, z' = gridShift w + i := by
      obtain ⟨δ₀, hδ₀, hb₀⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside _ h₀
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside _ h₁
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun z hz z' hz' => ?_⟩
      obtain ⟨r, b, j, rfl⟩ := exists_rowCentre_eq hz
      obtain ⟨r', j', hb'⟩ : ∃ r' j', ball (rowCentre r' b j') (min δ₀ δ₁) ⊆ inside J := by
        cases b
        · exact ⟨r₀, j₀, (ball_subset_ball (min_le_left _ _)).trans hb₀⟩
        · exact ⟨r₁, j₁, (ball_subset_ball (min_le_right _ _)).trans hb₁⟩
      refine ⟨(j - j', r - r'), z' - gridShift (j - j', r - r'), hb' ?_, by ring⟩
      have e : rowCentre r' b j' = rowCentre r b j - gridShift (j - j', r - r') := by
        rw [eq_sub_iff_add_eq, rowCentre_add_gridShift, add_sub_cancel, add_sub_cancel]
      rw [mem_ball, e, dist_sub_right]
      exact hz'
    have hR : ∀ z ∈ Tᶜ, ¬ IsCentre z := fun z hz hzc => by
      obtain ⟨w, i, hi, e⟩ := hcentre z hzc z (by simpa using hδ)
      exact hz ⟨_, mem_range_self w, i, Or.inl hi, e.symm⟩
    obtain ⟨Oout, hOout, eout⟩ := hP.exists_isOpen_image hTc.isOpen_compl hR
    -- the inside less the centres
    have hcfin : IsClosed {z : ℂ | IsCentre z} := by
      rw [show {z : ℂ | IsCentre z} = Complex.equivRealProdCLM ⁻¹' cutData.holes from
        Set.ext fun z => isCentre_iff_mem_holes]
      exact cutData.isClosed_holes.preimage Complex.equivRealProdCLM.continuous
    obtain ⟨Oin, hOin, ein⟩ := hP.exists_isOpen_image (hJ.isOpen_inside.sdiff hcfin)
      fun z hz => hz.2
    set P : Set (ℝ × ℝ) := {z | ∀ h ∈ cutData.holes, δ / 2 ≤ dist z h}
    have hKc : IsCompact (Ψ '' P \ Oin) := (hP.isCompact_image _ (half_pos hδ)).diff hOin
    have hcover : L \ c ⊆ Oout ∪ (Ψ '' P \ Oin)ᶜ := by
      intro x hx
      by_contra hnot
      rw [mem_union, mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨hxout, ⟨z, hzP, rfl⟩, hxin⟩ := hnot
      have hzc : ¬ IsCentre (⟨z.1, z.2⟩ : ℂ) := fun h => by
        have := hzP z (isCentre_iff_mem_holes.1 h)
        rw [dist_self] at this
        linarith
      by_cases hzT : (⟨z.1, z.2⟩ : ℂ) ∈ T
      · obtain ⟨_, ⟨w, rfl⟩, i, hi, e⟩ := hzT
        simp only at e
        have hic : ¬ IsCentre i := fun h => hzc (by
          rw [← e, add_comm, isCentre_add_gridShift]; exact h)
        have hΦ : Φ i = Ψ z := (hP.apply_eq_apply_iff hic hzc).2 ⟨w, by rw [← e, add_comm]⟩
        rcases hi with hi | hi
        · exact hxin (ein.subset ⟨i, ⟨hi, hic⟩, hΦ⟩).1
        · exact hx.2 (hΦ ▸ (hJc i hi).2)
      · exact hxout (eout.subset ⟨⟨z.1, z.2⟩, hzT, rfl⟩).1
    -- a point outside all the cells
    obtain ⟨a, ha⟩ : Tᶜ.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hJ.nonempty
      have hz₀T : z₀ ∉ T' := by
        rintro ⟨_, ⟨w, hw, rfl⟩, i, hi, e⟩
        simp only at e
        exact hw (happ i hi w (by rw [add_comm] at e; rw [e]; exact Or.inr hz₀))
      have hcl : z₀ ∈ closure (outside J) := by
        rw [hJ.closure_outside]
        exact Or.inr hz₀
      obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.1 hcl _ hT'c.isOpen_compl hz₀T
      refine ⟨a, ?_⟩
      rintro ⟨_, ⟨w, rfl⟩, i, hi, e⟩
      simp only at e
      rcases eq_or_ne w 0 with rfl | hw
      · rw [gridShift_zero, zero_add] at e
        exact (disjoint_cell_outside J).le_bot ⟨e ▸ hi, ha2⟩
      · exact ha1 ⟨_, ⟨w, hw, rfl⟩, i, hi, e⟩
    have haΦ : Φ a ∈ Oout ∩ L := eout.subset (mem_image_of_mem Φ ha)
    have hac : Φ a ∉ c := fun h => by
      obtain ⟨t, w, rfl⟩ := (hline a (hR a ha)).2 h
      exact ha ⟨_, mem_range_self w, ℓ t, Or.inr (mem_range_self t), add_comm _ _⟩
    obtain ⟨x, hx, hxout, hxK⟩ := hconn Oout _ hOout hKc.isClosed.isOpen_compl hcover
      ⟨Φ a, ⟨haΦ.2, hac⟩, haΦ.1⟩
      ⟨y, hyLc, fun h => by
        obtain ⟨⟨z, hzP, e⟩, -⟩ := h
        have hzh : z ∉ cutData.holes := fun h => by
          have := hzP z h
          rw [dist_self] at this
          linarith
        exact (hP.image_eq.subset ⟨z, hzh, e⟩).2 hy⟩
    obtain ⟨z, hz, rfl⟩ := eout.symm.subset ⟨hxout, hx.1⟩
    refine hxK ⟨⟨(z.re, z.im), fun h hh => ?_, rfl⟩, fun hxi => ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨w, i, hi, e⟩ := hcentre ⟨h.1, h.2⟩ (isCentre_iff_mem_holes.2 hh) z (by
        rw [Complex.dist_eq]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hlt
        simp only [Complex.sub_re, Complex.sub_im]
        linarith)
      exact hz ⟨_, mem_range_self w, i, Or.inl hi, e.symm⟩
    · obtain ⟨i, hi, e⟩ := ein.symm.subset ⟨hxi, hx.1⟩
      obtain ⟨w, hw⟩ := (hP.apply_eq_apply_iff hi.2 (hR z hz)).1 e
      exact hz ⟨_, mem_range_self w, i, Or.inl hi.1, by rw [hw, add_comm]⟩
  · -- no centre is enclosed: look inside
    have hins : ∀ z ∈ inside J, ¬ IsCentre z := fun z hz hzc => by
      obtain ⟨r, b, j, rfl⟩ := exists_rowCentre_eq hzc
      cases b
      · exact hin ⟨r, j, hz⟩
      · exact hin (hiff.2 ⟨r, j, hz⟩)
    have hcell : cell J ⊆ {z | ¬ IsCentre z} := fun z hz =>
      hz.elim (hins z) fun h => (hJc z h).1
    obtain ⟨O, hO, eO⟩ := hP.exists_isOpen_image hJ.isOpen_inside hins
    have hK : IsCompact (Φ '' cell J) :=
      hJ.isCompact_cell.image_of_continuousOn (hP.continuousOn_complex.mono hcell)
    have hcover : L \ c ⊆ O ∪ (Φ '' cell J)ᶜ := by
      intro x hx
      by_contra hnot
      rw [mem_union, mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨hxO, z, hz | hz, rfl⟩ := hnot
      · exact hxO (eO.subset (mem_image_of_mem Φ hz)).1
      · exact hx.2 (hJc z hz).2
    obtain ⟨a, ha⟩ := hJ.isConnected_inside.nonempty
    have haO : Φ a ∈ O ∩ L := eO.subset (mem_image_of_mem Φ ha)
    obtain ⟨x, hx, hxO, hxK⟩ := hconn O _ hO hK.isClosed.isOpen_compl hcover
      ⟨Φ a, ⟨haO.2, fun h => hlineJ a ha ((hline a (hins a ha)).2 h)⟩, haO.1⟩
      ⟨y, hyLc, fun ⟨z, hz, e⟩ => (hP.map_mem (hcell hz)).2 (e.symm ▸ hy :)⟩
    obtain ⟨z, hz, rfl⟩ := eO.symm.subset ⟨hxO, hx.1⟩
    exact hxK (mem_image_of_mem Φ (inside_subset_cell J hz))

end Chart

end Manifold3.SeifertIsotopy

end
