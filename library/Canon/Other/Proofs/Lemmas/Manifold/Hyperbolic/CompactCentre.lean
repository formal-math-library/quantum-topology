import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Self-homotopies of compact hyperbolic manifolds

An isometry of hyperbolic space at bounded distance from the identity is the identity, so in a
compact hyperbolic manifold every loop traced out by a homotopy of the identity to itself is
null-homotopic.

## Main results

* `Canon.UpperHalfSpace3.eq_one_of_dist_le`
* `Canon.IsUniformizingGroup.homotopic_refl_of_homotopy_id`
-/

noncomputable section

open Set Metric Topology
open scoped ComplexConjugate MatrixGroups Matrix unitInterval

namespace Canon

namespace UpperHalfSpace3

instance contractibleSpace : ContractibleSpace UpperHalfSpace3 :=
  have : ContractibleSpace (range toEuclidean) :=
    convex_range_toEuclidean.contractibleSpace ⟨_, default, rfl⟩
  isOpenEmbedding_toEuclidean.isEmbedding.toHomeomorph.contractibleSpace

/-- An isometry that moves every point by at most a fixed amount is the identity. -/
theorem eq_one_of_dist_le (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {C : ℝ}
    (h : ∀ p, dist p (e p) ≤ C) : e = 1 := by
  obtain ⟨g, ρ, hg, hρaxis, hρ⟩ : ∃ (g : SL(2, ℂ)) (ρ : UpperHalfSpace3 → UpperHalfSpace3),
      (∀ p, e p = g • ρ p) ∧ (∀ t ht, ρ ⟨0, t, ht⟩ = ⟨0, t, ht⟩) ∧
      ((∀ p, ρ p = p) ∨ ∀ p, ρ p = conjugation p) := by
    obtain ⟨g, hg | hg⟩ := exists_eq_smul_or_eq_smul_conjugation e.isometry
    · exact ⟨g, id, hg, fun _ _ => rfl, Or.inl fun _ => rfl⟩
    · exact ⟨g, conjugation, hg, fun t ht => by ext1 <;> simp [conjugation],
        Or.inr fun _ => rfl⟩
  have hC : ∀ p, Real.cosh (dist p (e p)) ≤ Real.cosh C := fun p =>
    Real.cosh_le_cosh.2 (by rw [abs_of_nonneg dist_nonneg]; exact (h p).trans (le_abs_self C))
  -- along the axis the bound kills the corners of the matrix
  have key : ∀ t : ℝ, 0 < t →
      Complex.normSq (g 1 0) * t ^ 2 + Complex.normSq (g 0 1) / t ^ 2 ≤ 2 * Real.cosh C := by
    intro t ht
    have htr := trace_toHermitian_mul_adjugate (⟨0, t, ht⟩ : UpperHalfSpace3) (e ⟨0, t, ht⟩)
    rw [hg, hρaxis, toHermitian_smul] at htr
    have hre : Complex.normSq (g 0 0) + Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * t ^ 2 +
        Complex.normSq (g 0 1) / t ^ 2 =
          2 * Real.cosh (dist (⟨0, t, ht⟩ : UpperHalfSpace3) (e ⟨0, t, ht⟩)) := by
      rw [hg, hρaxis]
      apply Complex.ofReal_injective
      rw [← htr]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      simp [toHermitian, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, ← Complex.mul_conj]
      field_simp
      ring
    have := hC ⟨0, t, ht⟩
    linarith [Complex.normSq_nonneg (g 0 0), Complex.normSq_nonneg (g 1 1)]
  have hB : 0 < 2 * Real.cosh C + 1 := by linarith [Real.cosh_pos C]
  have h10 : g 1 0 = 0 := by
    by_contra hne
    have hpos := Complex.normSq_pos.2 hne
    have h1 := key (√((2 * Real.cosh C + 1) / Complex.normSq (g 1 0))) (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hpos.ne'] at h1
    have : 0 ≤ Complex.normSq (g 0 1) / ((2 * Real.cosh C + 1) / Complex.normSq (g 1 0)) :=
      div_nonneg (Complex.normSq_nonneg _) (by positivity)
    linarith
  have h01 : g 0 1 = 0 := by
    by_contra hne
    have hpos := Complex.normSq_pos.2 hne
    have h1 := key (√(Complex.normSq (g 0 1) / (2 * Real.cosh C + 1))) (by positivity)
    rw [Real.sq_sqrt (by positivity), div_div_cancel₀ hpos.ne', h10] at h1
    simp at h1
    linarith
  have hdet : g 0 0 * g 1 1 = 1 := by
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    simpa [h01, h10] using this
  -- near the boundary plane the bound fixes every point
  have hbase : ∀ z : ℂ, g 0 0 * (ρ ⟨z, 1, one_pos⟩).base / g 1 1 = z := by
    intro z
    have hd : g 1 1 ≠ 0 := fun h0 => by simp [h0] at hdet
    by_contra hne
    set w := g 0 0 * (ρ ⟨z, 1, one_pos⟩).base / g 1 1 with hw
    set c := Complex.normSq (g 1 1) with hc
    have hc0 : 0 < c := Complex.normSq_pos.2 hd
    have hzw : 0 < Complex.normSq (z - w) := Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    obtain ⟨t, ht, hsmall⟩ : ∃ t : ℝ, 0 < t ∧
        2 * t * (t / c) * Real.cosh C < Complex.normSq (z - w) := by
      refine ⟨√(Complex.normSq (z - w) * c / (4 * Real.cosh C)), ?_, ?_⟩
      · have := Real.cosh_pos C; positivity
      · have hC0 := Real.cosh_pos C
        rw [show ∀ t : ℝ, 2 * t * (t / c) * Real.cosh C = t ^ 2 * (2 * Real.cosh C / c) from
          fun t => by ring, Real.sq_sqrt (by positivity)]
        field_simp
        linarith
    have hρb : (ρ ⟨z, t, ht⟩).base = (ρ ⟨z, 1, one_pos⟩).base ∧ (ρ ⟨z, t, ht⟩).height = t := by
      rcases hρ with hρ | hρ <;> simp [hρ, conjugation]
    have hb : (e ⟨z, t, ht⟩).base = w ∧ (e ⟨z, t, ht⟩).height = t / c := by
      rw [hg, smul_def]
      have hconj : (starRingEnd ℂ) (g 1 1) ≠ 0 := by simpa using hd
      refine ⟨?_, ?_⟩
      · simp only [poincareExtension, heightFactor, h01, h10, hρb]
        simp [← Complex.mul_conj, hw]
        field_simp
      · simp [poincareExtension, heightFactor, h10, hρb, hc]
    have h1 := hC ⟨z, t, ht⟩
    rw [cosh_dist, sq_dist_toEuclidean, hb.1, hb.2] at h1
    have hpos : 0 < 2 * t * (t / c) := by positivity
    have h2 : Complex.normSq (z - w) ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 +
        (t - t / c) ^ 2 := by
      simp [Complex.normSq_apply]
      nlinarith [sq_nonneg (t - t / c)]
    have h3 : ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 + (t - t / c) ^ 2) / (2 * t * (t / c))
        ≤ Real.cosh C := by linarith
    rw [div_le_iff₀ hpos] at h3
    linarith [mul_comm (Real.cosh C) (2 * t * (t / c))]
  have hρ1 : (ρ ⟨1, 1, one_pos⟩).base = 1 := by rcases hρ with hρ | hρ <;> simp [hρ, conjugation]
  have hd : g 1 1 ≠ 0 := fun h0 => by simp [h0] at hdet
  have h11 : g 1 1 = g 0 0 := by
    have := hbase 1
    rw [hρ1, mul_one, div_eq_one_iff_eq hd] at this
    exact this.symm
  have hid : ∀ p, ρ p = p := by
    refine hρ.resolve_right fun hconj => ?_
    have := hbase Complex.I
    rw [hconj] at this
    rw [h11] at this
    simp [conjugation] at this
    rw [neg_div, mul_div_cancel_left₀ _ (h11 ▸ hd)] at this
    exact Complex.I_ne_zero (by linear_combination (1 / 2 : ℂ) * this.symm)
  ext1 p
  show e p = p
  rw [hg, hid, smul_def]
  have hns : Complex.normSq (g 0 0) = 1 := by
    rw [h11] at hdet
    have := congrArg Complex.normSq hdet
    rw [map_mul, map_one] at this
    nlinarith [Complex.normSq_nonneg (g 0 0)]
  ext1
  · simp only [poincareExtension, heightFactor, h01, h10, h11]
    have hcj : g 0 0 * conj (g 0 0) = 1 := by rw [Complex.mul_conj, hns]; simp
    simp [hns]
    linear_combination p.base * hcj
  · simp [poincareExtension, heightFactor, h10, h11, hns]

end UpperHalfSpace3

namespace IsUniformizingGroup

variable {X : Type*} [TopologicalSpace X]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- In a compact hyperbolic manifold a homotopy from the identity to itself moves each point
along a null-homotopic loop. -/
theorem homotopic_refl_of_homotopy_id [CompactSpace X] (h : IsUniformizingGroup Γ X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X)) (x : X) :
    (H.evalAt x).Homotopic (Path.refl x) := by
  obtain ⟨q, hq, hs, horb⟩ := h.exists_isCoveringMap
  have hqΓ : ∀ (γ : Γ) p, q (γ • p) = q p := fun γ p => (horb _ _).2 ⟨γ, rfl⟩
  let Hq : C(I × UpperHalfSpace3, X) := ⟨fun tp => H (tp.1, q tp.2),
    (map_continuous H).comp (continuous_fst.prodMk (hq.continuous.comp continuous_snd))⟩
  have h0 : ∀ p, Hq (0, p) = q ((ContinuousMap.id UpperHalfSpace3) p) := fun p => H.apply_zero _
  set L := hq.liftHomotopy Hq (ContinuousMap.id _) h0 with hL
  have hLq : ∀ t p, q (L (t, p)) = H (t, q p) := fun t p =>
    congrFun (hq.liftHomotopy_lifts Hq (ContinuousMap.id _) h0) (t, p)
  have hL0 : ∀ p, L (0, p) = p := hq.liftHomotopy_zero Hq (ContinuousMap.id _) h0
  -- the lift commutes with the group
  have hequiv : ∀ (γ : Γ) t p, L (t, γ • p) = γ • L (t, p) := by
    intro γ t p
    refine congrFun (hq.eq_of_comp_eq (g₁ := fun s => L (s, γ • p))
      (g₂ := fun s => γ • L (s, p)) (by fun_prop) (by fun_prop) ?_ 0 ?_) t
    · funext s
      simp only [Function.comp_apply, hqΓ, hLq]
    · simp only [hL0]
  have hF : ∀ p, q (L (1, p)) = q p := fun p => (hLq 1 p).trans (H.apply_one _)
  obtain ⟨p₀, rfl⟩ := hs x
  obtain ⟨γ, hγ⟩ := (horb _ _).1 (hF p₀)
  have hFγ : ∀ p, L (1, p) = γ • p := fun p =>
    congrFun (hq.eq_of_comp_eq (g₁ := fun p => L (1, p)) (g₂ := fun p => γ • p) (by fun_prop)
      (by fun_prop) (funext fun p => (hF p).trans (hqΓ γ p).symm) p₀ hγ.symm) p
  -- its displacement is invariant, hence bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ p, dist p (L (1, p)) ≤ C := by
    have ho : ∀ n : ℕ, IsOpen (q '' {p | dist p (L (1, p)) < n}) := fun n =>
      hq.isLocalHomeomorph.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
    obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover _ ho (fun x _ => by
      obtain ⟨p, rfl⟩ := hs x
      obtain ⟨n, hn⟩ := exists_nat_gt (dist p (L (1, p)))
      exact mem_iUnion.2 ⟨n, p, hn, rfl⟩)
      (Monotone.directed_le fun m n hmn => image_mono fun p (hp : _ < (m : ℝ)) =>
        show _ < (n : ℝ) from hp.trans_le (by exact_mod_cast hmn))
    refine ⟨n, fun p => ?_⟩
    obtain ⟨p', hp', he⟩ := hn (mem_univ (q p))
    obtain ⟨δ, rfl⟩ := (horb _ _).1 he.symm
    rw [hequiv]
    exact ((δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3).dist_eq _ _).trans_le hp'.le
  have hone : (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) = 1 :=
    UpperHalfSpace3.eq_one_of_dist_le _ fun p => by
      have := hC p
      rwa [hFγ] at this
  have hloop : L (1, p₀) = p₀ := by
    rw [hFγ, show γ = 1 from Subtype.ext hone, one_smul]
  let β : Path p₀ p₀ := ⟨⟨fun t => L (t, p₀), by fun_prop⟩, hL0 p₀, hloop⟩
  have hmap : H.evalAt (q p₀) = β.map hq.continuous := by
    ext t
    exact (hLq t p₀).symm
  rw [hmap]
  exact (SimplyConnectedSpace.paths_homotopic β (Path.refl p₀)).map ⟨q, hq.continuous⟩

end IsUniformizingGroup

end Canon

end
