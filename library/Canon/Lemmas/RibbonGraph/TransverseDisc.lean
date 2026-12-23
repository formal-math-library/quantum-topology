/-
Every ribbon of a ribbon diagram is crossed once by a small flat disc.
-/
import Canon.RibbonGraph.Diagram
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.Tangle.Unfolding
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Small discs across a ribbon

* `RibbonGraphB.Diagram.exists_transverse_disc_at`: a small disc across a ribbon at any inner
  parameter.
* `RibbonGraphB.Diagram.exists_transverse_disc`: for every ribbon of a ribbon diagram and every
  open set containing the diagram there is a flat disc in that open set, centred at the point of
  parameter `1/2` of the ribbon, which meets the diagram in its centre only and whose two radii
  form a right-handed basis with the velocity of the ribbon taken in its direction.

The radii are a small multiple of the framing vector and of the cross product of the velocity
with the framing vector.  Near the centre the ribbon crosses the plane of the disc once, since
its velocity is transverse to the plane; the rest of the diagram is a compact set that does not
contain the centre.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The determinant with a combination of the first two vectors in the first place. -/
theorem det3_combination_left (a b c : ℝ × ℝ × ℝ) (x y : ℝ) :
    det3 (x • a + y • b) b c = x * det3 a b c := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant with a combination of the first two vectors in the second place. -/
theorem det3_combination_right (a b c : ℝ × ℝ × ℝ) (x y : ℝ) :
    det3 a (x • a + y • b) c = y * det3 a b c := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant of three vectors is the scalar product of the cross product of the first two
with the third. -/
theorem det3_eq_dotL_cross (a b c : ℝ × ℝ × ℝ) : det3 a b c = TangleB.dotL (TangleB.cross a b) c := by
  simp only [det3, TangleB.dotL_apply, TangleB.cross]
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **A ribbon is crossed once by a small flat disc at every inner parameter.**  For every
parameter `s₀` in `(0, 1)` of a ribbon of a ribbon diagram and every open set `U` containing
its point, there is a flat disc inside `U`, centred at the point, which meets the diagram in its
centre only, and whose radii form a right-handed basis with the velocity of the ribbon taken in
its direction. -/
theorem Diagram.exists_transverse_disc_at (D : Diagram A B) (ρ : Fin D.graph.ribbons) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hpU : D.strand ρ s₀ ∈ U) :
    ∃ u v : ℝ × ℝ × ℝ,
      (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → D.strand ρ s₀ + x • u + y • v ∈ D.support → x = 0 ∧ y = 0) ∧
      0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → D.strand ρ s₀ + x • u + y • v ∈ U := by
  have hγ : ContDiff ℝ ∞ (D.strand ρ) := D.strand_contDiff ρ
  have hs₀' : s₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₀
  have hind : LinearIndependent ℝ ![deriv (D.strand ρ) s₀, D.framing ρ s₀] :=
    D.framing_independent ρ s₀ hs₀'
  have hcpos := TangleB.dotL_cross_self_pos hind
  have ho2 : outward (D.graph.dir ρ) ^ 2 = 1 := by
    cases D.graph.dir ρ <;> simp [outward]
  -- the radii before scaling, and the determinant they form with the velocity
  obtain ⟨u₀, v₀, hκ⟩ : ∃ u₀ v₀ : ℝ × ℝ × ℝ,
      0 < det3 u₀ v₀ (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) := by
    refine ⟨D.framing ρ s₀, outward (D.graph.dir ρ) •
      TangleB.cross (deriv (D.strand ρ) s₀) (D.framing ρ s₀), ?_⟩
    have e : det3 (D.framing ρ s₀) (outward (D.graph.dir ρ) •
        TangleB.cross (deriv (D.strand ρ) s₀) (D.framing ρ s₀))
        (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) =
        outward (D.graph.dir ρ) ^ 2 *
          TangleB.dotL (TangleB.cross (deriv (D.strand ρ) s₀) (D.framing ρ s₀))
            (TangleB.cross (deriv (D.strand ρ) s₀) (D.framing ρ s₀)) := by
      simp only [det3, TangleB.dotL_apply, TangleB.cross, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [e, ho2, one_mul]
    exact hcpos
  set p := D.strand ρ s₀ with hp
  set κ := det3 u₀ v₀ (deriv (D.strand ρ) s₀) with hκdef
  have hκ' : 0 < outward (D.graph.dir ρ) * κ := by
    rw [det3_smul_right] at hκ
    exact hκ
  have hκ0 : κ ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hκ'
    exact lt_irrefl _ hκ'
  -- the height above the plane of the disc, as a function of the parameter
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ := TangleB.dotL (TangleB.cross u₀ v₀) with hL
  have hLdet : ∀ q, L q = det3 u₀ v₀ q := fun q => (det3_eq_dotL_cross u₀ v₀ q).symm
  set F : ℝ → ℝ := fun s => κ * L (D.strand ρ s - p) with hF
  have hFd : ∀ s, HasDerivAt F (κ * L (deriv (D.strand ρ) s)) s := by
    intro s
    have h1 : HasDerivAt (D.strand ρ) (deriv (D.strand ρ) s) s :=
      (hγ.differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun s => L (D.strand ρ s - p)) (L (deriv (D.strand ρ) s)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (h1.sub_const p)
    exact h2.const_mul κ
  have hcont : Continuous fun s => κ * L (deriv (D.strand ρ) s) :=
    continuous_const.mul (L.continuous.comp (hγ.continuous_deriv (by simp)))
  have hpos₀ : 0 < κ * L (deriv (D.strand ρ) s₀) := by
    rw [hLdet]
    exact mul_self_pos.2 hκ0
  obtain ⟨δ, hδ, hδpos⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (lt_mem_nhds hpos₀))
  have hmono : StrictMonoOn F (Ioo (s₀ - δ) (s₀ + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuous_iff_continuousAt.2 fun s => (hFd s).continuousAt).continuousOn fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hFd s).deriv]
    refine hδpos ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hF₀ : F s₀ = 0 := by
    simp only [hF, hp, sub_self, map_zero, mul_zero]
  have hmid : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  -- the rest of the diagram is a compact set that does not contain the centre
  set K : Set (ℝ × ℝ × ℝ) := D.strand ρ '' (Icc 0 1 \ Ioo (s₀ - δ) (s₀ + δ)) ∪
    ((⋃ r : {r : Fin D.graph.ribbons // r ≠ ρ}, D.strand r '' Icc 0 1) ∪
      ⋃ c, D.plaque c '' unitSquare) with hK
  have hKc : IsCompact K := by
    have h1 : IsCompact (D.strand ρ '' (Icc 0 1 \ Ioo (s₀ - δ) (s₀ + δ))) :=
      (isCompact_Icc.diff isOpen_Ioo).image hγ.continuous
    have h2 : IsCompact (⋃ r : {r : Fin D.graph.ribbons // r ≠ ρ}, D.strand r '' Icc 0 1) :=
      isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r.1).continuous
    have h3 : IsCompact (⋃ c, D.plaque c '' unitSquare) :=
      isCompact_iUnion fun c =>
        (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous
    exact h1.union (h2.union h3)
  have hpK : p ∉ K := by
    rintro (⟨s, ⟨hs, hsI⟩, hsp⟩ | h | h)
    · rcases (D.strand_injective ρ ρ s s₀ hs hs₀' hsp).2 with h1 | h1
      · exact hsI (h1 ▸ hmid)
      · have h2 : |s - s₀| < 1 :=
          abs_lt.2 ⟨by linarith [hs.1, hs₀.2], by linarith [hs.2, hs₀.1]⟩
        rw [h1.2] at h2
        exact lt_irrefl _ h2
    · obtain ⟨r, s, hs, hsp⟩ := mem_iUnion.1 h
      exact r.2 (D.strand_injective r ρ s s₀ hs hs₀' hsp).1
    · obtain ⟨c, q, hq, hqp⟩ := mem_iUnion.1 h
      obtain ⟨e, top, -, he, -⟩ := D.strand_plaque ρ c s₀ q hs₀' hq hqp.symm
      cases e <;> simp [level] at he <;> linarith [hs₀.1, hs₀.2]
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl p hpK
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 hU p hpU
  -- the radii, scaled
  set m := min ε₁ ε₂ with hm
  have hmpos : 0 < m := lt_min hε₁ hε₂
  set N := ‖u₀‖ + ‖v₀‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set t := m / (2 * N) with ht
  have htpos : 0 < t := by positivity
  have htN : t * (‖u₀‖ + ‖v₀‖) < m := by
    have h1 : t * (‖u₀‖ + ‖v₀‖) ≤ t * N := by
      refine mul_le_mul_of_nonneg_left ?_ htpos.le
      rw [hN]
      linarith
    have h2 : t * N = m / 2 := by
      rw [ht]
      field_simp
    linarith
  have hdist : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      dist (p + x • t • u₀ + y • t • v₀) p < m := by
    intro x y hxy
    have hx : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg y])
    have hy : |y| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x])
    have e : p + x • t • u₀ + y • t • v₀ - p = x • t • u₀ + y • t • v₀ := by abel
    rw [dist_eq_norm, e]
    calc ‖x • t • u₀ + y • t • v₀‖ ≤ ‖x • t • u₀‖ + ‖y • t • v₀‖ := norm_add_le _ _
      _ = |x| * (t * ‖u₀‖) + |y| * (t * ‖v₀‖) := by
        rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos htpos]
      _ ≤ 1 * (t * ‖u₀‖) + 1 * (t * ‖v₀‖) :=
        add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
          (mul_le_mul_of_nonneg_right hy (by positivity))
      _ = t * (‖u₀‖ + ‖v₀‖) := by ring
      _ < m := htN
  have hdet : 0 < det3 (t • u₀) (t • v₀)
      (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) := by
    have e : det3 (t • u₀) (t • v₀) (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) =
        t ^ 2 * det3 u₀ v₀ (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    positivity
  refine ⟨t • u₀, t • v₀, ?_, hdet, ?_⟩
  · intro x y hxy hmem
    have hq : p + x • t • u₀ + y • t • v₀ ∉ K :=
      hball₁ (mem_ball.2 (lt_of_lt_of_le (hdist x y hxy) (min_le_left _ _)))
    have hzero : x • t • u₀ + y • t • v₀ = 0 → x = 0 ∧ y = 0 := by
      intro h0
      have h1 := det3_combination_left (t • u₀) (t • v₀)
        (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) x y
      have h2 := det3_combination_right (t • u₀) (t • v₀)
        (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) x y
      rw [h0] at h1 h2
      have h3 : det3 0 (t • v₀) (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) = 0 :=
        det3_zero_left _ _
      have h4 : det3 (t • u₀) 0 (outward (D.graph.dir ρ) • deriv (D.strand ρ) s₀) = 0 := by
        simp [det3]
      rw [h3] at h1
      rw [h4] at h2
      exact ⟨(mul_eq_zero.1 h1.symm).resolve_right hdet.ne',
        (mul_eq_zero.1 h2.symm).resolve_right hdet.ne'⟩
    rcases hmem with h | h
    · obtain ⟨r, s, hs, hrs⟩ := mem_iUnion.1 h
      by_cases hr : r = ρ
      · subst hr
        by_cases hsI : s ∈ Ioo (s₀ - δ) (s₀ + δ)
        · have hFs : F s = 0 := by
            have e : D.strand r s - p = x • t • u₀ + y • t • v₀ := by
              rw [hrs]
              abel
            have e2 : x • t • u₀ + y • t • v₀ = (x * t) • u₀ + (y * t) • v₀ := by
              rw [smul_smul, smul_smul]
            simp only [hF]
            rw [e, e2, hLdet, det3_combination, mul_zero]
          have hs12 : s = s₀ := hmono.injOn hsI hmid (hFs.trans hF₀.symm)
          rw [hs12] at hrs
          refine hzero ?_
          have e3 : p + x • t • u₀ + y • t • v₀ = p + (x • t • u₀ + y • t • v₀) := by abel
          rw [e3] at hrs
          exact (add_eq_left.1 hrs.symm)
        · exact absurd (Or.inl ⟨s, ⟨hs, hsI⟩, hrs⟩) hq
      · have hmemK : p + x • t • u₀ + y • t • v₀ ∈ K :=
          Or.inr (Or.inl (mem_iUnion.2
            ⟨(⟨r, hr⟩ : {r : Fin D.graph.ribbons // r ≠ ρ}), s, hs, hrs⟩))
        exact absurd hmemK hq
    · exact absurd (Or.inr (Or.inr h)) hq
  · intro x y hxy
    exact hball₂ (mem_ball.2 (lt_of_lt_of_le (hdist x y hxy) (min_le_right _ _)))


/-- **Every ribbon is crossed once by a small flat disc.**  For every ribbon `ρ` of a ribbon
diagram and every open set `U` containing the diagram, there is a flat disc
`{p + x u + y v : x² + y² ≤ 1}` inside `U`, centred at the point of parameter `1/2` of the
ribbon, which meets the diagram in its centre only, and such that `u`, `v` and the velocity of
the ribbon taken in its direction form a right-handed basis. -/
theorem Diagram.exists_transverse_disc (D : Diagram A B) (ρ : Fin D.graph.ribbons)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hsub : D.support ⊆ U) :
    ∃ p u v : ℝ × ℝ × ℝ,
      (∃ s ∈ Ioo (0 : ℝ) 1, p = D.strand ρ s ∧
        (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ D.support → x = 0 ∧ y = 0) ∧
        0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s)) ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ U := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨u, v, h1, h2, h3⟩ := D.exists_transverse_disc_at ρ hs hU
    (hsub (Or.inl (mem_iUnion.2 ⟨ρ, 1 / 2, Ioo_subset_Icc_self hs, rfl⟩)))
  exact ⟨_, u, v, ⟨1 / 2, hs, rfl, h1, h2⟩, h3⟩

end RibbonGraphB
