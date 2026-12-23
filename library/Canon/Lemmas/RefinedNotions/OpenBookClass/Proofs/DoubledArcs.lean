/-
Families of circles on the surface of a tube with tunnels that are doubled arcs.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledArc

/-!
# Doubled families of arcs

Disjoint arcs on the boundary of a tube with tunnels that lead from the page over it back to the
page make disjoint circles with their mirror images.  The circles bound singular discs.

## Main results

* `RefinedNotions.OpenBookClass.exists_doubledFamily`: the circles.
-/

open Set Function Topology FloerAnalysis.Surgery FarFloer.LensSpace Manifold3
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d n : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M}

/-- **Doubled families.**  Disjoint arcs over the page with ends on it make disjoint circles with
their mirror images. -/
theorem exists_doubledFamily (h : IsPageTunnels θ H T G) {γ : Fin n → ℝ → M}
    (hγ : ∀ j, ContinuousOn (γ j) (Icc (-1) 1))
    (hinj : ∀ i j, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, γ i x = γ j y → i = j ∧ x = y)
    (hfr : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, γ j x ∈ frontier (tunnelBody T (pageTunnel H G)))
    (hpos : ∀ j, ∀ x ∈ Ioo (-1 : ℝ) 1, pageAngle θ (γ j x) ∈ Ioo 0 π)
    (hend : ∀ j x, |x| = 1 → pageAngle θ (γ j x) = 0) :
    ∃ e : Fin n → Circle → M, (∀ j, IsEmbedding (e j)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ j z, e j z ∈ frontier (tunnelBody T (pageTunnel H G))) ∧
      (∀ j, Bridge.BoundsSingularDisc (tunnelBody T (pageTunnel H G)) (range (e j))) ∧
      ∀ j x, x ∈ range (e j) ↔
        x ∈ γ j '' Icc (-1) 1 ∨ x ∈ (fun y => mirror θ H (γ j y)) '' Icc (-1) 1 := by
  have key := fun j => exists_doubledArc h (hγ j) (fun x hx y hy e => (hinj j j x hx y hy e).2)
    (hfr j) (hpos j) (hend j (-1) (by simp)) (hend j 1 (by simp))
  choose e he hef hup hlow hdisc using key
  have hre : ∀ z : Circle, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z))
  have hmem : ∀ j x, x ∈ range (e j) ↔
      x ∈ γ j '' Icc (-1) 1 ∨ x ∈ (fun y => mirror θ H (γ j y)) '' Icc (-1) 1 := fun j x => by
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact (le_total 0 (z : ℂ).im).imp (fun hz => ⟨_, hre z, (hup j z hz).symm⟩)
        fun hz => ⟨_, hre z, (hlow j z hz).symm⟩
    · have h1 : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ Real.sin (Real.arccos y) ∧
          Real.cos (Real.arccos y) = y := fun y hy =>
        ⟨Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
          Real.cos_arccos hy.1 hy.2⟩
      rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨Circle.exp (Real.arccos y), ?_⟩
        rw [hup j _ (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]; exact (h1 y hy).1),
          Circle.coe_exp, Complex.exp_ofReal_mul_I_re, (h1 y hy).2]
      · refine ⟨Circle.exp (-Real.arccos y), ?_⟩
        rw [hlow j _ (by
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
          exact neg_nonpos.2 (h1 y hy).1), Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Real.cos_neg, (h1 y hy).2]
  have hoff : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, γ j x ∉ ⋃ i, range (K i) := fun j x hx hm => by
    have h1 := hfr j x hx
    rw [← tunnelExterior_inter_tunnelBody h.isTunnelCharts] at h1
    exact tunnelExterior_subset_complement h1.1 hm
  have hang : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, pageAngle θ (γ j x) ∈ Ico 0 π := fun j x hx => by
    rcases (abs_le.2 hx).lt_or_eq with h1 | h1
    · exact Ioo_subset_Ico_self (hpos j _ (abs_lt.1 h1))
    · rw [hend j x h1]
      exact ⟨le_rfl, Real.pi_pos⟩
  have hmir := fun j x hx => pageAngle_mirror h (hoff j x hx) (hang j x hx).2.ne
  have hflat : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, pageAngle θ (γ j x) = 0 → mirror θ H (γ j x) = γ j x :=
    fun j x _ h0 => by
      rw [mirror, h0, mul_zero]
      exact h.isPageTurn.2.1 _
  refine ⟨e, he, fun i j hij => disjoint_left.2 fun x hi hj => hij ?_, hef, hdisc, hmem⟩
  have hmix : ∀ i j, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ y' ∈ Icc (-1 : ℝ) 1,
      γ i y = mirror θ H (γ j y') → i = j := fun i j y hy y' hy' e => by
    have h1 := (hmir j y' hy').1
    rw [← e] at h1
    have h2 : pageAngle θ (γ j y') = 0 := by linarith [(hang i y hy).1, (hang j y' hy').1]
    rw [hflat j y' hy' h2] at e
    exact (hinj i j y hy y' hy' e).1
  rcases (hmem i x).1 hi with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    rcases (hmem j _).1 hj with ⟨y', hy', e'⟩ | ⟨y', hy', e'⟩
  · exact (hinj i j y hy y' hy' e'.symm).1
  · exact hmix i j y hy y' hy' e'.symm
  · exact (hmix j i y' hy' y hy e').symm
  · refine (hinj i j y hy y' hy' ?_).1
    rw [← (hmir i y hy).2, ← show mirror θ H (γ j y') = mirror θ H (γ i y) from e',
      (hmir j y' hy').2]

end RefinedNotions.OpenBookClass

end
