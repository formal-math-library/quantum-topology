/-
Two parallel circles in the 3-sphere, as a drawing.
-/
import Canon.Lemmas.RibbonGraph.RoundGraph

/-!
# Two unlinked circles of the same colour

The diagram of two horizontal circles of radius `1/4` around the axis of the cube, at the
heights `1/2` and `3/4`, with the same colour and direction, drawn in the 3-sphere by
`RibbonGraphB.roundChart`.

* `RibbonGraphB.Diagram.roundPair`, `RibbonGraphB.roundPairDrawing`: the diagram and the drawing.
* `RibbonGraphB.eq_zero_of_disc_mem_roundPair`: the vertical disc of radius `1/8` across the
  lower circle meets the two circles in its centre only.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph of two annuli of the direction `d`. -/
def twoAnnuliGraph (d : Bool) : RibbonGraphB where
  ribbons := 2
  coupons := 0
  dir _ := d
  annular _ := true
  legs c _ := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

/-- The core of the circle `r`: the round circle of the cube, lifted by `r / 4`. -/
def pairStrand (r : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  roundStrand s + (0, 0, ((r : ℕ) : ℝ) / 4)

theorem pairStrand_zero : pairStrand 0 = roundStrand := by
  funext s
  simp [pairStrand]

theorem deriv_pairStrand (r : Fin 2) (s : ℝ) : deriv (pairStrand r) s = deriv roundStrand s :=
  deriv_add_const (f := roundStrand) _

namespace Diagram

/-- The diagram of two round annuli at the heights `1/2` and `3/4`, both coloured by `X` and
directed as `d` says. -/
def roundPair (X : C) (d : Bool) : Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := twoAnnuliGraph d
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := pairStrand
  framing := fun _ _ => (0, 0, 1)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top <;> simp [Boundary.empty] at ha
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_roundStrand.add contDiff_const
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro r s hs
    rw [show deriv (pairStrand r) s = _ from deriv_pairStrand r s]
    exact (roundAnnulus X d).framing_independent (0 : Fin 1) s hs
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ _ =>
    ⟨fun s => by simp only [pairStrand, periodic_roundStrand s], fun _ => rfl⟩
  strand_injective := by
    intro r r' s s' hs hs' h
    have h3 : (1 / 2 : ℝ) + ((r : ℕ) : ℝ) / 4 = 1 / 2 + ((r' : ℕ) : ℝ) / 4 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    have hr : r = r' := by
      refine Fin.ext ?_
      have : ((r : ℕ) : ℝ) = ((r' : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    subst hr
    exact ⟨rfl, ((roundAnnulus X d).strand_injective (0 : Fin 1) (0 : Fin 1) s s' hs hs'
      (add_right_cancel h)).2⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s _ _
    have h := roundStrand_mem_openCube s
    have hr : ((r : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
    have hr0 : (0 : ℝ) ≤ ((r : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [openCube, openSquare, pairStrand, roundStrand, mem_ofPred_eq, mem_prod, mem_Ioo,
      Prod.mk_add_mk, add_zero] at h ⊢
    exact ⟨h.1, by linarith, by linarith⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ hb
    exact absurd hb.1 (by simp [twoAnnuliGraph])

end Diagram

/-- The two circles drawn in the 3-sphere by `RibbonGraphB.roundChart`. -/
def roundPairDrawing (X : C) (d : Bool) : InManifold.Drawing C (Manifold.sphereOrientation 3) :=
  InManifold.Drawing.mk (Diagram.roundPair X d) univ roundChart isOpen_univ (subset_univ _)
    contMDiff_roundChart.contMDiffOn injective_roundChart.injOn fun p _ => preserves_roundChart p

/-- The vertical disc of radius `1/8` centred at the point `(1/4, 1/2, 1/2)` meets the two
circles in its centre only. -/
theorem eq_zero_of_disc_mem_roundPair (X : C) (d σ : Bool) {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (h : ((1 / 4, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) +
      y • (0, 0, outward σ * (1 / 8)) ∈ (Diagram.roundPair X d).support) : x = 0 ∧ y = 0 := by
  have ho : outward σ = 1 ∨ outward σ = -1 := by cases σ <;> simp [outward]
  rcases h with h | h
  · obtain ⟨r, s, hs, hrs⟩ := mem_iUnion.1 h
    have hy : -1 ≤ y ∧ y ≤ 1 :=
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg x]))
    have h3 : (1 / 2 : ℝ) + (((show Fin 2 from r) : ℕ) : ℝ) / 4 =
        (((1 / 4, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) +
          y • (0, 0, outward σ * (1 / 8))).2.2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hrs
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero] at h3
    have hr : (show Fin 2 from r) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ (show Fin 2 from r).isLt)
        with h0 | h1
      · exact Fin.ext h0
      · exfalso
        rw [h1] at h3
        rcases ho with ho | ho <;> rw [ho] at h3 <;> push_cast at h3 <;> linarith
    subst hr
    refine roundDisc_inter (c := outward σ * (1 / 8)) ?_ hxy ⟨s, ?_⟩
    · rcases ho with ho | ho <;> rw [ho] <;> norm_num
    · rw [← hrs]
      exact (congrFun pairStrand_zero s).symm
  · obtain ⟨c, -⟩ := mem_iUnion.1 h
    exact c.elim0

end RibbonGraphB
