/-
The class of the curves about a hyperbolic crossing of the torus brane.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.SkeinCount.CurveUnion
import Canon.Lemmas.SkeinCount.DiagonalClass
import Canon.Lemmas.SkeinCount.DiscClass
import Canon.Lemmas.SkeinCount.Hyperbolic.Family
import Canon.Lemmas.SkeinCount.StableArea

/-!
# The class of the curves about a hyperbolic crossing

The smoothings of a pair of discs have the class of the pair: each is homotopic to the diagonal disc
of the product of the two.

## Main results

* `SkeinsOnBranes.Hyperbolic.isCurveAt_curve`: the pairs and their smoothings are stable maps of one
  class.
-/

open Set Metric Filter Topology AlgebraicTopology
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Torus

variable {F : ℂ → Fin 3 → ℂ}

theorem mem_track {x : Fin 3 → ℂ} {s : ℝ} (hx : x ∈ chain) (h : (x 2).im = 0) :
    (x, s) ∈ track brane.map :=
  isAxial.range_eq.ge ⟨hx, h⟩

/-- The class of a disc of the torus brane. -/
theorem hasClass_disc (h : IsDisc F) (s : ℝ) : (disc h).HasClass brane s
    (JHolomorphic.discClass (track brane.map) fun z => (F (Complex.I * z), s)) := by
  have hb : MapsTo (fun p : Surface => (F (quarter p), s)) ((𝓡∂ 2).boundary Surface)
      (track brane.map) := fun p hp =>
    mem_track (h.mem_chain _ (norm_eq_one hp)).1 (h.mem_chain _ (norm_eq_one hp)).2
  refine ⟨Disc.fundamentalClass, hb,
    fun ψ h₀ hc hi hm hh => Disc.fundamentalClass_restrict ψ h₀ hc hi hm hh, ?_⟩
  refine (SkeinCount.map_discClass _ _ Disc.retract.continuous.continuousOn
    Disc.mapsTo_retract_sphere).trans (SkeinCount.discClass_congr ?_ ?_ fun z hz => ?_)
  · exact (((disc h).contMDiff_toFun.continuous.prodMk continuous_const).comp
      Disc.retract.continuous).continuousOn
  · exact hb.comp Disc.mapsTo_retract_sphere
  · show (F (Complex.I * val (Disc.retract z)), s) = _
    rw [Disc.val_retract, max_eq_left (mem_closedBall_zero_iff.1 hz), inv_one, one_smul]

/-- Homotopic discs of the torus brane have one class. -/
theorem discClass_eq {F : ℝ → ℂ → Fin 3 → ℂ} (s : ℝ)
    (hc : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc 0 1 ×ˢ closedBall 0 1))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ = 1 → F t z ∈ chain ∧ (F t z 2).im = 0) :
    JHolomorphic.discClass (track brane.map) (fun z => (F 0 z, s)) =
      JHolomorphic.discClass (track brane.map) fun z => (F 1 z, s) :=
  Disc.discClass_eq_of_homotopy (fun t z => (F t z, s)) (hc.prodMk continuousOn_const)
    (fun _ _ => rfl) (fun _ _ => rfl) fun t ht z hz =>
      mem_track (hF t ht z (mem_sphere_zero_iff_norm.1 hz)).1
        (hF t ht z (mem_sphere_zero_iff_norm.1 hz)).2

/-- The class of the discs along the first coordinate. -/
def firstClass (s : ℝ) : brane.RelativeClass :=
  JHolomorphic.discClass (track brane.map) fun z => (![z, 1, 0], s)

/-- The class of the discs along the second coordinate. -/
def secondClass (s : ℝ) : brane.RelativeClass :=
  JHolomorphic.discClass (track brane.map) fun z => (![1, z, 0], s)

theorem exists_exp {a : ℂ} (ha : ‖a‖ = 1) : ∃ x : ℝ, Complex.exp (x * Complex.I) = a :=
  ⟨a.arg, by simpa [ha] using Complex.norm_mul_exp_arg_mul_I a⟩

theorem discClass_first (s : ℝ) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (c : ℝ) :
    JHolomorphic.discClass (track brane.map) (fun z => (![a * z, b, (c : ℂ)], s)) =
      firstClass s := by
  obtain ⟨x, rfl⟩ := exists_exp ha
  obtain ⟨y, rfl⟩ := exists_exp hb
  have h := discClass_eq (F := fun t z => ![Complex.exp ((t * x : ℝ) * Complex.I) * z,
    Complex.exp ((t * y : ℝ) * Complex.I), ((t * c : ℝ) : ℂ)]) s ?_ fun t _ z hz => ?_
  · simp only [zero_mul, one_mul, Complex.ofReal_zero, Complex.exp_zero] at h
    exact h.symm
  · refine (continuous_pi fun k => ?_).continuousOn
    fin_cases k <;> simp <;> fun_prop
  · refine ⟨⟨?_, Complex.norm_exp_ofReal_mul_I _⟩, Complex.ofReal_im _⟩
    exact (norm_mul _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, hz, one_mul])

theorem discClass_second (s : ℝ) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (c : ℝ) :
    JHolomorphic.discClass (track brane.map) (fun z => (![b, a * z, (c : ℂ)], s)) =
      secondClass s := by
  obtain ⟨x, rfl⟩ := exists_exp ha
  obtain ⟨y, rfl⟩ := exists_exp hb
  have h := discClass_eq (F := fun t z => ![Complex.exp ((t * y : ℝ) * Complex.I),
    Complex.exp ((t * x : ℝ) * Complex.I) * z, ((t * c : ℝ) : ℂ)]) s ?_ fun t _ z hz => ?_
  · simp only [zero_mul, one_mul, Complex.ofReal_zero, Complex.exp_zero] at h
    exact h.symm
  · refine (continuous_pi fun k => ?_).continuousOn
    fin_cases k <;> simp <;> fun_prop
  · refine ⟨⟨Complex.norm_exp_ofReal_mul_I _, ?_⟩, Complex.ofReal_im _⟩
    exact (norm_mul _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, hz, one_mul])

end SkeinsOnBranes.Torus

namespace SkeinsOnBranes.Hyperbolic

open Torus

/-- The class of the curves. -/
def curveClass : brane.RelativeClass :=
  firstClass 0 + secondClass 0

theorem hasClass_branches (t : ℝ) : (branches t).HasClass brane 0 curveClass := by
  have h1 := hasClass_disc isDisc_first 0
  have h2 := hasClass_disc (isDisc_second t) 0
  rw [discClass_first 0 Complex.norm_I Complex.norm_I 0] at h1
  have e : (fun z : ℂ => (![-Complex.I, -(Complex.I * z), ((-t : ℝ) : ℂ)], (0 : ℝ))) =
      fun z => (![-Complex.I, -Complex.I * z, ((-t : ℝ) : ℂ)], 0) :=
    funext fun z => by rw [neg_mul]
  rw [e, discClass_second 0 (by simp) (by simp) (-t)] at h2
  exact h1.union h2

theorem fold_two (z : ℂ) : fold 2 z = z := by
  rw [fold, div_eq_iff]
  · push_cast
    ring
  · norm_num

theorem continuousOn_fold : ContinuousOn (fun p : ℝ × ℂ => fold p.1 p.2)
    (Ioi 0 ×ˢ closedBall 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  exact denom_ne_zero hp.1 (mem_closedBall_zero_iff.1 hp.2)

theorem hasClass_smoothing {r : ℝ} (hr : 0 < r) :
    (smoothing hr).HasClass brane 0 curveClass := by
  have h := hasClass_disc (isDisc_smoothing hr) 0
  have hI (z : ℂ) : ‖Complex.I * z‖ = ‖z‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * r + t * 2 := by
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hr
    · nlinarith [ht.2]
  have h1 := discClass_eq (F := fun t z => ![Complex.I * z,
    fold ((1 - t) * r + t * 2) (Complex.I * z), ((0 : ℝ) : ℂ)]) 0 ?_ fun t ht z hz => ?_
  · simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, fold_two] at h1
    rw [h1] at h
    have hP : Continuous fun p : ℂ × ℂ =>
        ((![Complex.I * p.1, Complex.I * p.2, ((0 : ℝ) : ℂ)] : Fin 3 → ℂ), (0 : ℝ)) := by
      refine Continuous.prodMk (continuous_pi fun k => ?_) continuous_const
      fin_cases k <;> simp <;> fun_prop
    obtain ⟨a, c, ha, hc, h2⟩ := JHolomorphic.exists_discClass_diagonal (L := track brane.map)
      hP.continuousOn fun p hp => mem_track ⟨(hI _).trans (mem_sphere_zero_iff_norm.1 hp.1),
        (hI _).trans (mem_sphere_zero_iff_norm.1 hp.2)⟩ (Complex.ofReal_im 0)
    have h3 := h2.trans (add_comm _ _)
    rw [discClass_first 0 Complex.norm_I ((hI c).trans hc) 0,
      discClass_second 0 Complex.norm_I ((hI a).trans ha) 0] at h3
    rw [h3] at h
    exact h
  · refine continuousOn_pi.2 fun k => ?_
    fin_cases k
    · exact (by fun_prop : Continuous fun p : ℝ × ℂ => Complex.I * p.2).continuousOn
    · exact continuousOn_fold.comp
        (f := fun p : ℝ × ℂ => ((1 - p.1) * r + p.1 * 2, Complex.I * p.2))
        (by fun_prop) fun p hp => ⟨hpos hp.1, by
          rw [mem_closedBall_zero_iff, hI]
          exact mem_closedBall_zero_iff.1 hp.2⟩
    · exact continuousOn_const
  · have hz' := (hI z).trans hz
    exact ⟨⟨hz', (norm_fold (hpos ht) hz'.le).1 hz'⟩, Complex.ofReal_im 0⟩

/-! ### Stability -/

/-- The density of the area of a disc is positive. -/
theorem density_disc_pos {F : ℂ → Fin 3 → ℂ} (h : IsDisc F) (p : Surface) :
    0 < Flat.symplectic.toFun ((disc h).toFun p)
      ![(disc h).partialDeriv p 1, (disc h).partialDeriv p 0] := by
  have h1 : (disc h).partialDeriv p 1 = _ := mfderiv_disc h p (EuclideanSpace.single 1 1)
  have h0 : (disc h).partialDeriv p 0 = _ := mfderiv_disc h p (EuclideanSpace.single 0 1)
  rw [Disc.planeEquiv_single_one, mul_one] at h1
  rw [Disc.planeEquiv_single_zero] at h0
  have h2 : (disc h).partialDeriv p 0 = Complex.I • (disc h).partialDeriv p 1 := by
    rw [h0, h1, smul_smul, mul_comm (Disc.scale _ _)]
  rw [h2]
  refine Flat.isTamed _ _ fun h3 => ?_
  have h4 := injective_mfderiv_disc h p (h3.trans (map_zero _).symm)
  exact one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h4)

/-- The density of the area of a pair of discs is positive. -/
theorem density_branches_pos (t : ℝ) (p : Surface ⊕ Surface) :
    0 < Flat.symplectic.toFun ((branches t).toFun p)
      ![(branches t).partialDeriv p 1, (branches t).partialDeriv p 0] := by
  have h := NodalMap.mfderiv_union (disc isDisc_first) (disc (isDisc_second t)) p
  rcases p with p | p
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ =>
      0 < Flat.symplectic.toFun ((branches t).toFun (Sum.inl p))
        ![L (EuclideanSpace.single 1 1), L (EuclideanSpace.single 0 1)]) h).mpr
          (density_disc_pos isDisc_first p)
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ =>
      0 < Flat.symplectic.toFun ((branches t).toFun (Sum.inr p))
        ![L (EuclideanSpace.single 1 1), L (EuclideanSpace.single 0 1)]) h).mpr
          (density_disc_pos (isDisc_second t) p)

theorem mapsTo_boundary_branches (t : ℝ) : MapsTo (branches t).toFun
    ((𝓡∂ 2).boundary (Surface ⊕ Surface)) (range (brane.map 0)) := by
  rintro p hp
  rw [ModelWithCorners.boundary_disjointUnion] at hp
  rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  exacts [isAxial.range_eq.ge (isDisc_first.mem_chain _ (norm_eq_one hp)),
    isAxial.range_eq.ge ((isDisc_second t).mem_chain _ (norm_eq_one hp))]

/-- The pairs of discs are stable maps of one class. -/
theorem isCurveAt_branches (t : ℝ) : (branches t).IsCurveAt brane.toBraneFamily curveClass 0 :=
  ⟨⟨{ branches t with
      mapsTo_boundary := mapsTo_boundary_branches t
      mapsTo_elliptic := fun _ hp => absurd hp (Finset.notMem_empty _)
      isStable := fun p h => absurd h (NodalMap.componentArea_pos (u := branches t)
        (fun q _ => (density_branches_pos t q).le)
        ⟨p, mem_connectedComponent, density_branches_pos t p⟩).ne' }, rfl⟩, hasClass_branches t⟩

/-- The pair of discs with a node is a stable map of this class. -/
theorem isCurveAt_nodal : nodal.IsCurveAt brane.toBraneFamily curveClass 0 :=
  ⟨⟨{ nodal with
      mapsTo_boundary := mapsTo_boundary_branches 0
      mapsTo_elliptic := fun p hp => by
        have h := Sym2.eq_iff.1 (Finset.mem_singleton.1 hp)
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [absurd (h1.symm.trans h2) Sum.inl_ne_inr, absurd (h2.symm.trans h1) Sum.inl_ne_inr]
      isStable := fun p h => absurd h (NodalMap.componentArea_pos (u := nodal)
        (fun q _ => (density_branches_pos 0 q).le)
        ⟨p, mem_connectedComponent, density_branches_pos 0 p⟩).ne' }, rfl⟩, hasClass_branches 0⟩

/-- The smoothings are stable maps of this class. -/
theorem isCurveAt_smoothing {r : ℝ} (hr : 0 < r) :
    (smoothing hr).IsCurveAt brane.toBraneFamily curveClass 0 :=
  ⟨⟨{ smoothing hr with
      mapsTo_boundary := fun _ hp =>
        isAxial.range_eq.ge ((isDisc_smoothing hr).mem_chain _ (norm_eq_one hp))
      mapsTo_elliptic := fun _ hp => absurd hp (Finset.notMem_empty _)
      isStable := fun p h => absurd h (NodalMap.componentArea_pos (u := smoothing hr)
        (fun q _ => (density_disc_pos (isDisc_smoothing hr) q).le)
        ⟨p, mem_connectedComponent, density_disc_pos (isDisc_smoothing hr) p⟩).ne' }, rfl⟩,
    hasClass_smoothing hr⟩

/-- **The pairs and their smoothings are stable maps of one class.** -/
theorem isCurveAt_curve (c : ℝ ⊕ Ici (0 : ℝ)) :
    (curve c).IsCurveAt brane.toBraneFamily curveClass 0 := by
  rcases c with t | g
  · exact isCurveAt_branches t
  · show (smoothed g).IsCurveAt brane.toBraneFamily curveClass 0
    unfold smoothed
    split_ifs
    exacts [isCurveAt_nodal, isCurveAt_smoothing _]

end SkeinsOnBranes.Hyperbolic
