import Canon.Lemmas.Skein.MarkedAnnulus
import Canon.Lemmas.RiemannSurface.CayleyDisc

/-!
# The complement of a round circle in the disc

For `0 < r < 1` the circle of radius `r` about the centre of the closed unit disc splits the disc
into two connected pieces, whose closures are a closed disc and an annulus. An annulus is not
homeomorphic to a disc.
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace DiscCircleComplement

open Canon.Models.CayleyDisc

/-- The closed disc is second countable. -/
instance : SecondCountableTopology Surface :=
  inferInstanceAs (SecondCountableTopology (Metric.closedBall (0 : ℂ) 1))

/-- The point of the disc given by a complex number of norm at most one. -/
def mk (z : ℂ) (hz : ‖z‖ ≤ 1) : Surface := ⟨z, mem_closedBall_zero_iff.2 hz⟩

@[simp] theorem val_mk (z : ℂ) (hz : ‖z‖ ≤ 1) : val (mk z hz) = z := rfl

/-- The inclusion of the disc into the plane is an embedding. -/
theorem isEmbedding_val : Topology.IsEmbedding val := Topology.IsEmbedding.subtypeVal

/-- The circle of radius `r` about the centre of the closed unit disc. -/
def circ (r : ℝ) : Set Surface := {x | ‖val x‖ = r}

/-- The open disc inside the circle of radius `r`. -/
def inner (r : ℝ) : Set Surface := {x | ‖val x‖ < r}

/-- The part of the disc outside the circle of radius `r`. -/
def outer (r : ℝ) : Set Surface := {x | r < ‖val x‖}

/-- The point at height `t` on a fixed radius of the disc, for `|t| ≤ 1`. -/
def ptAt (t : ℝ) (ht : |t| ≤ 1) : Surface :=
  mk t (by rwa [Complex.norm_real, Real.norm_eq_abs])

theorem norm_ptAt {t : ℝ} (ht : |t| ≤ 1) (h0 : 0 ≤ t) : ‖val (ptAt t ht)‖ = t := by
  rw [ptAt, val_mk, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]

/-- The points at the heights `0`, `1/4`, `1/2`, `3/4` and `1` on a radius of the disc. -/
def quarter (k : Fin 5) : Surface :=
  ptAt ((k : ℕ) / 4) (by fin_cases k <;> norm_num [abs_of_nonneg])

theorem norm_quarter (k : Fin 5) : ‖val (quarter k)‖ = (k : ℕ) / 4 :=
  norm_ptAt _ (by positivity)

variable {r : ℝ}

theorem continuous_norm_val : Continuous fun x : Surface => ‖val x‖ :=
  continuous_val.norm

/-- The circle of radius `r` is homeomorphic to the circle. -/
theorem nonempty_homeomorph_circ (h0 : 0 < r) (h1 : r ≤ 1) : Nonempty (circ r ≃ₜ Circle) := by
  have hn : ∀ z : Circle, ‖(r : ℂ) * z‖ = r := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, Circle.norm_coe, mul_one]
  let f : Circle → circ r := fun z => ⟨mk ((r : ℂ) * z) ((hn z).le.trans h1), hn z⟩
  have hc : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have hinj : Function.Injective f := fun z w h => by
    have := congrArg (fun p : circ r => val p.1) h
    simp only [f, val_mk] at this
    exact Circle.coe_injective (mul_left_cancel₀ hr this)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    have hw : ‖(r : ℂ)⁻¹ * val x‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,
        show ‖val x‖ = r from hx, inv_mul_cancel₀ h0.ne']
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hw⟩, Subtype.ext (val_injective ?_)⟩
    show (r : ℂ) * ((r : ℂ)⁻¹ * val x) = val x
    rw [mul_inv_cancel_left₀ hr]
  exact ⟨(hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm⟩

/-- The map `(z, t) ↦ t z` from the circle times the interval `[0, 1]` to the disc. -/
def polar (p : Circle × I) : Surface :=
  mk ((p.2 : ℝ) * (p.1 : ℂ)) (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
      abs_of_nonneg p.2.2.1]
    exact p.2.2.2)

theorem continuous_polar : Continuous polar := by
  refine Continuous.subtype_mk ?_ _
  show Continuous fun p : Circle × I => ((p.2 : ℝ) : ℂ) * (p.1 : ℂ)
  fun_prop

theorem norm_polar (p : Circle × I) : ‖val (polar p)‖ = (p.2 : ℝ) := by
  rw [polar, val_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
    abs_of_nonneg p.2.2.1]

theorem polar_surjective (x : Surface) : ∃ p, polar p = x :=
  ⟨(Circle.exp (val x).arg, ⟨‖val x‖, norm_nonneg _, norm_val_le x⟩), val_injective (by
    show (‖val x‖ : ℂ) * (Circle.exp (val x).arg : ℂ) = val x
    rw [Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I _)⟩

theorem polar_injective {p q : Circle × I} (hp : (p.2 : ℝ) ≠ 0) (h : polar p = polar q) :
    p = q := by
  have e2 : p.2 = q.2 := Subtype.ext (by rw [← norm_polar p, ← norm_polar q, h])
  refine Prod.ext (Circle.coe_injective ?_) e2
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp) ?_
  have h' := congrArg val h
  rw [polar, polar, val_mk, val_mk, ← e2] at h'
  exact h'

/-- The open disc inside the circle is connected. -/
theorem isPreconnected_inner (h1 : r ≤ 1) : IsPreconnected (inner r) := by
  have him : val '' inner r = Metric.ball 0 r := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 hx
    · intro hv
      have hv' : ‖v‖ < r := mem_ball_zero_iff.1 hv
      exact ⟨mk v (hv'.le.trans h1), hv', rfl⟩
  rw [← isEmbedding_val.isInducing.isPreconnected_image, him]
  exact (convex_ball _ _).isPreconnected

/-- The outer part is the image of `S¹ × (r, 1]`. -/
theorem image_polar_Ioc : polar '' (univ ×ˢ {t : I | r < t}) = outer r := by
  ext x
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    show r < ‖val (polar p)‖
    rw [norm_polar]
    exact hp
  · intro hx
    obtain ⟨p, rfl⟩ := polar_surjective x
    refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
    show r < (p.2 : ℝ)
    rw [← norm_polar p]
    exact hx

/-- The part of the disc outside the circle is connected. -/
theorem isPreconnected_outer : IsPreconnected (outer r) := by
  rw [← image_polar_Ioc]
  have hI : IsPreconnected {t : I | r < t} := by
    refine Set.OrdConnected.isPreconnected ⟨fun a ha b _ c hc => ?_⟩
    exact lt_of_lt_of_le (show r < a from ha) (show (a : ℝ) ≤ c from hc.1)
  exact (isPreconnected_univ.prod hI).image _ continuous_polar.continuousOn

theorem compl_circ : (circ r)ᶜ = inner r ∪ outer r := by
  ext x
  exact ne_iff_lt_or_gt

theorem disjoint_inner_outer : Disjoint (inner r) (outer r) :=
  Set.disjoint_left.2 fun x (h : ‖val x‖ < r) (h' : r < ‖val x‖) => lt_asymm h h'

theorem isOpen_inner : IsOpen (inner r) := isOpen_lt continuous_norm_val continuous_const

theorem isOpen_outer : IsOpen (outer r) := isOpen_lt continuous_const continuous_norm_val

/-- The component of a point inside the circle is the open disc. -/
theorem connectedComponentIn_inner (h1 : r ≤ 1) {x : Surface} (hx : x ∈ inner r) :
    connectedComponentIn (circ r)ᶜ x = inner r := by
  refine subset_antisymm ?_ ((isPreconnected_inner h1).subset_connectedComponentIn hx
    (compl_circ ▸ subset_union_left))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_inner isOpen_outer
    disjoint_inner_outer ((connectedComponentIn_subset _ _).trans compl_circ.subset)
    ⟨x, mem_connectedComponentIn (compl_circ ▸ Or.inl hx), hx⟩

/-- The component of a point outside the circle is the outer part. -/
theorem connectedComponentIn_outer {x : Surface} (hx : x ∈ outer r) :
    connectedComponentIn (circ r)ᶜ x = outer r := by
  refine subset_antisymm ?_ (isPreconnected_outer.subset_connectedComponentIn hx
    (compl_circ ▸ subset_union_right))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_outer isOpen_inner
    disjoint_inner_outer.symm
    ((connectedComponentIn_subset _ _).trans (compl_circ.trans (union_comm _ _)).subset)
    ⟨x, mem_connectedComponentIn (compl_circ ▸ Or.inr hx), hx⟩

/-- The complement of the circle has exactly two components. -/
theorem card_connectedComponents (h0 : 0 < r) (h1 : r < 1) :
    Nat.card (ConnectedComponents ↥((circ r)ᶜ : Set Surface)) = 2 := by
  let a : ↥((circ r)ᶜ : Set Surface) := ⟨ptAt 0 (by simp), fun h => h0.ne
    ((norm_ptAt _ le_rfl).symm.trans h)⟩
  let b : ↥((circ r)ᶜ : Set Surface) := ⟨ptAt 1 (by simp), fun h => h1.ne'
    ((norm_ptAt _ zero_le_one).symm.trans h)⟩
  have ha : a.1 ∈ inner r := by
    show ‖val (ptAt 0 (by simp))‖ < r
    rw [norm_ptAt _ le_rfl]
    exact h0
  have hb : b.1 ∈ outer r := by
    show r < ‖val (ptAt 1 (by simp))‖
    rw [norm_ptAt _ zero_le_one]
    exact h1
  have key : ∀ x y : ↥((circ r)ᶜ : Set Surface),
      ConnectedComponents.mk x = ConnectedComponents.mk y ↔
        connectedComponentIn (circ r)ᶜ x = connectedComponentIn (circ r)ᶜ y := by
    intro x y
    rw [ConnectedComponents.coe_eq_coe, connectedComponentIn_eq_image x.2,
      connectedComponentIn_eq_image y.2]
    exact (Set.image_injective.2 Subtype.val_injective).eq_iff.symm
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk a, ConnectedComponents.mk b, fun h => ?_, ?_⟩
  · have := (key a b).1 h
    rw [connectedComponentIn_inner h1.le ha, connectedComponentIn_outer hb] at this
    exact Set.disjoint_left.1 disjoint_inner_outer ha (this ▸ ha)
  · ext c
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
    rcases (compl_circ.subset z.2 : z.1 ∈ inner r ∪ outer r) with hz | hz
    · exact Or.inl ((key z a).2 (by
        rw [connectedComponentIn_inner h1.le hz, connectedComponentIn_inner h1.le ha]))
    · exact Or.inr ((key z b).2 (by
        rw [connectedComponentIn_outer hz, connectedComponentIn_outer hb]))

/-- The closure of the open disc is the closed disc. -/
theorem closure_inner (h0 : 0 < r) (h1 : r ≤ 1) : closure (inner r) = {x | ‖val x‖ ≤ r} := by
  have him : val '' inner r = Metric.ball 0 r := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 hx
    · intro hv
      have hv' : ‖v‖ < r := mem_ball_zero_iff.1 hv
      exact ⟨mk v (hv'.le.trans h1), hv', rfl⟩
  rw [isEmbedding_val.isInducing.closure_eq_preimage_closure_image, him, closure_ball _ h0.ne']
  ext x
  exact mem_closedBall_zero_iff

/-- The closure of the outer part is the closed annulus. -/
theorem closure_outer (h0 : 0 ≤ r) (h1 : r < 1) : closure (outer r) = {x | r ≤ ‖val x‖} := by
  refine subset_antisymm (closure_minimal (fun x (hx : r < ‖val x‖) => show r ≤ ‖val x‖ from hx.le)
    (isClosed_le continuous_const continuous_norm_val)) fun x (hx : r ≤ ‖val x‖) => ?_
  obtain ⟨p, rfl⟩ := polar_surjective x
  rw [norm_polar] at hx
  rw [← image_polar_Ioc]
  refine image_closure_subset_closure_image continuous_polar ⟨p, ?_, rfl⟩
  rw [closure_prod_eq, closure_univ]
  refine ⟨mem_univ _, ?_⟩
  obtain ⟨r', hr'⟩ : ∃ r' : I, (r' : ℝ) = r := ⟨⟨r, h0, h1.le⟩, rfl⟩
  have hlt : r' < 1 := Subtype.coe_lt_coe.1 (by rw [hr']; exact h1)
  have : ({t : I | r < t} : Set I) = Ioi r' := by
    ext t
    show r < (t : ℝ) ↔ r' < t
    rw [← Subtype.coe_lt_coe, hr']
  rw [this, closure_Ioi' (⟨(1 : I), hlt⟩ : (Ioi r').Nonempty), mem_Ici, ← Subtype.coe_le_coe, hr']
  exact hx

/-- The closure of the open disc is a closed disc. -/
theorem nonempty_homeomorph_closure_inner (h0 : 0 < r) (h1 : r ≤ 1) :
    Nonempty (closure (inner r) ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  rw [closure_inner h0 h1]
  have hn : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(r : ℂ) * w‖ ≤ r := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    exact mul_le_of_le_one_right h0.le (mem_closedBall_zero_iff.1 w.2)
  let f : Metric.closedBall (0 : ℂ) 1 → {x : Surface | ‖val x‖ ≤ r} := fun w =>
    ⟨mk ((r : ℂ) * w) ((hn w).trans h1), hn w⟩
  have hc : Continuous f := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have hinj : Function.Injective f := fun z w h => by
    have := congrArg (fun p : {x : Surface | ‖val x‖ ≤ r} => val p.1) h
    simp only [f, val_mk] at this
    exact Subtype.ext (mul_left_cancel₀ hr this)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    refine ⟨⟨(r : ℂ)⁻¹ * val x, ?_⟩, Subtype.ext (val_injective ?_)⟩
    · rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos h0]
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.2 h0.le)).trans
        (inv_mul_cancel₀ h0.ne').le
    · show (r : ℂ) * ((r : ℂ)⁻¹ * val x) = val x
      rw [mul_inv_cancel_left₀ hr]
  exact ⟨(hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm⟩

/-- The closure of the outer part is an annulus. -/
theorem nonempty_homeomorph_closure_outer (h0 : 0 < r) (h1 : r < 1) :
    Nonempty (closure (outer r) ≃ₜ Circle × I) := by
  rw [closure_outer h0.le h1]
  have hs : ∀ t : I, r ≤ r + (1 - r) * t ∧ r + (1 - r) * (t : ℝ) ≤ 1 := fun t =>
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h1.le) t.2.1),
      by nlinarith [t.2.2, sub_nonneg.2 h1.le]⟩
  let s : I → I := fun t => ⟨r + (1 - r) * t, h0.le.trans (hs t).1, (hs t).2⟩
  let f : Circle × I → {x : Surface | r ≤ ‖val x‖} := fun p =>
    ⟨polar (p.1, s p.2), by
      show r ≤ ‖val (polar (p.1, s p.2))‖
      rw [norm_polar]
      exact (hs p.2).1⟩
  have hc : Continuous f := by
    refine Continuous.subtype_mk (continuous_polar.comp (continuous_fst.prodMk ?_)) _
    exact Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective f := fun p q h => by
    have e := polar_injective (p := (p.1, s p.2)) (h0.trans_le (hs p.2).1).ne'
      (congrArg Subtype.val h)
    refine Prod.ext (congrArg Prod.fst e :) (Subtype.ext ?_)
    have e2 := congrArg (fun z : Circle × I => (z.2 : ℝ)) e
    simp only [s] at e2
    exact mul_left_cancel₀ (sub_ne_zero.2 h1.ne') (add_left_cancel e2)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨z, t⟩, rfl⟩ := polar_surjective x
    have ht : r ≤ (t : ℝ) := by
      have : r ≤ ‖val (polar (z, t))‖ := hx
      rwa [norm_polar] at this
    have h1' : 0 < 1 - r := sub_pos.2 h1
    refine ⟨(z, ⟨((t : ℝ) - r) / (1 - r), div_nonneg (sub_nonneg.2 ht) h1'.le,
      (div_le_one h1').2 (by linarith [t.2.2])⟩), Subtype.ext ?_⟩
    have e : s ⟨((t : ℝ) - r) / (1 - r), div_nonneg (sub_nonneg.2 ht) h1'.le,
        (div_le_one h1').2 (by linarith [t.2.2])⟩ = t := by
      refine Subtype.ext ?_
      simp only [s]
      rw [mul_div_cancel₀ _ h1'.ne', add_sub_cancel]
    simp only [f, e]
  exact ⟨(hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm⟩

/-- An annulus is not homeomorphic to a disc: the projection to the circle would lift to the
line along the disc, and the lift would be injective on a circle of the annulus. -/
theorem not_nonempty_disc_homeomorph_annulus :
    ¬ Nonempty (Metric.closedBall (0 : ℂ) 1 ≃ₜ Circle × I) := by
  rintro ⟨h⟩
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    Convex.locallyPathConnectedSpace ℂ (convex_closedBall 0 1)
  let q : C(Metric.closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun w => (h w).1, continuous_fst.comp h.continuous⟩
  let a₀ : Metric.closedBall (0 : ℂ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts q a₀
    ((q a₀ : ℂ).arg) (Circle.exp_arg _)
  refine MarkedAnnulus.not_injective_of_continuous_circle (G := fun z => G (h.symm (z, 0)))
    (G.continuous.comp (h.symm.continuous.comp (by fun_prop))) fun z w hzw => ?_
  have hz := congrFun hG (h.symm (z, 0))
  have hw := congrFun hG (h.symm (w, 0))
  simp only [Function.comp_apply] at hz hw
  have e : G (h.symm (z, 0)) = G (h.symm (w, 0)) := hzw
  rw [e, hw] at hz
  simpa [q] using hz.symm

/-- The closure of the outer part is not a disc. -/
theorem not_homeomorph_closure_outer (h0 : 0 < r) (h1 : r < 1) :
    ¬ Nonempty (closure (outer r) ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  rintro ⟨h⟩
  obtain ⟨g⟩ := nonempty_homeomorph_closure_outer h0 h1
  exact not_nonempty_disc_homeomorph_annulus ⟨h.symm.trans g⟩

end DiscCircleComplement

end
