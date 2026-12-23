/-
The cone over a space, as the quotient of the cylinder that collapses one end.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.UnitInterval

/-!
# The cone over a space as a quotient of the cylinder

The cone over a space `X` is the quotient of `X × [0, 1]` that collapses `X × {0}` to one point,
the vertex.  This file works with the quotient type itself,
`Quot fun a b : X × unitInterval => a.2 = 0 ∧ b.2 = 0`, and imports nothing but Mathlib.

* `ConeQuotient.height`: the height `t` of the class of `(x, t)`; the vertex is the only point of
  height `0` (`ConeQuotient.height_eq_zero_iff`).
* `ConeQuotient.mk_eq_mk_iff`: the classes of two points of the cylinder agree exactly when the
  points are equal or both lie on the collapsed end.
* `ConeQuotient.preconnectedSpace`, `ConeQuotient.isPreconnected_height_ne_zero`: a cone is
  preconnected, and the complement of the vertex in the cone over a preconnected space is
  preconnected.
* `ConeQuotient.puncturedHomeo`: the complement of the vertex is the product of `X` with the
  half-open interval, which is contractible (`ConeQuotient.contractibleSpace_ne_zero`).
* `ConeQuotient.exists_height_lt_subset`: over a compact space the points of small height form a
  basis of neighbourhoods of the vertex.
* `ConeQuotient.radialHomeo`: for compact `X` and continuous injective unit directions
  `j : X → E` in a normed space, `(x, t) ↦ p + (r t) • j x` is a homeomorphism of the cone onto
  its image; `ConeQuotient.ballHomeo` is the case of the unit sphere, whose image is the closed
  ball of radius `r` around `p`, and `ConeQuotient.segmentHomeo` the case of one direction of the
  line, whose image is the segment `[p, p + r]`.
-/

namespace ConeQuotient

open Set Metric Topology unitInterval

section Height

variable {X : Type*} [TopologicalSpace X]

/-- The height of a point of the cone over `X`: the class of `(x, t)` has height `t`. -/
def height : (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) → ℝ :=
  Quot.lift (fun a => (a.2 : ℝ)) fun a b h => by rw [h.1, h.2]

omit [TopologicalSpace X] in
/-- The height of the class of a point of the cylinder is its second coordinate. -/
theorem height_mk (a : X × I) :
    height (Quot.mk (fun a b : X × I => a.2 = 0 ∧ b.2 = 0) a) = a.2 :=
  rfl

/-- The height is continuous. -/
theorem continuous_height :
    Continuous (height : (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) → ℝ) :=
  continuous_quot_lift _ (continuous_subtype_val.comp continuous_snd)

omit [TopologicalSpace X] in
/-- The height of a point of the cone lies in `[0, 1]`. -/
theorem height_mem_Icc (q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) :
    height q ∈ Icc (0 : ℝ) 1 := by
  induction q using Quot.ind with | _ a => ?_
  exact a.2.2

omit [TopologicalSpace X] in
/-- Two points of the cylinder have the same class in the cone exactly when they are equal or
both lie on the collapsed end. -/
theorem mk_eq_mk_iff {a b : X × I} :
    Quot.mk (fun a b : X × I => a.2 = 0 ∧ b.2 = 0) a = Quot.mk _ b ↔
      a = b ∨ a.2 = 0 ∧ b.2 = 0 := by
  constructor
  · intro h
    have key : ∀ a b : X × I, Relation.EqvGen (fun a b : X × I => a.2 = 0 ∧ b.2 = 0) a b →
        a = b ∨ a.2 = 0 ∧ b.2 = 0 := by
      intro a b h
      induction h with
      | rel a b h => exact Or.inr h
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with h | ⟨h1, h2⟩
        exacts [Or.inl h.symm, Or.inr ⟨h2, h1⟩]
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, h2⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨-, h4⟩
          exacts [Or.inr ⟨h1, h2⟩, Or.inr ⟨h1, h4⟩]
    exact key a b (Quot.eq.1 h)
  · rintro (rfl | h)
    exacts [rfl, Quot.sound h]

omit [TopologicalSpace X] in
/-- The vertex is the only point of height `0`. -/
theorem height_eq_zero_iff {q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0} {x : X} :
    height q = 0 ↔ q = Quot.mk _ (x, 0) := by
  induction q using Quot.ind with | _ a => ?_
  rw [height_mk, mk_eq_mk_iff]
  constructor
  · intro h
    exact Or.inr ⟨Subtype.ext h, rfl⟩
  · rintro (rfl | ⟨h, -⟩)
    · rfl
    · rw [h]
      rfl

/-- The cone over any space is preconnected: each point lies on a segment issuing from the
vertex. -/
theorem preconnectedSpace : PreconnectedSpace (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) := by
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : IsEmpty (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) :=
      ⟨fun q => by induction q using Quot.ind with | _ a => exact hX.false a.1⟩
    exact isPreconnected_of_forall_pair fun q => isEmptyElim q
  · refine isPreconnected_of_forall (Quot.mk _ (x₀, 0)) fun q _ => ?_
    induction q using Quot.ind with | _ a => ?_
    refine ⟨range fun t : I => Quot.mk _ (a.1, t), subset_univ _, ⟨0, Quot.sound ⟨rfl, rfl⟩⟩,
      ⟨a.2, rfl⟩, ?_⟩
    exact isPreconnected_range (continuous_quot_mk.comp (by fun_prop))

/-- The complement of the vertex in the cone over a preconnected space is preconnected. -/
theorem isPreconnected_height_ne_zero [PreconnectedSpace X] :
    IsPreconnected {q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0 | height q ≠ 0} := by
  have h : {q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0 | height q ≠ 0} =
      (fun a : X × ℝ => Quot.mk _ (a.1, projIcc 0 1 zero_le_one a.2)) '' (univ ×ˢ Ioc 0 1) := by
    ext q
    induction q using Quot.ind with | _ a => ?_
    simp only [mem_ofPred_eq, height_mk, mem_image, mem_prod, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨(a.1, a.2), ⟨lt_of_le_of_ne a.2.2.1 (Ne.symm h), a.2.2.2⟩, by simp⟩
    · rintro ⟨b, hb, hq⟩
      have := congrArg height hq
      rw [height_mk, height_mk, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hb)] at this
      rw [← this]
      exact hb.1.ne'
  rw [h]
  exact (isPreconnected_univ.prod isPreconnected_Ioc).image _
    (continuous_quot_mk.comp (by fun_prop)).continuousOn

/-- The complement of the vertex of the cone over `X` is the product of `X` with the half-open
interval: the pair `(x, t)` goes to its class. -/
noncomputable def puncturedHomeo :
    X × {t : I // t ≠ 0} ≃ₜ {q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0 // height q ≠ 0} := by
  let F : X × {t : I // t ≠ 0} → {q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0 // height q ≠ 0} :=
    fun a => ⟨Quot.mk _ (a.1, a.2.1), fun h => a.2.2 (Subtype.ext h)⟩
  have hinj : Function.Injective F := by
    intro a b h
    rcases mk_eq_mk_iff.1 (congrArg Subtype.val h) with h | ⟨h, -⟩
    · exact Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
    · exact absurd h a.2.2
  have hsurj : Function.Surjective F := by
    rintro ⟨q, hq⟩
    induction q using Quot.ind with | _ a => ?_
    exact ⟨(a.1, ⟨a.2, fun h => hq (by rw [height_mk, h]; rfl)⟩), rfl⟩
  have hcont : Continuous F :=
    Continuous.subtype_mk (continuous_quot_mk.comp (by fun_prop)) _
  have hopen : IsOpenMap F := by
    intro W hW
    have hι : IsOpenEmbedding fun a : X × {t : I // t ≠ 0} => (a.1, (a.2 : I)) :=
      IsOpenEmbedding.id.prodMap isOpen_ne.isOpenEmbedding_subtypeVal
    have hW' : IsOpen ((fun a : X × {t : I // t ≠ 0} => (a.1, (a.2 : I))) '' W) :=
      hι.isOpenMap _ hW
    have hV : IsOpen (Quot.mk (fun a b : X × I => a.2 = 0 ∧ b.2 = 0) ''
        ((fun a : X × {t : I // t ≠ 0} => (a.1, (a.2 : I))) '' W)) := by
      rw [← isQuotientMap_quot_mk.isOpen_preimage]
      convert hW' using 1
      ext b
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
        rcases mk_eq_mk_iff.1 h with h | ⟨h, -⟩
        · exact ⟨a, ha, h⟩
        · exact absurd h a.2.2
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have himg : F '' W = Subtype.val ⁻¹' (Quot.mk (fun a b : X × I => a.2 = 0 ∧ b.2 = 0) ''
        ((fun a : X × {t : I // t ≠ 0} => (a.1, (a.2 : I))) '' W)) := by
      ext q
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
        exact ⟨a, ha, Subtype.ext h⟩
    rw [himg]
    exact hV.preimage continuous_subtype_val
  exact (Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

/-- The value of `ConeQuotient.puncturedHomeo` at `(x, t)` is the class of `(x, t)`. -/
theorem coe_puncturedHomeo (a : X × {t : I // t ≠ 0}) :
    (puncturedHomeo a : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) = Quot.mk _ (a.1, a.2.1) :=
  rfl

/-- In the cone over a compact space the points of small height form a basis of neighbourhoods
of the vertex: every neighbourhood of the vertex contains all points of height below some
positive bound. -/
theorem exists_height_lt_subset [CompactSpace X] {x : X}
    {U : Set (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0)} (hU : U ∈ 𝓝 (Quot.mk _ (x, 0))) :
    ∃ ε > 0, {q | height q < ε} ⊆ U := by
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  rcases (Oᶜ).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun q _ => hOU (by simpa using congrArg (q ∈ ·) (compl_empty_iff.1 h))⟩
  · obtain ⟨q₀, hq₀, hmin⟩ :=
      hO.isClosed_compl.isCompact.exists_isMinOn h continuous_height.continuousOn
    have hpos : 0 < height q₀ := by
      refine lt_of_le_of_ne (height_mem_Icc q₀).1 fun h0 => hq₀ ?_
      rw [height_eq_zero_iff.1 h0.symm]
      exact hxO
    refine ⟨height q₀, hpos, fun q hq => hOU ?_⟩
    by_contra hqO
    have hle : height q₀ ≤ height q := hmin hqO
    exact absurd hle (not_le.2 hq)

/-- The half-open interval `(0, 1]`, as the complement of `0` in the unit interval, is
contractible. -/
theorem contractibleSpace_ne_zero : ContractibleSpace {t : I // t ≠ 0} := by
  have hc : ContractibleSpace (Ioc (0 : ℝ) 1) :=
    (convex_Ioc (0 : ℝ) 1).contractibleSpace ⟨1, by simp⟩
  let e : {t : I // t ≠ 0} ≃ₜ Ioc (0 : ℝ) 1 :=
    { toFun := fun t => ⟨t.1.1, lt_of_le_of_ne t.1.2.1 fun h => t.2 (Subtype.ext h.symm), t.1.2.2⟩
      invFun := fun s => ⟨⟨s.1, s.2.1.le, s.2.2⟩, fun h => s.2.1.ne' (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  exact e.contractibleSpace

end Height

section Radial

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map of the cone over `X` into a normed space: for directions `j : X → E`, a centre
`p` and a radius `r`, the class of `(x, t)` goes to `p + (r t) • j x`. -/
def radial (j : X → E) (p : E) (r : ℝ) : (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) → E :=
  Quot.lift (fun a => p + (r * (a.2 : ℝ)) • j a.1) fun a b h => by simp [h.1, h.2]

omit [TopologicalSpace X] in
/-- The radial map on the class of a point of the cylinder. -/
theorem radial_mk (j : X → E) (p : E) (r : ℝ) (a : X × I) :
    radial j p r (Quot.mk _ a) = p + (r * (a.2 : ℝ)) • j a.1 :=
  rfl

/-- The radial map along continuous directions is continuous. -/
theorem continuous_radial {j : X → E} (hj : Continuous j) (p : E) (r : ℝ) :
    Continuous (radial j p r) :=
  continuous_quot_lift _ (by fun_prop)

omit [TopologicalSpace X] in
/-- Along unit directions the radial map carries the height to the distance from the centre, up
to the factor `r`. -/
theorem norm_radial_sub {j : X → E} (h1 : ∀ x, ‖j x‖ = 1) (p : E) {r : ℝ} (hr : 0 ≤ r)
    (q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) : ‖radial j p r q - p‖ = r * height q := by
  induction q using Quot.ind with | _ a => ?_
  rw [radial_mk, height_mk, add_sub_cancel_left, norm_smul, h1, mul_one,
    Real.norm_of_nonneg (mul_nonneg hr a.2.2.1)]

omit [TopologicalSpace X] in
/-- Along injective unit directions the radial map of positive radius is injective. -/
theorem radial_injective {j : X → E} (hj : Function.Injective j) (h1 : ∀ x, ‖j x‖ = 1) (p : E)
    {r : ℝ} (hr : 0 < r) : Function.Injective (radial j p r) := by
  intro q q' h
  have hh : height q = height q' := by
    have := congrArg (fun v => ‖v - p‖) h
    simp only [norm_radial_sub h1 p hr.le] at this
    exact mul_left_cancel₀ hr.ne' this
  induction q using Quot.ind with | _ a => ?_
  induction q' using Quot.ind with | _ b => ?_
  rw [height_mk, height_mk] at hh
  rw [mk_eq_mk_iff]
  by_cases h0 : (a.2 : ℝ) = 0
  · exact Or.inr ⟨Subtype.ext h0, Subtype.ext (hh ▸ h0)⟩
  · left
    rw [radial_mk, radial_mk, ← hh] at h
    have h2 : j a.1 = j b.1 :=
      smul_right_injective E (mul_ne_zero hr.ne' h0) (add_left_cancel h)
    exact Prod.ext (hj h2) (Subtype.ext hh)

/-- For compact `X` and continuous injective unit directions, the radial map of positive radius
is a homeomorphism of the cone over `X` onto its image. -/
noncomputable def radialHomeo [CompactSpace X] {j : X → E} (hc : Continuous j)
    (hj : Function.Injective j) (h1 : ∀ x, ‖j x‖ = 1) (p : E) {r : ℝ} (hr : 0 < r) :
    (Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) ≃ₜ range (radial j p r) :=
  ((continuous_radial hc p r).isClosedEmbedding
    (radial_injective hj h1 p hr)).isEmbedding.toHomeomorph

/-- The radial homeomorphism is the radial map. -/
theorem coe_radialHomeo [CompactSpace X] {j : X → E} (hc : Continuous j)
    (hj : Function.Injective j) (h1 : ∀ x, ‖j x‖ = 1) (p : E) {r : ℝ} (hr : 0 < r)
    (q : Quot fun a b : X × I => a.2 = 0 ∧ b.2 = 0) :
    (radialHomeo hc hj h1 p hr q : E) = radial j p r q :=
  rfl

/-- The image of the radial map along all unit directions is the closed ball. -/
theorem range_radial_sphere [Nontrivial E] (p : E) {r : ℝ} (hr : 0 < r) :
    range (radial (Subtype.val : sphere (0 : E) 1 → E) p r) = closedBall p r := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    rw [mem_closedBall, dist_eq_norm,
      norm_radial_sub (fun x : sphere (0 : E) 1 => norm_eq_of_mem_sphere x) p hr.le]
    have := (height_mem_Icc q).2
    nlinarith
  · intro hy
    rw [mem_closedBall, dist_eq_norm] at hy
    by_cases h0 : y = p
    · obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
      exact ⟨Quot.mk _ (⟨x, by simp [hx]⟩, 0), by simp [radial_mk, h0]⟩
    · have hn : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
      refine ⟨Quot.mk _ (⟨‖y - p‖⁻¹ • (y - p), by simp [norm_smul, hn.ne']⟩,
        ⟨‖y - p‖ / r, div_nonneg hn.le hr.le, (div_le_one hr).2 hy⟩), ?_⟩
      rw [radial_mk]
      simp only
      rw [smul_smul, mul_div_cancel₀ _ hr.ne', mul_inv_cancel₀ hn.ne', one_smul, add_sub_cancel]

/-- The closed ball of radius `r > 0` around `p` is the cone over the unit sphere: the class of
`(x, t)` goes to `p + (r t) • x`. -/
noncomputable def ballHomeo [ProperSpace E] [Nontrivial E] (p : E) {r : ℝ} (hr : 0 < r) :
    (Quot fun a b : sphere (0 : E) 1 × I => a.2 = 0 ∧ b.2 = 0) ≃ₜ closedBall p r :=
  (radialHomeo continuous_subtype_val Subtype.val_injective
    (fun x : sphere (0 : E) 1 => norm_eq_of_mem_sphere x) p hr).trans
      (Homeomorph.setCongr (range_radial_sphere p hr))

/-- The homeomorphism of the cone over the unit sphere with a closed ball is the radial map. -/
theorem coe_ballHomeo [ProperSpace E] [Nontrivial E] (p : E) {r : ℝ} (hr : 0 < r)
    (q : Quot fun a b : sphere (0 : E) 1 × I => a.2 = 0 ∧ b.2 = 0) :
    (ballHomeo p hr q : E) = radial Subtype.val p r q :=
  rfl

/-- The homeomorphism of the cone over the unit sphere with a closed ball carries the vertex to
the centre. -/
theorem ballHomeo_symm_center [ProperSpace E] [Nontrivial E] (p : E) {r : ℝ} (hr : 0 < r)
    (x : sphere (0 : E) 1) :
    (ballHomeo p hr).symm ⟨p, mem_closedBall_self hr.le⟩ = Quot.mk _ (x, 0) := by
  rw [Homeomorph.symm_apply_eq]
  ext
  simp [coe_ballHomeo, radial_mk]

/-- The image of the radial map of the cone over a point along the positive direction of the
line is a segment. -/
theorem range_radial_const (p : ℝ) {r : ℝ} (hr : 0 < r) :
    range (radial (fun _ : PUnit => (1 : ℝ)) p r) = Icc p (p + r) := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quot.ind with | _ a => ?_
    rw [radial_mk]
    have h0 := a.2.2.1
    have h1 := a.2.2.2
    simp only [smul_eq_mul, mul_one, mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left]
    exact ⟨mul_nonneg hr.le h0, by nlinarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Quot.mk _ (PUnit.unit, ⟨(y - p) / r, div_nonneg (by linarith) hr.le,
      (div_le_one hr).2 (by linarith)⟩), ?_⟩
    rw [radial_mk]
    simp only [smul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hr.ne']
    ring

/-- The segment `[p, p + r]` is the cone over a point, with vertex `p`: the class of `t` goes to
`p + r t`. -/
noncomputable def segmentHomeo (p : ℝ) {r : ℝ} (hr : 0 < r) :
    (Quot fun a b : PUnit × I => a.2 = 0 ∧ b.2 = 0) ≃ₜ Icc p (p + r) :=
  (radialHomeo (j := fun _ : PUnit => (1 : ℝ)) continuous_const
    (fun _ _ _ => rfl) (fun _ => norm_one) p hr).trans
      (Homeomorph.setCongr (range_radial_const p hr))

/-- The homeomorphism of the cone over a point with a segment is `t ↦ p + r t`. -/
theorem coe_segmentHomeo (p : ℝ) {r : ℝ} (hr : 0 < r) (a : PUnit × I) :
    (segmentHomeo p hr (Quot.mk _ a) : ℝ) = p + r * a.2 := by
  change radial (fun _ : PUnit => (1 : ℝ)) p r (Quot.mk _ a) = _
  rw [radial_mk, smul_eq_mul, mul_one]

end Radial

end ConeQuotient
