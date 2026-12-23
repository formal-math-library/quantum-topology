import Canon.Manifold3.KnotDiagram
import Canon.Lemmas.Manifold3.UnknotDiagram
import Canon.Lemmas.Manifold3.PoincareKnot
import Canon.Lemmas.Manifold3.UnknotTwoBridge
import Canon.Lemmas.Manifold3.CliffordKnotDiagram
import Canon.Lemmas.Manifold3.CliffordTurnedKnot
import Canon.Lemmas.Manifold3.TrefoilDiagram.Diagram
import Canon.Lemmas.Supplements.Manifold3.TrefoilStandardCircles
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Tests for null-homologous knots and Heegaard diagrams of knots

Null-homologous knots:

* the definition through the abelianised fundamental group agrees with Mathlib's singular
  homology: a knot in a path-connected space is null-homologous exactly when the homology class
  of its loop in the first singular homology with integer coefficients is zero;
* every knot in a simply connected space is null-homologous, so every knot in the 3-sphere is;
* the fibre circle of the product of the 2-sphere and the circle is not null-homologous;
* every knot in the Poincaré homology sphere is null-homologous, and one of them is not
  null-homotopic: the condition is about homology, not about the fundamental group;
* the reverse of a knot is null-homologous exactly when the knot is.

Heegaard diagrams of knots:

* the great circle `(cos t, sin t, 0, 0)` of the 3-sphere is presented by the diagram of genus
  zero on the two hemispheres, without circles, with one basepoint of each kind; with the two
  basepoints exchanged it is not, since the knot passes from the lower to the upper hemisphere
  at the basepoint of the first kind only;
* exchanging the two kinds of basepoints amounts to reversing the knot;
* a diagram of a knot turned upside down, with the handlebodies, the families of circles and the
  kinds of basepoints exchanged, is a diagram of the same knot;
* the knot meets the Heegaard surface in exactly `2 k` points, the basepoints lie on the knot,
  and a knot contained in the Heegaard surface, such as the great circle
  `(0, 0, cos t, sin t)`, has no diagram;
* an unknot that crosses the equatorial sphere four times is presented by the diagram of genus
  zero with two basepoints of each kind, one lower and one upper great circle; with the two
  circles exchanged it is not, since an arc of the knot in the lower hemisphere then joins two
  basepoints on different sides of the lower circle, although the exchanged circles still form
  a pointed Heegaard diagram with either family of basepoints;
* in genus one, the round circle of radius `1 / √2` through the points `(i, 1) / √2` and
  `(1, -i) / √2` of the Clifford torus, an unknot, is presented by the standard diagram of genus
  one of the 3-sphere with these two points as basepoints; with the two basepoints exchanged it
  is not;
* the same round circle turned in its second complex coordinate is an unknot that crosses the
  Clifford torus twice, in the right directions, and the standard circles with its two crossing
  points form pointed Heegaard diagrams; yet they are no diagram of it, for any basepoints: its
  arc in the lower solid torus winds past the lower circle, while its arc in the upper solid
  torus is pushed into the torus off the upper circle;
* a knotted knot: a trefoil, isotopic to the torus knot `T(3, 2)` and not to the unknot, is
  presented by a diagram of genus one with one basepoint of each kind whose two circles meet in
  exactly three points; the standard circles of genus one, which meet in one point, are no diagram
  of this trefoil, for any basepoints, although they are one of an unknot.
-/

namespace Knot.Link

universe u

open Set Topology Metric

open scoped Manifold ContDiff

section NullHomologous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- Link to Mathlib's singular homology. In a path-connected space a knot is null-homologous
exactly when the homology class of its loop, in the first singular homology with coefficients
in an infinite cyclic group, is zero. -/
theorem isNullHomologous_iff_loopClass_eq_zero {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [PathConnectedSpace M] (K : Link I M 1) {B₀ : ModuleCat.{u} ℤ}
    (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    K.IsNullHomologous ↔ Hurewicz.loopClass ψ (K 0 0)
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop))) = 0 := by
  have h := Hurewicz.loopClass_eq_iff ψ (K 0 0)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop)) 1
  rw [ofMul_one, map_zero, map_one] at h
  exact h.symm

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Property. A knot is null-homologous exactly when its loop lies in the commutator subgroup of
the fundamental group. -/
theorem isNullHomologous_iff_mem_commutator (K : Link I M 1) :
    K.IsNullHomologous ↔ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop) ∈
      commutator (FundamentalGroup M (K 0 0)) :=
  QuotientGroup.eq_one_iff _

/-- Property. A knot is null-homologous exactly when every homomorphism from the fundamental
group to a commutative group is trivial on its loop. -/
theorem isNullHomologous_iff_forall_hom (K : Link I M 1) :
    K.IsNullHomologous ↔ ∀ (A : Type u) [CommGroup A] (φ : FundamentalGroup M (K 0 0) →* A),
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop)) = 1 := by
  constructor
  · intro h A _ φ
    rw [← Abelianization.lift_apply_of φ, h, map_one]
  · intro h
    exact h _ Abelianization.of

/-- Property. In a simply connected space every knot is null-homologous. -/
theorem isNullHomologous_of_simplyConnected [SimplyConnectedSpace M] (K : Link I M 1) :
    K.IsNullHomologous := by
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop) = 1 :=
    Subsingleton.elim _ _
  rw [IsNullHomologous, h, map_one]

/-- Property. The reverse of a knot is null-homologous exactly when the knot is: the loop of the
reversed knot is the inverse of the loop of the knot. -/
theorem isNullHomologous_reverse (K : Link I M 1) :
    K.reverse.IsNullHomologous ↔ K.IsNullHomologous := by
  have key : ∀ (a : M) (h : a = K 0 0) (p : Path a a), (∀ t, p t = K.loop.symm t) →
      (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 ↔
        K.IsNullHomologous) := by
    intro a h p hp
    subst h
    obtain rfl : p = K.loop.symm := Path.ext (funext hp)
    have h0 : Path.Homotopic.Quotient.mk (K.loop.symm.trans K.loop) =
        Path.Homotopic.Quotient.mk (Path.refl _) :=
      Quotient.sound ⟨(Path.Homotopy.reflSymmTrans _).symm⟩
    have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop.symm) = 1 := h0
    have h2 := congrArg Abelianization.of h1
    rw [map_mul, map_one] at h2
    rw [IsNullHomologous]
    constructor
    · intro h3
      rw [h3, mul_one] at h2
      exact h2
    · intro h3
      rw [h3, one_mul] at h2
      exact h2
  refine key _ (congrArg (K 0) neg_zero) K.reverse.loop fun t => ?_
  have hper := K.periodic 0 (-(2 * Real.pi * t))
  change K 0 (-(2 * Real.pi * t)) = K 0 (2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ))
  rw [← hper, unitInterval.coe_symm_eq]
  congr 1
  ring

end NullHomologous

/-- Example. Every knot in the 3-sphere is null-homologous. -/
theorem isNullHomologous_sphere
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : K.IsNullHomologous := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isNullHomologous_of_simplyConnected K

/-- Non-example. The fibre circle of the product of the 2-sphere and the circle is not
null-homologous: the projection to the circle sends it to a loop that runs once around the
circle. -/
theorem not_isNullHomologous_fibreCircle (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ (fibreCircle p).IsNullHomologous := by
  intro h
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, Circle) :=
    ⟨Prod.snd, continuous_snd⟩
  let ψ : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (fibreCircle p 0 0) →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (f (fibreCircle p 0 0))).toMonoidHom.comp
      (FundamentalGroup.map f (fibreCircle p 0 0))
  have h1 : ψ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (fibreCircle p).loop)) = 1 := by
    rw [← Abelianization.lift_apply_of ψ, h, map_one]
  have h2 : ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (fibreCircle p).loop)) =
      Multiplicative.ofAdd 1 := by
    change Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((fibreCircle p).loop.map f.continuous))) = _
    rw [Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
      (fun t => rfl) 1]
    simp
  rw [h1] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- Example. Every knot in the Poincaré homology sphere is null-homologous: the first homology
of that manifold vanishes, although its fundamental group has 120 elements. -/
theorem isNullHomologous_poincareSphere (K : Link (𝓡 3) Manifold3.PoincareSphere 1) :
    K.IsNullHomologous :=
  Subsingleton.elim _ _

/-- Example. A null-homologous knot need not be null-homotopic: the knot of the Poincaré
homology sphere covered by the quarter great circle from `1` to `i` of the unit quaternions is
null-homologous, but its loop is not homotopic to the constant loop, since it lifts to that
quarter circle, which is not closed. -/
theorem isNullHomologous_poincareKnot_and_not_homotopic :
    Manifold3.PoincareSphere.knot.IsNullHomologous ∧
      ¬ Manifold3.PoincareSphere.knot.loop.Homotopic (Path.refl _) :=
  ⟨isNullHomologous_poincareSphere _,
    Manifold3.PoincareSphere.not_homotopic_refl_of_knot _ fun _ => rfl⟩

end Knot.Link

namespace Manifold3

open Set Topology Metric

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
  {K : Knot.Link I M 1}

/-- Property. A diagram of a knot has at least one basepoint of each kind. -/
theorem IsKnotDiagram.pos (h : IsKnotDiagram g k H₁ H₂ α β w z K) : 0 < k :=
  h.isPointed.1.basepoint_pos

/-- Property. The basepoints of both kinds lie on the knot. -/
theorem IsKnotDiagram.mem_carrier (h : IsKnotDiagram g k H₁ H₂ α β w z K) (i : Fin k) :
    w i ∈ K.carrier ∧ z i ∈ K.carrier := by
  have h1 : w i ∈ K.carrier ∩ (H₁ ∩ H₂) := by
    rw [h.carrier_inter]
    exact Or.inl (mem_range_self i)
  have h2 : z i ∈ K.carrier ∩ (H₁ ∩ H₂) := by
    rw [h.carrier_inter]
    exact Or.inr (mem_range_self i)
  exact ⟨h1.1, h2.1⟩

/-- Value. A knot with a diagram with `k` basepoints of each kind meets the Heegaard surface in
exactly `2 k` points. -/
theorem IsKnotDiagram.encard_carrier_inter (h : IsKnotDiagram g k H₁ H₂ α β w z K) :
    (K.carrier ∩ (H₁ ∩ H₂)).encard = 2 * k := by
  rw [h.carrier_inter, encard_union_eq h.disjoint_basepoints, ← image_univ, ← image_univ,
    h.isPointed.1.basepoint_injective.encard_image,
    h.isPointed.2.basepoint_injective.encard_image, encard_univ]
  simp [two_mul]

/-- Non-example. A knot contained in the Heegaard surface has no diagram: just before a
basepoint of the first kind the knot is outside the upper handlebody. -/
theorem not_isKnotDiagram_of_carrier_subset (hK : K.carrier ⊆ H₁ ∩ H₂) :
    ¬ IsKnotDiagram g k H₁ H₂ α β w z K := by
  intro h
  obtain ⟨s, t, ε, hε, -, -, h1⟩ := h.crosses ⟨0, h.pos⟩
  exact (h1 (ε / 2) ⟨by linarith, by linarith⟩).1
    (hK (mem_iUnion.2 ⟨0, mem_range_self _⟩)).2

omit [T2Space M] in
/-- Property. The reverse of a knot has the same points. -/
theorem carrier_reverse (K : Knot.Link I M 1) : K.reverse.carrier = K.carrier := by
  ext x
  simp only [Knot.Link.carrier, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, -t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, -t, congrArg (K i) (neg_neg t)⟩

/-- Property. Reversing the knot exchanges the two kinds of basepoints: the points where the
reversed knot passes from the lower to the upper handlebody are the points where the knot
passes from the upper to the lower handlebody. -/
theorem IsKnotDiagram.reverse (h : IsKnotDiagram g k H₁ H₂ α β w z K) :
    IsKnotDiagram g k H₁ H₂ α β z w K.reverse := by
  refine ⟨⟨h.isPointed.2, h.isPointed.1⟩, fun i => ?_, h.disjoint_basepoints.symm, ?_, ?_, ?_⟩
  · obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨-t, -s, ε, hε, (congrArg (K 0) (neg_neg t)).trans ht,
      (congrArg (K 0) (neg_neg s)).trans hs, fun u hu' => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu u hu'
    have e1 : K.reverse 0 (-t - u) = K 0 (t + u) :=
      congrArg (K 0) (show -(-t - u) = t + u by ring)
    have e2 : K.reverse 0 (-t + u) = K 0 (t - u) :=
      congrArg (K 0) (show -(-t + u) = t - u by ring)
    have e3 : K.reverse 0 (-s - u) = K 0 (s + u) :=
      congrArg (K 0) (show -(-s - u) = s + u by ring)
    have e4 : K.reverse 0 (-s + u) = K 0 (s - u) :=
      congrArg (K 0) (show -(-s + u) = s - u by ring)
    rw [e1, e2, e3, e4]
    exact ⟨h4, h3, h2, h1⟩
  · rw [carrier_reverse, h.carrier_inter, union_comm]
  · rw [carrier_reverse]
    exact h.lower_arcs
  · rw [carrier_reverse]
    exact h.upper_arcs

omit [ChartedSpace H M] in
/-- A pointed Heegaard diagram turned upside down, the two handlebodies and the two families of
circles exchanged, is a pointed Heegaard diagram. -/
theorem isPointedHeegaardDiagram_turned (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    IsPointedHeegaardDiagram g k H₂ H₁ β α w := by
  have hc : H₂ ∩ H₁ = H₁ ∩ H₂ := inter_comm _ _
  exact
    { isHeegaardSplitting :=
        ⟨(union_comm _ _).trans h.isHeegaardSplitting.union_eq_univ,
          h.isHeegaardSplitting.exists_homeomorph_snd, h.isHeegaardSplitting.exists_homeomorph_fst⟩
      lower_isEmbedding := h.upper_isEmbedding
      upper_isEmbedding := h.lower_isEmbedding
      lower_subset := hc ▸ h.upper_subset
      upper_subset := hc ▸ h.lower_subset
      lower_disjoint := h.upper_disjoint
      upper_disjoint := h.lower_disjoint
      lower_bounds := h.upper_bounds
      upper_bounds := h.lower_bounds
      transverse := fun p hp => hc ▸ (h.transverse p ⟨hp.2, hp.1⟩).elim fun _ hc => hc.exists_swap
      basepoint_pos := h.basepoint_pos
      basepoint_injective := h.basepoint_injective
      basepoint_mem := fun i => by
        rw [hc, union_comm]
        exact h.basepoint_mem i
      lower_component := hc ▸ h.upper_component
      upper_component := hc ▸ h.lower_component }

/-- Property. The splitting turned upside down: with the two handlebodies, the two families of
circles and the two kinds of basepoints exchanged, a diagram of a knot is a diagram of the same
knot. -/
theorem IsKnotDiagram.turned (h : IsKnotDiagram g k H₁ H₂ α β w z K) :
    IsKnotDiagram g k H₂ H₁ β α z w K where
  isPointed := ⟨isPointedHeegaardDiagram_turned h.isPointed.2,
    isPointedHeegaardDiagram_turned h.isPointed.1⟩
  crosses i := by
    obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    exact ⟨t, s, ε, hε, ht, hs, fun u hu' =>
      ⟨(hu u hu').2.2.1, (hu u hu').2.2.2, (hu u hu').1, (hu u hu').2.1⟩⟩
  disjoint_basepoints := h.disjoint_basepoints.symm
  carrier_inter := by rw [inter_comm H₂, h.carrier_inter, union_comm]
  lower_arcs := h.upper_arcs
  upper_arcs := h.lower_arcs

end General

section Unknot

open UnknotDiagram

/-- Example. The great circle `(cos t, sin t, 0, 0)` of the 3-sphere is presented by the diagram
of genus zero on the two hemispheres `0 ≤ x₁` and `x₁ ≤ 0`, without circles, with the basepoint
`(-1, 0, 0, 0)` of the first kind and the basepoint `(1, 0, 0, 0)` of the second kind. -/
theorem isKnotDiagram_unknot (α β : Fin (0 + 1 - 1) → Circle → _) :
    IsKnotDiagram 0 1 lower upper α β ![wPt] ![zPt] unknot := by
  refine ⟨⟨isPointedHeegaardDiagram α β wPt_mem, isPointedHeegaardDiagram α β zPt_mem⟩,
    fun i => ?_, ?_, ?_, lower_arcs α fun i => Fin.elim0 i, upper_arcs β fun i => Fin.elim0 i⟩
  · rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
    exact crosses
  · simpa using wPt_ne_zPt
  · rw [carrier_inter]
    ext x
    simp [or_comm]

/-- Example. The great circle of the 3-sphere is null-homologous. -/
theorem isNullHomologous_unknot : unknot.IsNullHomologous :=
  Knot.Link.isNullHomologous_sphere unknot

/-- Non-example. With the two basepoints exchanged the circles and the basepoints do not form a
diagram of the great circle: at the point `(1, 0, 0, 0)` the great circle comes from the upper
hemisphere. -/
theorem not_isKnotDiagram_unknot_swap (α β : Fin (0 + 1 - 1) → Circle → _) :
    ¬ IsKnotDiagram 0 1 lower upper α β ![zPt] ![wPt] unknot := by
  intro h
  obtain ⟨s, t, ε, hε, hs, -, h1⟩ := h.crosses 0
  have hδ : 0 < min ε Real.pi / 2 := by
    have := lt_min hε Real.pi_pos
    linarith
  have hδ1 : min ε Real.pi / 2 < ε := by
    have := min_le_left ε Real.pi
    linarith
  have hδ2 : min ε Real.pi / 2 < Real.pi := by
    have := min_le_right ε Real.pi
    linarith [Real.pi_pos]
  exact (h1 _ ⟨hδ, hδ1⟩).1 (unknot_sub_mem_upper hs hδ hδ2)

/-- Example. The reversed great circle is presented by the same circles with the two basepoints
exchanged. -/
theorem isKnotDiagram_unknot_reverse (α β : Fin (0 + 1 - 1) → Circle → _) :
    IsKnotDiagram 0 1 lower upper α β ![zPt] ![wPt] unknot.reverse :=
  (isKnotDiagram_unknot α β).reverse

/-- Value. The great circle meets the equatorial sphere in exactly two points. -/
theorem encard_carrier_unknot_inter : (unknot.carrier ∩ (lower ∩ upper)).encard = 2 :=
  (isKnotDiagram_unknot Fin.elim0 Fin.elim0).encard_carrier_inter

/-- Value. A diagram of a knot on the two hemispheres of the 3-sphere has genus zero. -/
theorem IsKnotDiagram.genus_eq_zero {g k : ℕ} {α β : Fin (g + k - 1) → Circle → _}
    {w z : Fin k → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsKnotDiagram g k lower upper α β w z K) : g = 0 :=
  h.isPointed.1.isHeegaardSplitting.genus_eq_zero isHeegaardSplitting

/-- Non-example. The great circle `(0, 0, cos t, sin t)` lies in the equatorial sphere, so no
circles and basepoints form a diagram of it on the two hemispheres. -/
theorem not_isKnotDiagram_complexHopf_one (g k : ℕ) (α β : Fin (g + k - 1) → Circle → _)
    (w z : Fin k → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsKnotDiagram g k lower upper α β w z (Kirby.complexHopf.component 1) := by
  refine not_isKnotDiagram_of_carrier_subset fun x hx => ?_
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
  have h : ((Kirby.complexHopf.component 1 i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
    change ((Kirby.complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 1 = 0
    rw [Kirby.coe_complexHopf_one]
    simp
  exact ⟨(mem_lower_iff _).2 h.ge, (mem_upper_iff _).2 h.le⟩

end Unknot

section TwoBridge

open UnknotTwoBridge

/-- Example. The unknot `t ↦ (cos t · cos d, sin t · cos d, 0, - sin d)`, `d = cos² t - sin² t`,
of the 3-sphere, which crosses the equatorial sphere at the four points
`(± √2 / 2, ± √2 / 2, 0, 0)`, is presented by the diagram of genus zero on the two hemispheres
`0 ≤ x₃` and `x₃ ≤ 0` with two basepoints of each kind, the great circle `x₁ = 0` as lower
circle and the great circle `x₀ = 0` as upper circle: the two arcs of the knot in the lower
hemisphere are pushed into the equatorial sphere off the lower circle, the two arcs in the
upper hemisphere off the upper circle. -/
theorem isKnotDiagram_twoBridge :
    IsKnotDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle) wPt zPt knot :=
  ⟨⟨isPointedHeegaardDiagram_wPt, isPointedHeegaardDiagram_zPt⟩, crosses,
    disjoint_range_wPt_zPt, carrier_inter, lower_arcs _ fun _ _ => rfl,
    upper_arcs _ fun _ _ => rfl⟩

/-- Non-example. With the lower and the upper circle exchanged the same unknot has no diagram,
whatever the basepoints: the arc of the knot in the lower hemisphere through the point
`(0, cos 1, 0, sin 1)` joins two crossing points on different sides of the great circle
`x₀ = 0`, so no arc of the surface off that circle bounds a disc with it. -/
theorem not_isKnotDiagram_twoBridge_swap
    (w z : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsKnotDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle) w z knot :=
  fun h => not_exists_lower_discs (fun _ : Fin (0 + 2 - 1) => upperCircle)
    (fun x h0 h3 => (mem_circleSet_upperCircle x).2 ⟨h0, h3⟩) h.lower_arcs

/-- Non-example, sharpened. With the two great circles exchanged and the crossing points of the
knot as basepoints, the circles still form a pointed Heegaard diagram for either family of
basepoints, since each great circle bounds a disc in either hemisphere; the knot crosses the
surface at these basepoints as before; yet the diagram is not compatible with the knot.  So
compatibility fails here only because the arcs of the knot cannot be pushed into the surface off
the circles of their handlebody. -/
theorem isPointedHeegaardDiagram_twoBridge_swap_and_not_isKnotDiagram :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle) wPt ∧
      IsPointedHeegaardDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle)
        zPt ∧
      ¬ IsKnotDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle) wPt zPt
        knot :=
  ⟨isPointedHeegaardDiagram_swap_wPt, isPointedHeegaardDiagram_swap_zPt,
    not_isKnotDiagram_twoBridge_swap wPt zPt⟩

/-- Value. The unknot with two bridges meets the equatorial sphere in exactly four points. -/
theorem encard_carrier_twoBridge_inter : (knot.carrier ∩ (lower ∩ upper)).encard = 4 := by
  rw [isKnotDiagram_twoBridge.encard_carrier_inter]
  norm_num

end TwoBridge

section Clifford

open Real

/-- The lower solid torus `x₀² + x₁² ≤ x₂² + x₃²` of the unit sphere of `ℝ⁴`: one side of the
Clifford torus `x₀² + x₁² = x₂² + x₃²`. -/
abbrev lowerSolidTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The upper solid torus `x₂² + x₃² ≤ x₀² + x₁²` of the unit sphere of `ℝ⁴`: the other side
of the Clifford torus. -/
abbrev upperSolidTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- The circles of the standard diagram of genus one on the Clifford torus: the lower circle
is `u ↦ (u, -1) / √2` and the upper circle is `u ↦ (-1, u) / √2`, in the coordinates of
`ℝ⁴ = ℂ²`. -/
abbrev IsCliffordCircles (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop :=
  (∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
    !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) ∧
  ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
    !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]

/-- The knot `K` traces the round circle
`t ↦ (1 - cos t - sin t, 1 + cos t - sin t, 1 + cos t + sin t, -1 + cos t - sin t) / (2 √2)`
of the unit sphere of `ℝ⁴`. -/
abbrev IsCliffordCircle (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Prop :=
  ∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = (1 / (2 * √2)) •
    !₂[1 - cos t - sin t, 1 + cos t - sin t, 1 + cos t + sin t, -1 + cos t - sin t]

/-- The knot `K` traces the round circle of `IsCliffordCircle` with its second complex
coordinate multiplied by `(-3 - 4i) / 5`:
`t ↦ (1 - cos t - sin t, 1 + cos t - sin t, (-7 + cos t - 7 sin t) / 5,
(-1 - 7 cos t - sin t) / 5) / (2 √2)`. -/
abbrev IsTurnedCliffordCircle
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = (1 / (2 * √2)) •
    !₂[1 - cos t - sin t, 1 + cos t - sin t, (-7 + cos t - 7 * sin t) / 5,
      (-1 - 7 * cos t - sin t) / 5]

variable {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Example (genus one). The Clifford torus cuts the 3-sphere into the lower and the upper
solid torus. The round circle of `IsCliffordCircle` crosses the torus at `z = (0, 1, 1, 0) / √2`
(at `t = 0`, going into the lower solid torus) and at `w = (1, 0, 0, -1) / √2` (at `t = π`,
going into the upper one). With the standard circles these two basepoints form a diagram of
genus one of this knot. -/
theorem isKnotDiagram_clifford_torus (hc : IsCliffordCircles α β)
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2])
    (hz : (z : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, 1 / √2, 0])
    (hK : IsCliffordCircle K) :
    IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K := by
  have h : K = Knot.cliffordUnknot := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext ((hK t).trans (Knot.coe_cliffordUnknot t).symm)
  rw [h]
  exact isKnotDiagram_cliffordUnknot hc.1 hc.2 hw hz

/-- Non-example (genus one). With the two basepoints of the preceding example exchanged the
circles and the basepoints do not form a diagram of the same round circle: right after the
point `(1, 0, 0, -1) / √2` the knot is in the upper solid torus. -/
theorem not_isKnotDiagram_clifford_torus_swap
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2])
    (hK : IsCliffordCircle K) :
    ¬ IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![z] ![w] K := by
  have h : K = Knot.cliffordUnknot := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext ((hK t).trans (Knot.coe_cliffordUnknot t).symm)
  rw [h]
  exact not_isKnotDiagram_cliffordUnknot_swap hw

/-- Example (the circles, the basepoints and the knot exist). There are circles, basepoints and
a knot with the coordinates of the example of genus one; the knot is isotopic to the standard
unknot of the 3-sphere, and the data form a diagram of genus one of it. -/
theorem exists_isKnotDiagram_clifford_torus :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K ∧
      Knot.unknot.toSphere.IsotopicB K ∧ IsCliffordCircles α β ∧ IsCliffordCircle K ∧
      (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] ∧
      (z : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, 1 / √2, 0] := by
  obtain ⟨α, β, hα, hβ⟩ := exists_clifford_circles (Circle.exp π) (Circle.exp π)
  have hα' : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0] := fun i u => by
    rw [hα i u, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hβ' : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun j u => by
    rw [hβ j u, circle_exp_pi_re, circle_exp_pi_im, zero_div]
  have hw : (Knot.cliffordUnknot 0 π : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] :=
    (Knot.coe_cliffordUnknot π).trans Knot.cliffordCircle_pi
  have hz : (Knot.cliffordUnknot 0 0 : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, 1 / √2, 0] :=
    (Knot.coe_cliffordUnknot 0).trans Knot.cliffordCircle_zero
  exact ⟨α, β, _, _, Knot.cliffordUnknot, isKnotDiagram_cliffordUnknot hα' hβ' hw hz,
    Knot.isotopic_unknot_toSphere_cliffordUnknot, ⟨hα', hβ'⟩, fun t => rfl, hw, hz⟩

/-- Non-example (genus one, the arc clause). The round circle of the example of genus one is
turned in its second complex coordinate, which is multiplied by `(-3 - 4i) / 5`. The turned
circle again crosses the Clifford torus in two points, but between them the angle of its second
coordinate passes `π`, where the lower circle `u ↦ (u, -1) / √2` lies: its arc in the lower
solid torus bounds no disc with an arc of the torus off the lower circle. So the lower circle
is compatible with this knot for no upper circle and no basepoints. -/
theorem not_isKnotDiagram_clifford_torus_turned
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hK : IsTurnedCliffordCircle K) :
    ¬ IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K := by
  have h : K = Knot.cliffordTurnedUnknot := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext ((hK t).trans (Knot.coe_cliffordTurnedUnknot t).symm)
  rw [h]
  exact not_isKnotDiagram_cliffordTurnedUnknot hα

/-- Non-example, sharpened (the diagram is pointed and the knot meets the torus in the
basepoints). For the turned circle take as basepoints its two points on the Clifford torus,
`w = (1, (-4 + 3i) / 5) / √2` (at `t = π`) and `z = (i, (-3 - 4i) / 5) / √2` (at `t = 0`). The
data are no diagram of the knot, although the knot is an unknot, with either basepoint the
standard circles form a pointed Heegaard diagram, the basepoints are distinct and the knot meets
the torus exactly in them. -/
theorem not_isKnotDiagram_clifford_torus_turned_and_isPointedHeegaardDiagram
    (hc : IsCliffordCircles α β)
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, -4 / (5 * √2), 3 / (5 * √2)])
    (hz : (z : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, -3 / (5 * √2), -4 / (5 * √2)])
    (hK : IsTurnedCliffordCircle K) :
    ¬ IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K ∧
    Knot.unknot.toSphere.IsotopicB K ∧
    IsPointedHeegaardDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ∧
    IsPointedHeegaardDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![z] ∧
    w ≠ z ∧ K.carrier ∩ (lowerSolidTorus ∩ upperSolidTorus) = {w, z} := by
  have h : K = Knot.cliffordTurnedUnknot := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext ((hK t).trans (Knot.coe_cliffordTurnedUnknot t).symm)
  obtain ⟨⟨hpw, hpz⟩, -, hdis, hint, -⟩ :=
    isKnotDiagram_clauses_cliffordTurnedUnknot rfl rfl hc.1 hc.2 hw hz
  have hrange : ∀ b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, range ![b] = {b} := fun b => by
    ext y
    simp [eq_comm]
  rw [hrange, hrange] at hdis hint
  rw [h]
  exact ⟨not_isKnotDiagram_cliffordTurnedUnknot hc.1,
    Knot.isotopic_unknot_toSphere_cliffordTurnedUnknot, hpw, hpz, disjoint_singleton.1 hdis,
    hint.trans (union_singleton.trans (pair_comm z w))⟩

/-- Non-example, sharpened (the knot crosses the torus as a diagram asks). With the basepoints
of the preceding test the data are no diagram of the turned circle, although the knot passes
from the lower to the upper solid torus at `w`, at the time `π`, and from the upper to the lower
one at `z`, at the time `0`. -/
theorem not_isKnotDiagram_clifford_torus_turned_and_crosses (hc : IsCliffordCircles α β)
    (hw : (w : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, -4 / (5 * √2), 3 / (5 * √2)])
    (hz : (z : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, -3 / (5 * √2), -4 / (5 * √2)])
    (hK : IsTurnedCliffordCircle K) :
    ¬ IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K ∧
    ∃ ε : ℝ, 0 < ε ∧ K 0 π = w ∧ K 0 0 = z ∧ ∀ u ∈ Ioo 0 ε,
      K 0 (π - u) ∉ upperSolidTorus ∧ K 0 (π + u) ∉ lowerSolidTorus ∧
        K 0 (0 - u) ∉ lowerSolidTorus ∧ K 0 (0 + u) ∉ upperSolidTorus := by
  have h : K = Knot.cliffordTurnedUnknot := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext ((hK t).trans (Knot.coe_cliffordTurnedUnknot t).symm)
  have hzero : Knot.cliffordTurnedUnknot 0 0 = z :=
    Subtype.ext (by rw [Knot.coe_cliffordTurnedUnknot, hz, Knot.cliffordTurnedCircle_zero])
  have hpi : Knot.cliffordTurnedUnknot 0 π = w :=
    Subtype.ext (by rw [Knot.coe_cliffordTurnedUnknot, hw, Knot.cliffordTurnedCircle_pi])
  rw [h]
  refine ⟨not_isKnotDiagram_cliffordTurnedUnknot hc.1, π, pi_pos, hpi, hzero, fun u hu => ?_⟩
  have hsin : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 hu.2
  rw [Knot.cliffordTurnedUnknot_mem_upper_iff, Knot.cliffordTurnedUnknot_mem_lower_iff,
    Knot.cliffordTurnedUnknot_mem_lower_iff, Knot.cliffordTurnedUnknot_mem_upper_iff,
    sin_pi_sub, add_comm π u, sin_add_pi, zero_sub, sin_neg, zero_add]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Non-example, sharpened (the arc in the upper solid torus is fine). The standard circles are
no diagram of the turned circle, whatever the basepoints, although the arc of the knot in the
upper solid torus does bound a disc with an arc of the Clifford torus that misses the upper
circle, as the clause on the upper arcs asks: only the clause on the lower arcs fails. -/
theorem not_isKnotDiagram_clifford_torus_turned_and_exists_upper_disc
    (hc : IsCliffordCircles α β) (hK : IsTurnedCliffordCircle K) :
    ¬ IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K ∧
    ∃ D : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding D ∧ range D ⊆ upperSolidTorus \ circleSet β ∧
      (∀ x : closedBall (0 : ℂ) 1, D x ∈ lowerSolidTorus ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ x : closedBall (0 : ℂ) 1, D x ∈ K.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      K.carrier ∩ upperSolidTorus ⊆ range D := by
  have h : K = Knot.cliffordTurnedUnknot := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext ((hK t).trans (Knot.coe_cliffordTurnedUnknot t).symm)
  obtain ⟨-, -, -, -, D, hD, -, hDH, hDK, hsub⟩ :=
    isKnotDiagram_clauses_cliffordTurnedUnknot rfl rfl hc.1 hc.2
      (w := Knot.cliffordTurnedUnknot 0 π) (z := Knot.cliffordTurnedUnknot 0 0)
      ((Knot.coe_cliffordTurnedUnknot π).trans Knot.cliffordTurnedCircle_pi)
      ((Knot.coe_cliffordTurnedUnknot 0).trans Knot.cliffordTurnedCircle_zero)
  rw [h]
  exact ⟨not_isKnotDiagram_cliffordTurnedUnknot hc.1, D 0, (hD 0).1, (hD 0).2, hDH 0, hDK 0,
    hsub.trans (iUnion_subset fun i => by rw [Subsingleton.elim i 0])⟩

/-- Example (genus one, a knotted knot). On the Clifford torus there are a lower circle, an upper
circle, one basepoint of each kind and a knot that form a diagram of genus one of the 3-sphere,
in which the knot is isotopic to the torus knot `T(3, 2)`, the right-handed trefoil, and so is
not isotopic to the unknot, and the two circles meet in exactly three points. The proof takes
the standard circles sheared along the torus, `Manifold3.TrefoilDiagram.lowerCircle` and
`Manifold3.TrefoilDiagram.upperCircle`, and the torus knot pushed off the torus,
`Manifold3.TrefoilDiagram.knot`. -/
theorem exists_isKnotDiagram_trefoil :
    ∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K ∧
      (Knot.torusKnot 3 2 (by decide)).IsotopicB K ∧ ¬ Knot.unknot.toSphere.IsotopicB K ∧
      (range (α 0) ∩ range (β 0)).ncard = 3 :=
  ⟨fun _ => TrefoilDiagram.lowerCircle, fun _ => TrefoilDiagram.upperCircle, _, _,
    TrefoilDiagram.knot, TrefoilDiagram.isKnotDiagram, TrefoilDiagram.isotopic_torusKnot_knot,
    fun h => Knot.TrefoilTorus.not_isotopic_torusKnot_three_two_unknot _
      (TrefoilDiagram.isotopic_torusKnot_knot.trans h.symm),
    TrefoilDiagram.ncard_range_lowerCircle_inter_range_upperCircle⟩

/-- Non-example (a knotted knot). Some trefoil has a diagram of genus one on the Clifford torus with
one basepoint of each kind, but the standard circles, which present an unknot, are no diagram of it,
whatever the basepoints: the arc of the trefoil in the lower solid torus turns by more than a full
angle in the second complex coordinate, so it is pushed into the torus only across the standard
lower circle. -/
theorem exists_isKnotDiagram_trefoil_and_not_isKnotDiagram_standard :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (Knot.torusKnot 3 2 (by decide)).IsotopicB K ∧
      (∃ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K) ∧
      ∀ (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsCliffordCircles α β →
        ¬ IsKnotDiagram 1 1 lowerSolidTorus upperSolidTorus α β ![w] ![z] K :=
  ⟨TrefoilDiagram.knot, TrefoilDiagram.isotopic_torusKnot_knot,
    ⟨_, _, _, _, TrefoilDiagram.isKnotDiagram⟩,
    fun _ _ _ _ h => Supplements.TrefoilStandardCircles.not_isKnotDiagram h.1⟩

end Clifford

end Manifold3
