import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Covolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Pairings
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Stars
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The orbit space of the figure-eight group as two glued tetrahedra

Sending the barycentric weights of the two ideal tetrahedra to their orbits is a proper surjection
onto the orbit space of the figure-eight group, whose fibres are given by the face pairings.
Hence that orbit space is the quotient of the two tetrahedra without their vertices by the
gluing along their faces.

## Main results

* `isProperMap_toOrbit`
* `toOrbit_eq_iff`
-/

noncomputable section

open Set Topology Matrix Filter
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The weighted points of the two tetrahedra. -/
abbrev WeightedPoint : Type := {p : Fin 2 × (Fin 4 → ℝ) // IsWeight p.2}

/-- The orbit space of the figure-eight group. -/
abbrev OrbitSpace : Type := MulAction.orbitRel.Quotient figureEightGroup UpperHalfSpace3

/-- The point of a weighted point. -/
def cellPoint (p : WeightedPoint) : UpperHalfSpace3 := develop p.1.1 p.1.2

/-- The orbit of a weighted point. -/
def toOrbit (p : WeightedPoint) : OrbitSpace := Quotient.mk'' (cellPoint p)

/-- The point depends continuously on the weights. -/
theorem continuous_cellPoint : Continuous cellPoint := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨i, u⟩, hu⟩
  have hcont : Continuous fun p : WeightedPoint => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hconst : ∀ᶠ p : WeightedPoint in 𝓝 ⟨(i, u), hu⟩, p.1.1 = i :=
    ((isOpen_discrete ({i} : Set (Fin 2))).preimage hcont).mem_nhds rfl
  have hat : Tendsto (fun p : WeightedPoint => p.1.2) (𝓝 ⟨(i, u), hu⟩) (𝓝[{u | IsWeight u}] u) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.comp continuous_subtype_val).continuousAt,
      .of_forall fun p => p.2⟩
  refine ((continuousOn_develop i u hu).tendsto.comp hat).congr' ?_
  filter_upwards [hconst] with p hp
  simp only [Function.comp_apply, cellPoint, hp]

/-- Two points have the same orbit when an element of Riley's group moves one to the other. -/
theorem mk_eq_mk_iff (x y : UpperHalfSpace3) :
    (Quotient.mk'' x : OrbitSpace) = Quotient.mk'' y ↔ ∃ g ∈ riley, toSL g • x = y := by
  rw [Quotient.eq'']
  change x ∈ MulAction.orbit figureEightGroup y ↔ _
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨g, hg, hgγ⟩ := exists_riley_of_mem γ.2
    refine ⟨g⁻¹, inv_mem hg, ?_⟩
    rw [← hγ, map_inv, inv_smul_eq_iff, ← toIsometry_apply, hgγ]
    rfl
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨toIsometry g⁻¹, map_riley ▸ Subgroup.mem_map_of_mem _ (inv_mem hg)⟩, ?_⟩
    change toSL g⁻¹ • toSL g • x = x
    rw [map_inv, inv_smul_smul]

/-- Every orbit meets the two tetrahedra. -/
theorem surjective_toOrbit : Function.Surjective toOrbit := by
  intro y
  induction y using Quotient.inductionOn' with
  | h x =>
    obtain ⟨g, hg, i, u, hu, hx⟩ := exists_mem_develop x
    exact ⟨⟨(i, u), hu⟩, (mk_eq_mk_iff _ _).2 ⟨g, hg, hx⟩⟩

/-- The gluing relation on weighted points. -/
def GlueRel (p q : WeightedPoint) : Prop := Glue p.1 q.1

/-- Weighted points have one orbit exactly when the face pairings relate them. -/
theorem toOrbit_eq_iff (p q : WeightedPoint) :
    toOrbit p = toOrbit q ↔ Relation.EqvGen GlueRel p q := by
  refine (mk_eq_mk_iff _ _).trans ((develop_equiv_iff p.2 q.2).trans ⟨fun h => ?_, fun h => ?_⟩)
  · have key : ∀ a b, Relation.EqvGen Glue a b → a = b ∨ ∃ (ha : IsWeight a.2) (hb : IsWeight b.2),
        Relation.EqvGen GlueRel ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | rel a b hr => exact Or.inr ⟨hr.exists_mem.1, hr.exists_mem.2.1, .rel _ _ hr⟩
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with e | ⟨ha, hb, e⟩
        exacts [Or.inl e.symm, Or.inr ⟨hb, ha, e.symm _ _⟩]
      | trans a b c _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨ha, hb, e⟩
        · exact ih₂
        rcases ih₂ with rfl | ⟨_, hc, e'⟩
        exacts [Or.inr ⟨ha, hb, e⟩, Or.inr ⟨ha, hc, e.trans _ _ _ e'⟩]
    rcases key _ _ h with e | ⟨_, _, e⟩
    · obtain rfl := Subtype.ext e
      exact .refl _
    · exact e
  · induction h with
    | rel a b hr => exact .rel _ _ hr
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm _ _
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- The cusp distance to a non-zero vector is bounded below by the height or its inverse. -/
theorem min_height_le_cuspDistance (x : UpperHalfSpace3) {w : Fin 2 → EisensteinInt} (hw : w ≠ 0) :
    min x.height x.height⁻¹ ≤ cuspDistance x w := by
  have ht := x.height_pos
  rw [cuspDistance_eq]
  by_cases h1 : w 1 = 0
  · have h0 : w 0 ≠ 0 := fun h0 => hw (funext fun a => by fin_cases a <;> assumption)
    refine (min_le_right _ _).trans ?_
    have : (1 : ℝ) ≤ norm (w 0) := by exact_mod_cast one_le_norm h0
    simp [h1, normSq_toComplex, EisensteinInt.norm] at this ⊢
    rw [inv_eq_one_div]
    gcongr
  · refine (min_le_left _ _).trans ?_
    have h : (1 : ℝ) ≤ norm (w 1) := by exact_mod_cast one_le_norm h1
    have h' : x.height ≤ x.height * norm (w 1) := le_mul_of_one_le_right ht.le h
    have : 0 ≤ Complex.normSq (toComplex (w 0) - x.base * toComplex (w 1)) / x.height :=
      div_nonneg (Complex.normSq_nonneg _) ht.le
    rw [normSq_toComplex (w 1)]
    linarith

/-- If a translate of a weighted point lies in a region where heights are within `[c, 1/c]`, no
weight exceeds `1 - min (1/2) (c²/2)`. -/
theorem weight_le_of_height {g : SL(2, EisensteinInt)} {i : Fin 2} {u : Fin 4 → ℝ}
    (hu : IsWeight u) {c : ℝ} (hc : 0 < c)
    (h : c ≤ min (toSL g • develop i u).height (toSL g • develop i u).height⁻¹) (k : Fin 4) :
    u k ≤ 1 - min (1 / 2) (c ^ 2 / 2) := by
  obtain ⟨hd, -⟩ := hu.pos
  have hle := h.trans (min_height_le_cuspDistance _ (mulVec_vertex_ne_zero g i k))
  rw [cuspDistance_smul, cuspDistance_develop i hu k, le_div_iff₀ (Real.sqrt_pos.2 hd)] at hle
  by_cases hk : u k ≤ 1 / 2
  · linarith [min_le_left (1 / 2 : ℝ) (c ^ 2 / 2)]
  have hD : (1 - u k) / 2 ≤ pairSum u := by
    have h0 := hu.nonneg 0; have h1 := hu.nonneg 1; have h2 := hu.nonneg 2; have h3 := hu.nonneg 3
    have hs := hu.sum_eq_one
    simp [Fin.sum_univ_four] at hs
    have hkey : u k * (1 - u k) ≤ pairSum u := by
      unfold pairSum
      fin_cases k <;> simp <;> nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h0 h3,
        mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]
    have h1k : 0 ≤ 1 - u k := by linarith [mul_pos hc (Real.sqrt_pos.2 hd)]
    nlinarith
  have hsq : c ^ 2 * pairSum u ≤ (1 - u k) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hle 2
    rwa [mul_pow, Real.sq_sqrt hd.le] at this
  have hpos : 0 < 1 - u k := lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.2 hd)) hle
  have hfinal : c ^ 2 / 2 ≤ 1 - u k := by
    refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [mul_le_mul_of_nonneg_left hD (sq_nonneg c)]
  linarith [min_le_right (1 / 2 : ℝ) (c ^ 2 / 2)]

/-- The orbit space is Hausdorff. -/
theorem t2Space_orbitSpace : T2Space OrbitSpace :=
  have := properlyDiscontinuous_figureEightGroup
  t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- The orbit space is locally compact. -/
theorem weaklyLocallyCompactSpace_orbitSpace : WeaklyLocallyCompactSpace OrbitSpace := by
  refine ⟨fun y => ?_⟩
  induction y using Quotient.inductionOn' with
  | h x =>
    exact ⟨_, (isCompact_closedBall x 1).image continuous_quotient_mk',
      (isOpenMap_quotient_mk'_mul (Γ := figureEightGroup)).image_mem_nhds
        (Metric.closedBall_mem_nhds x one_pos)⟩

/-- The map to the orbit space is continuous. -/
theorem continuous_toOrbit : Continuous toOrbit := continuous_quotient_mk'.comp continuous_cellPoint

/-- The map to the orbit space is proper: weights near a vertex go to infinity. -/
theorem isProperMap_toOrbit : IsProperMap toOrbit := by
  have := t2Space_orbitSpace
  have := weaklyLocallyCompactSpace_orbitSpace
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_toOrbit, fun K hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  set mk : UpperHalfSpace3 → OrbitSpace := Quotient.mk''
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => mk '' Metric.ball x 1)
    (fun x => isOpenMap_quotient_mk'_mul _ Metric.isOpen_ball) fun y _ => by
      induction y using Quotient.inductionOn' with
      | h x => exact mem_iUnion.2 ⟨x, x, Metric.mem_ball_self one_pos, rfl⟩
  set L := ⋃ x ∈ t, Metric.closedBall x 1
  have hL : IsCompact L := t.isCompact_biUnion fun x _ => isCompact_closedBall x 1
  have hlift : ∀ y ∈ K, ∃ x ∈ L, mk x = y := fun y hy => by
    obtain ⟨x, hxt, z, hz, rfl⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨z, mem_iUnion₂.2 ⟨x, hxt, Metric.ball_subset_closedBall hz⟩, rfl⟩
  have hLne : L.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, hx, -⟩ := hlift y hy
    exact ⟨x, hx⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hL.exists_isMinOn hLne (f := fun x => min x.height x.height⁻¹)
    ((continuous_height.min (continuous_height.inv₀ fun x => x.height_pos.ne')).continuousOn)
  set c := min x₀.height x₀.height⁻¹ with hc
  have hcpos : 0 < c := lt_min x₀.height_pos (inv_pos.2 x₀.height_pos)
  set δ := min (1 / 2) (c ^ 2 / 2) with hδ
  have hδpos : 0 < δ := lt_min one_half_pos (by positivity)
  set S : Set (Fin 2 × (Fin 4 → ℝ)) :=
    univ ×ˢ ((univ.pi fun _ => Icc 0 (1 - δ)) ∩ {u | ∑ k, u k = 1})
  have hS : IsCompact S :=
      isCompact_univ.prod ((isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const))
  have hSW : S ⊆ range (Subtype.val : WeightedPoint → _) := by
    rintro ⟨i, u⟩ ⟨-, hu, hs⟩
    refine ⟨⟨(i, u), fun k => (hu k (mem_univ k)).1, hs, fun k hk => ?_⟩, rfl⟩
    linarith [(hu k (mem_univ k)).2]
  refine ((Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hSW).2
      hS).of_isClosed_subset
    (hK.isClosed.preimage continuous_toOrbit) ?_
  rintro ⟨⟨i, u⟩, hu⟩ hp
  obtain ⟨x, hx, hxe⟩ := hlift _ hp
  obtain ⟨g, -, hgx⟩ := (mk_eq_mk_iff _ _).1 hxe.symm
  refine ⟨mem_univ _, fun k _ => ⟨hu.nonneg k, ?_⟩, hu.sum_eq_one⟩
  refine weight_le_of_height (g := g) (i := i) hu hcpos ?_ k
  rw [show toSL g • develop i u = x from hgx]
  exact hmin hx

/-- The map to the orbit space is a quotient map. -/
theorem isQuotientMap_toOrbit : IsQuotientMap toOrbit :=
  isProperMap_toOrbit.isClosedMap.isQuotientMap continuous_toOrbit surjective_toOrbit

end Canon.UpperHalfSpace3.FigureEight
