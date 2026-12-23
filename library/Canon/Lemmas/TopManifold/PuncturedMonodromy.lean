/-
Monodromies round finitely many points of a closed oriented surface.
-/
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.TopManifold.ROrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Monodromies round the points of a surface

The small circles round finitely many points of a closed oriented surface bound the rest of the
surface.  So the product of the monodromies round these points is one, for every flat bundle over
the rest whose group is commutative.

In the proof the parallel transport is a singular cocycle of the rest.  Relative to the rest, the
fundamental cycle of the surface is homologous to a sum of small triangles round the points.

## Main results

* `TopManifold.exists_oneCocycle_of_transport`: a parallel transport is a cocycle.
* `TopManifold.pow_card_eq_one`: equal monodromies.
-/

open AlgebraicTopology CategoryTheory Opposite Set SingularCochain SingularSimplex Topology
open scoped Simplicial

noncomputable section

namespace TopManifold

section Transport

variable {V : Type} [TopologicalSpace V] {G : Type*} [CommGroup G]
  {τ : ∀ {x y : V}, Path x y → G}

omit [CommGroup G] in
/-- A parallel transport takes one value on paths with the same points. -/
private theorem transport_congr {x y x' y' : V} (p : Path x y) (q : Path x' y')
    (h : ∀ t, p t = q t) : τ p = τ q := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  exact congrArg _ (Path.ext (funext h))

/-- **A parallel transport** in a commutative group is a cocycle. -/
theorem exists_oneCocycle_of_transport
    (hτ : ∀ {x y z : V} (p : Path x y) (q : Path y z), τ (p.trans q) = τ p * τ q)
    (hτ' : ∀ {x y : V} (p q : Path x y), p.Homotopic q → τ p = τ q) :
    ∃ c ∈ oneCocycles V (Additive G), ∀ {x y : V} (p : Path x y), c (ofPath p) = .ofMul (τ p) := by
  have h (x y : V) (p : Path x y) : τ (edgePath (ofPath p)) = τ p := transport_congr _ _ fun t => by
    change toMap (ofPath p) (stdSimplexHomeomorphUnitInterval.symm t) = p t
    rw [toMap_ofPath]
    congr 1
  refine ⟨fun e => .ofMul (τ (edgePath e)), fun s => ?_, fun p => congrArg _ (h _ _ p)⟩
  rw [δ_eq_ofPath_map_stdEdge s 0 1 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 1 0 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 2 0 1 (by funext i; fin_cases i <;> rfl)]
  beta_reduce
  rw [h, h, h, hτ' _ _ (stdEdge_homotopic.map (toMap s)), Path.map_trans, hτ, ofMul_mul]
  abel

/-- A cocycle vanishes on boundaries. -/
private theorem linearCombination_boundary_eq_zero {A : Type*} [AddCommGroup A]
    {c : (TopCat.toSSet.obj (TopCat.of V)) _⦋1⦌ → A} (hc : c ∈ oneCocycles V A)
    (w : singularChain V 2) :
    Finsupp.linearCombination ℤ c (singularChainBoundary V 2 w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w w' h h' => rw [map_add, map_add, h, h', add_zero]
  | single s n =>
    rw [singularChainBoundary_single_succ, Fin.sum_univ_three]
    have h := congrArg (n • ·) (hc s)
    simp only [smul_zero, smul_add, smul_sub] at h
    simpa [sub_eq_add_neg] using h

end Transport

/-- The point of the unit circle after `t` turns. -/
private def circlePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

private theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

private theorem inner_circlePoint (s t : ℝ) :
    inner ℝ (circlePoint s) (circlePoint t) = Real.cos (2 * Real.pi * (s - t)) := by
  rw [mul_sub, Real.cos_sub]
  simp [circlePoint, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The points of a short arc are on one side of a line. -/
private theorem inner_circlePoint_pos {t₀ t₁ s : ℝ} (h : abs (t₁ - t₀) < 1 / 2) (hs : s ∈ Icc 0 1) :
    0 < inner ℝ (circlePoint ((1 - s) * t₀ + s * t₁)) (circlePoint ((t₀ + t₁) / 2)) := by
  rw [inner_circlePoint]
  have h1 : abs ((s - 1 / 2) * (t₁ - t₀)) < 1 / 4 := by
    rw [abs_mul]
    have h2 : abs (s - 1 / 2) ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    nlinarith [abs_nonneg (s - 1 / 2), abs_nonneg (t₁ - t₀)]
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have hpi := Real.pi_pos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith

section Circle

variable {S : Type} [TopologicalSpace S] {F : Finset S} {φ : EuclideanSpace ℝ (Fin 2) → S}
  (hφ : Continuous φ) (hF : ∀ v, φ v ∈ F → v = 0)

/-- The circle round a point, in the complement of the finite set. -/
private def circleMap : C(ℝ, {z : S // z ∉ F}) where
  toFun t := ⟨φ (circlePoint t), fun h => by
    have h1 := inner_circlePoint t t
    rw [hF _ h, inner_zero_left, sub_self, mul_zero, Real.cos_zero] at h1
    exact zero_ne_one h1⟩
  continuous_toFun := (hφ.comp continuous_circlePoint).subtype_mk _

/-- On a chord of the circle a cocycle has the same value as on the arc. -/
private theorem exists_chord {A : Type*} [AddCommGroup A]
    {c : (TopCat.toSSet.obj (TopCat.of {z : S // z ∉ F})) _⦋1⦌ → A} (hc : c ∈ oneCocycles _ A)
    {t₀ t₁ : ℝ} (h : abs (t₁ - t₀) < 1 / 2) :
    ∃ e : (TopCat.toSSet.obj (TopCat.of {z : S // z ∉ F})) _⦋1⦌,
      (∀ s : stdSimplex ℝ (Fin 2), (toMap e s : {z : S // z ∉ F}).1 =
        φ (affine ![circlePoint t₀, circlePoint t₁] s)) ∧
      c e = c (seg (circleMap hφ hF) t₀ t₁) := by
  have h0 (r s : unitInterval) : φ ((1 - (r : ℝ)) • ((1 - (s : ℝ)) • circlePoint t₀ +
      (s : ℝ) • circlePoint t₁) + (r : ℝ) • circlePoint ((1 - (s : ℝ)) * t₀ + s * t₁)) ∉ F := by
    intro h1
    have h2 := congrArg (fun v => inner ℝ v (circlePoint ((t₀ + t₁) / 2))) (hF _ h1)
    simp only [inner_add_left, inner_smul_left, inner_zero_left, conj_trivial] at h2
    have h3 := inner_circlePoint_pos h (s := 0) (by simp)
    have h4 := inner_circlePoint_pos h (s := 1) (by simp)
    have h5 := inner_circlePoint_pos h s.2
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h3 h4
    have h6 := convex_Ioi (0 : ℝ) h3 h4 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))
    have h7 := convex_Ioi (0 : ℝ) h6 h5 (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel 1 (r : ℝ))
    exact (ne_of_gt h7) h2
  let g := circleMap hφ hF
  let H : C(unitInterval × unitInterval, {z : S // z ∉ F}) :=
    ⟨fun x => ⟨_, h0 x.1 x.2⟩, by
      have := continuous_circlePoint
      refine Continuous.subtype_mk (hφ.comp ?_) _
      fun_prop⟩
  let γ₀ : Path (g t₀) (g t₁) := {
    toFun s := H (0, s)
    source' := Subtype.ext (by simp [H, g, circleMap])
    target' := Subtype.ext (by simp [H, g, circleMap]) }
  let γ₁ : Path (g t₀) (g t₁) := {
    toFun s := H (1, s)
    source' := Subtype.ext (by simp [H, g, circleMap])
    target' := Subtype.ext (by simp [H, g, circleMap]) }
  have h1 : γ₀.Homotopic γ₁ := ⟨{
    toContinuousMap := H
    map_zero_left := fun s => rfl
    map_one_left := fun s => rfl
    prop' := fun r s hs => Subtype.ext (by
      have h2 (v : EuclideanSpace ℝ (Fin 2)) : (1 - (r : ℝ)) • v + (r : ℝ) • v = v := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rcases hs with rfl | rfl <;> simp [γ₀, H, h2]) }⟩
  have h3 : seg g t₀ t₁ = ofPath γ₁ := seg_eq_ofPath g t₀ t₁ γ₁ fun s => Subtype.ext (by
    change φ (circlePoint _) = φ ((1 - ((1 : unitInterval) : ℝ)) • _ +
      ((1 : unitInterval) : ℝ) • circlePoint _)
    simp)
  refine ⟨ofPath γ₀, fun s => ?_, (map_ofPath_eq_of_homotopic hc h1).trans (congrArg c h3.symm)⟩
  rw [toMap_ofPath]
  simp [γ₀, H, affine_pair]

/-- The equilateral triangle in the unit circle. -/
private def trianglePoint (i : Fin 3) : EuclideanSpace ℝ (Fin 2) := circlePoint ((i : ℕ) / 3)

/-- The equilateral triangle, read through a map. -/
private def triangle : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌ :=
  affineSimplex ⟨φ, hφ⟩ trianglePoint

/-- A cocycle has the same value on the boundary of the triangle as on the circle. -/
private theorem exists_boundary_triangle {A : Type*} [AddCommGroup A]
    {c : (TopCat.toSSet.obj (TopCat.of {z : S // z ∉ F})) _⦋1⦌ → A} (hc : c ∈ oneCocycles _ A) :
    ∃ b : singularChain {z : S // z ∉ F} 1,
      singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ b =
        singularChainBoundary S 2 (Finsupp.single (triangle hφ) 1) ∧
      Finsupp.linearCombination ℤ c b = c (seg (circleMap hφ hF) 0 1) := by
  have h3 (t₀ t₁ : ℝ) (i : Fin 3) (h0 : trianglePoint ∘ i.succAbove =
      ![circlePoint t₀, circlePoint t₁]) (h1 : abs (t₁ - t₀) < 1 / 2) :
      ∃ e : (TopCat.toSSet.obj (TopCat.of {z : S // z ∉ F})) _⦋1⦌,
        singularSimplexMap 1 ⟨Subtype.val, continuous_subtype_val⟩ e =
          (TopCat.toSSet.obj (TopCat.of S)).δ i (triangle hφ) ∧
        c e = c (seg (circleMap hφ hF) t₀ t₁) := by
    obtain ⟨e, he, he'⟩ := exists_chord hφ hF hc h1
    refine ⟨e, ext_toMap fun s => ?_, he'⟩
    rw [triangle, δ_affineSimplex, h0, toMap_singularSimplexMap]
    exact he s
  obtain ⟨e₀, h0, h0'⟩ := h3 (1 / 3) (2 / 3) 0 (by
    funext j
    fin_cases j <;> simp [trianglePoint]) (by norm_num)
  obtain ⟨e₁, h1, h1'⟩ := h3 1 (2 / 3) 1 (by
    funext j
    fin_cases j <;> simp [trianglePoint, circlePoint]) (by norm_num [abs_lt])
  obtain ⟨e₂, h2, h2'⟩ := h3 0 (1 / 3) 2 (by
    funext j
    fin_cases j
    · simp [trianglePoint]
    · change circlePoint (((1 : ℕ) : ℝ) / 3) = circlePoint (1 / 3)
      simp) (by norm_num)
  refine ⟨Finsupp.single e₀ 1 - Finsupp.single e₁ 1 + Finsupp.single e₂ 1, ?_, ?_⟩
  · rw [map_add, map_sub, singularChainPush_single, singularChainPush_single,
      singularChainPush_single, h0, h1, h2, singularChainBoundary_single_succ, Fin.sum_univ_three]
    simp [sub_eq_add_neg]
  · have h4 := map_seg_add hc (circleMap hφ hF) 0 (1 / 3) 1
    have h5 := map_seg_add hc (circleMap hφ hF) (1 / 3) 1 (2 / 3)
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, h0', h1', h2', h4, h5]
    abel

end Circle

/-- The equilateral triangle represents the orientation of a chart. -/
private theorem isOrientationCycleAt_triangle {S : Type} [TopologicalSpace S]
    {φ : EuclideanSpace ℝ (Fin 2) → S} (hφ : IsOpenEmbedding φ) :
    IsOrientationCycleAt (⇑(hφ.toOpenPartialHomeomorph φ).symm)
      (Finsupp.single (triangle hφ.continuous) 1) (φ 0) := by
  have h1 : trianglePoint 1 = WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2] := by
    have h1 : 2 * Real.pi * (((1 : Fin 3) : ℕ) / 3) = Real.pi - Real.pi / 3 := by
      rw [Fin.val_one, Nat.cast_one]
      ring
    rw [trianglePoint, circlePoint, h1, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
  have h2 : trianglePoint 2 = WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)] := by
    have h1 : 2 * Real.pi * (((2 : Fin 3) : ℕ) / 3) = Real.pi / 3 + Real.pi := by
      rw [Fin.val_two, Nat.cast_ofNat]
      ring
    rw [trianglePoint, circlePoint, h1, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
  have h3 : trianglePoint 0 = WithLp.toLp 2 ![1, 0] := by simp [trianglePoint, circlePoint]
  have h0 : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      fun i : Fin 2 => trianglePoint i.succ - trianglePoint 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    have h4 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    simp [Module.Basis.toMatrix_apply, h1, h2, h3]
    nlinarith
  have hli : LinearIndependent ℝ fun i : Fin 2 => trianglePoint i.succ - trianglePoint 0 := by
    by_contra h
    exact h0.ne' (AlternatingMap.map_linearDependent _ _ h)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ⇑b = fun i : Fin 2 => trianglePoint i.succ - trianglePoint 0 :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨_, trianglePoint, fun t => ?_, ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩, b,
    ?_, fun _ _ => rfl, fun _ => ?_, ?_, congrFun hb, hb ▸ h0, .refl _ _⟩
  · exact (mem_univ (affine trianglePoint t) :)
  · exact (hφ.toOpenPartialHomeomorph φ).map_source (mem_univ 0)
  · exact (by norm_num : (0 : ℝ) < 1 / 3)
  · refine Eq.trans ?_ ((hφ.toOpenPartialHomeomorph φ).left_inv (mem_univ 0)).symm
    rw [affine_apply, Fin.sum_univ_three, h1, h2, h3]
    change (1 / 3 : ℝ) • _ + (1 / 3 : ℝ) • _ + (1 / 3 : ℝ) • _ = _
    ext i
    fin_cases i <;> norm_num

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- **Equal monodromies** `ε` round the points of a finite set `F` of a closed oriented surface have
the product one.  Here `τ` is the parallel transport in a commutative group along the paths off
`F`. -/
theorem pow_card_eq_one (hS : Nonempty (ROrientation ℤ 2 S))
    (hS' : ∀ x : S, ∃ φ : EuclideanSpace ℝ (Fin 2) → S, IsOpenEmbedding φ ∧ x ∈ range φ)
    (F : Finset S) {G : Type*} [CommGroup G] {τ : ∀ {x y : {z : S // z ∉ F}}, Path x y → G}
    (hτ : ∀ {x y z : {z : S // z ∉ F}} (p : Path x y) (q : Path y z), τ (p.trans q) = τ p * τ q)
    (hτ' : ∀ {x y : {z : S // z ∉ F}} (p q : Path x y), p.Homotopic q → τ p = τ q) {ε : G}
    (hε : ∀ φ : EuclideanSpace ℝ (Fin 2) → S, IsOpenEmbedding φ → φ 0 ∈ F →
      ∀ {x : {z : S // z ∉ F}} (p : Path x x),
        (∀ t, (p t : S) = φ (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t),
          Real.sin (2 * Real.pi * t)])) → (∀ v, φ v ∈ F → v = 0) → τ p = ε) :
    ε ^ F.card = 1 := by
  obtain ⟨o⟩ := hS
  obtain ⟨c, hc, hcτ⟩ := exists_oneCocycle_of_transport hτ hτ'
  let ι : C({z : S // z ∉ F}, S) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the orientation on chains
  have hchart (x : S) : ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (1 + 1))),
      x ∈ e.source := by
    obtain ⟨φ, hφ, v, rfl⟩ := hS' x
    exact ⟨(hφ.toOpenPartialHomeomorph φ).symm,
      (hφ.toOpenPartialHomeomorph φ).map_source (mem_univ v)⟩
  obtain ⟨O, hO, -⟩ := exists_isOrientation_of_isLocallyConsistent hchart
    (fun x => (o.toFun x).span_eq_top) fun x => by
      obtain ⟨U, hU, hx, z, -, hz⟩ := o.locally_consistent x
      exact ⟨U, hU, hx, z, hz⟩
  -- small charts round the points of the finite set
  have hsmall (p : S) (hp : p ∈ F) : ∃ φ : EuclideanSpace ℝ (Fin 2) → S,
      IsOpenEmbedding φ ∧ φ 0 = p ∧ ∀ v, φ v ∈ F → v = 0 := by
    classical
    obtain ⟨φ, hφ, v, rfl⟩ := hS' p
    obtain ⟨r, hr, hv⟩ := Metric.isOpen_iff.1
      ((F.erase (φ v)).finite_toSet.isClosed.isOpen_compl.preimage hφ.continuous) v (by simp)
    let e := OpenPartialHomeomorph.univBall v r
    have he := e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source v r)
    refine ⟨φ ∘ e, hφ.comp he, congrArg φ (OpenPartialHomeomorph.univBall_apply_zero v r),
      fun w hw => he.injective ?_⟩
    have h1 : e w ∈ Metric.ball v r := OpenPartialHomeomorph.univBall_target v hr ▸
      e.map_source (OpenPartialHomeomorph.univBall_source v r ▸ mem_univ w)
    have h2 : φ (e w) ∉ F.erase (φ v) := hv h1
    rw [Finset.mem_erase, not_and', not_not] at h2
    exact (hφ.injective (h2 hw)).trans (OpenPartialHomeomorph.univBall_apply_zero v r).symm
  -- the circles
  have hloop (φ : EuclideanSpace ℝ (Fin 2) → S) (hφ : IsOpenEmbedding φ) (h0 : φ 0 ∈ F)
      (hF : ∀ v, φ v ∈ F → v = 0) :
      c (seg (circleMap hφ.continuous hF) 0 1) = .ofMul ε := by
    let g := circleMap hφ.continuous hF
    let p : Path (g 0) (g 0) := {
      toFun t := g t
      source' := rfl
      target' := Subtype.ext (by simp [g, circleMap, circlePoint]) }
    rw [seg_eq_ofPath g 0 1 p fun t => by simp [p], hcτ, hε φ hφ h0 p (fun t => rfl) hF]
  have hneg (p : S) (hp : p ∈ F) : -(Additive.ofMul ε) = .ofMul ε := by
    obtain ⟨φ, hφ, rfl, hF⟩ := hsmall p hp
    let R : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := {
      toFun v := WithLp.toLp 2 ![v 0, -v 1]
      invFun v := WithLp.toLp 2 ![v 0, -v 1]
      left_inv v := by ext i; fin_cases i <;> simp
      right_inv v := by ext i; fin_cases i <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    have hR : R 0 = 0 := by ext i; fin_cases i <;> simp [R]
    have hF' (v) (hv : (φ ∘ R) v ∈ F) : v = 0 := R.injective ((hF _ hv).trans hR.symm)
    have h1 := hloop (φ ∘ R) (hφ.comp R.isOpenEmbedding) (by rwa [Function.comp_apply, hR]) hF'
    have h2 : seg (circleMap (hφ.comp R.isOpenEmbedding).continuous hF') 0 1 =
        seg (circleMap hφ.continuous hF) 1 0 := ext_toMap fun s => Subtype.ext (by
      change φ (R (circlePoint (affine ![0, 1] s))) = φ (circlePoint (affine ![1, 0] s))
      rw [affine_pair, affine_pair]
      have h3 : 2 * Real.pi * (1 - s 1) = 2 * Real.pi - 2 * Real.pi * s 1 := by ring
      simp [R, circlePoint, h3, Real.cos_two_pi_sub, Real.sin_two_pi_sub])
    have h3 := map_seg_add hc (circleMap hφ.continuous hF) 0 1 0
    rw [map_seg_self hc, hloop φ hφ hp hF, ← h2, h1] at h3
    exact neg_eq_of_add_eq_zero_left h3.symm
  -- the triangles
  have htri (p : S) (hp : p ∈ F) : ∃ (z : singularChain S 2) (b : singularChain {z : S // z ∉ F} 1),
      O z p ∧ (∀ q ∈ F, q ≠ p → z ∈ singularChainsIn S {q}ᶜ 2) ∧
      singularChainPush 1 ι b = singularChainBoundary S 2 z ∧
      Finsupp.linearCombination ℤ c b = .ofMul ε := by
    obtain ⟨φ, hφ, rfl, hF⟩ := hsmall p hp
    obtain ⟨b, hb, hb'⟩ := exists_boundary_triangle hφ.continuous hF hc
    obtain ⟨e, he, he'⟩ := hO (φ 0)
    have h1 := (isOrientationCycleAt_iff_chartOrientationSign_smul two_ne_zero
      ((hφ.toOpenPartialHomeomorph φ).map_source (mem_univ 0)) he _).1
        (isOrientationCycleAt_triangle hφ)
    generalize chartOrientationSign _ e (φ 0) = u at h1
    refine ⟨_, (u : ℤ) • b, (he' _ he _).2 h1, fun q hq hqp => ?_, ?_, ?_⟩
    · refine Submodule.smul_mem (singularChainsIn S {q}ᶜ 2) (u : ℤ)
        (single_mem_singularChainsIn_of_forall_mem (S := {q}ᶜ) (triangle hφ.continuous)
          (fun t (h2 : φ (affine trianglePoint t) = q) => hqp ?_) 1)
      exact h2.symm.trans (congrArg φ (hF _ (by rwa [h2])))
    · rw [map_smul, hb]
      exact (map_smul _ _ _).symm
    · rw [map_smul, hb', hloop φ hφ hp hF]
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simpa using hneg _ hp
  choose! z b h1 h2 h3 h4 using htri
  -- their sum and the fundamental cycle are homologous relative to the complement of the set
  have hz : IsOrientedFundamentalChain O (F : Set S) (∑ p ∈ F, z p) := by
    classical
    refine ⟨?_, fun p hp => hO.of_homologousRel (h1 p hp) ⟨0, ∑ q ∈ F.erase p, z q, ?_, ?_⟩⟩
    · rw [map_sum]
      exact Submodule.sum_mem _ fun p hp => h3 p hp ▸
        singularChainPush_mem_singularChainsIn_of_forall 1 ι (fun x => x.2) (b p)
    · exact Submodule.sum_mem _ fun q hq =>
        h2 q (Finset.mem_of_mem_erase hq) p hp (Finset.ne_of_mem_erase hq).symm
    · rw [map_zero, ← Finset.add_sum_erase F z hp]
      abel
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO isCompact_univ
  have h5 : singularChainBoundary S 2 z₀ = 0 := Finsupp.support_eq_empty.1
    (Finset.eq_empty_of_forall_notMem fun σ hσ =>
      (mem_singularChainsIn_iff _).1 hz₀.1 σ hσ (stdSimplex.vertex 0) (mem_univ _))
  obtain ⟨w, u, hu, hw⟩ := (hz₀.mono (subset_univ _)).homologousRel hO F.finite_toSet.isCompact hz
  obtain ⟨u', rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := ι) IsEmbedding.subtypeVal
    (c := u) (by rwa [show range ι = (F : Set S)ᶜ from Subtype.range_val])
  have h6 : ∑ p ∈ F, b p = singularChainBoundary _ 2 u' := by
    refine singularChainPush_injective 1 (f := ι) Subtype.val_injective ?_
    have h7 := singularChainBoundary_singularChainBoundary 1 w
    rw [hw, map_sub, map_sub, h5, sub_zero, sub_eq_zero, singularChainBoundary_singularChainPush,
      map_sum] at h7
    rw [map_sum, ← h7]
    exact Finset.sum_congr rfl h3
  have h8 := linearCombination_boundary_eq_zero hc u'
  rw [← h6, map_sum, Finset.sum_congr rfl h4, Finset.sum_const] at h8
  exact h8

end TopManifold
