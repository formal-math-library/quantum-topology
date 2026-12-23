/-
The signs of a map to the circle along edges on the tori of families of circles.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.EdgeTurns
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.EdgeSigns

/-!
# Windings along edges

The product of the values of a map to the circle on the entries of a tuple is a map on the symmetric
product.  Its signs along the edges of a disc are read from one angle on the whole disc.  Two edges
on the torus of a family of circles with the same ends form a loop, and the ratio of their signs is
the parity of the winding of this loop, a combination of the windings along the circles.

The names are in the namespace `RefinedNotions.SignedNaturality.EdgeSigns`.

## Main definitions

* `edgeMap`: the map to the circle along the edges of one family of circles.
* `IsMapOver`: maps to the circle over each other, for circles over each other.

## Main results

* `IsEdge.exists_winding`: the winding of two edges with the same ends.
* `IsEdge.exists_winding_over`: the same for two edges with ends over each other.
* `edgeSign_edgeMap_eq`: the ratio of their signs.
-/

open Set Function Metric HeegaardFloer FloerAnalysis Bruschlinsky
open scoped Real

noncomputable section

namespace RefinedNotions.SignedNaturality.EdgeSigns

theorem halfSign_exp_add (θ : ℝ) (m : ℤ) :
    halfSign (Circle.exp ((θ + m * (2 * π)) / 2)) =
      m.negOnePow * halfSign (Circle.exp (θ / 2)) := by
  obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
  · rw [Int.negOnePow_even _ (even_two_mul k), one_mul,
      show (θ + ((2 * k : ℤ) : ℝ) * (2 * π)) / 2 = θ / 2 + k * (2 * π) by push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · rw [Int.negOnePow_odd _ ⟨k, rfl⟩,
      show (θ + ((2 * k + 1 : ℤ) : ℝ) * (2 * π)) / 2 = θ / 2 + k * (2 * π) + π by push_cast; ring,
      Circle.exp_add, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.coe_mul,
      Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one, halfSign_neg (Circle.coe_ne_zero _),
      neg_one_mul]

/-! ### Common vertices of edges -/

theorem arc_disc_start : arc true (-1) 1 (-1) = arc false (-1) 1 (-1) :=
  Subtype.ext ((coe_arc_bottom (by norm_num) le_rfl).trans
    (coe_arc_bottom (by norm_num) le_rfl).symm)

theorem arc_disc_stop : arc true (-1) 1 1 = arc false (-1) 1 1 :=
  Subtype.ext ((coe_arc_top le_rfl (by norm_num)).trans (coe_arc_top le_rfl (by norm_num)).symm)

theorem arc_triangle_start : arc true (-1) 1 (-1) = arc false (-1) 0 (-1) :=
  Subtype.ext ((coe_arc_bottom (by norm_num) le_rfl).trans
    (coe_arc_bottom (by norm_num) (by norm_num)).symm)

theorem arc_triangle_middle : arc false (-1) 0 0 = arc false 0 1 0 :=
  Subtype.ext ((coe_arc_eq (w := -1) le_rfl (by norm_num) (by norm_num) ⟨by norm_num, le_rfl⟩
    (by simp) (by simp) (by simp)).trans (coe_arc_eq (by norm_num) (by norm_num) le_rfl
      ⟨le_rfl, by norm_num⟩ (by simp) (by simp) (by simp)).symm)

theorem arc_triangle_stop : arc true (-1) 1 1 = arc false 0 1 1 :=
  Subtype.ext ((coe_arc_top le_rfl (by norm_num)).trans
    (coe_arc_top (by norm_num) (by norm_num)).symm)

/-! ### The map along the edges of a family -/

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The map to the circle along the edges on the torus of `a`: the product of the values of `W`, if
`a` belongs to `A`. -/
def edgeMap (W : C(S, Circle)) (A : Set (Fin d → Circle → S)) (a : Fin d → Circle → S) :
    C(torus (range ∘ a), Circle) :=
  open scoped Classical in if a ∈ A then (ClassExistence.productMap W).restrict _ else 1

variable {a : Fin d → Circle → S} {W : C(S, Circle)} {A : Set (Fin d → Circle → S)}

theorem edgeMap_congr {B : Set (Fin d → Circle → S)} (h : a ∈ A ↔ a ∈ B) :
    edgeMap W A a = edgeMap W B a := by
  by_cases ha : a ∈ A
  · rw [edgeMap, if_pos ha, edgeMap, if_pos (h.1 ha)]
  · rw [edgeMap, if_neg ha, edgeMap, if_neg (mt h.2 ha)]

variable {p q : SymmetricProductSpace S d} {b : Bool} {s t : ℝ}
  {Q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → Prop}
  (h : IsEdge Q (torus (range ∘ a)) b s t p q)

include h

theorem edgeSign_edgeMap_of_notMem (ha : a ∉ A)
    (φ : Quot fun a b : {u // Q u} => ContinuousMap.HomotopicWith a.1 b.1 Q) :
    edgeSign h (edgeMap W A a) φ = 1 := by
  obtain ⟨u, hu⟩ := φ
  rw [edgeMap, if_neg ha]
  exact (rootSign_eq (V := fun _ => 1) continuous_const (fun _ => by simp) s t).trans
    (Int.units_mul_self _)

theorem edgeSign_edgeMap_of_mem (ha : a ∈ A)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q u)
    {Θ : C(closedBall (0 : ℂ) 1, ℝ)}
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z)) :
    edgeSign h (edgeMap W A a) (Quot.mk _ ⟨u, hu⟩) =
      halfSign (Circle.exp (Θ (arc b s t s) / 2)) *
        halfSign (Circle.exp (Θ (arc b s t t) / 2)) := by
  rw [edgeMap, if_pos ha]
  refine rootSign_eq (V := fun r => Circle.exp (Θ (arc b s t r) / 2)) (by fun_prop) (fun r => ?_)
    s t
  rw [sq, ← Circle.coe_mul, ← Circle.exp_add, add_halves, hΘ]
  rfl

/-- The sign of an edge and of its image under a map of symmetric products. -/
theorem edgeSign_edgeMap_comp {S' : Type*} [TopologicalSpace S'] {d' : ℕ}
    {F : C(SymmetricProductSpace S d, SymmetricProductSpace S' d')} {V : C(S', Circle)}
    (hF : ∀ q, ClassExistence.productMap V (F q) = ClassExistence.productMap W q)
    {a' : Fin d' → Circle → S'} {B : Set (Fin d' → Circle → S')} (ha : a ∈ A ↔ a' ∈ B)
    {p' q' : SymmetricProductSpace S' d'}
    {Q' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d') → Prop}
    (h' : IsEdge Q' (torus (range ∘ a')) b s t p' q')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q u) (hu' : Q' (F.comp u)) :
    edgeSign h' (edgeMap V B a') (Quot.mk _ ⟨F.comp u, hu'⟩) =
      edgeSign h (edgeMap W A a) (Quot.mk _ ⟨u, hu⟩) := by
  by_cases hA : a ∈ A
  · obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u)
    rw [edgeSign_edgeMap_of_mem h hA hu hΘ,
      edgeSign_edgeMap_of_mem h' (ha.1 hA) hu' fun z => (hΘ z).trans (hF _).symm]
  · rw [edgeSign_edgeMap_of_notMem h hA, edgeSign_edgeMap_of_notMem h' (mt ha.2 hA)]

/-- The signs of two edges when a map to the circle has equal values at their first ends, and the
angle increases along the first one by `l` turns more. -/
theorem edgeSign_edgeMap_eq {S' : Type*} [TopologicalSpace S'] {d' : ℕ} {V : C(S', Circle)}
    {a' : Fin d' → Circle → S'} {B : Set (Fin d' → Circle → S')} (ha : a ∈ A) (ha' : a' ∈ B)
    {p' q' : SymmetricProductSpace S' d'}
    {Q' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d') → Prop}
    (h' : IsEdge Q' (torus (range ∘ a')) b s t p' q')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q' u) (hu₀ : Q u₀)
    (hp : ClassExistence.productMap V p' = ClassExistence.productMap W p) {l : ℤ}
    (hl : ∀ Θ Θ₀ : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap V (u z)) →
      (∀ z, Circle.exp (Θ₀ z) = ClassExistence.productMap W (u₀ z)) →
      Θ (arc b s t t) - Θ (arc b s t s) - (Θ₀ (arc b s t t) - Θ₀ (arc b s t s)) = l * (2 * π)) :
    edgeSign h' (edgeMap V B a') (Quot.mk _ ⟨u, hu⟩) =
      l.negOnePow * edgeSign h (edgeMap W A a) (Quot.mk _ ⟨u₀, hu₀⟩) := by
  obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap V).comp u)
  obtain ⟨Θ₀, hΘ₀⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u₀)
  have hl := hl Θ Θ₀ hΘ hΘ₀
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((((hΘ _).trans (congrArg (ClassExistence.productMap V)
    (h'.start u hu))).trans (hp.trans (congrArg (ClassExistence.productMap W)
      (h.start u₀ hu₀)).symm)).trans (hΘ₀ (arc b s t s)).symm)
  have ht : Θ (arc b s t t) = Θ₀ (arc b s t t) + (m + l : ℤ) * (2 * π) := by
    rw [hm] at hl
    push_cast
    linarith
  rw [edgeSign_edgeMap_of_mem h' ha' hu hΘ, edgeSign_edgeMap_of_mem h ha hu₀ hΘ₀, hm, ht,
    halfSign_exp_add, halfSign_exp_add, Int.negOnePow_add]
  exact (by decide : ∀ m l x y : ℤˣ, m * x * (m * l * y) = l * (x * y)) _ _ _ _

/-- The points of an edge on the torus of a family of circles have continuous angles. -/
theorem IsEdge.exists_angles [T2Space S] [ChartedSpace ℂ S] (hc : CurveFamily.IsCurveFamily a)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q u) :
    ∃ v : Fin d → C(ℝ, ℝ), ∀ r,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (v k r))) = u (arc b s t r) := by
  have h1 : ∀ r, ∃ σ : Fin d → Circle,
      SymmetricProductSpace.mk (fun k => a k (σ k)) = u (arc b s t r) := by
    intro r
    obtain ⟨p, hp, e⟩ := h.mem u hu r
    choose σ hσ using hp
    exact ⟨σ, (congrArg _ (funext hσ)).trans e⟩
  choose σ hσ using h1
  have hσc : Continuous σ := (isClosedEmbedding_mk_curves hc).isInducing.continuous_iff.2
    ((show Continuous fun r => u (arc b s t r) by fun_prop).congr fun r => (hσ r).symm)
  have h2 : ∀ k, ∃ v : C(ℝ, ℝ), ∀ r, Circle.exp (v r) = σ r k := by
    intro k
    obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun r => σ r k, (continuous_apply k).comp hσc⟩ 0 (Complex.arg (σ 0 k)) (Circle.exp_arg _)
    exact ⟨L, congrFun hL⟩
  choose v hv using h2
  exact ⟨v, fun r => by simp only [hv, hσ]⟩

omit h in
/-- The increase of the angle of a map to the circle along an edge. -/
theorem angle_sub_eq_sum {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {Θ : C(closedBall (0 : ℂ) 1, ℝ)} {v : Fin d → C(ℝ, ℝ)} {H : Fin d → C(ℝ, ℝ)}
    (hH : ∀ k θ, Circle.exp (H k θ) = W (a k (Circle.exp θ)))
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z))
    (hv : ∀ r, SymmetricProductSpace.mk (fun k => a k (Circle.exp (v k r))) = u (arc b s t r)) :
    Θ (arc b s t t) - Θ (arc b s t s) = ∑ k, (H k (v k t) - H k (v k s)) := by
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun r => Θ (arc b s t r))
    (G := fun r => ∑ k, H k (v k r)) (by fun_prop) (by fun_prop) fun r => by
      rw [hΘ, ← hv, ClassExistence.productMap_mk]
      exact ((map_sum Circle.expHom _ _).trans
        (congrArg _ (funext fun k => hH k (v k r)))).symm
  rw [hm, hm, Finset.sum_sub_distrib]
  ring

section Over

variable {S' : Type*} [TopologicalSpace S'] {d' : ℕ} {a' : Fin d' → Circle → S'}
  {j : Fin d → Fin d'}

/-- The circles of `a'` with the numbers `j k` lie over those of `a`.  A map `W'` to the circle *is
over* `W` on them when it has the same values there and is trivial on the other circles of `a'`. -/
def IsMapOver (j : Fin d → Fin d') (a : Fin d → Circle → S) (a' : Fin d' → Circle → S')
    (W : C(S, Circle)) (W' : C(S', Circle)) : Prop :=
  (∀ k θ, W' (a' (j k) θ) = W (a k θ)) ∧ ∀ k ∉ range j, ∀ θ, W' (a' k θ) = 1

omit h in
theorem isMapOver_id (W : C(S, Circle)) : IsMapOver id a a W W :=
  ⟨fun _ _ => rfl, fun k hk => (hk ⟨k, rfl⟩).elim⟩

variable [T2Space S'] [ChartedSpace ℂ S'] (hc' : CurveFamily.IsCurveFamily a') {i : S → S'}
  (hi : ∀ k θ, a' (j k) θ = i (a k θ))

include hc' hi

omit h [T2Space S'] in
/-- Points over each other on circles over each other have equal parameters. -/
theorem param_eq_of_points {σ' : Fin d' → Circle} {σ : Fin d → Circle}
    (hσ : ∀ x ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk fun k => a k (σ k)),
      i x ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk fun k => a' k (σ' k)))
    (k : Fin d) : σ' (j k) = σ k := by
  have h := hσ (a k (σ k)) (by simp [SymmetricProductSpace.points_mk])
  rw [← hi, SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at h
  obtain ⟨m, hm⟩ := h
  obtain rfl : m = j k := by
    by_contra hne
    exact disjoint_left.1 (hc'.disjoint hne) ⟨σ' m, rfl⟩ ⟨σ k, hm.symm⟩
  exact hc'.injective _ hm

omit h [T2Space S'] in
/-- Maps over each other have equal products at points over each other. -/
theorem IsMapOver.productMap_eq {W' : C(S', Circle)} (hW : IsMapOver j a a' W W') (hj : Injective j)
    {p' : SymmetricProductSpace S' d'} (hp : p ∈ torus (range ∘ a)) (hp' : p' ∈ torus (range ∘ a'))
    (hpp : ∀ x ∈ SymmetricProductSpace.points p, i x ∈ SymmetricProductSpace.points p') :
    ClassExistence.productMap W' p' = ClassExistence.productMap W p := by
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨p', hp', rfl⟩ := hp'
  choose σ hσ using hp
  choose σ' hσ' using hp'
  obtain rfl : (fun k => a k (σ k)) = p := funext hσ
  obtain rfl : (fun k => a' k (σ' k)) = p' := funext hσ'
  rw [ClassExistence.productMap_mk, ClassExistence.productMap_mk]
  refine (Fintype.prod_of_injective j hj _ _ (fun k hk => hW.2 k hk _) fun k => ?_).symm
  rw [param_eq_of_points hc' hi hpp, hW.1]

/-- The circles of a family may lie over those of another one, and the ends of an edge on the first
torus over those of an edge on the second.  Then all maps to the circle over each other turn along
the first edge more often by a combination of the windings along the circles. -/
theorem IsEdge.exists_winding_over [T2Space S] [ChartedSpace ℂ S]
    {p' q' : SymmetricProductSpace S' d'}
    {Q' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d') → Prop}
    (h' : IsEdge Q' (torus (range ∘ a')) b s t p' q') (hc : CurveFamily.IsCurveFamily a)
    (hj : Injective j)
    (hp : ∀ x ∈ SymmetricProductSpace.points p, i x ∈ SymmetricProductSpace.points p')
    (hq : ∀ x ∈ SymmetricProductSpace.points q, i x ∈ SymmetricProductSpace.points q')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q' u) (hu₀ : Q u₀) :
    ∃ l ∈ windingSpan (range (range ∘ a)), ∀ (W : C(S, Circle)) (W' : C(S', Circle)),
      IsMapOver j a a' W W' → ∀ Θ Θ₀ : C(closedBall (0 : ℂ) 1, ℝ),
        (∀ z, Circle.exp (Θ z) = ClassExistence.productMap W' (u z)) →
        (∀ z, Circle.exp (Θ₀ z) = ClassExistence.productMap W (u₀ z)) →
        Θ (arc b s t t) - Θ (arc b s t s) - (Θ₀ (arc b s t t) - Θ₀ (arc b s t s)) =
          l (cls W) * (2 * π) := by
  obtain ⟨v, hv⟩ := h'.exists_angles hc' hu
  obtain ⟨w, hw⟩ := h.exists_angles hc hu₀
  have ends : ∀ {r}, (∀ x ∈ SymmetricProductSpace.points (u₀ (arc b s t r)),
      i x ∈ SymmetricProductSpace.points (u (arc b s t r))) →
      ∀ k, ∃ n : ℤ, v (j k) r = w k r + n * (2 * π) := fun {r} e k => Circle.exp_eq_exp.1
    (param_eq_of_points hc' hi (σ := fun k => Circle.exp (w k r))
      (σ' := fun k => Circle.exp (v k r)) (by rwa [hv, hw]) k)
  choose n hn using ends (by rwa [h.start u₀ hu₀, h'.start u hu])
  choose m hm using ends (by rwa [h.stop u₀ hu₀, h'.stop u hu])
  refine ⟨∑ k, (m k - n k) • degree ⟨a k, hc.continuous k⟩, Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (degree_mem_windingSpan
      ((hc.continuous k).isClosedEmbedding (hc.injective k)).isEmbedding ⟨k, rfl⟩),
    fun W W' hW Θ Θ₀ hΘ hΘ₀ => ?_⟩
  choose H hH using fun k => Circle.exists_lift (W'.comp ⟨a' k, hc'.continuous k⟩)
  have hH' : ∀ k θ, Circle.exp (H (j k) θ) = W.comp ⟨a k, hc.continuous k⟩ (Circle.exp θ) :=
    fun k θ => (hH _ θ).trans (hW.1 k _)
  have h0 : ∀ k ∉ range j, H k (v k t) - H k (v k s) = 0 := fun k hk => by
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := H k) (G := fun _ => 0) (H k).continuous
      continuous_const fun θ => (hH k θ).trans ((hW.2 k hk _).trans Circle.exp_zero.symm)
    rw [hm, hm, sub_self]
  rw [angle_sub_eq_sum hH hΘ hv, angle_sub_eq_sum hH' hΘ₀ hw,
    ← Fintype.sum_of_injective j hj _ _ h0 fun _ => rfl, ← Finset.sum_sub_distrib,
    LinearMap.coe_sum, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hn, hm, Circle.lift_add_int_mul (H (j k)).continuous (hH' k),
    Circle.lift_add_int_mul (H (j k)).continuous (hH' k), LinearMap.smul_apply, degree_cls,
    smul_eq_mul, Int.cast_mul, Int.cast_sub]
  ring

end Over

/-- Two edges on the torus of a family of circles with the same ends: all maps to the circle turn
along the first one more often by a combination of the windings along the circles. -/
theorem IsEdge.exists_winding [T2Space S] [ChartedSpace ℂ S] (hc : CurveFamily.IsCurveFamily a)
    {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : Q u) (hu₀ : Q u₀) :
    ∃ l ∈ windingSpan (range (range ∘ a)), ∀ (W : C(S, Circle))
      (Θ Θ₀ : C(closedBall (0 : ℂ) 1, ℝ)),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z)) →
      (∀ z, Circle.exp (Θ₀ z) = ClassExistence.productMap W (u₀ z)) →
      Θ (arc b s t t) - Θ (arc b s t s) - (Θ₀ (arc b s t t) - Θ₀ (arc b s t s)) =
        l (cls W) * (2 * π) := by
  obtain ⟨l, hl, e⟩ := h.exists_winding_over hc (i := id) (fun _ _ => rfl) h hc injective_id
    (fun _ => id) (fun _ => id) hu hu₀
  exact ⟨l, hl, fun W => e W W (isMapOver_id W)⟩

end RefinedNotions.SignedNaturality.EdgeSigns
