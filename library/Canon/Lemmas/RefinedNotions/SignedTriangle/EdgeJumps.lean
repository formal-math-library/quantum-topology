/-
The sign of a class of triangles for a map to the circle, from the jumps of its domain.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist

/-!
# Signs of triangles from jumps

The character of a map to the circle gives a sign to each class of triangles, by the turns of the
map along the edge on the first family of circles.  The multiplicities of the class jump across
these circles as often as the edge passes there, so two classes with the same corners have signs
that differ by the parity of the difference of their jumps.

## Main result

* `RefinedNotions.SignedNaturality.triangle_classTwist_eq_of_hasJump`: the two signs.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration (Gen)
open RefinedNotions.SignedNaturality.EdgeSigns
open scoped Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- The edge of a triangle on the first family has angles, and the windings of the triangle jump
across the circles of this family by the passages of the angles. -/
theorem exists_isBoundaryLift_hasJump (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {x y v : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {f : S → ℤ} (hf : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) →
      (∀ k, w ∉ range (c k)) → HasWindingAt w u (f w)) :
    ∃ s, IsBoundaryLift a u (-(π / 2)) (π / 2) s ∧ ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      (∀ j, a k (Circle.exp θ) ∉ range (c j)) →
        HasJump f (a k) θ (crossCount θ (s k (-(π / 2))) (s k (π / 2))) := by
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle hu
  let C : ℕ → Fin d → Circle → S := Polygon.triangleFamilies a b c
  have hfam : ∀ i < 3, IsCurveFamily (C i)
    | 0, _ => ha
    | 1, _ => hc
    | 2, _ => hb
  choose! s hs using fun i (hi : i < 3) =>
    exists_isBoundaryLift (hfam i hi) (t₀ := Polygon.triangleTimes i)
      (t₁ := Polygon.triangleTimes (i + 1)) fun t ht => hedge i hi t ht
  refine ⟨s 0, hs 0 (by omega), fun k θ h h' => hasJump_polygon (m := 3) (by omega)
    Polygon.triangleTimes_le Polygon.triangleTimes_three hfam hs (fun w hw =>
      hf w (hw 0 (by omega)) (hw 2 (by omega)) (hw 1 (by omega))) (i₀ := 0) (by omega) k θ ?_⟩
  exact fun
    | 0, _, h0 => absurd rfl h0
    | 1, _, _ => h'
    | 2, _, _ => h

variable {W : C(S, Circle)} {A : Set (Fin d → Circle → S)}

/-- **The sign of a triangle from the jumps of its domain.**  Let the map `W` turn along one circle
of the first family only.  The signs of two classes of triangles with the same corners differ by the
difference of the jumps of their multiplicities across this circle, times the turns of `W`. -/
theorem triangle_classTwist_eq_of_hasJump (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) {x : Gen a b} {y : Gen b c} {v : Gen a c}
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x.1 y.1 v.1} {f f' : S → ℤ} (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hf' : HS.IsTriangleMultiplicities a b c ψ' f') {k : Fin d} {θ : ℝ}
    (hkb : ∀ j, a k (Circle.exp θ) ∉ range (b j)) (hkc : ∀ j, a k (Circle.exp θ) ∉ range (c j))
    {n n' : ℤ} (hn : HasJump f (a k) θ n) (hn' : HasJump f' (a k) θ n')
    (hW : ∀ j, j ≠ k → Circle.degree (W.comp ⟨a j, ha.continuous j⟩) = 0) (haA : a ∈ A)
    (hbA : b ∉ A) (hcA : c ∉ A) :
    (classTwist W A).triangle (x := x) (y := y) (v := v) ψ =
      (Circle.degree (W.comp ⟨a k, ha.continuous k⟩) * (n - n')).negOnePow *
        (classTwist W A).triangle (x := x) (y := y) (v := v) ψ' := by
  obtain ⟨u, hu⟩ := ψ
  obtain ⟨u', hu'⟩ := ψ'
  obtain ⟨s, hs, h⟩ := exists_isBoundaryLift_hasJump ha hb hc hu hf.hasWindingAt
  obtain ⟨s', hs', h'⟩ := exists_isBoundaryLift_hasJump ha hb hc hu' hf'.hasWindingAt
  have hle := ModelDisk.neg_pi_div_two_le_pi_div_two
  -- the angles of the two edges have equal ends modulo whole turns
  have hends {r : ℝ} (hr : r ∈ Icc (-(π / 2)) (π / 2)) (z : closedBall (0 : ℂ) 1)
      (hz : (z : ℂ) = Complex.exp (r * Complex.I)) (e : u z = u' z) (j : Fin d) :
      ∃ m : ℤ, s j r = s' j r + m * (2 * π) := by
    refine Circle.exp_eq_exp.1 (congrFun ((isClosedEmbedding_mk_curves ha).injective
      ((hs.2 r hr).trans (Eq.trans ?_ (hs'.2 r hr).symm))) j)
    rw [← hz, diskExtension, diskExtension, dif_pos z.2, dif_pos z.2]
    exact e
  have h0 : ((arc true (-1) 1 (-1) : closedBall (0 : ℂ) 1) : ℂ) = -Complex.I :=
    coe_arc_bottom (by norm_num) le_rfl
  have h1 : ((arc true (-1) 1 1 : closedBall (0 : ℂ) 1) : ℂ) = Complex.I :=
    coe_arc_top le_rfl (by norm_num)
  have e0 := h0.trans ModelDisk.exp_neg_pi_div_two_mul_I.symm
  have e1 := h1.trans ModelDisk.exp_pi_div_two_mul_I'.symm
  choose m₀ hm₀ using hends (left_mem_Icc.2 hle) _ e0 ((hu.1 _ h0).trans (hu'.1 _ h0).symm)
  choose m₁ hm₁ using hends (right_mem_Icc.2 hle) _ e1 ((hu.2.2.1 _ h1).trans (hu'.2.2.1 _ h1).symm)
  have hjump : n - n' = m₁ k - m₀ k := by
    rw [hn.unique (h k θ hkb hkc), hn'.unique (h' k θ hkb hkc), hm₀, hm₁]
    have := DomainDetermines.crossCount_add_int_mul θ (s' k (-(π / 2))) (m₀ k)
    have := DomainDetermines.crossCount_add_int_mul θ (s' k (π / 2)) (m₁ k)
    simp only [crossCount] at *
    omega
  have h1 := edgeSign_edgeMap_eq isEdge_triangle_right haA haA isEdge_triangle_right hu hu' (V := W)
    (W := W) rfl (l := Circle.degree (W.comp ⟨a k, ha.continuous k⟩) * (n - n'))
    fun Θ Θ' hΘ hΘ' => by
      choose H hH using fun j => Circle.exists_lift (W.comp ⟨a j, ha.continuous j⟩)
      rw [Bubble.turn_eq_sum hle hs hH hΘ e0 e1, Bubble.turn_eq_sum hle hs' hH hΘ' e0 e1,
        ← Finset.sum_sub_distrib, hjump]
      have hterm (j) : H j (s j (π / 2)) - H j (s j (-(π / 2))) -
          (H j (s' j (π / 2)) - H j (s' j (-(π / 2)))) =
            Circle.degree (W.comp ⟨a j, ha.continuous j⟩) * (m₁ j - m₀ j) * (2 * π) := by
        rw [hm₀, hm₁, Circle.lift_add_int_mul (H j).continuous (hH j),
          Circle.lift_add_int_mul (H j).continuous (hH j)]
        ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_eq_single k
        (fun j _ hj => by rw [hW j hj, Int.cast_zero, zero_mul, zero_mul])
        fun hk => absurd (Finset.mem_univ k) hk]
      push_cast
      ring
  have h2 := edgeSign_edgeMap_of_notMem (W := W) (isEdge_triangle_lower (Ta := torus (range ∘ a))
    (Tc := torus (range ∘ c)) (x := x.1) (y := y.1) (v := v.1)) hbA
  have h3 := edgeSign_edgeMap_of_notMem (W := W) (isEdge_triangle_upper (Ta := torus (range ∘ a))
    (Tb := torus (range ∘ b)) (x := x.1) (y := y.1) (v := v.1)) hcA
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 (h2 _)) (h3 _)).trans
    (.trans ?_ (congrArg (_ * ·) (congrArg₂ (· * ·) (congrArg (_ * ·) (h2 _)) (h3 _)).symm))
  rw [mul_one, mul_one, mul_one, mul_one]

end RefinedNotions.SignedNaturality
