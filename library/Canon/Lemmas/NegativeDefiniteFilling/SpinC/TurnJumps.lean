/-
The turns between the edges of two triangles with the same vertices are the jumps of the
difference of their domains.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.HS.EdgeMatching
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.CLS.Straightening

/-!
# Turns and jumps

Two triangles with the same vertices have on each edge angles that start equally and end apart by
whole turns.  When their windings differ off the curves by a triply periodic domain and a
constant, these turns are the jumps of the domain across the circles.

## Main definitions

* `FloerAnalysis.HasTurnedLifts`: the angles of the two triangles on the edges and their turns.

## Main results

* `FloerAnalysis.exists_hasTurnedLifts`: they exist.
* `FloerAnalysis.HasTurnedLifts.eq_jumps`: the turns are the jumps.
-/

noncomputable section

open Set Filter Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real Topology

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The angles on the three edges of the triangle `u` and those of `u'` start equally, and those
of `u'` end `ma`, `mc`, `mb` turns later than those of `u`. -/
structure HasTurnedLifts (a b c : Fin d → Circle → S)
    (u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (va vc vb va' vc' vb' : Fin d → ℝ → ℝ) (ma mb mc : Fin d → ℤ) : Prop where
  /-- The first edge of `u`. -/
  first : IsBoundaryLift a u (-(π / 2)) (π / 2) va
  /-- The second edge of `u`, of the third family. -/
  third : IsBoundaryLift c u (π / 2) π vc
  /-- The third edge of `u`, of the second family. -/
  second : IsBoundaryLift b u π (3 * π / 2) vb
  /-- The first edge of `u'`. -/
  first' : IsBoundaryLift a u' (-(π / 2)) (π / 2) va'
  /-- The second edge of `u'`. -/
  third' : IsBoundaryLift c u' (π / 2) π vc'
  /-- The third edge of `u'`. -/
  second' : IsBoundaryLift b u' π (3 * π / 2) vb'
  /-- The starts on the first edge. -/
  first_start : ∀ k, va' k (-(π / 2)) = va k (-(π / 2))
  /-- The starts on the second edge. -/
  third_start : ∀ k, vc' k (π / 2) = vc k (π / 2)
  /-- The starts on the third edge. -/
  second_start : ∀ k, vb' k π = vb k π
  /-- The ends on the first edge. -/
  first_end : ∀ k, va' k (π / 2) = va k (π / 2) + ma k * (2 * π)
  /-- The ends on the second edge. -/
  third_end : ∀ k, vc' k π = vc k π + mc k * (2 * π)
  /-- The ends on the third edge. -/
  second_end : ∀ k, vb' k (3 * π / 2) = vb k (3 * π / 2) + mb k * (2 * π)

omit [Nonempty S] in
/-- On one edge angles with equal starts, apart at the end by turns. -/
theorem exists_lifts_equal_start {e : Fin d → Circle → S} (he : IsCurveFamily e) {t₀ t₁ : ℝ}
    (h : t₀ ≤ t₁) {w : Fin d → ℝ → ℝ} (hw : IsBoundaryLift e u t₀ t₁ w)
    (hu' : ∀ t ∈ Icc t₀ t₁, diskExtension u' (Complex.exp (t * Complex.I)) ∈ torus (range ∘ e))
    (h₀ : diskExtension u' (Complex.exp (t₀ * Complex.I)) =
      diskExtension u (Complex.exp (t₀ * Complex.I)))
    (h₁ : diskExtension u' (Complex.exp (t₁ * Complex.I)) =
      diskExtension u (Complex.exp (t₁ * Complex.I))) :
    ∃ (w' : Fin d → ℝ → ℝ) (m : Fin d → ℤ),
      IsBoundaryLift e u' t₀ t₁ w' ∧ (∀ k, w' k t₀ = w k t₀) ∧
      ∀ k, w' k t₁ = w k t₁ + m k * (2 * π) := by
  obtain ⟨V, hV⟩ := exists_isBoundaryLift he hu'
  have key : ∀ {t : ℝ}, t ∈ Icc t₀ t₁ → diskExtension u' (Complex.exp (t * Complex.I)) =
      diskExtension u (Complex.exp (t * Complex.I)) →
      ∀ k, ∃ m : ℤ, V k t = w k t + m * (2 * π) := fun {t} ht hte k =>
    Circle.exp_eq_exp.1 (congrFun ((isClosedEmbedding_mk_curves he).injective
      (((hV.2 t ht).trans hte).trans (hw.2 t ht).symm)) k)
  choose m₀ hm₀ using key (left_mem_Icc.2 h) h₀
  choose m₁ hm₁ using key (right_mem_Icc.2 h) h₁
  refine ⟨fun k t => V k t - m₀ k * (2 * π), fun k => m₁ k - m₀ k,
    ⟨fun k => (hV.1 k).sub continuousOn_const, fun t ht => ?_⟩, fun k => by simp [hm₀ k],
    fun k => by simp [hm₁ k]; ring⟩
  rw [← hV.2 t ht]
  refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg (e k) ?_)
  exact Circle.exp_eq_exp.2 ⟨-m₀ k, by push_cast; ring⟩

omit [Nonempty S] in
/-- Two triangles with the same vertices have turned angles. -/
theorem exists_hasTurnedLifts (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v
      u')
    {va vc vb : Fin d → ℝ → ℝ} (hA : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hC : IsBoundaryLift c u (π / 2) π vc) (hB : IsBoundaryLift b u π (3 * π / 2) vb) :
    ∃ va' vc' vb' ma mb mc, HasTurnedLifts a b c u u' va vc vb va' vc' vb' ma mb mc := by
  have hvert : ∀ {w : ℂ} {A : SymmetricProductSpace S d}
      {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hw : w ∈ closedBall (0 : ℂ) 1),
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = w → U z = A) → diskExtension U w = A :=
    fun hw h => by rw [diskExtension, dif_pos hw]; exact h _ rfl
  have h₀ : ∀ {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)},
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v U →
      diskExtension U (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x ∧
      diskExtension U (Complex.exp ((π / 2 : ℝ) * Complex.I)) = v ∧
      diskExtension U (Complex.exp ((π : ℝ) * Complex.I)) = y ∧
      diskExtension U (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x := fun {U} hU => by
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, ModelDisk.exp_pi_div_two_mul_I', Complex.exp_pi_mul_I,
      ModelDisk.exp_three_pi_div_two_mul_I]
    exact ⟨hvert (by simp) hU.1, hvert (by simp) hU.2.2.1, hvert (by simp) hU.2.1,
      hvert (by simp) hU.1⟩
  obtain ⟨x₁, v₁, y₁, x₂⟩ := h₀ hu
  obtain ⟨x₁', v₁', y₁', x₂'⟩ := h₀ hu'
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu'
  obtain ⟨va', ma, hA', sA, eA⟩ := exists_lifts_equal_start ha
    ModelDisk.neg_pi_div_two_le_pi_div_two hA (hedge 0 (by omega))
    (x₁'.trans x₁.symm) (v₁'.trans v₁.symm)
  obtain ⟨vc', mc, hC', sC, eC⟩ := exists_lifts_equal_start hc
    (show π / 2 ≤ π by linarith [Real.pi_pos]) hC (hedge 1 (by omega))
    (v₁'.trans v₁.symm) (y₁'.trans y₁.symm)
  obtain ⟨vb', mb, hB', sB, eB⟩ := exists_lifts_equal_start hb
    (show π ≤ 3 * π / 2 by linarith [Real.pi_pos]) hB (hedge 2 (by omega))
    (y₁'.trans y₁.symm) (x₂'.trans x₂.symm)
  exact ⟨va', vc', vb', ma, mb, mc, hA, hC, hB, hA', hC', hB', sA, sC, sB, eA, eC, eB⟩

/-- The jumps of the windings of a triangle across its three families. -/
theorem hasJump_edges (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {va vc vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hvc : IsBoundaryLift c u (π / 2) π vc) (hvb : IsBoundaryLift b u π (3 * π / 2) vb)
    {f : S → ℤ} (hf : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (f w)) (k : Fin d) (θ : ℝ) :
    ((∀ j, a k (Circle.exp θ) ∉ range (b j)) → (∀ j, a k (Circle.exp θ) ∉ range (c j)) →
      HasJump f (a k) θ (crossCount θ (va k (-(π / 2))) (va k (π / 2)))) ∧
    ((∀ j, b k (Circle.exp θ) ∉ range (a j)) → (∀ j, b k (Circle.exp θ) ∉ range (c j)) →
      HasJump f (b k) θ (crossCount θ (vb k π) (vb k (3 * π / 2)))) ∧
    ((∀ j, c k (Circle.exp θ) ∉ range (a j)) → (∀ j, c k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (c k) θ (crossCount θ (vc k (π / 2)) (vc k π))) := by
  have hfam : ∀ i < 3, IsCurveFamily (Polygon.triangleFamilies a b c i) := fun i hi =>
    match i, hi with
    | 0, _ => ha
    | 1, _ => hc
    | 2, _ => hb
  have main := fun (i₀ : ℕ) (hi₀ : i₀ < 3) => hasJump_polygon (u := u) (m := 3) (by omega)
    Polygon.triangleTimes_le Polygon.triangleTimes_three hfam
    (v := fun i => if i = 0 then va else if i = 1 then vc else vb)
    (fun i hi => match i, hi with
      | 0, _ => hva
      | 1, _ => hvc
      | 2, _ => hvb)
    (f := f) (fun w hw => hf w (fun j t h => hw 0 (by omega) j ⟨t, h⟩)
      (fun j t h => hw 2 (by omega) j ⟨t, h⟩) fun j t h => hw 1 (by omega) j ⟨t, h⟩)
    hi₀ k θ
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  exacts [main 0 (by omega) fun i hi hne => match i, hi, hne with
      | 0, _, h => absurd rfl h
      | 1, _, _ => h₂
      | 2, _, _ => h₁,
    main 2 (by omega) fun i hi hne => match i, hi, hne with
      | 0, _, _ => h₁
      | 1, _, _ => h₂
      | 2, _, h => absurd rfl h,
    main 1 (by omega) fun i hi hne => match i, hi, hne with
      | 0, _, _ => h₁
      | 1, _, h => absurd rfl h
      | 2, _, _ => h₂]

omit [Nonempty S] in
/-- The points beside a point of a simple regular closed curve off a closed set are off both. -/
theorem eventually_sidePoint_notMem {e : Circle → S} (hinj : Function.Injective e)
    (he : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℂ) 1
      fun θ : ℝ => e (Circle.exp θ))
    (hv : ∀ s, velocity e s ≠ 0) {θ : ℝ} {O : Set S} (hO : IsClosed O)
    (hθ : e (Circle.exp θ) ∉ O) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint e θ ε ∉ range e ∪ O ∧ sidePoint e θ (-ε) ∉ range e ∪ O := by
  set x := e (Circle.exp θ)
  obtain ⟨L, R, hLR⟩ := exists_sides (f := fun _ : S => (0 : ℤ)) hinj he hv (x₀ := x) (θ := θ)
    (mem_chart_source ℂ x) (Eventually.of_forall fun y _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨hs, hσ⟩ := hLR.self_of_nhds
  have h0 : sidePoint e θ 0 = x := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
  have ht := tendsto_sidePoint e θ
  have hev := hσ _ h0 (by rw [ContinuousAt, h0]; exact ht) _
    (hasDerivAt_chartAt_sidePoint (c := e) hs) (by
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hv _) hs))
  have hev' : ∀ᶠ ε : ℝ in 𝓝 0, sidePoint e θ ε ∈ Oᶜ :=
    ht.eventually (hO.isOpen_compl.mem_nhds hθ)
  filter_upwards [hev, nhdsWithin_le_nhds hev',
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hev')]
    with ε hε h₁ h₂
  exact ⟨fun h => h.elim hε.1 h₁, fun h => h.elim hε.2.1 h₂⟩

omit [RiemannSurface S] [Nonempty S] in
/-- A turn at the end is a jump of a function that differs by the domain and a constant. -/
theorem eq_of_jumps {e : Circle → S} {θ s t : ℝ} {m j k : ℤ} {f f' P : S → ℤ} {others : Set S}
    (hf : HasJump f e θ (crossCount θ s t))
    (hf' : HasJump f' e θ (crossCount θ s (t + m * (2 * π))))
    (hP : HasCircleJump P others e j) (hθ : e (Circle.exp θ) ∉ others) {U : Set S}
    (hU : ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint e θ ε ∈ U ∧ sidePoint e θ (-ε) ∈ U)
    (hff' : ∀ p ∈ U, f' p = f p + P p + k) : m = j := by
  have hm : crossCount θ s (t + m * (2 * π)) = crossCount θ s t + m := by
    rw [← crossCount_add θ s t, DomainDetermines.crossCount_add_int_mul]
  obtain ⟨ε, h₁, h₂, h₃, h₄, h₅⟩ := (((hf.and hf').and ((hP _ hθ).and hU))).exists.imp
    fun ε h => (⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)
  rw [hm, hff' _ h₄, hff' _ h₅] at h₂
  have e₁ : (chartAt ℂ (e (Circle.exp θ))).symm (chartAt ℂ (e (Circle.exp θ)) (e (Circle.exp θ)) -
      (ε : ℂ) * (Complex.I * velocity e (Circle.exp θ))) = sidePoint e θ (-ε) := by
    simp only [sidePoint, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  rw [e₁] at h₃
  change P (sidePoint e θ ε) - P (sidePoint e θ (-ε)) = j at h₃
  omega

/-- **The turns are the jumps.** -/
theorem HasTurnedLifts.eq_jumps (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {va vc vb va' vc' vb' : Fin d → ℝ → ℝ} {ma mb mc : Fin d → ℤ}
    (H : HasTurnedLifts a b c u u' va vc vb va' vc' vb' ma mb mc) {f f' : S → ℤ}
    (hf : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (f w))
    (hf' : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u' (f' w))
    {z : S} {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    {k₀ : ℤ} (hff' : ∀ p ∈ offTriple a b c, f' p = f p + P p + k₀) :
    ma = ja ∧ mb = jb ∧ mc = jc := by
  have hoff : ∀ {e g h : Fin d → Circle → S}, IsCurveFamily e → IsCurveFamily g →
      IsCurveFamily h → offTriple a b c = offTriple e g h → ∀ {k : Fin d} {θ : ℝ},
      (∀ j, e k (Circle.exp θ) ∉ range (g j)) → (∀ j, e k (Circle.exp θ) ∉ range (h j)) →
      (e k (Circle.exp θ) ∉ otherCircles e (Manifold3.circleSet g ∪ Manifold3.circleSet h) k ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint (e k) θ ε ∈ offTriple a b c ∧
        sidePoint (e k) θ (-ε) ∈ offTriple a b c) := by
    intro e g h he hg hh heq k θ hgθ hhθ
    have hnot : e k (Circle.exp θ) ∉
        otherCircles e (Manifold3.circleSet g ∪ Manifold3.circleSet h) k := by
      rintro ((h' | h') | h')
      · exact (mem_iUnion.1 h').elim fun j => hgθ j
      · exact (mem_iUnion.1 h').elim fun j => hhθ j
      · obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 h'
        exact Set.disjoint_left.1 (he.disjoint hj) hmem ⟨_, rfl⟩
    have hclosed : IsClosed
        (otherCircles e (Manifold3.circleSet g ∪ Manifold3.circleSet h) k) :=
      ((isClosed_iUnion_of_finite hg.isClosed_range).union
        (isClosed_iUnion_of_finite hh.isClosed_range)).union
        ((Set.toFinite _).isClosed_biUnion fun j _ => he.isClosed_range j)
    refine ⟨hnot, ?_⟩
    have hcov : ∀ p : S, p ∉ range (e k) ∪
        otherCircles e (Manifold3.circleSet g ∪ Manifold3.circleSet h) k →
        p ∈ offTriple a b c := fun p hp => by
      rw [heq]
      rintro ((h' | h') | h')
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        by_cases hjk : j = k
        · exact hp (Or.inl (hjk ▸ hj))
        · exact hp (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hjk, hj⟩)))
      · exact hp (Or.inr (Or.inl (Or.inl h')))
      · exact hp (Or.inr (Or.inl (Or.inr h')))
    filter_upwards [eventually_sidePoint_notMem (he.injective k) (he.contMDiff k)
      (he.velocity_ne_zero k) hclosed hnot] with ε hε
    exact ⟨hcov _ hε.1, hcov _ hε.2⟩
  have hperm₁ : offTriple a b c = offTriple b a c := by simp only [offTriple, union_comm]
  have hperm₂ : offTriple a b c = offTriple c a b := by
    simp only [offTriple, union_comm, union_left_comm]
  refine ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_⟩
  · obtain ⟨θ, h₁, h₂⟩ := HS.exists_angle_notMem_two hb ha hc hab hac k
    obtain ⟨hθ, hev⟩ := hoff ha hb hc rfl h₁ h₂
    refine eq_of_jumps ((hasJump_edges ha hb hc H.first H.third H.second hf k θ).1 h₁ h₂) ?_
      (hP.2.2.1 k) hθ hev hff'
    rw [← H.first_end k, ← H.first_start k]
    exact (hasJump_edges ha hb hc H.first' H.third' H.second' hf' k θ).1 h₁ h₂
  · obtain ⟨θ, h₁, h₂⟩ := HS.exists_angle_notMem_two ha hb hc (MOV.crosses_symm hab) hbc k
    obtain ⟨hθ, hev⟩ := hoff hb ha hc hperm₁ h₁ h₂
    refine eq_of_jumps ((hasJump_edges ha hb hc H.first H.third H.second hf k θ).2.1 h₁ h₂) ?_
      (hP.2.2.2.1 k) hθ hev hff'
    rw [← H.second_end k, ← H.second_start k]
    exact (hasJump_edges ha hb hc H.first' H.third' H.second' hf' k θ).2.1 h₁ h₂
  · obtain ⟨θ, h₁, h₂⟩ := HS.exists_angle_notMem_two ha hc hb (MOV.crosses_symm hac)
      (MOV.crosses_symm hbc) k
    obtain ⟨hθ, hev⟩ := hoff hc ha hb hperm₂ h₁ h₂
    refine eq_of_jumps ((hasJump_edges ha hb hc H.first H.third H.second hf k θ).2.2 h₁ h₂) ?_
      (hP.2.2.2.2 k) hθ hev hff'
    rw [← H.third_end k, ← H.third_start k]
    exact (hasJump_edges ha hb hc H.first' H.third' H.second' hf' k θ).2.2 h₁ h₂

end FloerAnalysis

end
