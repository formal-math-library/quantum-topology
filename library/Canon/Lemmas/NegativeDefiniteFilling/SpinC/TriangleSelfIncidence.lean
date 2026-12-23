/-
The winding of the self-incidence of a Whitney triangle through pushes of one vertex and the
crossings of the pairs of edges.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.EdgeBox
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleMaslov

/-!
# The self-incidence of a triangle

Let `Φ` push a surface along a field transverse to three families of curves and let the time `s`
be small.  On the square of the boundary parameter of a triangle the resultant of the tuple at the
first parameter with the push of that at the second one has no zeros on the three diagonal squares,
so its winding along the diagonal is the one along the two sides that meet the first vertex, less
the increments round the three rectangles of two different edges.  These are pair increments of
the curves between the angles at the ends of the edges.

The same function of a point of the disc and a point of a pushed closed curve shows that the pair
increments of the three edges with the whole curve together vanish: the boundary of a triangle is
null-homologous.

## Main results

* `FloerAnalysis.IND.selfIncidence_ne_zero_of_triangle`: it has no zeros on the circle.
* `FloerAnalysis.IND.selfIncidence_winding_eq`: its winding.
* `FloerAnalysis.IND.pushBox_closed_sum_eq_zero`: the three edges with a closed curve.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace Increment TransverseField
open scoped Manifold ContDiff Topology Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {Φ : ℝ → S → S} {V : S → ℂ}

omit [ChartedSpace ℂ S] in
/-- The three vertices of a triangle. -/
theorem diskExtension_vertices {Tα Tβ Tγ : Set (SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    diskExtension u (-Complex.I) = x ∧ diskExtension u (-1) = y ∧
      diskExtension u Complex.I = v := by
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [diskExtension, dif_pos (by simp)]
  exacts [hu.1 _ rfl, hu.2.1 _ rfl, hu.2.2.1 _ rfl]

omit [ChartedSpace ℂ S] in
/-- The points of a boundary arc are on the curves of its family. -/
theorem mem_range_of_isBoundaryLift {e : Fin d → Circle → S} {t₀ t₁ : ℝ} {w : Fin d → ℝ → ℝ}
    (hw : IsBoundaryLift e u t₀ t₁ w) {t : ℝ} (ht : t ∈ Icc t₀ t₁) {p : S}
    (hp : p ∈ points (diskExtension u (Complex.exp (t * Complex.I)))) :
    ∃ k, p = e k (Circle.exp (w k t)) := by
  rw [← hw.2 t ht, mem_points_mk] at hp
  obtain ⟨k, hk⟩ := hp
  exact ⟨k, hk.symm⟩

omit [ChartedSpace ℂ S] in
/-- The ends of a boundary arc between points of `W`. -/
theorem ends_mem_of_isBoundaryLift {e : Fin d → Circle → S} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {w : Fin d → ℝ → ℝ} (hw : IsBoundaryLift e u t₀ t₁ w) {A B : SymmetricProductSpace S d}
    (hA : diskExtension u (Complex.exp (t₀ * Complex.I)) = A)
    (hB : diskExtension u (Complex.exp (t₁ * Complex.I)) = B) {W : Set S}
    (hAW : ∀ p ∈ points A, p ∈ W) (hBW : ∀ p ∈ points B, p ∈ W) (k : Fin d) :
    e k (Circle.exp (w k t₀)) ∈ W ∧ e k (Circle.exp (w k t₁)) ∈ W :=
  ⟨hAW _ ((hw.2 t₀ (left_mem_Icc.2 h)).trans hA ▸ mem_points_mk.2 ⟨k, rfl⟩),
    hBW _ ((hw.2 t₁ (right_mem_Icc.2 h)).trans hB ▸ mem_points_mk.2 ⟨k, rfl⟩)⟩

omit [ChartedSpace ℂ S] in
/-- On the circle the points of a triangle are on the curves. -/
theorem mem_circles_of_triangle
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {z : ℂ} (hz : ‖z‖ = 1) {p : S}
    (hp : p ∈ points (diskExtension u z)) :
    p ∈ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) := by
  rcases mem_edge_of_triangle hu hz with ⟨-, q, hq, e⟩ | ⟨-, -, q, hq, e⟩ | ⟨-, -, q, hq, e⟩
  all_goals rw [← e, mem_points_mk] at hp; obtain ⟨k, rfl⟩ := hp
  exacts [Or.inl (mem_iUnion.2 ⟨k, hq k⟩), Or.inr (Or.inl (mem_iUnion.2 ⟨k, hq k⟩)),
    Or.inr (Or.inr (mem_iUnion.2 ⟨k, hq k⟩))]

variable [RiemannSurface S]

/-- On the unit circle the self-incidence of a triangle along a field without zeros on the curves
does not vanish. -/
theorem selfIncidence_ne_zero_of_triangle (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hVa : ∀ k t, V (a k t) ≠ 0) (hVb : ∀ k t, V (b k t) ≠ 0)
    (hVc : ∀ k t, V (c k t) ≠ 0)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {z : ℂ} (hz : ‖z‖ = 1) (φ : Chart S)
    (hφ : ∀ p ∈ points (diskExtension u z), p ∈ φ.1.source) :
    selfIncidence V φ.1 (diskExtension u z) ≠ 0 := by
  obtain ⟨p, hp, hpu, hon⟩ := exists_lift_of_triangle ha hb hc hu hz
  rw [← hpu] at hφ ⊢
  have hsrc : ∀ k, p k ∈ φ.1.source := fun k => hφ _ (mem_points_mk.2 ⟨k, rfl⟩)
  simp only [selfIncidence, discr, fieldProd, offDiagProd_mk, pointsProd_mk, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine ⟨fun i _ j hj => sub_ne_zero.2 fun h => ?_, fun k _ => ?_⟩
  · exact (Finset.ne_of_mem_erase hj) (hp (φ.1.injOn (hsrc j) (hsrc i) h))
  · refine mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) φ.2
      (mem_chart_source ℂ _) (hsrc k)) ?_
    rcases hon with h | h | h
    all_goals obtain ⟨t, ht⟩ := h k
    exacts [ht ▸ hVa k t, ht ▸ hVb k t, ht ▸ hVc k t]

variable [Nonempty S]

/-- A glued resultant does not vanish where the two tuples are apart. -/
theorem glued_resultant_ne_zero {E : Type*} [TopologicalSpace E] {K : Set E} {m m' : ℕ}
    {f : E → SymmetricProductSpace S m} {g : E → SymmetricProductSpace S m'} {F : E → ℂ}
    (hF : IsGlued K f g (fun φ z => resultant φ.1 (f z) (g z)) F) {z : E} (hz : z ∈ K)
    (h : ∀ p ∈ points (f z), ∀ q ∈ points (g z), p ≠ q) : F z ≠ 0 := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (f z) (g z)
  rw [Ne, hF.eq_zero_iff (φ := ⟨φ, hφ⟩) hz ⟨h₁, h₂⟩]
  exact resultant_ne_zero_of_apart ⟨φ, hφ⟩ h₁ h₂ h

/-- **The winding of the self-incidence of a triangle** is that of the triangle about the pushes
by `s` and by `-s` of the points of its first vertex, less the pair increments of the three pairs
of edges between the angles at their ends. -/
theorem selfIncidence_winding_eq (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hVa : ∀ k t, V (a k t) ≠ 0) (hVb : ∀ k t, V (b k t) ≠ 0)
    (hVc : ∀ k t, V (c k t) ≠ 0)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {W : Set S} {s : ℝ}
    (hs : IsSmallTime Φ a b c W s) (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W)
    (hvW : ∀ p ∈ points v, p ∈ W) {px : Fin d → S} (hpx : mk px = x) {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {n : S → ℤ}
    (hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w))
    {FR : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR) {nR : ℤ}
    (hnR : HasWinding FR nR) :
    (nR : ℂ) * (2 * π * Complex.I) =
      ((∑ k, n (Φ s (px k)) + ∑ k, n (Φ (-s) (px k)) : ℤ) : ℂ) * (2 * π * Complex.I) -
        (pushBox (Φ s) c a (fun k => vc k (π / 2)) (fun k => vc k π)
            (fun k => va k (-(π / 2))) (fun k => va k (π / 2)) +
          pushBox (Φ s) b a (fun k => vb k π) (fun k => vb k (3 * π / 2))
            (fun k => va k (-(π / 2))) (fun k => va k (π / 2)) +
          pushBox (Φ s) b c (fun k => vb k π) (fun k => vb k (3 * π / 2))
            (fun k => vc k (π / 2)) fun k => vc k π) := by
  have hs0 := hs.ne_zero
  set f := diskExtension u with hfdef
  have hf : ContinuousOn f (closedBall (0 : ℂ) 1) := MultiplicityUnique.continuousOn_diskExtension u
  have hconv := convex_closedBall (0 : ℂ) 1
  have h0D : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  rw [← hfdef] at hfx hfy hfv
  have hmI : ‖(-Complex.I)‖ = 1 := by simp
  have hpx' : mk px = f (-Complex.I) := hpx.trans hfx.symm
  have hpxW : ∀ k, px k ∈ W := fun k => hxW _ (hpx ▸ mem_points_mk.2 ⟨k, rfl⟩)
  -- the points on the circle lie on one family and are apart from their pushes
  have hU : ∀ z : ℂ, ‖z‖ = 1 → ∀ p ∈ points (f z), p ∈ U := fun z hz p hp =>
    mem_circles_of_triangle hu hz hp
  have hself : ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, t ≠ 0 → |t| ≤ |s| →
      ∀ p ∈ points (f z), ∀ p' ∈ points (f z), p ≠ Φ t p' := fun z hz t ht hts p hp p' hp' => by
    obtain ⟨q, -, hq, hon⟩ := exists_lift_of_triangle ha hb hc hu hz
    rw [hfdef, ← hq] at hp hp'
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    obtain ⟨l, rfl⟩ := mem_points_mk.1 hp'
    rcases hon with h | h | h
    exacts [hs.first.ne hΦ.apply_zero ht hts (mem_iUnion.2 ⟨k, h k⟩) (mem_iUnion.2 ⟨l, h l⟩),
      hs.second.ne hΦ.apply_zero ht hts (mem_iUnion.2 ⟨k, h k⟩) (mem_iUnion.2 ⟨l, h l⟩),
      hs.third.ne hΦ.apply_zero ht hts (mem_iUnion.2 ⟨k, h k⟩) (mem_iUnion.2 ⟨l, h l⟩)]
  have hoff : ∀ t : ℝ, t ≠ 0 → |t| ≤ |s| → ∀ k,
      HasWindingAt (Φ t (px k)) u (n (Φ t (px k))) := fun t ht hts k => by
    have h : ∀ {q : S}, q ∈ U → q ≠ Φ t (px k) := fun {q} hq =>
      hs.points.symm.ne hΦ.apply_zero ht hts hq (hpxW k)
    exact hn _ (fun j τ => h (Or.inl (mem_iUnion.2 ⟨j, mem_range_self τ⟩)))
      (fun j τ => h (Or.inr (Or.inl (mem_iUnion.2 ⟨j, mem_range_self τ⟩))))
      fun j τ => h (Or.inr (Or.inr (mem_iUnion.2 ⟨j, mem_range_self τ⟩)))
  -- the glued resultant with the push
  have hmapc := continuous_map_param (d := d) hΦ.continuous
  obtain ⟨G, hGc, hG⟩ := exists_isGlued_resultant
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
    (fun z hz t ht => (hconv.prod hconv).smul_mem_of_zero_mem (mk_mem_prod h0D h0D) hz ht)
    (f := fun w : ℂ × ℂ => f w.1) (g := fun w : ℂ × ℂ => map (Φ s) (f w.2))
    (hf.comp continuous_fst.continuousOn fun _ h => h.1)
    ((hmapc.comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      (hf.comp continuous_snd.continuousOn fun _ h => h.2))
  have hD1 : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hG0 : ∀ {z z' : ℂ}, ‖z‖ = 1 → ‖z'‖ = 1 →
      (∀ p ∈ points (f z), ∀ p' ∈ points (f z'), p ≠ Φ s p') → G (z, z') ≠ 0 := by
    intro z z' hz hz' hap
    refine glued_resultant_ne_zero hG ⟨hD1 z hz, hD1 z' hz'⟩ fun p hp q hq => ?_
    rw [points_map, Multiset.mem_map] at hq
    obtain ⟨p', hp', rfl⟩ := hq
    exact hap p hp p' hp'
  have hxc : ∀ z : ℂ, ‖z‖ = 1 → G (z, -Complex.I) ≠ 0 ∧ G (-Complex.I, z) ≠ 0 := fun z hz =>
    ⟨hG0 hz hmI fun p hp p' hp' => hs.points.symm.ne hΦ.apply_zero hs0 le_rfl (hU z hz p hp)
        (hxW _ (hfx ▸ hp')),
      hG0 hmI hz fun p hp p' hp' => hs.points.ne hΦ.apply_zero hs0 le_rfl (hxW _ (hfx ▸ hp))
        (hU z hz p' hp')⟩
  -- the windings along the sides and the diagonal
  have h₁ := hasWinding_pushed_left hG hmI hpx' (hoff s hs0 le_rfl)
  have h₂ := hasWinding_pushed_right hΦ hs0 hG hmI hpx' (fun z hz t t' ht ht' htt h0 w hw k =>
    hs.points.symm t t' ht ht' htt h0 w (hU z hz w hw) _ (hpxW k))
    (hoff (-s) (neg_ne_zero.2 hs0) (abs_neg s).le)
  have hsph : ∀ {g : ℂ → ℂ × ℂ}, Continuous g →
      (∀ z : ℂ, ‖z‖ = 1 → g z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) →
      ContinuousOn (fun z => G (g z)) (sphere 0 1) := fun {g} hg hm =>
    hGc.comp hg.continuousOn fun z hz => hm z (mem_sphere_zero_iff_norm.1 hz)
  have hc₁ := hsph (g := fun z => (z, -Complex.I)) (by fun_prop) fun z hz => ⟨hD1 z hz, hD1 _ hmI⟩
  have hc₂ := hsph (g := fun z => (-Complex.I, z)) (by fun_prop) fun z hz => ⟨hD1 _ hmI, hD1 z hz⟩
  have hc₃ := hsph (g := fun z => (z, z)) (by fun_prop) fun z hz => ⟨hD1 z hz, hD1 z hz⟩
  obtain ⟨N, hN⟩ := exists_hasWinding hc₃ fun z hz => hG0 hz hz (hself z hz s hs0 le_rfl)
  obtain rfl : N = nR := (hasWinding_selfIncidence_of_diag hΦ hs0 hG
    (fun z hz φ hφ => selfIncidence_ne_zero_of_triangle ha hb hc hVa hVb hVc hu hz φ hφ)
    hself hN hFR).unique hnR
  -- the square of the parameter
  set e : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with he
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, Complex.norm_exp_ofReal_mul_I]
  have hec : Continuous e := by fun_prop
  have heD : ∀ p : ℝ × ℝ, (e p.1, e p.2) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun p => ⟨hD1 _ (hen _), hD1 _ (hen _)⟩
  have het₀ : e (-(π / 2)) = -Complex.I := exp_neg_pi_div_two_mul_I
  have het₁ : e (π / 2) = Complex.I := exp_pi_div_two_mul_I'
  have het₂ : e π = -1 := Complex.exp_pi_mul_I
  have het₃ : e (3 * π / 2) = -Complex.I := exp_three_pi_div_two_mul_I
  set T : ℝ × ℝ → ℂ := fun p => G (e p.1, e p.2) with hT
  have hTc : ∀ K, ContinuousOn T K := fun K => hGc.comp (by fun_prop) fun p _ => heD p
  have h01 : -(π / 2) ≤ π / 2 := neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  have hsame : ∀ {e' : Fin d → Circle → S} {t₀ t₁ : ℝ} {w : Fin d → ℝ → ℝ},
      PushApart Φ (⋃ k, range (e' k)) (⋃ k, range (e' k)) s → IsBoundaryLift e' u t₀ t₁ w →
      ∀ p ∈ Icc t₀ t₁ ×ˢ Icc t₀ t₁, T p ≠ 0 := by
    intro e' t₀ t₁ w hap hw p hp
    refine hG0 (hen _) (hen _) fun q hq q' hq' => ?_
    obtain ⟨k, rfl⟩ := mem_range_of_isBoundaryLift hw hp.1 hq
    obtain ⟨l, rfl⟩ := mem_range_of_isBoundaryLift hw hp.2 hq'
    exact hap.ne hΦ.apply_zero hs0 le_rfl (mem_iUnion.2 ⟨k, mem_range_self _⟩)
      (mem_iUnion.2 ⟨l, mem_range_self _⟩)
  have key := increment_diagonal_three (T := T) h01 h12 h23 (hTc _) (hsame hs.first hva)
    (hsame hs.third hvc) (hsame hs.second hvb)
    (fun x _ => by simpa only [hT, het₀] using (hxc _ (hen x)).1)
    (fun t _ => by simpa only [hT, het₃] using (hxc _ (hen t)).2)
    fun x _ => hG0 (hen x) (hen x) (hself _ (hen x) s hs0 le_rfl)
  simp only [hT, het₀, het₃] at key
  rw [show increment (fun x => G (e x, e x)) (-(π / 2)) (3 * π / 2) = _ from
      increment_circle hN hc₃,
    show increment (fun x => G (e x, -Complex.I)) (-(π / 2)) (3 * π / 2) = _ from
      increment_circle h₁ hc₁,
    show increment (fun t => G (-Complex.I, e t)) (-(π / 2)) (3 * π / 2) = _ from
      increment_circle h₂ hc₂] at key
  -- the three rectangles
  have hbox : ∀ {e₁ e₂ : Fin d → Circle → S} {p q r w : ℝ} {w₁ w₂ : Fin d → ℝ → ℝ},
      IsCurveFamily e₁ → IsCurveFamily e₂ → (⋃ k, range (e₁ k)) ⊆ U → (⋃ k, range (e₂ k)) ⊆ U →
      p ≤ q → r ≤ w → IsBoundaryLift e₁ u p q w₁ → IsBoundaryLift e₂ u r w w₂ →
      (∀ k, e₁ k (Circle.exp (w₁ k p)) ∈ W ∧ e₁ k (Circle.exp (w₁ k q)) ∈ W) →
      (∀ k, e₂ k (Circle.exp (w₂ k r)) ∈ W ∧ e₂ k (Circle.exp (w₂ k w)) ∈ W) →
      rectIncrement T p q r w = pushBox (Φ s) e₁ e₂ (fun k => w₁ k p) (fun k => w₁ k q)
        (fun k => w₂ k r) fun k => w₂ k w := by
    intro e₁ e₂ p q r w w₁ w₂ he₁ he₂ hsub₁ hsub₂ hpq hrw hw₁ hw₂ hW₁ hW₂
    refine rectIncrement_eq_pushBox hΦ.continuous hΦ.apply_zero hs0 he₁.continuous he₂.continuous
      (fun t t' ht ht' htt h0 p hp q hq => hs.points t t' ht ht' htt h0 p hp q (hsub₁ hq))
      (fun t t' ht ht' htt h0 p hp q hq => hs.points t t' ht ht' htt h0 p hp q (hsub₂ hq))
      hpq hrw hw₁.1 hw₂.1 hW₁ hW₂
      (f := fun z : ℝ × ℝ => f (e z.1)) (g := fun z : ℝ × ℝ => map (Φ s) (f (e z.2)))
      (fun z hz => (hw₁.2 _ hz.1).symm) (fun z hz => ?_)
      ((hG.comp (h := fun z : ℝ × ℝ => (e z.1, e z.2)) (by fun_prop) fun z _ => heD z).congr
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
    show map (Φ s) (f (e z.2)) = _
    rw [show f (e z.2) = _ from (hw₂.2 _ hz.2).symm, map_mk]
    rfl
  have ea := ends_mem_of_isBoundaryLift h01 hva ((congrArg f het₀).trans hfx)
    ((congrArg f het₁).trans hfv) hxW hvW
  have ec := ends_mem_of_isBoundaryLift h12 hvc ((congrArg f het₁).trans hfv)
    ((congrArg f het₂).trans hfy) hvW hyW
  have eb := ends_mem_of_isBoundaryLift h23 hvb ((congrArg f het₂).trans hfy)
    ((congrArg f het₃).trans hfx) hyW hxW
  rw [hbox hc ha (subset_union_right.trans subset_union_right) subset_union_left h12 h01 hvc hva
      ec ea,
    hbox hb ha (subset_union_left.trans subset_union_right) subset_union_left h23 h01 hvb hva
      eb ea,
    hbox hb hc (subset_union_left.trans subset_union_right)
      (subset_union_right.trans subset_union_right) h23 h12 hvb hvc eb ec] at key
  rw [key]
  push_cast
  ring

/-- **The three edges together have no increment with a closed curve.** -/
theorem pushBox_closed_sum_eq_zero (hΦ : IsPush Φ V) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {W : Set S} {s : ℝ}
    (hs : IsSmallTime Φ a b c W s) (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W)
    (hvW : ∀ p ∈ points v, p ∈ W) {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {δ : Circle → S} (hδ : Continuous δ)
    (hδU : range δ ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) {τ : ℝ}
    (hδW : δ (Circle.exp τ) ∈ W) :
    pushBox (Φ s) a (fun _ : Fin 1 => δ) (fun k => va k (-(π / 2))) (fun k => va k (π / 2))
        (fun _ => τ) (fun _ => τ + 2 * π) +
      pushBox (Φ s) c (fun _ : Fin 1 => δ) (fun k => vc k (π / 2)) (fun k => vc k π)
        (fun _ => τ) (fun _ => τ + 2 * π) +
      pushBox (Φ s) b (fun _ : Fin 1 => δ) (fun k => vb k π) (fun k => vb k (3 * π / 2))
        (fun _ => τ) (fun _ => τ + 2 * π) = 0 := by
  have hs0 := hs.ne_zero
  set f := diskExtension u with hfdef
  have hf : ContinuousOn f (closedBall (0 : ℂ) 1) := MultiplicityUnique.continuousOn_diskExtension u
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  rw [← hfdef] at hfx hfy hfv
  set e : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with he
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by simp [he, Complex.norm_exp_ofReal_mul_I]
  have hec : Continuous e := by fun_prop
  have het₀ : e (-(π / 2)) = -Complex.I := exp_neg_pi_div_two_mul_I
  have het₁ : e (π / 2) = Complex.I := exp_pi_div_two_mul_I'
  have het₂ : e π = -1 := Complex.exp_pi_mul_I
  have het₃ : e (3 * π / 2) = -Complex.I := exp_three_pi_div_two_mul_I
  have hτ : τ ≤ τ + 2 * π := by linarith [Real.pi_pos]
  set R : ℝ := |τ| + 2 * π with hR
  have hR0 : 0 ≤ R := by positivity
  have hτR : Icc τ (τ + 2 * π) ⊆ Icc (-R) R :=
    Icc_subset_Icc (by linarith [neg_abs_le τ, Real.pi_pos]) (by linarith [le_abs_self τ])
  -- the glued resultant with the pushed curve
  set q : ℝ → S := fun t => Φ s (δ (Circle.exp t)) with hq
  have hqc : Continuous q := hΦ.continuous.comp (continuous_const.prodMk
    (hδ.comp Circle.exp.continuous))
  obtain ⟨G, hGc, hG⟩ := exists_isGlued_resultant
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := -R) (b := R)))
    (fun z hz t ht => ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (-R) R)).smul_mem_of_zero_mem
      (mk_mem_prod (mem_closedBall_self zero_le_one) ⟨neg_nonpos.2 hR0, hR0⟩) hz ht)
    (f := fun w : ℂ × ℝ => f w.1) (g := fun w : ℂ × ℝ => mk fun _ : Fin 1 => q w.2)
    (hf.comp continuous_fst.continuousOn fun _ h => h.1)
    (mk.continuous.comp (continuous_pi fun _ => hqc.comp continuous_snd)).continuousOn
  have hD1 : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  set T : ℝ × ℝ → ℂ := fun p => G (e p.1, p.2) with hT
  have hTc : ContinuousOn T (univ ×ˢ Icc τ (τ + 2 * π)) :=
    hGc.comp (by fun_prop) fun p hp => ⟨hD1 _ (hen _), hτR hp.2⟩
  have hper : q (τ + 2 * π) = q τ := by simp only [hq, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hG0 : ∀ t ∈ Icc τ (τ + 2 * π), q t = q τ → ∀ z : ℂ, ‖z‖ = 1 → G (z, t) ≠ 0 := by
    intro t ht hqt z hz
    refine glued_resultant_ne_zero hG ⟨hD1 z hz, hτR ht⟩ fun p hp r hr => ?_
    obtain ⟨-, rfl⟩ := mem_points_mk.1 hr
    rw [hqt]
    exact hs.points.symm.ne hΦ.apply_zero hs0 le_rfl (mem_circles_of_triangle hu hz hp) hδW
  -- the windings at the two ends of the curve agree
  have hat : ∀ t ∈ Icc τ (τ + 2 * π), ContinuousOn (fun z => G (z, t)) (sphere 0 1) :=
    fun t ht => hGc.comp (by fun_prop) fun z hz => ⟨sphere_subset_closedBall hz, hτR ht⟩
  obtain ⟨N, hN⟩ := exists_hasWinding (hat τ (left_mem_Icc.2 hτ))
    fun z hz => hG0 τ (left_mem_Icc.2 hτ) rfl z hz
  have hN' : HasWinding (fun z => G (z, τ + 2 * π)) N := by
    have hl := hG.comp (h := fun z : ℂ => (z, τ)) (K' := closedBall 0 1) (by fun_prop)
      fun z hz => ⟨hz, hτR (left_mem_Icc.2 hτ)⟩
    have hr := hG.comp (h := fun z : ℂ => (z, τ + 2 * π)) (K' := closedBall 0 1) (by fun_prop)
      fun z hz => ⟨hz, hτR (right_mem_Icc.2 hτ)⟩
    refine (IsGlued.hasWinding_iff (f := f) (g := fun _ => mk fun _ : Fin 1 => q τ) hf
      continuousOn_const (hl.congr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        fun _ _ => rfl) (hr.congr (fun _ _ => rfl) (fun z _ => ?_) (fun φ z _ _ => ?_)
        fun _ _ => rfl)).1 hN
    · show mk (fun _ : Fin 1 => q τ) = _
      rw [← hper]
      rfl
    · show resultant φ.1 (f z) (mk fun _ : Fin 1 => q τ) = _
      rw [← hper]
      rfl
  have h01 : -(π / 2) ≤ π / 2 := neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  have hsplit : ∀ t ∈ Icc τ (τ + 2 * π), q t = q τ → HasWinding (fun z => G (z, t)) N →
      increment (fun x => T (x, t)) (-(π / 2)) (π / 2) + increment (fun x => T (x, t)) (π / 2) π +
        increment (fun x => T (x, t)) π (3 * π / 2) = (N : ℂ) * (2 * π * Complex.I) := by
    intro t ht hqt hw
    have m₀ : -(π / 2) ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨le_rfl, by linarith⟩
    have m₁ : π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨h01, by linarith⟩
    have m₂ : π ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨by linarith, h23⟩
    have m₃ : 3 * π / 2 ∈ Icc (-(π / 2)) (3 * π / 2) := ⟨by linarith, le_rfl⟩
    have hc' : ContinuousOn (fun x => T (x, t)) (Icc (-(π / 2)) (3 * π / 2)) :=
      hTc.comp (by fun_prop) fun x _ => ⟨trivial, ht⟩
    rw [increment_add hc' (fun x _ => hG0 t ht hqt _ (hen x)) m₀ m₁ m₂,
      increment_add hc' (fun x _ => hG0 t ht hqt _ (hen x)) m₀ m₂ m₃]
    exact increment_circle hw (hat t ht)
  have hbox : ∀ {e₁ : Fin d → Circle → S} {p r : ℝ} {w₁ : Fin d → ℝ → ℝ}
      {A B : SymmetricProductSpace S d},
      IsCurveFamily e₁ → (⋃ k, range (e₁ k)) ⊆ U → p ≤ r → IsBoundaryLift e₁ u p r w₁ →
      f (e p) = A → f (e r) = B → (∀ o ∈ points A, o ∈ W) → (∀ o ∈ points B, o ∈ W) →
      rectIncrement T p r τ (τ + 2 * π) = pushBox (Φ s) e₁ (fun _ : Fin 1 => δ)
        (fun k => w₁ k p) (fun k => w₁ k r) (fun _ => τ) fun _ => τ + 2 * π := by
    intro e₁ p r w₁ A B he₁ hsub hpr hw₁ hA hB hAW hBW
    refine rectIncrement_eq_pushBox hΦ.continuous hΦ.apply_zero hs0 he₁.continuous (fun _ => hδ)
      (fun t t' ht ht' htt h0 o ho o' ho' => hs.points t t' ht ht' htt h0 o ho o' (hsub ho'))
      (fun t t' ht ht' htt h0 o ho o' ho' => hs.points t t' ht ht' htt h0 o ho o'
        (hδU ((mem_iUnion.1 ho').choose_spec)))
      hpr hτ hw₁.1 (v' := fun _ t => t) (fun _ => continuousOn_id)
      (ends_mem_of_isBoundaryLift hpr hw₁ hA hB hAW hBW) (fun _ => ⟨hδW, ?_⟩)
      (f := fun z : ℝ × ℝ => f (e z.1)) (g := fun z : ℝ × ℝ => mk fun _ : Fin 1 => q z.2)
      (fun z hz => (hw₁.2 _ hz.1).symm) (fun z _ => rfl)
      ((hG.comp (h := fun z : ℝ × ℝ => (e z.1, z.2)) (by fun_prop)
        fun z hz => ⟨hD1 _ (hen _), hτR hz.2⟩).congr
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl)
    simpa only [Circle.exp_add, Circle.exp_two_pi, mul_one] using hδW
  rw [← hbox ha subset_union_left h01 hva ((congrArg f het₀).trans hfx)
      ((congrArg f het₁).trans hfv) hxW hvW,
    ← hbox hc (subset_union_right.trans subset_union_right) h12 hvc ((congrArg f het₁).trans hfv)
      ((congrArg f het₂).trans hfy) hvW hyW,
    ← hbox hb (subset_union_left.trans subset_union_right) h23 hvb ((congrArg f het₂).trans hfy)
      ((congrArg f het₃).trans hfx) hyW hxW]
  have e₁ := hsplit τ (left_mem_Icc.2 hτ) rfl hN
  have e₂ := hsplit (τ + 2 * π) (right_mem_Icc.2 hτ) hper hN'
  have hclose : increment (fun t => T (3 * π / 2, t)) τ (τ + 2 * π) =
      increment (fun t => T (-(π / 2), t)) τ (τ + 2 * π) := by simp only [hT, het₀, het₃]
  simp only [rectIncrement]
  linear_combination e₁ - e₂ + hclose

end IND

end FloerAnalysis

end
