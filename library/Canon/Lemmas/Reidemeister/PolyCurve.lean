/-
The closed polygons of a configuration as parametrised closed curves, and the Gauss data read off
a configuration in regular position.
-/
import Canon.Lemmas.Reidemeister.CyclicPolygon
import Canon.Lemmas.Reidemeister.Interp
import Canon.Lemmas.Reidemeister.ReadOff
import Canon.Lemmas.Reidemeister.Regular

/-!
# Closed polygons as closed curves

A configuration `v : κ × ZMod m → E` with the successor map `Reidemeister.cyclicNext` is a family
of closed polygons with `m` vertices each.  `Reidemeister.polyCurve v i` parametrises the polygon
`i` as a closed curve of period `m`: on `[k, k + 1]` it runs along the edge that starts at the
vertex `(i, k)`.  In this way the notions for families of closed curves of
`Canon.Lemmas.Reidemeister.ReadOff` apply to polygons.

The file contains the dictionary between the parameter points of these curves and the edge points
of the configuration, and, for polygons in `ℝ³`:

* `Reidemeister.Regular.exists_gaussReadOff`: the signed Gauss data of an embedded configuration
  in regular position, with the ordered pairs of crossing edges, upper edge first, as crossings,
  and the passage of the edge `a` through its crossing with the edge `b` at the parameter
  `index of a + crossParam a b` (`Reidemeister.visitPt`);
* `Reidemeister.GaussReadOff.regular` and `Reidemeister.GaussReadOff.isEmbedded`: conversely, a
  configuration off which Gauss data are read, no passage being at a vertex, is embedded and in
  regular position;
* `Reidemeister.polyCurve_inscribed`: the curve of a polygon inscribed in a closed curve is the
  piecewise linear interpolation of that curve, reparametrised.
-/

open Set

namespace Reidemeister

variable {κ : Type*} {m : ℕ}

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed polygon `i` of a configuration with cyclically numbered vertices, as a closed
curve of period `m`: on `[k, k + 1]` it runs at constant speed along the edge from the vertex
`(i, k)` to the vertex `(i, k + 1)`. -/
noncomputable def polyCurve (v : κ × ZMod m → E) (i : κ) (x : ℝ) : E :=
  polyPath (fun k : ℤ => v (i, (k : ZMod m))) x

/-- At the parameter `K + s`, with `K` an integer and `s` in `[0, 1]`, the curve is at the point
at parameter `s` of the edge that starts at the vertex `(i, K)`. -/
theorem polyCurve_intCast_add (v : κ × ZMod m → E) (i : κ) (K : ℤ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polyCurve v i (K + s) = edgePoint (cyclicNext κ m) v (i, (K : ZMod m)) s := by
  rw [polyCurve, polyPath_of_mem _ (by linarith [hs.1]) (by linarith [hs.2]), edgePoint_eq_add]
  simp [cyclicNext]

/-- At the parameter `k + s`, with `k` the number of the vertex `p` on its polygon and `s` in
`[0, 1]`, the curve is at the point at parameter `s` of the edge that starts at `p`. -/
theorem polyCurve_val_add [NeZero m] (v : κ × ZMod m → E) (p : κ × ZMod m) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    polyCurve v p.1 ((p.2.val : ℝ) + s) = edgePoint (cyclicNext κ m) v p s := by
  have h := polyCurve_intCast_add v p.1 (p.2.val : ℤ) hs
  have h1 : (((p.2.val : ℕ) : ℤ) : ZMod m) = p.2 := by simp
  rw [h1] at h
  exact_mod_cast h

/-- At every parameter the curve is at the edge point given by the integer part and the
fractional part of the parameter. -/
theorem polyCurve_eq_edgePoint (v : κ × ZMod m → E) (i : κ) (x : ℝ) :
    polyCurve v i x = edgePoint (cyclicNext κ m) v (i, ((⌊x⌋ : ℤ) : ZMod m)) (Int.fract x) := by
  have h := polyCurve_intCast_add v i ⌊x⌋ (s := Int.fract x)
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rwa [Int.floor_add_fract] at h

/-- The curve of a closed polygon with `m` vertices has period `m`. -/
theorem periodic_polyCurve (v : κ × ZMod m → E) (i : κ) :
    Function.Periodic (polyCurve v i) (m : ℝ) := by
  intro x
  have h := polyPath_add_intCast (fun k : ℤ => v (i, (k : ZMod m))) (m : ℤ) (fun k => by simp) x
  exact_mod_cast h

/-- The curve of a closed polygon is continuous. -/
theorem continuous_polyCurve (v : κ × ZMod m → E) (i : κ) : Continuous (polyCurve v i) :=
  continuous_polyPath fun k : ℤ => v (i, (k : ZMod m))

/-- Strictly inside an edge the curve is differentiable, and its derivative is the vector of
that edge. -/
theorem hasDerivAt_polyCurve (v : κ × ZMod m → E) (i : κ) (K : ℤ) {x : ℝ} (h1 : (K : ℝ) < x)
    (h2 : x < K + 1) :
    HasDerivAt (polyCurve v i)
      (v (cyclicNext κ m (i, (K : ZMod m))) - v (i, (K : ZMod m))) x := by
  have hg : HasDerivAt (fun y : ℝ => v (i, (K : ZMod m)) +
      (y - K) • (v (cyclicNext κ m (i, (K : ZMod m))) - v (i, (K : ZMod m))))
      (v (cyclicNext κ m (i, (K : ZMod m))) - v (i, (K : ZMod m))) x := by
    have h3 : HasDerivAt (fun y : ℝ => y - (K : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have h4 := h3.smul_const (v (cyclicNext κ m (i, (K : ZMod m))) - v (i, (K : ZMod m)))
    simpa using h4.const_add (v (i, (K : ZMod m)))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  rw [polyCurve, polyPath_of_mem _ hy.1.le hy.2.le]
  simp [cyclicNext]

/-- The derivative of the curve at an interior parameter of the edge that starts at the vertex
`p`. -/
theorem deriv_polyCurve_val_add [NeZero m] (v : κ × ZMod m → E) (p : κ × ZMod m) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (polyCurve v p.1) ((p.2.val : ℝ) + s) = v (cyclicNext κ m p) - v p := by
  have h := hasDerivAt_polyCurve v p.1 (p.2.val : ℤ) (x := (p.2.val : ℝ) + s)
    (by push_cast; linarith [hs.1]) (by push_cast; linarith [hs.2])
  have h1 : (((p.2.val : ℕ) : ℤ) : ZMod m) = p.2 := by simp
  rw [h1] at h
  exact h.deriv

/-- The curve of the polygon inscribed in a closed curve `c i` of period `2π`, with `m` vertices
and offset `a`, is the piecewise linear interpolation of `c i` on the grid `a + (2π / m) ℤ`,
reparametrised so that the edges have length one. -/
theorem polyCurve_inscribed [NeZero m] {c : κ → ℝ → E}
    (hc : ∀ i, Function.Periodic (c i) (2 * Real.pi)) (a : ℝ) (i : κ) (x : ℝ) :
    polyCurve (inscribed m a c) i x =
      interp (2 * Real.pi / m) a (c i) (a + x * (2 * Real.pi / m)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hh : 2 * Real.pi / m ≠ 0 := div_ne_zero (by positivity) hm
  have h1 : (a + x * (2 * Real.pi / m) - a) / (2 * Real.pi / m) = x := by
    rw [add_sub_cancel_left, mul_div_assoc, div_self hh, mul_one]
  rw [polyCurve, interp, h1]
  congr 1
  funext k
  exact inscribed_intCast hc a i k

end Curve

/-! ### Points of the circles and edge points -/

section Circle

variable [NeZero m]

/-- Every parameter point is the same point of the circles of period `m` as the parameter point
given by the residue of its integer part and by its fractional part. -/
theorem samePoint_floor_fract (x : κ × ℝ) :
    SamePoint (fun _ => (m : ℝ)) x
      (x.1, ((((⌊x.2⌋ : ℤ) : ZMod m).val : ℕ) : ℝ) + Int.fract x.2) := by
  refine ⟨rfl, -(⌊x.2⌋ / (m : ℤ)), ?_⟩
  have h2 : ((((⌊x.2⌋ : ℤ) : ZMod m).val : ℕ) : ℤ) = ⌊x.2⌋ % m := ZMod.val_intCast _
  have h4 : ⌊x.2⌋ % (m : ℤ) + (m : ℤ) * (⌊x.2⌋ / (m : ℤ)) = ⌊x.2⌋ := Int.emod_add_mul_ediv _ _
  have h5 : ((((⌊x.2⌋ : ℤ) : ZMod m).val : ℕ) : ℝ) + (m : ℝ) * ((⌊x.2⌋ / (m : ℤ) : ℤ) : ℝ) =
      (⌊x.2⌋ : ℝ) := by
    rw [← h2] at h4
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h4
  have h6 : Int.fract x.2 = x.2 - ⌊x.2⌋ := rfl
  show ((((⌊x.2⌋ : ℤ) : ZMod m).val : ℕ) : ℝ) + Int.fract x.2 =
    x.2 + ((-(⌊x.2⌋ / (m : ℤ)) : ℤ) : ℝ) * (m : ℝ)
  push_cast
  linarith

/-- Two parameter points in the half-open parameter intervals of two edges are the same point of
the circles only if the edges and the parameters on them agree. -/
theorem samePoint_val_add_iff (p q : κ × ZMod m) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    SamePoint (fun _ => (m : ℝ)) (p.1, (p.2.val : ℝ) + s) (q.1, (q.2.val : ℝ) + t) ↔
      p = q ∧ s = t := by
  constructor
  · rintro ⟨h1, k, hk⟩
    have h1' : p.1 = q.1 := h1
    have hk' : (q.2.val : ℝ) + t = (p.2.val : ℝ) + s + k * (m : ℝ) := hk
    have hp := ZMod.val_lt p.2
    have hq := ZMod.val_lt q.2
    have e1 : ⌊(q.2.val : ℝ) + t⌋ = (q.2.val : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e2 : ⌊(p.2.val : ℝ) + s + k * (m : ℝ)⌋ = (p.2.val : ℤ) + k * (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e3 : (q.2.val : ℤ) = (p.2.val : ℤ) + k * (m : ℤ) := by rw [← e1, hk', e2]
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    subst hk0
    have e4 : q.2.val = p.2.val := by
      have : (q.2.val : ℤ) = (p.2.val : ℤ) := by simpa using e3
      exact_mod_cast this
    have e5 : q.2 = p.2 := ZMod.val_injective m e4
    refine ⟨Prod.ext h1' e5.symm, ?_⟩
    rw [e4] at hk'
    push_cast at hk'
    linarith
  · rintro ⟨rfl, rfl⟩
    exact SamePoint.refl _ _

end Circle

/-! ### Polygons in space -/

section Space

variable {v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)}

/-- Two parameter points of the curves of a configuration in space lie above each other exactly
when the corresponding edge points have the same shadow. -/
theorem sameShadowAt_polyCurve_iff [NeZero m] (v : κ × ZMod m → EuclideanSpace ℝ (Fin 3))
    (p q : κ × ZMod m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    SameShadowAt (polyCurve v) (p.1, (p.2.val : ℝ) + s) (q.1, (q.2.val : ℝ) + t) ↔
      ShadowEq (edgePoint (cyclicNext κ m) v p s) (edgePoint (cyclicNext κ m) v q t) := by
  show polyCurve v p.1 ((p.2.val : ℝ) + s) 0 = polyCurve v q.1 ((q.2.val : ℝ) + t) 0 ∧
    polyCurve v p.1 ((p.2.val : ℝ) + s) 1 = polyCurve v q.1 ((q.2.val : ℝ) + t) 1 ↔ _
  rw [polyCurve_val_add v p hs, polyCurve_val_add v q ht]
  exact Iff.rfl

/-- At interior parameters of two edges, the determinant of the horizontal velocities of the
curves is the horizontal determinant of the two edge vectors. -/
theorem turn_polyCurve [NeZero m] (v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)) (p q : κ × ZMod m)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    turn (polyCurve v) (p.1, (p.2.val : ℝ) + s) (q.1, (q.2.val : ℝ) + t) =
      hdet (edgeVec (cyclicNext κ m) v p) (edgeVec (cyclicNext κ m) v q) := by
  show deriv (polyCurve v p.1) ((p.2.val : ℝ) + s) 0 *
      deriv (polyCurve v q.1) ((q.2.val : ℝ) + t) 1 -
    deriv (polyCurve v p.1) ((p.2.val : ℝ) + s) 1 *
      deriv (polyCurve v q.1) ((q.2.val : ℝ) + t) 0 = _
  rw [deriv_polyCurve_val_add v p hs, deriv_polyCurve_val_add v q ht]
  rfl

/-- The parameter point of the passage of the edge `a` through its crossing with the edge `b`:
it lies on the circle of the polygon of `a`, at the number of the vertex `a` plus the crossing
parameter. -/
noncomputable def visitPt (v : κ × ZMod m → EuclideanSpace ℝ (Fin 3)) (a b : κ × ZMod m) :
    κ × ℝ :=
  (a.1, (a.2.val : ℝ) + crossParam (cyclicNext κ m) v a b)

/-- The passages of the crossings of a configuration.  A crossing is an ordered pair of edges
whose shadows cross, the upper edge first; its over passage is the passage of the upper edge and
its under passage is the passage of the lower edge. -/
noncomputable def crossingPt (v : κ × ZMod m → EuclideanSpace ℝ (Fin 3))
    (c : {p : (κ × ZMod m) × (κ × ZMod m) //
      Cross (cyclicNext κ m) v p.1 p.2 ∧ IsOver (cyclicNext κ m) v p.1 p.2})
    (b : Bool) : κ × ℝ :=
  bif b then visitPt v c.1.1 c.1.2 else visitPt v c.1.2 c.1.1

/-- **The Gauss data of a configuration in regular position.**  For an embedded family of closed
polygons in regular position, signed Gauss data are read off the curves of the polygons with the
ordered pairs of crossing edges, upper edge first, as crossings, and with the passages at the
parameter points `Reidemeister.visitPt`.  The sign of a crossing is positive exactly when the
lower edge crosses the upper edge from right to left. -/
theorem Regular.exists_gaussReadOff [Finite κ] [NeZero m]
    (hv : Regular (cyclicNext κ m) v) (hemb : IsEmbedded (cyclicNext κ m) v) :
    ∃ (sgn : {p : (κ × ZMod m) × (κ × ZMod m) //
        Cross (cyclicNext κ m) v p.1 p.2 ∧ IsOver (cyclicNext κ m) v p.1 p.2} → Bool)
      (nxt : _ → _) (loops : ℕ),
      GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) (crossingPt v) sgn nxt loops ∧
        ∀ c, sgn c = true ↔ IsLeft (cyclicNext κ m) v c.1.1 c.1.2 := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hper : ∀ i, Function.Periodic (polyCurve v i) ((fun _ : κ => (m : ℝ)) i) :=
    fun i => periodic_polyCurve v i
  have hne : ∀ a, ¬ Cross (cyclicNext κ m) v a a := fun a h => h.1 (hdet_self _)
  -- the two passages of a crossing lie above each other
  have hshadow : ∀ a b, Cross (cyclicNext κ m) v a b →
      SameShadowAt (polyCurve v) (visitPt v a b) (visitPt v b a) := fun a b h =>
    (sameShadowAt_polyCurve_iff v a b (Ioo_subset_Icc_self h.2.1) (Ioo_subset_Icc_self h.2.2)).2
      (shadowEq_crossParam h.1)
  -- no third edge passes through a crossing point
  have htriple : ∀ a b b', Cross (cyclicNext κ m) v a b → Cross (cyclicNext κ m) v a b' →
      crossParam (cyclicNext κ m) v a b = crossParam (cyclicNext κ m) v a b' → b = b' := by
    intro a b b' h h' heq
    have e1 := shadowEq_crossParam h.1
    have e2 := shadowEq_crossParam h'.1
    rw [← heq] at e2
    rcases hv.triple a b b' _ ⟨h.2.1.1.le, h.2.1.2⟩ _ ⟨h.2.2.1.le, h.2.2.2⟩ _
      ⟨h'.2.2.1.le, h'.2.2.2⟩ e1 e2 with h1 | h1 | h1
    · subst h1
      exact absurd h (hne a)
    · subst h1
      exact absurd h' (hne a)
    · exact h1
  -- different passages are different points of the circles
  have hvisit : ∀ a b a' b', Cross (cyclicNext κ m) v a b → Cross (cyclicNext κ m) v a' b' →
      SamePoint (fun _ => (m : ℝ)) (visitPt v a b) (visitPt v a' b') → a = a' ∧ b = b' := by
    intro a b a' b' h h' hs
    obtain ⟨rfl, heq⟩ := (samePoint_val_add_iff a a' ⟨h.2.1.1.le, h.2.1.2⟩
      ⟨h'.2.1.1.le, h'.2.1.2⟩).1 hs
    exact ⟨rfl, htriple a b b' h h' heq⟩
  -- the over passage is the higher one
  have hheight : ∀ c, polyCurve v (crossingPt v c false).1 (crossingPt v c false).2 2 <
      polyCurve v (crossingPt v c true).1 (crossingPt v c true).2 2 := by
    intro c
    show polyCurve v c.1.2.1 ((c.1.2.2.val : ℝ) + crossParam (cyclicNext κ m) v c.1.2 c.1.1) 2 <
      polyCurve v c.1.1.1 ((c.1.1.2.val : ℝ) + crossParam (cyclicNext κ m) v c.1.1 c.1.2) 2
    rw [polyCurve_val_add v c.1.2 (Ioo_subset_Icc_self c.2.1.2.2),
      polyCurve_val_add v c.1.1 (Ioo_subset_Icc_self c.2.1.2.1)]
    exact c.2.2
  have hinj : ∀ c b c' b', SamePoint (fun _ => (m : ℝ)) (crossingPt v c b) (crossingPt v c' b') →
      c = c' ∧ b = b' := by
    rintro ⟨⟨a, b⟩, hc, ho⟩ β ⟨⟨a', b'⟩, hc', ho'⟩ β' hs
    cases β <;> cases β'
    · obtain ⟨rfl, rfl⟩ := hvisit _ _ _ _ hc.symm hc'.symm hs
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hvisit _ _ _ _ hc.symm hc' hs
      exact absurd ho' (not_lt.2 (le_of_lt ho))
    · obtain ⟨rfl, rfl⟩ := hvisit _ _ _ _ hc hc'.symm hs
      exact absurd ho' (not_lt.2 (le_of_lt ho))
    · obtain ⟨rfl, rfl⟩ := hvisit _ _ _ _ hc hc' hs
      exact ⟨rfl, rfl⟩
  -- every double point of the shadow is a crossing
  have hcomplete : ∀ x y, SameShadowAt (polyCurve v) x y → ¬ SamePoint (fun _ => (m : ℝ)) x y →
      ∃ c b, SamePoint (fun _ => (m : ℝ)) (crossingPt v c b) x ∧
        SamePoint (fun _ => (m : ℝ)) (crossingPt v c (!b)) y := by
    intro x y hxy hns
    have hs : Int.fract x.2 ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have ht : Int.fract y.2 ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    obtain ⟨p, hx'⟩ : ∃ p : κ × ZMod m,
        SamePoint (fun _ => (m : ℝ)) x (p.1, (p.2.val : ℝ) + Int.fract x.2) :=
      ⟨(x.1, ((⌊x.2⌋ : ℤ) : ZMod m)), samePoint_floor_fract x⟩
    obtain ⟨q, hy'⟩ : ∃ q : κ × ZMod m,
        SamePoint (fun _ => (m : ℝ)) y (q.1, (q.2.val : ℝ) + Int.fract y.2) :=
      ⟨(y.1, ((⌊y.2⌋ : ℤ) : ZMod m)), samePoint_floor_fract y⟩
    have hxy' : SameShadowAt (polyCurve v) (p.1, (p.2.val : ℝ) + Int.fract x.2)
        (q.1, (q.2.val : ℝ) + Int.fract y.2) := by
      unfold SameShadowAt
      rw [← hx'.apply_eq hper, ← hy'.apply_eq hper]
      exact hxy
    have hsh := (sameShadowAt_polyCurve_iff v p q (Ico_subset_Icc_self hs)
      (Ico_subset_Icc_self ht)).1 hxy'
    rcases hv.pair p q _ hs _ ht hsh with ⟨hpq, hst⟩ | ⟨hs0, ht0, hd⟩
    · exfalso
      apply hns
      refine hx'.trans (SamePoint.trans ?_ hy'.symm)
      rw [hpq, hst]
      exact SamePoint.refl _ _
    · have e1 := eq_crossParam_of_shadowEq hsh hd
      have hd' : hdet (edgeVec (cyclicNext κ m) v q) (edgeVec (cyclicNext κ m) v p) ≠ 0 := by
        rw [hdet_swap]
        exact neg_ne_zero.2 hd
      have e2 := eq_crossParam_of_shadowEq (shadowEq_comm.1 hsh) hd'
      have hcr : Cross (cyclicNext κ m) v p q :=
        ⟨hd, e1 ▸ ⟨hs0, hs.2⟩, e2 ▸ ⟨ht0, ht.2⟩⟩
      have hxp : SamePoint (fun _ => (m : ℝ)) (visitPt v p q) x := by
        rw [visitPt, ← e1]
        exact hx'.symm
      have hyq : SamePoint (fun _ => (m : ℝ)) (visitPt v q p) y := by
        rw [visitPt, ← e2]
        exact hy'.symm
      rcases lt_trichotomy ((edgePoint (cyclicNext κ m) v q (crossParam (cyclicNext κ m) v q p)) 2)
        ((edgePoint (cyclicNext κ m) v p (crossParam (cyclicNext κ m) v p q)) 2)
        with hlt | heq | hgt
      · exact ⟨⟨(p, q), hcr, hlt⟩, true, hxp, hyq⟩
      · exfalso
        have hpt : edgePoint (cyclicNext κ m) v p (Int.fract x.2) =
            edgePoint (cyclicNext κ m) v q (Int.fract y.2) := by
          ext i
          fin_cases i
          · exact hsh.1
          · exact hsh.2
          · rw [e1, e2]
            exact heq.symm
        obtain ⟨hpq, -⟩ := hemb p q _ hs _ ht hpt
        rw [hpq] at hcr
        exact hne _ hcr
      · exact ⟨⟨(q, p), hcr.symm, hgt⟩, false, hxp, hyq⟩
  -- the two passages of a crossing are transversal, and the sign is the side of crossing
  have hturn : ∀ c, turn (polyCurve v) (crossingPt v c true) (crossingPt v c false) =
      hdet (edgeVec (cyclicNext κ m) v c.1.1) (edgeVec (cyclicNext κ m) v c.1.2) := by
    intro c
    show turn (polyCurve v) (visitPt v c.1.1 c.1.2) (visitPt v c.1.2 c.1.1) = _
    rw [visitPt, visitPt, turn_polyCurve v _ _ c.2.1.2.1 c.2.1.2.2]
  obtain ⟨sgn, nxt, loops, H⟩ := GaussReadOff.exists_of_labelling (T := fun _ => (m : ℝ))
    (γ := polyCurve v) (pt := crossingPt v) (fun _ => hmpos) (fun c => hshadow _ _ c.2.1) hheight
    hinj hcomplete (fun c => by rw [hturn c]; exact c.2.1.1)
  refine ⟨sgn, nxt, loops, H, fun c => ?_⟩
  rw [H.sgn_iff c, hturn c]
  exact Iff.rfl

namespace GaussReadOff

variable {C : Type*} {pt : C → Bool → κ × ℝ} {sgn : C → Bool} {nxt : C × Bool → C × Bool}
  {loops : ℕ}

/-- A family of closed polygons off whose curves Gauss data are read is embedded. -/
theorem isEmbedded [NeZero m]
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops) :
    IsEmbedded (cyclicNext κ m) v := by
  have hper : ∀ i, Function.Periodic (polyCurve v i) ((fun _ : κ => (m : ℝ)) i) :=
    fun i => periodic_polyCurve v i
  intro a b s hs t ht hst
  by_contra hcon
  have hns : ¬ SamePoint (fun _ => (m : ℝ)) (a.1, (a.2.val : ℝ) + s) (b.1, (b.2.val : ℝ) + t) :=
    fun hS => hcon ((samePoint_val_add_iff a b hs ht).1 hS)
  have hsh : SameShadowAt (polyCurve v) (a.1, (a.2.val : ℝ) + s) (b.1, (b.2.val : ℝ) + t) :=
    (sameShadowAt_polyCurve_iff v a b (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht)).2
      ⟨by rw [hst], by rw [hst]⟩
  obtain ⟨c, β, h1, h2⟩ := h.complete _ _ hsh hns
  have e1 := h1.apply_eq hper
  have e2 := h2.apply_eq hper
  have e3 : polyCurve v a.1 ((a.2.val : ℝ) + s) = polyCurve v b.1 ((b.2.val : ℝ) + t) := by
    rw [polyCurve_val_add v a (Ico_subset_Icc_self hs),
      polyCurve_val_add v b (Ico_subset_Icc_self ht)]
    exact hst
  have hh := h.height c
  cases β
  · rw [Bool.not_false] at h2 e2
    rw [e1, e2, e3] at hh
    exact lt_irrefl _ hh
  · rw [Bool.not_true] at h2 e2
    rw [e1, e2, e3] at hh
    exact lt_irrefl _ hh

/-- A family of closed polygons off whose curves Gauss data are read, no passage being at a
vertex, is in regular position. -/
theorem regular [NeZero m]
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve v) pt sgn nxt loops)
    (hgrid : ∀ (c : C) (b : Bool) (K : ℤ), (pt c b).2 ≠ K) : Regular (cyclicNext κ m) v := by
  have hper : ∀ i, Function.Periodic (polyCurve v i) ((fun _ : κ => (m : ℝ)) i) :=
    fun i => periodic_polyCurve v i
  -- a passage is not at a vertex
  have hpos : ∀ (a : κ × ZMod m) (s : ℝ) (c : C) (β : Bool), s ∈ Ico (0 : ℝ) 1 →
      SamePoint (fun _ => (m : ℝ)) (pt c β) (a.1, (a.2.val : ℝ) + s) → 0 < s := by
    intro a s c β hs hS
    rcases hs.1.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      obtain ⟨-, k, hk⟩ := hS
      have hk' : (a.2.val : ℝ) + s = (pt c β).2 + k * (m : ℝ) := hk
      apply hgrid c β ((a.2.val : ℤ) - k * (m : ℤ))
      push_cast
      linarith
  -- points on different edges are different points of the circles
  have hdiff : ∀ (p q : κ × ZMod m) (s t : ℝ), s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → p ≠ q →
      ¬ SamePoint (fun _ => (m : ℝ)) (p.1, (p.2.val : ℝ) + s) (q.1, (q.2.val : ℝ) + t) :=
    fun p q s t hs ht hpq hS => hpq ((samePoint_val_add_iff p q hs ht).1 hS).1
  constructor
  · intro a b s hs t ht hst
    by_cases hS : SamePoint (fun _ => (m : ℝ)) (a.1, (a.2.val : ℝ) + s) (b.1, (b.2.val : ℝ) + t)
    · exact Or.inl ((samePoint_val_add_iff a b hs ht).1 hS)
    · right
      have hsh := (sameShadowAt_polyCurve_iff v a b (Ico_subset_Icc_self hs)
        (Ico_subset_Icc_self ht)).2 hst
      obtain ⟨c, β, h1, h2⟩ := h.complete _ _ hsh hS
      have hs0 := hpos a s c β hs h1
      have ht0 := hpos b t c (!β) ht h2
      refine ⟨hs0, ht0, ?_⟩
      have htn := h.turn_ne c
      cases β
      · rw [Bool.not_false] at h2
        rw [turn_congr hper h2 h1, turn_polyCurve v b a ⟨ht0, ht.2⟩ ⟨hs0, hs.2⟩, hdet_swap] at htn
        exact neg_ne_zero.1 htn
      · rw [Bool.not_true] at h2
        rw [turn_congr hper h1 h2, turn_polyCurve v a b ⟨hs0, hs.2⟩ ⟨ht0, ht.2⟩] at htn
        exact htn
  · intro a b c s hs t ht u hu hst hsu
    by_contra hcon
    obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
      ⟨fun e => hcon (Or.inl e), fun e => hcon (Or.inr (Or.inl e)),
        fun e => hcon (Or.inr (Or.inr e))⟩
    obtain ⟨c₁, β₁, h1, h2⟩ := h.complete _ _
      ((sameShadowAt_polyCurve_iff v a b (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht)).2 hst)
      (hdiff a b s t hs ht hab)
    obtain ⟨c₂, β₂, h3, h4⟩ := h.complete _ _
      ((sameShadowAt_polyCurve_iff v a c (Ico_subset_Icc_self hs) (Ico_subset_Icc_self hu)).2 hsu)
      (hdiff a c s u hs hu hac)
    obtain ⟨rfl, rfl⟩ := h.inj _ _ _ _ (h1.trans h3.symm)
    exact hdiff b c t u ht hu hbc (h2.symm.trans h4)

end GaussReadOff

end Space

end Reidemeister
