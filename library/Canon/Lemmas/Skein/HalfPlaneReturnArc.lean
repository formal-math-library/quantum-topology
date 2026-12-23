/-
Vertical arcs of the closed half-plane which return to the boundary line are classified by the
order of their ends.
-/
import Canon.Lemmas.QuantumTrace.ReturnArcClass
import Canon.Lemmas.Skein.HalfPlaneArc

/-!
# Returning arcs of the closed half-plane

A vertical arc (`Skein.StatedSurfaceTangle.IsVerticalArc`) of the thickened closed half-plane has
both its ends over the boundary line.  The order of the heights of the two ends cannot change in
an isotopy, nor can the order of the two end points along the line.  This file shows that there
is nothing else: two vertical arcs whose first end is the higher one, with the end points in the
same order along the boundary line and with the same states, are isotopic stated tangles.

The closed half-plane has global plane coordinates (`Skein.IsPlaneCoordinates`), the inclusion
into the plane, and the open half-plane is convex.  As for the returning arcs of an ideal triangle
(`Skein.StatedTangle.class_eq_of_returnArc`), the classification of vertical planar bands of a
convex region brings each arc to the standard band over the arc of parabola between its end
points, and the arcs of parabola are moved into each other by sliding their ends along the line.

## Main statements

* `Skein.isPlaneCoordinates_halfPlane`: the inclusion into the plane is a system of global plane
  coordinates of the closed half-plane.
* `Surface.isArc_bezierArc_halfPlane`: the arc of parabola between two points of the boundary
  line, with the control point in the open half-plane, is an embedded arc of the open half-plane.
* `Skein.StatedTangle.class_eq_of_returnArc_halfPlane`: two vertical arcs of the closed
  half-plane, higher end first, with the end points in the same order along the boundary line
  and with the same states, are isotopic.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

noncomputable section

namespace Surface

/-! ### Arcs of parabola in the half-plane -/

/-- The coordinates of the points of an arc of parabola. -/
theorem bezierArc_apply (P M Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    bezierArc P M Q t i = (1 - t) ^ 2 * P i + 2 * t * (1 - t) * M i + t ^ 2 * Q i := by
  simp only [bezierArc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The coordinates of the velocity of an arc of parabola. -/
theorem derivWithin_bezierArc_apply (P M Q : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    derivWithin (bezierArc P M Q) (Icc 0 1) t i =
      2 * (1 - t) * (M i - P i) + 2 * t * (Q i - M i) := by
  rw [(hasDerivAt_bezierArc P M Q t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- The arc of parabola between two different points of the boundary line of the half-plane, with
its control point in the open half-plane, is an embedded arc of the open half-plane. -/
theorem isArc_bezierArc_halfPlane {P M Q : EuclideanSpace ℝ (Fin 2)} (hP : P 0 = 0)
    (hQ : Q 0 = 0) (hM : 0 < M 0) (hne : P 1 ≠ Q 1) :
    Skein.DiscArc.IsArc {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} P Q (bezierArc P M Q) := by
  have hc : ∀ t, bezierArc P M Q t 0 = 2 * t * (1 - t) * M 0 := fun t => by
    rw [bezierArc_apply, hP, hQ]
    ring
  refine ⟨?_, fun t ht t' ht' e => ?_, fun t ht h0 => ?_, fun t ht => ?_,
    by simp [bezierArc], by simp [bezierArc]⟩
  · have : ContDiff ℝ ∞ (bezierArc P M Q) := by
      unfold bezierArc
      fun_prop
    exact this.contDiffOn
  · have e1 := hc t
    rw [e, hc t'] at e1
    have e2 := bezierArc_apply P M Q t 1
    rw [e, bezierArc_apply P M Q t' 1] at e2
    have e3 : (t - t') * (1 - t - t') = 0 := by
      have : (t' * (1 - t') - t * (1 - t)) * M 0 = 0 := by
        linear_combination (1 / 2 : ℝ) * e1
      rcases mul_eq_zero.1 this with h | h
      · linear_combination (-1 : ℝ) * h
      · exact absurd h hM.ne'
    rcases mul_eq_zero.1 e3 with h | h
    · linarith
    · obtain rfl : t' = 1 - t := by linarith
      have e4 : (1 - 2 * t) * (P 1 - Q 1) = 0 := by
        linear_combination (-1 : ℝ) * e2
      rcases mul_eq_zero.1 e4 with h' | h'
      · linarith
      · exact absurd (sub_eq_zero.1 h') hne
  · have i1 := derivWithin_bezierArc_apply P M Q ht 0
    have i2 := derivWithin_bezierArc_apply P M Q ht 1
    rw [h0, hP, hQ, PiLp.zero_apply] at i1
    rw [h0, PiLp.zero_apply] at i2
    have ht2 : t = 1 / 2 := by
      have : (1 - 2 * t) * M 0 = 0 := by
        linear_combination (-1 / 2 : ℝ) * i1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hM.ne'
    subst ht2
    apply hne
    linarith
  · change 0 < bezierArc P M Q t 0
    rw [hc]
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 := ht.1
    positivity

end Surface

namespace Skein

open Surface DiscArc

/-! ### The plane coordinates of the closed half-plane -/

/-- The inclusion into the plane is a system of global plane coordinates of the closed
half-plane, whose interior is the open half-plane. -/
theorem isPlaneCoordinates_halfPlane :
    IsPlaneCoordinates {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} {x | 0 ≤ x 0}
      (fun x => HalfPlaneBand.pt (x 0) (x 1)) (fun y : EuclideanHalfSpace 2 => y.1) where
  isOpen := isOpen_lt continuous_const (by fun_prop)
  subset := fun x (hx : 0 < x 0) => hx.le
  contMDiffOn_par := HalfPlaneBand.contMDiffOn_pt (by fun_prop) (by fun_prop) fun _ hq => hq
  contMDiff_pl := (𝓡∂ 2).contMDiff
  pl_par := fun x hx => by
    rw [HalfPlaneBand.pt_val, max_eq_left hx]
    ext i
    fin_cases i <;> rfl
  par_pl := HalfPlaneArc.pt_val_self
  pl_mem := fun y => y.2
  mem_boundary_iff := fun y => by
    rw [HalfPlaneArc.mem_boundary_iff]
    exact ⟨fun h => by simp [h], fun h => le_antisymm (not_lt.1 h) y.2⟩

/-- The open half-plane is convex. -/
theorem convex_openHalfPlane : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} :=
  convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

/-! ### Returning arcs -/

/-- A vertical arc of the closed half-plane whose first end is the higher one has the class of
the standard band over the arc of parabola between its end points, with any control point in the
open half-plane. -/
theorem bandClass_bezierArc_of_isVerticalArc_halfPlane
    {K : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)} {p₁ p₂ : EuclideanHalfSpace 2 × ℝ}
    {ε ε' : ℤˣ} (hK : K.IsVerticalArc p₁ p₂ ε ε') (hlt : p₂.2 < p₁.2)
    {M : EuclideanSpace ℝ (Fin 2)} (hM : 0 < M 0) :
    IsPlaneCoordinates.bandClass (fun x => HalfPlaneBand.pt (x 0) (x 1))
      ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ε ε'
      (fun p => bezierArc p₁.1.val M p₂.1.val p.1) (fun p => -3 * p.1 + 1 * p.2) =
        some (Quot.mk _ K) := by
  have hc := isPlaneCoordinates_halfPlane
  obtain ⟨a, ha, hT, hvert, -, hinj, h0, h1⟩ := hK
  obtain rfl : K = arcTangle ha ε ε' := Subtype.ext hT
  subst h0 h1
  obtain ⟨hPK, hQK⟩ := hc.pl_end_of_isTangleParam ha
  set P := (a (0, 0)).1.val with hP_def
  set Q := (a (1, 0)).1.val with hQ_def
  have hPD : P ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := (a (0, 0)).1.2
  have hQD : Q ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := (a (1, 0)).1.2
  have hP : P 0 = 0 := le_antisymm (not_lt.1 hPK) hPD
  have hQ : Q 0 = 0 := le_antisymm (not_lt.1 hQK) hQD
  have hne : P 1 ≠ Q 1 := fun e =>
    zero_ne_one (hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (Subtype.ext (by
      ext i
      fin_cases i
      · exact hP.trans hQ.symm
      · exact e)))
  have hb := hc.isPlanarBand_of_isTangleParam ha
  have hβ : IsArc {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} P Q (bezierArc P M Q) :=
    isArc_bezierArc_halfPlane hP hQ hM hne
  have hb' := hβ.isPlanarBand_vertical (-3) one_pos
  have hinv : IsPathInvariant {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} P Q
      (connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
          (HalfPlaneBand.pt (P 0) (P 1)) =
        connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
          (HalfPlaneBand.pt (Q 0) (Q 1)))
      (IsPlaneCoordinates.bandClass (fun x => HalfPlaneBand.pt (x 0) (x 1))
        ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ε ε') :=
    ⟨fun hg hz => IsPlaneCoordinates.bandClass_congr _ _ ε ε' hg hz, fun hpath =>
      hc.bandClass_eq_of_isPlanarPath hpath hPD hPK hQD hQK
        ((hc.mem_boundary_iff _).2 (by rw [hc.pl_par P hPD]; exact hPK))
        ((hc.mem_boundary_iff _).2 (by rw [hc.pl_par Q hQD]; exact hQK)) ε ε'⟩
  have hin : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ = v 0 := fun v => by
    simp [EuclideanSpace.inner_single_left]
  have key := hinv.eq_of_vertical hc.isOpen convex_openHalfPlane hPK hQK hβ
    (e₀ := EuclideanSpace.single 0 1) (e₁ := EuclideanSpace.single 0 1)
    (fun x hx => by rw [hin, PiLp.sub_apply, hP, sub_zero]; exact le_of_lt hx)
    (by rw [hin, PiLp.sub_apply, hP, hQ, sub_zero])
    (fun x hx => by rw [hin, PiLp.sub_apply, hQ, sub_zero]; exact le_of_lt hx)
    (by rw [hin, PiLp.sub_apply, hP, hQ, sub_zero])
    (by
      rw [hin, derivWithin_bezierArc_apply _ _ _ ⟨le_rfl, zero_le_one⟩, hP]
      linarith)
    (by
      rw [hin, derivWithin_bezierArc_apply _ _ _ ⟨zero_le_one, le_rfl⟩, hQ]
      linarith)
    hb hb' (fun p hp => congrArg Subtype.val (hvert p.1 hp.1 p.2 hp.2)) (fun _ _ => rfl)
    (fun t ht t' ht' e => hinj ht ht' (Subtype.val_injective e)) hβ.injOn
    (fun hord s hs s' hs' => ha.end_heights_ne
      (by rwa [hP_def, hQ_def, HalfPlaneArc.pt_val_self, HalfPlaneArc.pt_val_self] at hord)
      hs hs')
    (fun _ s hs s' hs' => by
      change -3 * (0 : ℝ) + 1 * s ≠ -3 * 1 + 1 * s'
      intro e
      linarith [hs.1, hs'.2])
    (fun _ => mul_pos (sub_pos.2 hlt) (by norm_num))
  rw [← key]
  exact hc.bandClass_of_isTangleParam ha ε ε'

/-- **Returning arcs of the closed half-plane are classified by the order of their ends.**  Two
vertical arcs of the thickened closed half-plane whose first end is higher than the second, with
the two end points in the same order along the boundary line and with the same states at their
ends, are isotopic stated tangles.  The arcs may be tangent to the boundary line at their ends;
their end points and heights are arbitrary otherwise. -/
theorem StatedTangle.class_eq_of_returnArc_halfPlane (ε₁ ε₂ : ℤˣ)
    (K K' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (p₁ p₂ p₁' p₂' : EuclideanHalfSpace 2 × ℝ) (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂)
    (hK' : K'.IsVerticalArc p₁' p₂' ε₁ ε₂) (hlt : p₂.2 < p₁.2) (hlt' : p₂'.2 < p₁'.2)
    (hside : (p₁.1.val 1 < p₂.1.val 1 ∧ p₁'.1.val 1 < p₂'.1.val 1) ∨
      (p₂.1.val 1 < p₁.1.val 1 ∧ p₂'.1.val 1 < p₁'.1.val 1)) :
    (Quot.mk _ K : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ) =
      Quot.mk _ K' := by
  have hc := isPlaneCoordinates_halfPlane
  set M : EuclideanSpace ℝ (Fin 2) := !₂[1, 0] with hM_def
  have hM : 0 < M 0 := by simp [hM_def]
  have e₁ := bandClass_bezierArc_of_isVerticalArc_halfPlane hK hlt hM
  have e₂ := bandClass_bezierArc_of_isVerticalArc_halfPlane hK' hlt' hM
  -- the end points lie on the boundary line
  have hline : ∀ {L : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
      {q₁ q₂ : EuclideanHalfSpace 2 × ℝ}, L.IsVerticalArc q₁ q₂ ε₁ ε₂ →
      q₁.1.val 0 = 0 ∧ q₂.1.val 0 = 0 := by
    rintro L q₁ q₂ ⟨a, ha, -, -, -, -, rfl, rfl⟩
    obtain ⟨h0, h1⟩ := hc.pl_end_of_isTangleParam ha
    exact ⟨le_antisymm (not_lt.1 h0) (a (0, 0)).1.2, le_antisymm (not_lt.1 h1) (a (1, 0)).1.2⟩
  obtain ⟨hP, hQ⟩ := hline hK
  obtain ⟨hP', hQ'⟩ := hline hK'
  set P := p₁.1.val with hP_def
  set Q := p₂.1.val with hQ_def
  set P' := p₁'.1.val with hP'_def
  set Q' := p₂'.1.val with hQ'_def
  -- the arcs of parabola between the points which slide along the boundary line
  set A : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • P + u • P' with hA_def
  set B : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => (1 - u) • Q + u • Q' with hB_def
  have hA : ∀ u, A u 0 = 0 := fun u => by simp [hA_def, hP, hP']
  have hB : ∀ u, B u 0 = 0 := fun u => by simp [hB_def, hQ, hQ']
  have hA1 : ∀ u, A u 1 = (1 - u) * P 1 + u * P' 1 := fun u => by simp [hA_def]
  have hB1 : ∀ u, B u 1 = (1 - u) * Q 1 + u * Q' 1 := fun u => by simp [hB_def]
  have hAB : ∀ u ∈ Icc (0 : ℝ) 1, A u 1 ≠ B u 1 := by
    intro u hu
    rw [hA1, hB1]
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    rcases hside with ⟨h, h'⟩ | ⟨h, h'⟩
    · apply ne_of_lt
      by_cases hu1 : u < 1
      · nlinarith [mul_pos (sub_pos.2 hu1) (sub_pos.2 h), mul_nonneg hu.1 (sub_pos.2 h').le]
      · obtain rfl : u = 1 := le_antisymm hu.2 (not_lt.1 hu1)
        linarith
    · apply ne_of_gt
      by_cases hu1 : u < 1
      · nlinarith [mul_pos (sub_pos.2 hu1) (sub_pos.2 h), mul_nonneg hu.1 (sub_pos.2 h').le]
      · obtain rfl : u = 1 := le_antisymm hu.2 (not_lt.1 hu1)
        linarith
  have hmem : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x 0 = 0 →
      x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∧
        x ∉ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} ∧
        HalfPlaneBand.pt (x 0) (x 1) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun {x} hx =>
    ⟨hx.ge, fun h => (ne_of_gt h) hx, HalfPlaneBand.pt_mem_boundary_iff.2 hx.le⟩
  have hfam := hc.bandClass_eq_of_family (X := (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (G := fun u p => bezierArc (A u) M (B u) p.1) (Z := fun _ p => -3 * p.1 + 1 * p.2)
    (A := A) (B := B)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => bezierArc (A q.1) M (B q.1) q.2.1) := by
        simp only [bezierArc, hA_def, hB_def]
        fun_prop
      exact this.contDiffOn)
    (by
      have : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => -3 * q.2.1 + 1 * q.2.2) := by fun_prop
      exact this.contDiffOn)
    (fun u hu => (isArc_bezierArc_halfPlane (hA u) (hB u) hM (hAB u hu)).isPlanarBand_vertical
      (-3) one_pos)
    (fun u _ => hmem (hA u)) (fun u _ => hmem (hB u))
    (fun u hu _ s hs s' hs' => by
      change -3 * (0 : ℝ) + 1 * s ≠ -3 * 1 + 1 * s'
      intro e
      linarith [hs.1, hs'.2])
    ε₁ ε₂
  have hA0 : A 0 = P := by simp [hA_def]
  have hA1' : A 1 = P' := by simp [hA_def]
  have hB0 : B 0 = Q := by simp [hB_def]
  have hB1' : B 1 = Q' := by simp [hB_def]
  simp only [hA0, hA1', hB0, hB1'] at hfam
  rw [e₁, e₂] at hfam
  exact Option.some.inj hfam

end Skein
