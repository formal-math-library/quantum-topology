/-
The signs of the crossings of a tangle without arcs are the local writhes of its plane diagram.
-/
import Canon.Lemmas.Tangle.ClosedLink
import Canon.Lemmas.Tangle.CupClosureDiagram
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Tangle.SingularStringLink

/-!
# The signs of the crossings of a tangle

The diagram of a tangle is its view from the front.  Turned by a right angle, so that what was in
front lies above, a tangle without arcs is a link, and its diagram is the vertical projection of the
link.  The positive crossings of the tangle are then the crossings with local writhe `1`, and the
others have local writhe `-1`.

## Main results

* `TangleB.HasGenericProjection.isPositiveCrossing_iff_tripleProduct_pos`: the sign of a crossing
  as an orientation of space, for any order of the two branches.
* `TangleB.HasGenericProjection.exists_localWrithe`: the local writhes of the diagram of a tangle
  without arcs.
-/

open Set
open scoped Manifold ContDiff

namespace TangleB

variable {a c l : ℕ}

/-- Over a crossing of a tangle in generic position lie only two points with their velocities. -/
private theorem eq_or_eq_of_proj_eq {T : TangleB a c} (hT : T.HasGenericProjection)
    {j j' k : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) (hj' : j' ∈ T.jets) (hk : k ∈ T.jets)
    (hne : j.1 ≠ j'.1) (h : proj j.1 = proj j'.1) (hp : proj k.1 = proj j.1) : k = j ∨ k = j' := by
  have hc : ∀ i ∈ T.jets, i.1 ∈ T.carrier := fun i hi => by
    rw [carrier_eq_image_jets]
    exact ⟨i, hi, rfl⟩
  rcases hT.2.2 k.1 (hc k hk) j.1 (hc j hj) j'.1 (hc j' hj') hp h with e | e | e
  · exact .inl (Prod.ext e (snd_eq_of_mem_jets hk hj e))
  · exact absurd e hne
  · exact .inr (Prod.ext e (snd_eq_of_mem_jets hk hj' e))

/-- The triple product of two vectors and a vector in the direction of the view. -/
private theorem tripleProduct_sub {p q v w : ℝ × ℝ × ℝ} (h : proj p = proj q) :
    tripleProduct v w (p - q) = (q.2.1 - p.2.1) * det2 (proj v) (proj w) := by
  obtain ⟨h1, h2⟩ : p.1 = q.1 ∧ p.2.2 = q.2.2 := Prod.ext_iff.1 h
  rw [tripleProduct, Matrix.det_fin_three]
  simp [det2, proj, h1, h2]
  ring

/-- **The sign of a crossing as an orientation of space.**  Let two different points of a tangle in
generic position lie over one point of the plane.  This crossing is positive exactly when the
velocity at the first point, the velocity at the second and the vector from the second to the first
are a positively oriented basis of `ℝ³`, whichever of the two is taken first. -/
theorem HasGenericProjection.isPositiveCrossing_iff_tripleProduct_pos {T : TangleB a c}
    (hT : T.HasGenericProjection) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hj' : j' ∈ T.jets) (hne : j.1 ≠ j'.1) (h : proj j.1 = proj j'.1) :
    T.IsPositiveCrossing (proj j.1) ↔ 0 < tripleProduct j.2 j'.2 (j.1 - j'.1) := by
  have hy : j.1.2.1 ≠ j'.1.2.1 := fun e =>
    have h' : j.1.1 = j'.1.1 ∧ j.1.2.2 = j'.1.2.2 := Prod.ext_iff.1 h
    hne (Prod.ext h'.1 (Prod.ext e h'.2))
  have hs : det2 (proj j'.2) (proj j.2) = -det2 (proj j.2) (proj j'.2) := by
    simp only [det2]
    ring
  rw [tripleProduct_sub h]
  constructor
  · rintro ⟨k, hk, k', hk', hp, hf, hd⟩
    have hlt := hf.2
    rcases eq_or_eq_of_proj_eq hT hj hj' hk hne h hp with rfl | rfl <;>
      rcases eq_or_eq_of_proj_eq hT hj hj' hk' hne h (hf.1.symm.trans hp) with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · exact mul_pos (sub_pos.2 hlt) hd
    · rw [← neg_mul_neg, neg_sub, ← hs]
      exact mul_pos (sub_pos.2 hlt) hd
    · exact absurd hlt (lt_irrefl _)
  · intro hpos
    rcases hy.lt_or_gt with hlt | hlt
    · exact ⟨j, hj, j', hj', rfl, ⟨h, hlt⟩, (mul_pos_iff_of_pos_left (sub_pos.2 hlt)).1 hpos⟩
    · refine ⟨j', hj', j, hj, h.symm, ⟨h.symm, hlt⟩, ?_⟩
      rw [← neg_mul_neg, neg_sub, ← hs] at hpos
      exact (mul_pos_iff_of_pos_left (sub_pos.2 hlt)).1 hpos

/-- The link of a tangle without arcs, turned so that what was in front lies above. -/
private theorem exists_link (T : TangleB 0 l) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
      ∀ i s, L i s = toDiagramSpace (T.circle i (s / (2 * Real.pi))) :=
  ⟨T.circleLink.map toDiagramSpaceL toDiagramSpaceL.contDiff.contMDiff toDiagramSpace_injective
    fun x => by
      rw [mfderiv_eq_fderiv, toDiagramSpaceL.fderiv]
      exact toDiagramSpace_injective, fun _ _ => rfl⟩

/-- **The positive crossings are those with local writhe `1`.**  Let a tangle without arcs be in
generic position.  In the coordinates `(x, z, -y)`, in which what is in front lies above, it is a
link whose vertical projection is a plane diagram.  The positive crossings of the tangle are the
crossings of this diagram with local writhe `1`, and its other crossings have local writhe `-1`. -/
theorem HasGenericProjection.exists_localWrithe {T : TangleB 0 l} (hT : T.HasGenericProjection) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l)
      (D : Diagram.PlaneDiagram l),
      (∀ i t, L i (2 * Real.pi * t) =
        !₂[(T.circle i t).1, (T.circle i t).2.2, -(T.circle i t).2.1]) ∧
      D.IsProjectionOf L ∧ ∀ x : ℝ × ℝ,
        (T.IsPositiveCrossing x ↔ D.localWrithe !₂[x.1, x.2] = 1) ∧
        (x ∈ T.crossings ∧ ¬ T.IsPositiveCrossing x ↔ D.localWrithe !₂[x.1, x.2] = -1) := by
  obtain ⟨L, hL⟩ := exists_link T
  have hpi : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
  have hjet : ∀ i s, ∃ j ∈ T.jets, L i s = toDiagramSpace j.1 ∧
      deriv (L i) s = (1 / (2 * Real.pi)) • toDiagramSpace j.2 := fun i s => by
    refine ⟨_, .inr ⟨i, s / (2 * Real.pi), rfl⟩, hL i s, ?_⟩
    have h := hasDerivAt_toDiagramSpace_comp (γ := T.circle i) (t := s / (2 * Real.pi))
      ((T.circle_contDiff i).differentiable (by simp) _) 0 Real.two_pi_pos.ne'
    simp only [sub_zero, add_zero, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
    rw [show (L i : ℝ → _) = fun s => toDiagramSpace (T.circle i (s / (2 * Real.pi))) from
      funext (hL i)]
    exact h.deriv
  have hdet : ∀ v w : ℝ × ℝ × ℝ, Diagram.planeDet
      (Diagram.vertProj ((1 / (2 * Real.pi)) • toDiagramSpace v))
      (Diagram.vertProj ((1 / (2 * Real.pi)) • toDiagramSpace w)) =
        1 / (2 * Real.pi) * (1 / (2 * Real.pi)) * det2 (proj v) (proj w) := fun v w => by
    rw [vertProj_smul_toDiagramSpace, vertProj_smul_toDiagramSpace, ← map_smul, ← map_smul,
      planeDet_planeEquiv]
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hproj : ∀ {i i' s s' j j'}, L i s = toDiagramSpace j → L i' s' = toDiagramSpace j' →
      Diagram.vertProj (L i s) = Diagram.vertProj (L i' s') → proj j = proj j' := by
    intro i i' s s' j j' h h' e
    rw [h, h', vertProj_toDiagramSpace, vertProj_toDiagramSpace] at e
    exact planeEquiv.injective e
  have hcar : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  -- the diagram
  let D := Diagram.PlaneDiagram.ofLink L
    (fun i s => by
      obtain ⟨j, hj, -, hd⟩ := hjet i s
      rw [hd, vertProj_smul_toDiagramSpace]
      exact smul_ne_zero hpi.ne' fun e =>
        hT.1 j hj (planeEquiv.injective (e.trans (map_zero _).symm)))
    (fun i i' s s' h hne => by
      obtain ⟨j, hj, he, hd⟩ := hjet i s
      obtain ⟨j', hj', he', hd'⟩ := hjet i' s'
      refine Diagram.linearIndependent_of_planeDet_ne_zero ?_
      rw [hd, hd', hdet]
      exact mul_ne_zero (mul_pos hpi hpi).ne' (hT.2.1 j hj j' hj'
        (fun e => hne (L.injective (by rw [he, he', e]))) (hproj he he' h)))
    (fun i i' i'' s s' s'' h h' => by
      obtain ⟨j, hj, he, -⟩ := hjet i s
      obtain ⟨j', hj', he', -⟩ := hjet i' s'
      obtain ⟨j'', hj'', he'', -⟩ := hjet i'' s''
      exact (hT.2.2 _ (hcar j hj) _ (hcar j' hj') _ (hcar j'' hj'') (hproj he he' h)
        (hproj he' he'' h')).imp (fun e => L.injective (by rw [he, he', e]))
          (Or.imp (fun e => L.injective (by rw [he', he'', e]))
            fun e => L.injective (by rw [he, he'', e])))
  have hD : D.IsProjectionOf L := Diagram.PlaneDiagram.isProjectionOf_ofLink L _ _ _
  have hderiv : ∀ i s, deriv (D i) s = Diagram.vertProj (deriv (L i) s) := fun i s =>
    Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) s)
  have hpar : ∀ j ∈ T.jets, ∃ i s, L i s = toDiagramSpace j.1 ∧
      deriv (L i) s = (1 / (2 * Real.pi)) • toDiagramSpace j.2 := by
    rintro j (⟨i, -⟩ | ⟨i, t, rfl⟩)
    · exact i.elim0
    · obtain ⟨j, hj, he, hd⟩ := hjet i (2 * Real.pi * t)
      have e : L i (2 * Real.pi * t) = toDiagramSpace (T.circle i t) := by
        rw [hL, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      have h1 := snd_eq_of_mem_jets hj (.inr ⟨i, t, rfl⟩)
        (toDiagramSpace_injective (he.symm.trans e))
      exact ⟨i, _, e, by rw [hd, h1]⟩
  -- the local writhe at two points over each other
  have key : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, InFront j.1 j'.1 → D.localWrithe (planeEquiv (proj j.1)) =
      if 0 < det2 (proj j.2) (proj j'.2) then 1 else -1 := by
    intro j hj j' hj' hf
    obtain ⟨i, s, he, hd⟩ := hpar j hj
    obtain ⟨i', s', he', hd'⟩ := hpar j' hj'
    have h : D i s = D i' s' := by
      rw [hD.1, hD.1, he, he', vertProj_toDiagramSpace, vertProj_toDiagramSpace, hf.1]
    have hne : ¬ Diagram.SameParam i i' s s' := fun e => hf.2.ne <| congrArg (·.2.1) <|
      toDiagramSpace_injective <| he.symm.trans <|
        (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L e).trans he'
    have h1 := D.localWrithe_of_over h hne ((hD.2 i i' s s' h hne).2 (by
      rw [he, he']
      simpa using hf.2))
    rw [hD.1, he, vertProj_toDiagramSpace, hderiv, hderiv, hd, hd', hdet] at h1
    simpa only [mul_pos_iff_of_pos_left (mul_pos hpi hpi)] using h1
  refine ⟨L, D, fun i t => ?_, hD, fun x => ?_⟩
  · rw [hL, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    rfl
  have hx : (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) = planeEquiv x := by
    ext i
    fin_cases i <;> simp
  rw [hx]
  have h1 : T.IsPositiveCrossing x → D.localWrithe (planeEquiv x) = 1 := by
    rintro ⟨j, hj, j', hj', rfl, hf, hd⟩
    rw [key j hj j' hj' hf, if_pos hd]
  have h2 : x ∈ T.crossings → ¬ T.IsPositiveCrossing x → D.localWrithe (planeEquiv x) = -1 := by
    rintro ⟨p, hp, q, hq, hne, rfl, hqp⟩ hx
    rw [carrier_eq_image_jets] at hp hq
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨j', hj', rfl⟩ := hq
    have hy : j.1.2.1 ≠ j'.1.2.1 := fun e =>
      have h' : j'.1.1 = j.1.1 ∧ j'.1.2.2 = j.1.2.2 := Prod.ext_iff.1 hqp
      hne (Prod.ext h'.1.symm (Prod.ext e h'.2.symm))
    rcases hy.lt_or_gt with hlt | hlt
    · rw [key j hj j' hj' ⟨hqp.symm, hlt⟩,
        if_neg fun h => hx ⟨j, hj, j', hj', rfl, ⟨hqp.symm, hlt⟩, h⟩]
    · rw [← hqp, key j' hj' j hj ⟨hqp, hlt⟩,
        if_neg fun h => hx ⟨j', hj', j, hj, hqp, ⟨hqp, hlt⟩, h⟩]
  have h3 : D.localWrithe (planeEquiv x) ≠ 0 → x ∈ T.crossings := by
    intro h
    obtain ⟨i, i', s, s', h1, h2, hne⟩ := not_imp_comm.1 D.localWrithe_eq_zero h
    obtain ⟨j, hj, he, -⟩ := hjet i s
    obtain ⟨j', hj', he', -⟩ := hjet i' s'
    rw [hD.1, he, vertProj_toDiagramSpace] at h1
    rw [hD.1, he', vertProj_toDiagramSpace] at h2
    exact ⟨j.1, hcar j hj, j'.1, hcar j' hj', fun e => hne (L.injective (by rw [he, he', e])),
      planeEquiv.injective h1, planeEquiv.injective h2⟩
  refine ⟨⟨h1, fun h => ?_⟩, fun h => h2 h.1 h.2, fun h => ⟨h3 (by rw [h]; decide), fun h' => ?_⟩⟩
  · by_contra hx
    have := h2 (h3 (by rw [h]; decide)) hx
    rw [h] at this
    exact absurd this (by decide)
  · have := h1 h'
    rw [h] at this
    exact absurd this (by decide)

end TangleB
