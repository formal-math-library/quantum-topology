import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.CrossBox

/-!
# Labels of the regions of a shadow

Values attached to the faces of a connected code that is drawn by the shadow of a link give a
function on the plane which is constant near every point off the shadow and takes, in each of the
four quarters at a crossing, the value of the face that has this quarter as a corner. A point is
assigned to a face by the winding numbers of the face boundaries about it, so no Jordan curve
argument is needed.

## Main results

* `Canon.LinkDiagram.Visits.exists_isFaceLabel`
-/

noncomputable section

open Set Filter Topology Complex

namespace Canon.LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) {G : Type*}

/-- The slot naming the face at a quarter of a crossing: `u` says that the quarter is on the side
of slot `1` along the upper strand, `v` that it is on the side of slot `2` along the lower one. -/
def quarterSlot (u v : Bool) : Fin 4 := if u then (if v then 2 else 1) else (if v then 3 else 0)

/-- A function on the plane that gives the points off the shadow the values `R` of their faces: it
is constant near each of them, and in the quarters at a crossing it takes the value of the face
with that corner. -/
structure IsFaceLabel (R : Fin D.numCrossings × Fin 4 → G) (φ : ℝ × ℝ → G) : Prop where
  eventually_eq : ∀ p : ℝ × ℝ, (∀ i t, L.shadow i t ≠ p) → ∀ᶠ q in 𝓝 p, φ q = φ p
  quarter : ∀ c, ∃ η > 0, ∀ a b : ℝ, |a| < η → |b| < η → a ≠ 0 → b ≠ 0 →
    φ ((V.crossFrame c).map (V.time (c, true) + a, V.time (c, false) + b)) =
      R (c, quarterSlot (decide (0 < D.realSign c * a)) (decide (0 < b)))

/-- Values on the faces of a connected code are the values of a face label on its drawing. -/
theorem exists_isFaceLabel [Nonempty G] (hconn : D.toUnorientedDiagram.IsConnected)
    (R : Fin D.numCrossings × Fin 4 → G) (hface : ∀ x, R (D.turn (D.edge x)) = R x) :
    ∃ φ, V.IsFaceLabel R φ := by
  classical
  obtain ⟨P, hP⟩ := IsProjectionVia.exists_planeRealisation (L := L) (D := D) V.generic
    (strand := V.strand) ⟨V.injective, V.mem_range,
      fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩
  choose μ hμ harc using hP
  -- one circulation for each face, and its potential
  let z : Quotient D.faceSetoid → Fin D.numCrossings × Fin 4 → ℝ := fun Φ =>
    D.toUnorientedDiagram.faceDifference (Pi.single Φ 1)
  have hz : ∀ Φ, (∀ x, z Φ (D.edge x) = -z Φ x) ∧ ∀ c, ∑ s, z Φ (c, s) = 0 := fun Φ =>
    UnorientedDiagram.mem_circulations_iff.1
      (D.toUnorientedDiagram.faceDifference_mem_circulations _)
  choose Λ hΛ using fun Φ x => P.exists_leftValue (hz Φ).1 (hz Φ).2 x
  let ψ : Fin D.numCrossings × Fin 4 → Quotient D.faceSetoid → ℝ := fun x Φ => Λ Φ (D.edge x)
  -- potentials tell the faces apart
  have hψ : ∀ x y, ψ x = ψ y →
      (Quotient.mk D.faceSetoid x : Quotient D.faceSetoid) = Quotient.mk D.faceSetoid y := by
    intro x y hxy
    let d : Fin D.numCrossings × Fin 4 → ℝ := fun w =>
      ψ w (Quotient.mk _ x) - (Pi.single (Quotient.mk D.faceSetoid x) (1 : ℝ) : _ → ℝ)
        (Quotient.mk _ w)
    have hedge : ∀ w, d (D.edge w) = d w := fun w => by
      have := P.leftValue_sub (hz (Quotient.mk _ x)).1 (hz (Quotient.mk _ x)).2 (hΛ _) w
      simp only [d, ψ, D.edge_edge, z, UnorientedDiagram.faceDifference, LinearMap.coe_mk,
        AddHom.coe_mk] at this ⊢
      linarith
    have hturn : ∀ w, d (D.turn w) = d w := fun w => by
      have h1 : (Quotient.mk D.faceSetoid (D.turn w) : Quotient D.faceSetoid) =
          Quotient.mk D.faceSetoid (D.edge w) := by
        refine (Quotient.sound ?_).symm
        exact Relation.EqvGen.rel (r := fun u v => D.turn (D.edge u) = v ∨ id u = v) (D.edge w)
          (D.turn w) (Or.inl (show D.turn (D.edge (D.edge w)) = D.turn w by rw [D.edge_edge]))
      rw [← hedge w]
      simp only [d, ψ, D.edge_edge, h1,
        P.leftValue_turn (hz (Quotient.mk _ x)).1 (hz (Quotient.mk _ x)).2 (hΛ _) w]
    have hconst : D.pieceSetoid ≤ Setoid.ker d := by
      refine Setoid.eqvGen_le ?_
      rintro u w (rfl | rfl)
      exacts [(hedge u).symm, (hturn u).symm]
    have hsub : Nat.card (Quotient D.pieceSetoid) ≤ 1 := by
      have h : numClassesUnder D.edge D.turn + D.numFreeCircles = 1 := hconn
      rw [numClassesUnder_eq_card_quotient D.edge_injective D.toUnorientedDiagram.turn_injective]
        at h
      exact Nat.le_of_add_right_le h.le
    have : Subsingleton (Quotient D.pieceSetoid) := Finite.card_le_one_iff_subsingleton.1 hsub
    have hd : d x = d y := hconst (Quotient.exact (Subsingleton.elim
      (Quotient.mk D.pieceSetoid x) (Quotient.mk D.pieceSetoid y)))
    by_contra hne
    simp [d, hxy, Pi.single_apply, Ne.symm hne] at hd
  let e := equivRealProdCLM.symm
  let φ : ℝ × ℝ → G := fun p =>
    if h : ∃ x, (fun Φ => P.winding (z Φ) (e p)) = ψ x then R h.choose else Classical.arbitrary G
  have hR : ∀ x y, Quotient.mk D.faceSetoid x = Quotient.mk D.faceSetoid y → R x = R y := by
    have : D.faceSetoid ≤ Setoid.ker R := by
      refine Setoid.eqvGen_le ?_
      rintro u w (rfl | rfl)
      exacts [(hface u).symm, rfl]
    exact fun x y h => this (Quotient.exact h)
  refine ⟨φ, ⟨fun p hp => ?_, fun c => ?_⟩⟩
  · have hsupp : e p ∉ P.support := by
      intro h
      obtain ⟨x, t, -, ht⟩ := mem_iUnion.1 h
      rw [harc] at ht
      exact hp _ _ (e.injective ht)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 P.isClosed_support.isOpen_compl _ hsupp
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (e p) hr)]
      with q hq
    have hw : (fun Φ => P.winding (z Φ) (e q)) = fun Φ => P.winding (z Φ) (e p) := funext fun Φ =>
      P.winding_eq_of_isPreconnected (hz Φ).1 (hz Φ).2 (convex_ball (e p) r).isPreconnected
        continuousOn_id (fun a ha => hball ha) hq (Metric.mem_ball_self hr)
    simp only [φ, hw]
  · choose hturn η hη hcorner using fun Φ s => P.exists_corner_winding (hz Φ).1 (hz Φ).2 (hΛ Φ) c s
    obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ (Φ : Quotient D.faceSetoid) (s s' : Fin 4),
        ε ≤ η Φ s * |μ (c, s')| := by
      have hpos : ∀ w : Quotient D.faceSetoid × Fin 4 × Fin 4,
          0 < η w.1 w.2.1 * |μ (c, w.2.2)| := fun w => by
        refine mul_pos (hη _ _) (abs_pos.2 fun h0 => ?_)
        have := hμ (c, w.2.2)
        simp [h0] at this
      obtain ⟨w, hw⟩ := Finite.exists_min fun w : Option (Quotient D.faceSetoid × Fin 4 × Fin 4) =>
        w.elim 1 fun w => η w.1 w.2.1 * |μ (c, w.2.2)|
      exact ⟨_, by cases w <;> simp [hpos], fun Φ s s' => hw (some (Φ, s, s'))⟩
    refine ⟨ε, hε, fun a b ha hb ha0 hb0 => ?_⟩
    set p := (V.crossFrame c).map (V.time (c, true) + a, V.time (c, false) + b)
    -- the point is in the corner of two slots, one on each strand
    have key : ∀ (s : Fin 4) (upperFirst : Bool),
        isUpper (c, s) = upperFirst → isUpper (c, s + 1) = !upperFirst →
        0 < (if upperFirst then a else b) / μ (c, s) →
        0 < (if upperFirst then b else a) / μ (c, s + 1) → φ p = R (c, s + 1) := by
      intro s upperFirst hu1 hu2 h1 h2
      have hmem : ∀ Φ (s' : Fin 4) (w : ℝ), |w| < ε → 0 < w / μ (c, s') →
          w / μ (c, s') ∈ Ioo 0 (η Φ s) := fun Φ s' w hw h => by
        refine ⟨h, ?_⟩
        rw [← abs_of_pos h, abs_div, div_lt_iff₀ (abs_pos.2 fun h0 => by simp [h0] at h)]
        exact hw.trans_le (hεle Φ s s')
      have hpt : P.arc (c, s) ((if upperFirst then a else b) / μ (c, s)) +
          P.arc (c, s + 1) ((if upperFirst then b else a) / μ (c, s + 1)) - P.point c = e p := by
        have hμ0 : ∀ s', μ (c, s') ≠ 0 := fun s' h0 => by
          have := hμ (c, s'); simp [h0] at this
        have hpoint : P.point c = e (L.shadow (V.comp (c, true)) (V.time (c, true))) := by
          rw [← P.arc_zero (c, 1), harc]
          simp [isUpper, Link.complexShadow, e]
        rw [harc, harc, hu1, hu2, mul_div_cancel₀ _ (hμ0 _), mul_div_cancel₀ _ (hμ0 _), hpoint]
        cases upperFirst <;>
          simp [p, e, PlaneFrame.map, crossFrame, Link.complexShadow, map_add, map_sub]
        ring
      have hval : (fun Φ => P.winding (z Φ) (e p)) = ψ (c, s + 1) := funext fun Φ => by
        rw [← hpt, hcorner Φ s _ (hmem Φ s _ (by cases upperFirst <;> simp [ha, hb]) h1) _
          (hmem Φ (s + 1) _ (by cases upperFirst <;> simp [ha, hb]) h2)]
        exact (hturn Φ s).symm
      have hex : ∃ x, (fun Φ => P.winding (z Φ) (e p)) = ψ x := ⟨_, hval⟩
      simp only [φ, dif_pos hex]
      exact hR _ _ (hψ _ _ (hex.choose_spec.symm.trans hval))
    have hsign : ∀ s', if D.isOutgoing (c, s') then 0 < μ (c, s') else μ (c, s') < 0 :=
      fun s' => hμ (c, s')
    have h0 : μ (c, 0) < 0 := by simpa [isOutgoing] using hsign 0
    have h2 : 0 < μ (c, 2) := by simpa [isOutgoing] using hsign 2
    have h13 : 0 < D.realSign c * μ (c, 1) ∧ D.realSign c * μ (c, 3) < 0 := by
      have h1 := hsign 1
      have h3 := hsign 3
      cases hb : D.isPositive c <;> simp [isOutgoing, realSign, hb] at h1 h3 ⊢ <;> exact ⟨h1, h3⟩
    have hs : D.realSign c * D.realSign c = 1 := by unfold realSign; split_ifs <;> norm_num
    have hdiv : ∀ w m : ℝ, 0 < D.realSign c * w * (D.realSign c * m) → 0 < w / m := fun w m h => by
      rw [mul_mul_mul_comm, hs, one_mul] at h
      exact div_pos_iff.2 (pos_and_pos_or_neg_and_neg_of_mul_pos h)
    rcases lt_or_gt_of_ne (show D.realSign c * a ≠ 0 from mul_ne_zero (fun h => by
        rw [h, mul_zero] at hs; exact zero_ne_one hs) ha0) with hA | hA <;>
      rcases lt_or_gt_of_ne hb0 with hB | hB
    · simpa [quarterSlot, hA.not_gt, hB.not_gt] using key 3 true rfl rfl
        (hdiv _ _ (mul_pos_of_neg_of_neg hA h13.2)) (div_pos_of_neg_of_neg hB h0)
    · simpa [quarterSlot, hA.not_gt, hB] using key 2 false rfl rfl (div_pos hB h2)
        (hdiv _ _ (mul_pos_of_neg_of_neg hA h13.2))
    · simpa [quarterSlot, hA, hB.not_gt] using key 0 false rfl rfl (div_pos_of_neg_of_neg hB h0)
        (hdiv _ _ (mul_pos hA h13.1))
    · simpa [quarterSlot, hA, hB] using key 1 true rfl rfl (hdiv _ _ (mul_pos hA h13.1))
        (div_pos hB h2)

end Canon.LinkDiagram.Visits
