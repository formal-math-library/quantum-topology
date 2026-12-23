import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.EventDisc
import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.GenericTimes

/-!
# Diagrams on the two sides of an event

Round the point of an event a small disc is fixed. At nearby times the diagrams, pulled back by
isotopies of the plane close to the identity, are outside the disc the projection at the time of
the event and meet the disc in the same arcs; inside, they cross as the moving branches do. So
any two of them differ by a change inside the disc.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- If functions tend together with their derivatives to one that is below `c` inside an interval
and crosses `c` with nonzero slope at its ends, and all of them equal `c` at the ends, then they
are eventually below `c` inside. -/
theorem eventually_lt_on_Ioo {α : Type*} [TopologicalSpace α] {x₀ : α} {f g : α → ℝ → ℝ}
    {f₀ g₀ : ℝ → ℝ} {L U c : ℝ}
    (hd : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc L U, HasDerivAt (f x) (g x t) t)
    (hf : ∀ t ∈ Icc L U, Tendsto (fun z : α × ℝ => f z.1 z.2) (𝓝 (x₀, t)) (𝓝 (f₀ t)))
    (hg : ∀ t ∈ Icc L U, Tendsto (fun z : α × ℝ => g z.1 z.2) (𝓝 (x₀, t)) (𝓝 (g₀ t)))
    (hL : ∀ᶠ x in 𝓝 x₀, f x L = c) (hU : ∀ᶠ x in 𝓝 x₀, f x U = c)
    (hgL : g₀ L < 0) (hgU : 0 < g₀ U) (hin : ∀ t ∈ Ioo L U, f₀ t < c) :
    ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Ioo L U, f x t < c := by
  have hloc : ∀ t ∈ Icc L U, ∀ᶠ z : α × ℝ in 𝓝 (x₀, t), z.2 ∈ Ioo L U → f z.1 z.2 < c := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hLt
    · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ((hg L ht).eventually (gt_mem_nhds hgL))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB
      filter_upwards [prod_mem_nhds (inter_mem hA (hd.and hL)) (Metric.ball_mem_nhds L hδ)]
        with z hz hzI
      obtain ⟨⟨hzA, hzd, hzL⟩, hzB⟩ := hz
      have hsub : ∀ s ∈ Icc L z.2, s ∈ Metric.ball L δ := fun s hs => by
        rw [Metric.mem_ball, Real.dist_eq] at hzB ⊢
        rw [abs_lt] at hzB ⊢
        constructor <;> linarith [hs.1, hs.2, hzI.1]
      have hanti : StrictAntiOn (f z.1) (Icc L z.2) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun s hs => (hzd s ⟨hs.1, hs.2.trans hzI.2.le⟩).continuousAt.continuousWithinAt)
          fun s hs => by
            rw [interior_Icc] at hs
            rw [(hzd s ⟨hs.1.le, hs.2.le.trans hzI.2.le⟩).deriv]
            exact hAB (mk_mem_prod hzA (hball (hsub s (Ioo_subset_Icc_self hs))))
      exact hzL ▸ hanti (left_mem_Icc.2 hzI.1.le) (right_mem_Icc.2 hzI.1.le) hzI.1
    rcases eq_or_lt_of_le ht.2 with rfl | htU
    · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ((hg t ht).eventually (lt_mem_nhds hgU))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB
      filter_upwards [prod_mem_nhds (inter_mem hA (hd.and hU)) (Metric.ball_mem_nhds t hδ)]
        with z hz hzI
      obtain ⟨⟨hzA, hzd, hzU⟩, hzB⟩ := hz
      have hsub : ∀ s ∈ Icc z.2 t, s ∈ Metric.ball t δ := fun s hs => by
        rw [Metric.mem_ball, Real.dist_eq] at hzB ⊢
        rw [abs_lt] at hzB ⊢
        constructor <;> linarith [hs.1, hs.2, hzI.2]
      have hmono : StrictMonoOn (f z.1) (Icc z.2 t) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun s hs => (hzd s ⟨hzI.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
          fun s hs => by
            rw [interior_Icc] at hs
            rw [(hzd s ⟨hzI.1.le.trans hs.1.le, hs.2.le⟩).deriv]
            exact hAB (mk_mem_prod hzA (hball (hsub s (Ioo_subset_Icc_self hs))))
      exact hzU ▸ hmono (left_mem_Icc.2 hzI.2.le) (right_mem_Icc.2 hzI.2.le) hzI.2
    exact ((hf t ht).eventually (gt_mem_nhds (hin t ⟨hLt, htU⟩))).mono fun z hz _ => hz
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x t => t ∈ Ioo L U → f x t < c) hloc] with x hx t ht
  exact hx t (Ioo_subset_Icc_self ht) ht

/-- If near `τ₀` the side where `κ' (τ - τ₀)` is negative lies in that where `κ (τ - τ₀)` is,
then `κ` and `κ'` have one sign. -/
lemma mul_pos_of_sides {κ κ' τ₀ : ℝ} (hκ' : κ' ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 τ₀)
    (h : ∀ τ ∈ V, κ' * (τ - τ₀) < 0 → κ * (τ - τ₀) < 0) : 0 < κ * κ' := by
  obtain ⟨τ, hτ, hs⟩ : ∃ τ ∈ V, κ' * (τ - τ₀) < 0 := by
    have ht : Tendsto (fun d : ℝ => τ₀ - d * κ') (𝓝[>] 0) (𝓝 τ₀) :=
      ((continuous_const.sub (continuous_id.mul continuous_const)).tendsto' 0 τ₀
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd, hd0⟩ := ((ht.eventually hV).and
      (eventually_mem_nhdsWithin : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0)).exists
    refine ⟨_, hd, ?_⟩
    nlinarith [mul_pos (mem_Ioi.1 hd0) (mul_self_pos.2 hκ')]
  have hp := mul_pos_of_neg_of_neg (h τ hτ hs) hs
  exact pos_of_mul_pos_left (b := (τ - τ₀) * (τ - τ₀)) (by linarith) (mul_self_nonneg _)

namespace DiagramArc

variable {n : ℕ} (α : DiagramArc n)

/-- An interior parameter lies on the closed arc. -/
lemma Contains.of_interior {p : Fin n × ℝ} (h : α.ContainsInterior p) : α.Contains p :=
  ⟨h.1, h.2.imp fun _ hk => Ioo_subset_Icc_self hk⟩

/-- A parameter of an arc that no arc holds in its interior is an end of it. -/
lemma start_or_finish_of_contains {p : Fin n × ℝ} (h : α.Contains p)
    (h' : ¬ α.ContainsInterior p) :
    ∃ s ∈ ({α.start, α.finish} : Set ℝ), SameParam (α.component, s) p := by
  obtain ⟨hc, k, hk⟩ := h
  refine ⟨p.2 + k, ?_, hc.symm, -k, by push_cast; ring⟩
  rcases hk.1.eq_or_lt with e | hl
  · exact Or.inl e.symm
  rcases hk.2.eq_or_lt with e | hr
  · exact Or.inr e
  exact absurd ⟨hc, k, hl, hr⟩ h'

/-- The ends of an arc are not interior to it. -/
lemma not_containsInterior_end {s : ℝ} (hs : s ∈ ({α.start, α.finish} : Set ℝ)) :
    ¬ α.ContainsInterior (α.component, s) := by
  rintro ⟨-, k, hk⟩
  simp only [mem_Ioo] at hk
  have hw := α.finish_lt
  have hl := α.start_lt
  rcases hs with rfl | hs
  · have h₁ : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
    have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h₁ h₂
    omega
  · rw [mem_singleton_iff] at hs
    subst hs
    have h₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have h₂ : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h₁ h₂
    omega

end DiagramArc

namespace CurveFamily

variable {F : CurveFamily} {τ₀ τ τ' : ℝ} {x₀ : ℝ × ℝ} {R : ℝ} {k : ℕ}
  {arc : Fin k → DiagramArc F.numComponents}

/-- The diagram `E`, its components numbered by `e`, is the projection at time `τ` pulled back to
agree outside a disc with the one at `τ₀`, inside keeping the meetings, heights and signs of
time `τ`. -/
structure IsPulledBack (F : CurveFamily) (τ₀ τ : ℝ) (x₀ : ℝ × ℝ) (R : ℝ)
    (arc : Fin k → DiagramArc F.numComponents) (E : PlaneDiagram)
    (e : Fin F.numComponents ≃ Fin E.numComponents) : Prop where
  meets : E.MeetsDiscIn x₀ R fun l => (arc l).map e
  outside : ∀ p : Fin F.numComponents × ℝ, (∀ l, ¬ (arc l).ContainsInterior p) →
    E.curve (e p.1) p.2 = F.plane p.1 (τ₀, p.2) ∧
      (E.IsOver (e p.1) p.2 ↔
        ∃ q, F.IsMeeting τ₀ p q ∧ F.height q.1 (τ₀, q.2) < F.height p.1 (τ₀, p.2))
  meet_iff : ∀ l l', ∀ s ∈ Ioo (arc l).start (arc l).finish,
    ∀ t ∈ Ioo (arc l').start (arc l').finish,
      E.curve (e (arc l).component) s = E.curve (e (arc l').component) t ↔
        F.plane (arc l).component (τ, s) = F.plane (arc l').component (τ, t)
  over_iff : ∀ l l', ∀ s ∈ Ioo (arc l).start (arc l).finish,
    ∀ t ∈ Ioo (arc l').start (arc l').finish,
      F.IsMeeting τ ((arc l).component, s) ((arc l').component, t) →
        (E.IsOver (e (arc l).component) s ↔
          F.height (arc l').component (τ, t) < F.height (arc l).component (τ, s))
  positive_iff : ∀ l l', ∀ s ∈ Ioo (arc l).start (arc l).finish,
    ∀ t ∈ Ioo (arc l').start (arc l').finish,
      F.plane (arc l).component (τ, s) = F.plane (arc l').component (τ, t) →
        (E.IsPositiveCrossing (e (arc l).component, s) (e (arc l').component, t) ↔
          0 < F.cross τ ((arc l).component, s) ((arc l').component, t))

namespace IsPulledBack

variable {E E' : PlaneDiagram} {e : Fin F.numComponents ≃ Fin E.numComponents}
  {e' : Fin F.numComponents ≃ Fin E'.numComponents}

/-- Two diagrams pulled back to one time differ inside the disc only. -/
theorem isLocalChange (h : F.IsPulledBack τ₀ τ x₀ R arc E e)
    (h' : F.IsPulledBack τ₀ τ' x₀ R arc E' e') :
    E.IsLocalChange E' (e.symm.trans e') fun l => (arc l).map e := by
  refine ⟨x₀, R, h.meets, ?_, fun ⟨j, t⟩ hp => ?_⟩
  · simpa [DiagramArc.map] using h'.meets
  obtain ⟨i, rfl⟩ := e.surjective j
  have hp' : ∀ l, ¬ (arc l).ContainsInterior (i, t) := fun l ⟨hc, hk⟩ =>
    hp l ⟨congrArg e hc, hk⟩
  obtain ⟨h₁, h₂⟩ := h.outside (i, t) hp'
  obtain ⟨h₁', h₂'⟩ := h'.outside (i, t) hp'
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h₁ h₁' h₂ h₂' ⊢
  exact ⟨h₁'.trans h₁.symm, h₂'.trans h₂.symm⟩

/-- The self-crossings of an arc are the meetings at time `τ` within it. -/
lemma selfCrossings_eq (h : F.IsPulledBack τ₀ τ x₀ R arc E e) (l : Fin k) :
    E.selfCrossings ((arc l).map e) = {st | (arc l).start < st.1 ∧ st.1 < st.2 ∧
      st.2 < (arc l).finish ∧
      F.plane (arc l).component (τ, st.1) = F.plane (arc l).component (τ, st.2)} := by
  ext ⟨s, t⟩
  simp only [PlaneDiagram.selfCrossings, DiagramArc.map, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> refine ⟨h₁, h₂, h₃, ?_⟩
  · exact (h.meet_iff l l s ⟨h₁, h₂.trans h₃⟩ t ⟨h₁.trans h₂, h₃⟩).1 h₄
  · exact (h.meet_iff l l s ⟨h₁, h₂.trans h₃⟩ t ⟨h₁.trans h₂, h₃⟩).2 h₄

/-- The crossings of two arcs are their meetings at time `τ`. -/
lemma mutualCrossings_eq (h : F.IsPulledBack τ₀ τ x₀ R arc E e) (l l' : Fin k) :
    E.mutualCrossings ((arc l).map e) ((arc l').map e) =
      {st | st.1 ∈ Ioo (arc l).start (arc l).finish ∧
        st.2 ∈ Ioo (arc l').start (arc l').finish ∧
        F.plane (arc l).component (τ, st.1) = F.plane (arc l').component (τ, st.2)} := by
  ext ⟨s, t⟩
  simp only [PlaneDiagram.mutualCrossings, DiagramArc.map, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨h₁, h₂, ?_⟩
  · exact (h.meet_iff l l' s h₁ t h₂).1 h₃
  · exact (h.meet_iff l l' s h₁ t h₂).2 h₃

end IsPulledBack

/-- Round an event point a disc can be chosen so that the diagrams at all nearby times are
isotopic to pulled back ones. -/
theorem exists_eventDiagrams (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (a : Fin k → Fin F.numComponents × ℝ)
    (hx : ∀ p : Fin F.numComponents × ℝ,
      F.plane p.1 (τ₀, p.2) = x₀ ↔ ∃ l, SameParam (a l) p)
    (hdist : ∀ l l', SameParam (a l) (a l') → l = l')
    (haway : ∀ l, ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate x₀
      (F.plane (a l).1 (τ₀, (a l).2 + r)) (partialParam (F.plane (a l).1) (τ₀, (a l).2 + r)))
    (himm : ∀ i t, F.plane i (τ₀, t) ≠ x₀ → partialParam (F.plane i) (τ₀, t) ≠ 0)
    (hreg : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ x₀ →
      F.cross τ₀ p q ≠ 0 ∧ ∀ r, F.IsMeeting τ₀ p r → SameParam q r)
    (hlocal : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F.plane i (τ₀, s) = F.plane j (τ₀, t) →
      (SameParam (i, s) (j, t) ∧ partialParam (F.plane i) (τ₀, s) ≠ 0) ∨
      F.cross τ₀ (i, s) (j, t) ≠ 0 ∨
      ∀ᶠ w : ℝ × ℝ in 𝓝 (s, t), F.IsMeeting τ₀ (i, w.1) (j, w.2) →
        F.cross τ₀ (i, w.1) (j, w.2) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∃ arc : Fin k → DiagramArc F.numComponents,
      (∀ l, (arc l).component = (a l).1 ∧ (a l).2 - ε < (arc l).start ∧
        (arc l).finish < (a l).2 + ε ∧ (arc l).start < (a l).2 ∧ (a l).2 < (arc l).finish) ∧
      (∀ l l' p, (arc l).Contains p → (arc l').Contains p → l = l') ∧
      (∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ x₀ → ∀ l, ¬ (arc l).Contains p) ∧
      ∀ᶠ τ in 𝓝 τ₀, ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (D : PlaneDiagram),
        D.IsProjectionOf (F.link hτ) → ∃ E, ∃ e : Fin F.numComponents ≃ Fin E.numComponents,
          D.IsIsotopic E ∧ F.IsPulledBack τ₀ τ x₀ R arc E e := by
  classical
  -- the crossings away from the event point
  obtain ⟨C₀, _, P₀, hmem, hmeet, hlt, hcross, hlist, hpair⟩ :=
    exists_transversal_list hτ₀ hlocal
  let C := {c : C₀ // F.plane (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) ≠ x₀}
  let Q : C × Bool → Fin F.numComponents × ℝ := fun y => P₀ (y.1.1, y.2)
  have hQ : ∀ (c : C) b, F.IsMeeting τ₀ (Q (c, b)) (Q (c, !b)) ∧
      F.plane (Q (c, b)).1 (τ₀, (Q (c, b)).2) =
        F.plane (P₀ (c.1, true)).1 (τ₀, (P₀ (c.1, true)).2) := fun c b => by
    have h₀ : F.IsMeeting τ₀ (Q (c, true)) (Q (c, false)) :=
      ⟨hmeet c.1, fun h => (hlt c.1).ne (height_eq_of_sameParam h τ₀)⟩
    cases b
    exacts [⟨h₀.symm, (hmeet c.1).symm⟩, ⟨h₀, rfl⟩]
  have hcov : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ x₀ →
      ∃ c b, SameParam (Q (c, b)) p ∧ SameParam (Q (c, !b)) q := fun p q hm hp => by
    obtain ⟨c, b, h₁, h₂⟩ := hlist p q hm (hreg p q hm hp).1
    refine ⟨⟨c, fun e => hp ?_⟩, b, h₁, h₂⟩
    rw [plane_eq_of_sameParam h₁ τ₀]
    cases b
    exacts [(hmeet c).symm.trans e, e]
  have hinj : ∀ x y, SameParam (Q x) (Q y) → x = y := by
    refine eq_of_sameParam_of_partner (fun c b d b' h => ?_) (fun c => hlt c.1)
      (fun x => hmem _) fun c d h₁ h₂ => Subtype.ext (hpair _ _ h₁ h₂)
    exact (hreg _ _ (hQ c b).1 ((hQ c b).2 ▸ c.2)).2 _
      ((hQ d b').1.congr h.symm ⟨rfl, 0, by simp⟩)
  -- the disc
  have hX : (range fun c : C => F.plane (P₀ (c.1, true)).1 (τ₀, (P₀ (c.1, true)).2)).Finite :=
    finite_range _
  obtain ⟨R, hR, arc, hwin, hdisc, hdisj, harc, hXR⟩ :=
    exists_eventDisc a x₀ hx hdist haway hX (by rintro ⟨c, hc⟩; exact c.2 hc) hε
  have hfar : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ≠ x₀ →
      F.plane p.1 (τ₀, p.2) ∉ roundDisc x₀ R := fun p q hm hp => by
    obtain ⟨c, b, h₁, -⟩ := hcov p q hm hp
    rw [plane_eq_of_sameParam h₁ τ₀, (hQ c b).2]
    exact hXR _ ⟨c, rfl⟩
  refine ⟨R, hR, arc, hwin, hdisj, fun p q hm hp l hl => hfar p q hm hp ((hdisc p).2 ⟨l, hl⟩), ?_⟩
  -- the free parameters are those inside the arcs
  let W : Fin F.numComponents → Set ℝ := fun i => {t | ∃ l, (arc l).ContainsInterior (i, t)}
  have hW : ∀ i, IsOpen (W i) := fun i => by
    rw [show W i = ⋃ l ∈ {l | i = (arc l).component}, ⋃ m : ℤ,
      (fun t : ℝ => t + m) ⁻¹' Ioo (arc l).start (arc l).finish by
        ext t; simp [W, DiagramArc.ContainsInterior, sub_lt_iff_lt_add, lt_sub_iff_add_lt]]
    exact isOpen_biUnion fun l _ => isOpen_iUnion fun m => isOpen_Ioo.preimage (by fun_prop)
  have hWper : ∀ i, ∀ t ∈ W i, ∀ m : ℤ, t + m ∈ W i := fun i t ⟨l, hi, j, hj⟩ m =>
    ⟨l, hi, j - m, by push_cast; convert hj using 1; ring⟩
  have hWcl : ∀ i, ∀ t ∈ closure (W i), F.plane i (τ₀, t) ∈ roundDisc x₀ R := fun i => by
    have hcl : IsClosed ((fun t => F.plane i (τ₀, t)) ⁻¹' roundDisc x₀ R) :=
      (isClosed_le (continuous_sqDist x₀) continuous_const).preimage
        ((F.contDiff_plane i).continuous.comp (Continuous.prodMk_right τ₀))
    exact closure_minimal (fun t ⟨l, hl⟩ =>
      (hdisc (i, t)).2 ⟨l, DiagramArc.Contains.of_interior _ hl⟩) hcl
  have hx_of : ∀ p : Fin F.numComponents × ℝ, p.2 ∉ W p.1 → F.plane p.1 (τ₀, p.2) ≠ x₀ := by
    rintro ⟨i, t⟩ hp he
    obtain ⟨l, hl₁, m, hm⟩ := (hx _).1 he
    obtain ⟨hc, -, -, hs, hf⟩ := hwin l
    simp only at hl₁ hm
    refine hp ⟨l, (hl₁.symm.trans hc.symm), -m, ?_⟩
    rw [hm]
    push_cast
    constructor <;> linarith
  obtain ⟨P, hP, htrack⟩ := F.exists_isTracking τ₀ Q (fun c => hmeet c.1) (fun c => hlt c.1)
    fun c => hcross c.1
  clear_value Q
  subst hP
  have hQout : ∀ x, F.plane (P τ₀ x).1 (τ₀, (P τ₀ x).2) ∉ roundDisc x₀ R := fun ⟨c, b⟩ =>
    hfar _ _ (hQ c b).1 ((hQ c b).2 ▸ c.2)
  obtain ⟨ψ, g, hev, hclose⟩ := htrack.exists_deformation (C := C) hinj W hW hWper
    (fun x h => hQout x (hWcl _ _ h)) (fun i t ht => himm i t (hx_of (i, t) ht))
    fun p q hp _ hm => hcov p q hm (hx_of p hp)
  -- the pulled back curves
  let φ : ℝ → Fin F.numComponents → ℝ → ℝ × ℝ := fun τ i t =>
    (ψ τ).invFun 1 (F.plane i (τ, (g τ i).toFun t))
  have hφd : ∀ τ i t, HasDerivAt (φ τ i) (deriv (φ τ i) t) t := fun τ i t =>
    ((((ψ τ).smooth_inv_at 1).comp ((F.contDiff_plane i).comp
      (contDiff_const.prodMk (g τ i).smooth))).differentiable (by simp) t).hasDerivAt
  have hφlim : ∀ i t, Tendsto (fun z : ℝ × ℝ => (φ z.1 i z.2, deriv (φ z.1 i) z.2)) (𝓝 (τ₀, t))
      (𝓝 (F.plane i (τ₀, t), partialParam (F.plane i) (τ₀, t))) := fun i t => by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hp : Continuous fun z : ℝ × ℝ =>
        (F.plane i (τ₀, z.2), partialParam (F.plane i) (τ₀, z.2)) := by
      have := (F.contDiff_plane i).continuous
      have := (contDiff_partialParam (F.contDiff_plane i)).continuous
      fun_prop
    have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 (τ₀, t), ∀ i s,
        ‖φ z.1 i s - F.plane i (τ₀, s)‖ < η / 2 ∧
        ‖deriv (φ z.1 i) s - partialParam (F.plane i) (τ₀, s)‖ < η / 2 :=
      (continuous_fst.tendsto (τ₀, t)).eventually (hclose (η / 2) (half_pos hη))
    filter_upwards [h₁, Metric.tendsto_nhds.1 (hp.tendsto (τ₀, t)) (η / 2) (half_pos hη)]
      with z hz hz'
    have hd : dist (φ z.1 i z.2, deriv (φ z.1 i) z.2)
        (F.plane i (τ₀, z.2), partialParam (F.plane i) (τ₀, z.2)) < η / 2 := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (hz i z.2).1 (hz i z.2).2
    linarith [dist_triangle (φ z.1 i z.2, deriv (φ z.1 i) z.2)
      (F.plane i (τ₀, z.2), partialParam (F.plane i) (τ₀, z.2))
      (F.plane i (τ₀, t), partialParam (F.plane i) (τ₀, t))]
  have hend : ∀ l, ∀ s ∈ ({(arc l).start, (arc l).finish} : Set ℝ), s ∉ W (arc l).component := by
    rintro l s hs ⟨l', hl'⟩
    have hl : (arc l).Contains ((arc l).component, s) := ⟨rfl, 0, by
      have := (arc l).start_lt
      rcases hs with rfl | hs
      · simpa using this.le
      · rw [mem_singleton_iff] at hs
        subst hs
        simpa using this.le⟩
    obtain rfl := hdisj l l' _ hl (DiagramArc.Contains.of_interior _ hl')
    exact (arc l).not_containsInterior_end hs hl'
  have hfix : ∀ᶠ τ in 𝓝 τ₀, ∀ i t, t ∉ W i → φ τ i t = F.plane i (τ₀, t) := by
    filter_upwards [hev] with τ hτ i t ht
    simp only [φ, ← hτ.1 i t ht]
    exact (ψ τ).left_inv 1 _
  have hopen : ∀ᶠ τ in 𝓝 τ₀, ∀ l, ∀ t ∈ Ioo (arc l).start (arc l).finish,
      φ τ (arc l).component t ∈ openRoundDisc x₀ R := by
    refine eventually_all.2 fun l => ?_
    set i := (arc l).component
    obtain ⟨hin, hbd, hsl, hfl⟩ := harc l
    have hr : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => 2 * radialRate x₀ z.1 z.2 := by
      unfold radialRate
      fun_prop
    have hends : ∀ s ∈ ({(arc l).start, (arc l).finish} : Set ℝ),
        ∀ᶠ τ in 𝓝 τ₀, sqDist x₀ (φ τ i s) = R ^ 2 := fun s hs => by
      filter_upwards [hfix] with τ hτ
      rw [hτ i s (hend l s hs)]
      exact hbd s hs
    exact eventually_lt_on_Ioo (f₀ := fun t => sqDist x₀ (F.plane i (τ₀, t)))
      (g₀ := fun t => 2 * radialRate x₀ (F.plane i (τ₀, t)) (partialParam (F.plane i) (τ₀, t)))
      (Eventually.of_forall fun τ t _ => hasDerivAt_sqDist (hφd τ i t))
      (fun t _ => ((continuous_sqDist x₀).tendsto _).comp
        ((continuous_fst.tendsto _).comp (hφlim i t)))
      (fun t _ => (hr.tendsto _).comp (hφlim i t)) (hends _ (mem_insert _ _))
      (hends _ (mem_insert_of_mem _ rfl)) (by linarith) (by linarith) hin
  filter_upwards [hev, hfix, hopen, htrack.eventually_crossing] with τ hall hfix hopen hcr hτ D hD
  obtain ⟨-, hg, hgP⟩ := hall
  obtain ⟨E, e, hiso, hE, hov⟩ : ∃ E, ∃ e : Fin F.numComponents ≃ Fin E.numComponents,
      D.IsIsotopic E ∧ (∀ i t, E.curve (e i) t = φ τ i t) ∧
      ∀ p q : Fin F.numComponents × ℝ, E.curve (e p.1) p.2 = E.curve (e q.1) q.2 →
        ¬ SameParam p q → (E.IsOver (e p.1) p.2 ↔
          F.height q.1 (τ, (g τ q.1).toFun q.2) < F.height p.1 (τ, (g τ p.1).toFun p.2)) := by
    obtain ⟨E, e, hiso, hcur, hover⟩ := hD.exists_moved (ψ τ).symm (g τ)
    refine ⟨E, e, hiso, fun i t => (hcur i t).trans ?_, fun p q h h' => (hover p q h h').trans
      (link_height_lt_iff hτ (q.1, (g τ q.1).toFun q.2) (p.1, (g τ p.1).toFun p.2))⟩
    exact congrArg ((ψ τ).invFun 1) (congrFun (link_shadow hτ i) _)
  have hEout : ∀ p : Fin F.numComponents × ℝ, p.2 ∉ W p.1 →
      E.curve (e p.1) p.2 = F.plane p.1 (τ₀, p.2) := fun p hp => (hE _ _).trans (hfix _ _ hp)
  have hsame : ∀ p q : Fin F.numComponents × ℝ,
      SameParam (e p.1, p.2) (e q.1, q.2) ↔ SameParam p q := fun p q => by
    simp [SameParam]
  have hint : ∀ p : Fin F.numComponents × ℝ, p.2 ∈ W p.1 →
      E.curve (e p.1) p.2 ∈ openRoundDisc x₀ R := by
    rintro ⟨i, t⟩ ⟨l, hi, m, hm⟩
    simp only at hi hm ⊢
    subst hi
    rw [← E.curve_add_int (e (arc l).component) t m, hE]
    exact hopen l _ hm
  have hmeetsW : ∀ p : Fin F.numComponents × ℝ,
      E.curve (e p.1) p.2 ∈ roundDisc x₀ R ↔ ∃ l, (arc l).Contains p := fun p => by
    by_cases hp : p.2 ∈ W p.1
    · exact iff_of_true (show sqDist x₀ _ ≤ R ^ 2 from (hint p hp).le)
        (hp.imp fun l hl => DiagramArc.Contains.of_interior _ hl)
    · rw [hEout p hp]
      exact hdisc p
  -- a crossing with one branch outside the open disc has both outside and is a followed one
  have hsplit : ∀ p q : Fin F.numComponents × ℝ, p.2 ∉ W p.1 →
      E.curve (e p.1) p.2 = E.curve (e q.1) q.2 → ¬ SameParam p q →
      q.2 ∉ W q.1 ∧ F.IsMeeting τ₀ p q := fun p q hp hpq hne => by
    by_cases hq : q.2 ∈ W q.1
    swap
    · exact ⟨hq, by rw [← hEout p hp, ← hEout q hq]; exact hpq, hne⟩
    exfalso
    have hqi := hpq ▸ hint q hq
    obtain ⟨l, hl⟩ := (hmeetsW p).1 (show sqDist x₀ _ ≤ R ^ 2 from hqi.le)
    obtain ⟨s, hs, h₁, m, hm⟩ := (arc l).start_or_finish_of_contains hl fun h => hp ⟨l, h⟩
    rw [hEout p hp] at hqi
    simp only at h₁ hm
    rw [← h₁, hm, plane_add_int] at hqi
    exact hqi.ne ((harc l).2.1 s hs)
  have hfull : ∀ c b, SameParam (P τ₀ (c, b)) (P τ₀ (c, b)) := fun c b => ⟨rfl, 0, by simp⟩
  refine ⟨E, e, hiso, ⟨⟨hR, fun q => ?_, fun l l' q h₁ h₂ => ?_, fun l => ⟨fun t ht => ?_, ?_⟩⟩,
    fun p hp => ?_, fun l l' s hs t ht => ?_, fun l l' s hs t ht hm => ?_,
    fun l l' s hs t ht hm => ?_⟩⟩
  · obtain ⟨i, hi⟩ := e.surjective q.1
    rw [← hi, hmeetsW (i, q.2)]
    simp only [DiagramArc.Contains, DiagramArc.map, ← hi, EmbeddingLike.apply_eq_iff_eq]
  · obtain ⟨i, hi⟩ := e.surjective q.1
    simp only [DiagramArc.Contains, DiagramArc.map, ← hi, EmbeddingLike.apply_eq_iff_eq] at h₁ h₂
    exact hdisj l l' (i, q.2) h₁ h₂
  · exact hint ((arc l).component, t) ⟨l, rfl, 0, by simpa [DiagramArc.map] using ht⟩
  · intro s hs
    change s ∈ ({(arc l).start, (arc l).finish} : Set ℝ) at hs
    have hsW := hend l s hs
    refine ⟨fun h => ?_, fun ⟨j, u⟩ hq => ?_⟩
    · rw [show ((arc l).map e).component = e (arc l).component from rfl,
        hEout ((arc l).component, s) hsW] at h
      exact h.ne ((harc l).2.1 s hs)
    obtain ⟨i, rfl⟩ := e.surjective j
    change SameParam (e (arc l).component, s) (e i, u)
    by_contra hne
    obtain ⟨-, hm⟩ := hsplit ((arc l).component, s) (i, u) hsW hq
      fun h => hne ((hsame _ (i, u)).2 h)
    refine hfar _ _ hm (hx_of ((arc l).component, s) hsW) ?_
    show sqDist x₀ _ ≤ R ^ 2
    exact ((harc l).2.1 s hs).le
  · have hpW : p.2 ∉ W p.1 := fun ⟨l, hl⟩ => hp l hl
    refine ⟨hEout p hpW, ?_⟩
    have key : ∀ q, F.IsMeeting τ₀ p q → q.2 ∉ W q.1 → (E.IsOver (e p.1) p.2 ↔
        F.height q.1 (τ₀, q.2) < F.height p.1 (τ₀, p.2)) := fun q hm hq => by
      rw [hov p q (by rw [hEout p hpW, hEout q hq]; exact hm.1) hm.2]
      obtain ⟨c, b, h₁, h₂⟩ := hcov p q hm (hx_of p hpW)
      have hat : ∀ {x r}, SameParam (P τ₀ x) r →
          F.height r.1 (τ₀, r.2) = F.height (P τ₀ x).1 (τ₀, (P τ₀ x).2) ∧
          F.height r.1 (τ, (g τ r.1).toFun r.2) = F.height (P τ x).1 (τ, (P τ x).2) :=
        fun {x r} h => by
          refine ⟨height_eq_of_sameParam h τ₀, ?_⟩
          obtain ⟨h₁, m, hm⟩ := h
          rw [← h₁, hm, CircleReparam.map_add_int, height_add_int, hgP, htrack.comp τ x]
      obtain ⟨a₀, a₁⟩ := hat h₁
      obtain ⟨b₀, b₁⟩ := hat h₂
      rw [a₀, a₁, b₀, b₁]
      cases b
      · exact iff_of_false (hcr c).2.1.not_gt (htrack.height_lt c).not_gt
      · exact iff_of_true (hcr c).2.1 (htrack.height_lt c)
    refine ⟨fun h => ?_, fun ⟨q, hm, hlt'⟩ => ?_⟩
    · obtain ⟨⟨j, u⟩, hq, hne⟩ := E.over_double (e p.1, p.2) h
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨hqW, hm⟩ := hsplit p (i, u) hpW hq fun h' => hne ((hsame p (i, u)).2 h')
      exact ⟨_, hm, (key _ hm hqW).1 h⟩
    · refine (key q hm fun hqW => ?_).2 hlt'
      refine hfar p q hm (hx_of p hpW) ?_
      rw [hm.1]
      obtain ⟨l, hl⟩ := hqW
      exact (hdisc q).2 ⟨l, DiagramArc.Contains.of_interior _ hl⟩
  · rw [hE, hE]
    simp only [φ, hg _ s ⟨l, rfl, 0, by simpa using hs⟩, hg _ t ⟨l', rfl, 0, by simpa using ht⟩]
    exact ⟨fun h => ((ψ τ).symm.injective_at 1 h), fun h => by rw [h]⟩
  · have hs' := hg _ s ⟨l, rfl, 0, by simpa using hs⟩
    have ht' := hg _ t ⟨l', rfl, 0, by simpa using ht⟩
    refine (hov ((arc l).component, s) ((arc l').component, t) ?_ hm.2).trans ?_
    · rw [hE, hE]
      simp only [φ, hs', ht', hm.1]
    · simp only [hs', ht']
  · have hd : ∀ (m : Fin k), ∀ u ∈ Ioo (arc m).start (arc m).finish,
        deriv (E.curve (e (arc m).component)) u = fderiv ℝ ((ψ τ).symm.toFun 1)
          (F.plane (arc m).component (τ, u)) (partialParam (F.plane (arc m).component) (τ, u)) :=
      fun m u hu => by
        have heq : E.curve (e (arc m).component) =ᶠ[𝓝 u]
            (ψ τ).symm.toFun 1 ∘ fun v => F.plane (arc m).component (τ, v) := by
          filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
          rw [hE]
          simp only [φ, hg _ v ⟨m, rfl, 0, by simpa using hv⟩]
          rfl
        exact heq.deriv_eq.trans ((((ψ τ).symm.smooth_at 1).differentiable (by simp) _).hasFDerivAt
          |>.comp_hasDerivAt u (F.hasDerivAt_plane _ τ u)).deriv
    simp only [PlaneDiagram.IsPositiveCrossing]
    rw [hd l s hs, hd l' t ht, hm, PlaneIsotopy.planeCross_fderiv]
    exact ⟨fun h => pos_of_mul_pos_right h ((ψ τ).symm.jacobian_pos _ _).le,
      fun h => mul_pos ((ψ τ).symm.jacobian_pos _ _) h⟩

end CurveFamily

end Canon
