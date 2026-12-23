import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.Deformation
import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.MovedDiagram
import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.Steps
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Regular

/-!
# Times of general position

While a moving link stays in general position its plane diagram moves by an isotopy of the plane.
-/

noncomputable section

open Set Filter Topology

namespace Canon.CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ} {R : PlaneDiagram → PlaneDiagram → Prop}

/-- Near a time of general position the plane diagrams are isotopic to those at that time. -/
theorem eventually_isIsotopic (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hgen : (F.link hτ₀).IsGeneric) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (D D' : PlaneDiagram),
      D.IsProjectionOf (F.link hτ₀) → D'.IsProjectionOf (F.link hτ) → D.IsIsotopic D' := by
  obtain ⟨C, _, P₀, hP₀⟩ := hgen.exists_finite_crossingList
  have hm : ∀ c, F.plane (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) =
      F.plane (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) := fun c =>
    (link_shadow_eq_iff hτ₀ _ _).1 (hP₀.shadow_eq c)
  have hz : ∀ c, F.height (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) <
      F.height (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) := fun c =>
    (link_height_lt_iff hτ₀ _ _).1 (hP₀.height_lt c)
  obtain ⟨P, rfl, htrack⟩ := F.exists_isTracking τ₀ P₀ hm hz fun c =>
    cross_ne_zero_of_isGeneric hgen _ _ ⟨hm c, fun h => (hz c).ne (height_eq_of_sameParam h τ₀)⟩
  have hcov : ∀ p q, F.IsMeeting τ₀ p q →
      ∃ c b, SameParam (P τ₀ (c, b)) p ∧ SameParam (P τ₀ (c, !b)) q := fun p q h => by
    rcases lt_or_gt_of_ne (height_ne_of_isMeeting hτ₀ h) with hlt | hlt
    · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet q p ((link_shadow_eq_iff hτ₀ _ _).2 h.1.symm)
        ((link_height_lt_iff hτ₀ _ _).2 hlt)
      exact ⟨c, false, h₂, h₁⟩
    · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet p q ((link_shadow_eq_iff hτ₀ _ _).2 h.1)
        ((link_height_lt_iff hτ₀ _ _).2 hlt)
      exact ⟨c, true, h₁, h₂⟩
  obtain ⟨ψ, g, hev, -⟩ := htrack.exists_deformation hP₀.eq_of_sameParam (fun _ => ∅)
    (fun _ => isOpen_empty) (fun _ t ht => absurd ht (Set.notMem_empty t))
    (fun x => by simp) (fun i t _ => deriv_link_shadow hτ₀ i t ▸ hgen.immersed i t)
    fun p q _ _ h => hcov p q h
  filter_upwards [hev, htrack.eventually_crossing] with τ hall hcr hτ D D' hD hD'
  obtain ⟨hψ, -, hg⟩ := hall
  obtain ⟨E, e, hiso, hE, hover⟩ := hD'.exists_moved (ψ τ).symm (g τ)
  have hcurve : ∀ i t, E.curve (e i) t = F.plane i (τ₀, t) := fun i t => by
    rw [hE]
    refine (congrArg _ (congrFun (link_shadow hτ i) _)).trans ?_
    exact (congrArg ((ψ τ).invFun 1) (hψ i t (Set.notMem_empty t)).symm).trans ((ψ τ).left_inv 1 _)
  have hP : E.IsProjectionOf (F.link hτ₀) := by
    refine ⟨e.symm, fun _ => .id, fun j t => ?_, fun p q hpq hne => ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      refine (congrFun (link_shadow hτ₀ (e.symm (e i))) t).trans ?_
      simp only [Equiv.symm_apply_apply, hcurve]
    obtain ⟨j, s⟩ := p
    obtain ⟨j', t⟩ := q
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨i', rfl⟩ := e.surjective j'
    simp only at hpq hne ⊢
    have hne' : ¬ SameParam (i, s) (i', t) := fun h => hne ⟨congrArg e h.1, h.2⟩
    rw [hover (i, s) (i', t) hpq hne']
    refine (link_height_lt_iff hτ (i', (g τ i').toFun t) (i, (g τ i).toFun s)).trans
      (Iff.trans ?_ (link_height_lt_iff hτ₀ (e.symm (e i'), t) (e.symm (e i), s)).symm)
    simp only [Equiv.symm_apply_apply]
    rw [hcurve, hcurve] at hpq
    -- both sides are the order of a followed crossing
    obtain ⟨c, b, h₁, h₂⟩ := hcov (i, s) (i', t) ⟨hpq, hne'⟩
    have hat : ∀ {x p}, SameParam (P τ₀ x) p →
        F.height p.1 (τ₀, p.2) = F.height (P τ₀ x).1 (τ₀, (P τ₀ x).2) ∧
        F.height p.1 (τ, (g τ p.1).toFun p.2) = F.height (P τ x).1 (τ, (P τ x).2) :=
      fun {x p} h => by
        refine ⟨height_eq_of_sameParam h τ₀, ?_⟩
        obtain ⟨h₁, k, hk⟩ := h
        rw [← h₁, hk, CircleReparam.map_add_int, height_add_int, hg, htrack.comp τ x]
    obtain ⟨a₀, a₁⟩ := hat h₁
    obtain ⟨b₀, b₁⟩ := hat h₂
    simp only at a₀ a₁ b₀ b₁
    rw [a₀, a₁, b₀, b₁]
    cases b
    · exact iff_of_false (hcr c).2.1.not_gt (htrack.height_lt c).not_gt
    · exact iff_of_true (hcr c).2.1 (htrack.height_lt c)
  exact (hD.isIsotopic_diagram hP).trans hiso.symm

/-- A time of general position needs only plane isotopies. -/
theorem isPlaneStepAt_of_isGeneric (hI : ∀ D D', PlaneDiagram.IsIsotopic D D' → R D D')
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hgen : (F.link hτ₀).IsGeneric) : F.IsPlaneStepAt R τ₀ := by
  obtain ⟨U, hU, hgenU, -⟩ := isJoinedAt_of_isGeneric (free := ()) (F.isMarking_const ()) hτ₀ hgen
  obtain ⟨D₀, hD₀⟩ := hgen.exists_planeDiagram
  obtain ⟨V, hV, hiso⟩ := eventually_iff_exists_mem.1 (eventually_isIsotopic hτ₀ hgen)
  exact ⟨U ∩ V, inter_mem hU hV, fun τ hτ => hgenU τ hτ.1,
    fun τ hτ τ' hτ' hI₁ hI₂ D D' hD hD' => .single (hI _ _
      ((hiso τ hτ.2 hI₁ D₀ D hD₀ hD).symm.trans (hiso τ' hτ'.2 hI₂ D₀ D' hD₀ hD')))⟩

/-- If all times of an interval are of general position, its ends have isotopic diagrams. -/
theorem isIsotopic_of_forall_isGeneric {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hgen : ∀ τ ∈ Icc a b, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric)
    {h₀ : a ∈ Icc (0 : ℝ) 1} {h₁ : b ∈ Icc (0 : ℝ) 1} {D D' : PlaneDiagram}
    (hD : D.IsProjectionOf (F.link h₀)) (hD' : D'.IsProjectionOf (F.link h₁)) :
    D.IsIsotopic D' := by
  have h : Relation.ReflTransGen PlaneDiagram.IsIsotopic D D' :=
    reflTransGen_of_isPlaneStepAt ha hab hb (fun τ hτ => isPlaneStepAt_of_isGeneric
      (fun _ _ h => h) (Icc_subset_Icc ha hb hτ) (hgen τ hτ _)) hD hD'
  clear hD hD'
  induction h with
  | refl => exact D.isIsotopic_refl
  | tail _ h ih => exact ih.trans h

/-- If near a time all other times are of general position and times on its two sides have
diagrams joined by steps in `R`, then so are all diagrams near it. -/
theorem isPlaneStepAt_of_sides (hI : ∀ D D', PlaneDiagram.IsIsotopic D D' → R D D')
    (hng : ∀ hτ : τ₀ ∈ Icc (0 : ℝ) 1, ¬ (F.link hτ).IsGeneric)
    (hgen : ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsGeneric)
    (hmove : ∃ V ∈ 𝓝 τ₀, ∀ τ ∈ V, ∀ τ' ∈ V, (τ - τ₀) * (τ' - τ₀) < 0 →
      ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) (D D' : PlaneDiagram),
        D.IsProjectionOf (F.link hτ) → D'.IsProjectionOf (F.link hτ') →
          Relation.ReflTransGen R D D') :
    F.IsPlaneStepAt R τ₀ := by
  obtain ⟨V, hV, hmove⟩ := hmove
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hgen hV)
  refine ⟨Metric.ball τ₀ η, Metric.ball_mem_nhds _ hη, fun τ hτ => (hball hτ).1, ?_⟩
  intro τ hτ τ' hτ' hI₁ hI₂ D D' hD hD'
  have hne : τ ≠ τ₀ := fun e => by subst e; exact hng hI₁ hD.isGeneric
  have hne' : τ' ≠ τ₀ := fun e => by subst e; exact hng hI₂ hD'.isGeneric
  rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hne) (sub_ne_zero.2 hne')) with hs | hs
  · exact hmove τ (hball hτ).2 τ' (hball hτ').2 hs hI₁ hI₂ D D' hD hD'
  -- two times on one side
  have key : ∀ {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (E E' : PlaneDiagram),
      u ∈ Metric.ball τ₀ η → v ∈ Metric.ball τ₀ η → u ≤ v → 0 < (u - τ₀) * (v - τ₀) →
      E.IsProjectionOf (F.link hu) → E'.IsProjectionOf (F.link hv) → E.IsIsotopic E' := by
    intro u v hu hv E E' hub hvb huv hside hE hE'
    refine isIsotopic_of_forall_isGeneric hu.1 huv hv.2 (fun σ hσ hσI => ?_) hE hE'
    refine (hball ?_).1 hσI fun e => ?_
    · rw [Real.ball_eq_Ioo] at hub hvb ⊢
      exact ⟨hub.1.trans_le hσ.1, hσ.2.trans_lt hvb.2⟩
    · subst e
      nlinarith [mul_nonneg (sub_nonneg.2 hσ.1) (sub_nonneg.2 hσ.2)]
  rcases le_total τ τ' with h | h
  · exact .single (hI _ _ (key hI₁ hI₂ D D' hτ hτ' h hs hD hD'))
  · exact .single (hI _ _ (key hI₂ hI₁ D' D hτ' hτ h (by linarith) hD' hD).symm)

end Canon.CurveFamily
