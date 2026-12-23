import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SubFamily
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CalmOutside
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Sublink

/-!
# Some components of a moving link during a part of its time

Some components of a moving link, and the moving link during a part of its time, keep clean
crossing of a circle, calm outside it and general position.

## Main results

* `Canon.CurveFamily.IsInGeneralPosition.restrict`, `Canon.CurveFamily.CrossesCleanly.restrict`,
  `Canon.CurveFamily.IsCalmOutside.restrict`, and the same for `subFamily`.
-/

noncomputable section

open Set

namespace Canon.CurveFamily

variable {F : CurveFamily} {c : ℝ × ℝ} {r τ : ℝ} {C : Finset (Fin F.numComponents)}

/-- A parameter of some components as one of all. -/
private abbrev lift (C : Finset (Fin F.numComponents)) (p : Fin C.card × ℝ) :
    Fin F.numComponents × ℝ :=
  (C.orderEmbOfFin rfl p.1, p.2)

private theorem sameParam_lift {p q : Fin C.card × ℝ} :
    SameParam (lift C p) (lift C q) ↔ SameParam p q :=
  and_congr_left' (C.orderEmbOfFin rfl).injective.eq_iff

private theorem isMeeting_lift {p q : Fin C.card × ℝ} :
    F.IsMeeting τ (lift C p) (lift C q) ↔ (F.restrict C).IsMeeting τ p q :=
  and_congr_right' (not_congr sameParam_lift)

private theorem exists_lift {x : Fin F.numComponents × ℝ} (h : x.1 ∈ C) :
    ∃ p, lift C p = x := by
  obtain ⟨i, hi⟩ := Link.exists_orderEmbOfFin_eq (L := F.link (τ := 0) ⟨le_rfl, zero_le_one⟩) h
  exact ⟨(i, x.2), Prod.ext hi rfl⟩

private theorem fst_mem {x : Fin F.numComponents × ℝ} {p : Fin C.card × ℝ}
    (h : SameParam x (lift C p)) : x.1 ∈ C :=
  h.1 ▸ C.orderEmbOfFin_mem rfl p.1

/-- Some components cross the circle cleanly. -/
theorem CrossesCleanly.restrict (h : F.CrossesCleanly c r) :
    (F.restrict C).CrossesCleanly c r :=
  ⟨fun τ hτ _ s hs => h.speed_ne τ hτ _ s hs,
    fun τ hτ _ s hs q hq => sameParam_lift.1 (h.alone τ hτ _ s hs (lift C q) hq)⟩

/-- Some components are calm outside. -/
theorem IsCalmOutside.restrict (h : F.IsCalmOutside c r) : (F.restrict C).IsCalmOutside c r :=
  fun τ hτ p hp =>
    let ⟨h₁, h₂, h₃⟩ := h τ hτ (lift C p) hp
    ⟨h₁, fun q hq => h₂ (lift C q) (isMeeting_lift.2 hq),
      fun q q' hq hq' => sameParam_lift.1
        (h₃ (lift C q) (lift C q') (isMeeting_lift.2 hq) (isMeeting_lift.2 hq'))⟩

private theorem HasNoTriple.restrict (h : F.HasNoTriple τ) : (F.restrict C).HasNoTriple τ :=
  fun p q r' hpq hpr => sameParam_lift.1
    (h (lift C p) (lift C q) (lift C r') (isMeeting_lift.2 hpq) (isMeeting_lift.2 hpr))

/-- Some components of a moving link in general position are in general position. -/
theorem IsInGeneralPosition.restrict (h : F.IsInGeneralPosition) :
    (F.restrict C).IsInGeneralPosition := fun τ hτ => by
  rcases h τ hτ with hg | ⟨hτ', ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, d, hd⟩⟩
  · exact .inl (F.restrict_link C hτ ▸ hg.sublink)
  · by_cases hC : x.1 ∈ C
    · obtain ⟨p, rfl⟩ := exists_lift hC
      exact .inr ⟨hτ', .inl ⟨p, hx.eq_zero,
        fun q hq => sameParam_lift.1 (hx.sameParam (lift C q) hq),
        hx.third_ne, hx.speed_ne, fun q hq => hx.not_isMeeting (lift C q) (isMeeting_lift.2 hq),
        fun q q' hq => hx.cross_ne (lift C q) (lift C q') (isMeeting_lift.2 hq),
        hx.noTriple.restrict⟩⟩
    · exact .inl (isGeneric_link_of_hasNoTriple hτ
        (fun i t h0 => hC (fst_mem (p := (i, t)) (hx.sameParam (lift C (i, t)) h0)))
        (fun p q hpq => hx.cross_ne (lift C p) (lift C q) (isMeeting_lift.2 hpq))
        hx.noTriple.restrict)
  · by_cases hC : a.1 ∈ C ∧ b.1 ∈ C
    · obtain ⟨p, rfl⟩ := exists_lift hC.1
      obtain ⟨q, rfl⟩ := exists_lift hC.2
      exact .inr ⟨hτ', .inr (.inl ⟨p, q, fun i t => hab.immersed _ t,
        isMeeting_lift.1 hab.isMeeting, hab.cross_eq_zero, fun p' q' hm h0 =>
          (hab.sameParam (lift C p') (lift C q') (isMeeting_lift.2 hm) h0).imp
            (And.imp sameParam_lift.1 sameParam_lift.1) (And.imp sameParam_lift.1 sameParam_lift.1),
        hab.curvature_ne, hab.speed_ne, hab.noTriple.restrict⟩)⟩
    · refine .inl (isGeneric_link_of_hasNoTriple hτ (fun i t => hab.immersed _ t)
        (fun p q hm h0 => hC ?_) hab.noTriple.restrict)
      rcases hab.sameParam (lift C p) (lift C q) (isMeeting_lift.2 hm) h0 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      exacts [⟨fst_mem h₁, fst_mem h₂⟩, ⟨fst_mem h₂, fst_mem h₁⟩]
  · by_cases hC : a.1 ∈ C ∧ b.1 ∈ C ∧ d.1 ∈ C
    · obtain ⟨p, rfl⟩ := exists_lift hC.1
      obtain ⟨q, rfl⟩ := exists_lift hC.2.1
      obtain ⟨r', rfl⟩ := exists_lift hC.2.2
      exact .inr ⟨hτ', .inr (.inr ⟨p, q, r', fun i t => hd.immersed _ t,
        fun p' q' hm => hd.cross_ne (lift C p') (lift C q') (isMeeting_lift.2 hm),
        isMeeting_lift.1 hd.isMeeting_top_middle, isMeeting_lift.1 hd.isMeeting_top_bottom,
        isMeeting_lift.1 hd.isMeeting_middle_bottom, hd.middle_lt_top, hd.bottom_lt_middle,
        fun p' q' s' h₁ h₂ h₃ => (hd.sameParam (lift C p') (lift C q') (lift C s')
          (isMeeting_lift.2 h₁) (isMeeting_lift.2 h₂) (mt sameParam_lift.1 h₃)).imp
            sameParam_lift.1 (Or.imp sameParam_lift.1 sameParam_lift.1),
        fun q' hq => (hd.sameParam_of_isMeeting (lift C q') (isMeeting_lift.2 hq)).imp
          sameParam_lift.1 sameParam_lift.1,
        hd.speed_ne⟩)⟩
    · refine .inl (isGeneric_link_of_hasNoTriple hτ (fun i t => hd.immersed _ t)
        (fun p q hm => hd.cross_ne (lift C p) (lift C q) (isMeeting_lift.2 hm))
        fun p q s hpq hps => by_contra fun hqs => hC ?_)
      -- the three parameters of a triple point are the three branches
      have key : ∀ {u v w : Fin C.card × ℝ}, (F.restrict C).IsMeeting τ u v →
          (F.restrict C).IsMeeting τ u w → ¬ SameParam v w →
            SameParam a (lift C u) ∨ SameParam b (lift C u) ∨ SameParam d (lift C u) :=
        fun h₁ h₂ h₃ => hd.sameParam _ _ _ (isMeeting_lift.2 h₁) (isMeeting_lift.2 h₂)
          (mt sameParam_lift.1 h₃)
      have hqs' : (F.restrict C).IsMeeting τ q s := ⟨hpq.1.symm.trans hps.1, hqs⟩
      have hp := key hpq hps hqs
      have hq := key hpq.symm hqs' hps.2
      have hs := key hps.symm hqs'.symm hpq.2
      have hne : ∀ {u v : Fin C.card × ℝ} {x : Fin F.numComponents × ℝ},
          (F.restrict C).IsMeeting τ u v → SameParam x (lift C u) → SameParam x (lift C v) →
            False := fun h h₁ h₂ => h.2 (sameParam_lift.1 (h₁.symm.trans h₂))
      rcases hp with h₁ | h₁ | h₁ <;> rcases hq with h₂ | h₂ | h₂ <;>
        rcases hs with h₃ | h₃ | h₃ <;>
        first
          | exact (hne hpq h₁ h₂).elim
          | exact (hne hps h₁ h₃).elim
          | exact (hne hqs' h₂ h₃).elim
          | exact ⟨fst_mem (by assumption : SameParam a _), fst_mem (by assumption : SameParam b _),
              fst_mem (by assumption : SameParam d _)⟩

variable {α β : ℝ} {hα : α ∈ Icc (0 : ℝ) 1} {hβ : β ∈ Icc (0 : ℝ) 1}

/-- A part of the time crosses the circle cleanly. -/
theorem CrossesCleanly.subFamily (h : F.CrossesCleanly c r) :
    (F.subFamily hα hβ).CrossesCleanly c r := by
  refine ⟨fun τ hτ i s hs => ?_, fun τ hτ i s hs q hq =>
    h.alone _ (mem_Icc_subFamily hα hβ hτ) i s hs q hq⟩
  rw [radialSpeed, F.partialParam_subFamily hα hβ i]
  exact h.speed_ne _ (mem_Icc_subFamily hα hβ hτ) i s hs

/-- A part of the time is calm outside. -/
theorem IsCalmOutside.subFamily (h : F.IsCalmOutside c r) :
    (F.subFamily hα hβ).IsCalmOutside c r := fun τ hτ p hp => by
  obtain ⟨h₁, h₂, h₃⟩ := h _ (mem_Icc_subFamily hα hβ hτ) p hp
  refine ⟨?_, fun q hq => ?_, fun q q' hq hq' => h₃ q q' hq hq'⟩
  · rw [F.partialParam_subFamily hα hβ p.1]
    exact h₁
  · rw [cross_subFamily]
    exact h₂ q hq

/-- A part of the time between two times of general position is in general position. -/
theorem IsInGeneralPosition.subFamily (h : F.IsInGeneralPosition) (hαβ : α < β)
    (hgα : (F.link hα).IsGeneric) (hgβ : (F.link hβ).IsGeneric) :
    (F.subFamily hα hβ).IsInGeneralPosition := fun τ hτ => by
  have hlink : ∀ {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1), α + τ * (β - α) = σ →
      (F.link hσ).IsGeneric → ((F.subFamily hα hβ).link hτ).IsGeneric := fun hσ e hg => by
    subst e
    exact hg
  rcases h _ (mem_Icc_subFamily hα hβ hτ) with hg | ⟨-, hev⟩
  · exact .inl (hlink _ rfl hg)
  rcases hτ.1.eq_or_lt with rfl | h0
  · exact .inl (hlink hα (by ring) hgα)
  rcases hτ.2.eq_or_lt with rfl | h1
  · exact .inl (hlink hβ (by ring) hgβ)
  exact .inr ⟨⟨h0, h1⟩, hev.imp (fun ⟨x, hx⟩ => ⟨x, hx.subFamily hα hβ hαβ.ne⟩) <|
    Or.imp (fun ⟨a, b, hab⟩ => ⟨a, b, hab.subFamily hα hβ hαβ.ne⟩)
      fun ⟨a, b, d, hd⟩ => ⟨a, b, d, hd.subFamily hα hβ hαβ.ne⟩⟩

end Canon.CurveFamily

end
