/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.FurtherTheory.GraphHQFT.IsoGroupoid
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Carries
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Threading

/-!
# Diffeomorphisms that match ribbon graphs

To see that a diffeomorphism carries a ribbon graph to another one it is enough to know the images
of the coupons, of the framed lines as a whole, and of some points of the arcs: an arc without its
ends is connected, so that its image lies on one arc.

## Main definitions

* `Supplements.GraphHQFT.MatchesGraph`: a diffeomorphism matches the coupons and framed lines.

## Main results

* `Supplements.GraphHQFT.MatchesGraph.image_support`: it carries the points of the graph.
* `Supplements.GraphHQFT.MatchesGraph.image_face`: it carries every stratum.
* `Supplements.GraphHQFT.MatchesGraph.framing_eq`: it keeps the ends of the arcs and the framing.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT (RibbonGraph joint sameRay_velocity_comp velocity velocity_comp)

variable {V V' : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Γ' : RibbonGraph V'}
  {f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.W} {arc : Fin Γ.arcs ≃ Fin Γ'.arcs}
  {coupon : Fin Γ.coupons ≃ Fin Γ'.coupons} {B : Set (Fin Γ.coupons)}

/-- The diffeomorphism `f` carries the coupons of a ribbon graph to those of another one, point by
point and with the direction of the framing.  It carries the framed lines, the middles of the arcs
and the ends of arcs that are on no coupon. -/
structure MatchesGraph (Γ : RibbonGraph V) (Γ' : RibbonGraph V')
    (f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V'.W) (arc : Fin Γ.arcs ≃ Fin Γ'.arcs)
    (coupon : Fin Γ.coupons ≃ Fin Γ'.coupons) (B : Set (Fin Γ.coupons)) : Prop where
  legs_eq : ∀ c top, Γ'.legs (coupon c) top = (Γ.legs c top).map (Prod.map arc id)
  coupon_eq : ∀ c, ∀ p ∈ Γ.face (.inr c), f (Γ.rise (.inr c) p 0) = Γ'.rise (.inr (coupon c)) p 0 ∧
    SameRay ℝ (velocity fun z => f (Γ.rise (.inr c) p z)) (velocity (Γ'.rise (.inr (coupon c)) p))
  carries : ∀ w,
    CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (threading Γ B) (threading Γ' (coupon '' B)) f w
  mid_eq : ∀ r, f (Γ.arc r (1 / 2, 1 / 2, 0)) = Γ'.arc (arc r) (1 / 2, 1 / 2, 0)
  tip_eq : ∀ r e, (∀ c top, (r, e) ∉ Γ.legs c top) → f (Γ.tip (r, e)) = Γ'.tip (arc r, e)

namespace MatchesGraph

variable (h : MatchesGraph Γ Γ' f arc coupon B)

include h

/-- The inverse matches the graphs, too. -/
theorem symm : MatchesGraph Γ' Γ f.symm arc.symm coupon.symm (coupon '' B) where
  legs_eq c top := by
    obtain ⟨c, rfl⟩ := coupon.surjective c
    have h' : Prod.map arc.symm id ∘ Prod.map arc id = (id : Fin Γ.arcs × Bool → _) := by
      ext1 ⟨r, e⟩
      simp
    rw [Equiv.symm_apply_apply, h.legs_eq, List.map_map, h', List.map_id]
  coupon_eq c p hp := by
    obtain ⟨c, rfl⟩ := coupon.surjective c
    obtain ⟨h₁, h₂⟩ := h.coupon_eq c p hp
    rw [Equiv.symm_apply_apply]
    refine ⟨f.symm_apply_eq.2 h₁.symm, ?_⟩
    have h₃ := sameRay_velocity_comp f.symm ((f.mdifferentiable (by simp) _).comp (0 : ℝ)
      (Γ.mdifferentiableAt_rise (.inr c) hp)) (Γ'.mdifferentiableAt_rise _ hp) h₁ h₂
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply] at h₃
    exact h₃.symm
  carries w := by
    obtain ⟨w, rfl⟩ := f.surjective w
    rw [Equiv.symm_image_image]
    exact (h.carries w).symm (by simp)
  mid_eq r := by
    obtain ⟨r, rfl⟩ := arc.surjective r
    rw [Equiv.symm_apply_apply, ← h.mid_eq, f.symm_apply_apply]
  tip_eq r e hr := by
    obtain ⟨r, rfl⟩ := arc.surjective r
    rw [Equiv.symm_apply_apply, ← h.tip_eq r e, f.symm_apply_apply]
    intro c top hc
    refine hr (coupon c) top ?_
    rw [h.legs_eq]
    exact List.mem_map_of_mem hc

/-- It keeps all ends of arcs. -/
theorem tip_eq' (a : Fin Γ.arcs × Bool) : f (Γ.tip a) = Γ'.tip (arc a.1, a.2) := by
  by_cases ha : ∀ c top, a ∉ Γ.legs c top
  · exact h.tip_eq a.1 a.2 ha
  push Not at ha
  obtain ⟨c, top, hc⟩ := ha
  obtain ⟨i, rfl⟩ := List.get_of_mem hc
  have hn := RibbonGraph.length_of_eq_map (h.legs_eq c top)
  have h₁ := Γ.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  have h₂ := Γ'.arc_level (coupon c) top (i.cast hn.symm) (s := 1 / 2) (z := 0) (by norm_num)
    (by norm_num)
  simp only [RibbonGraph.get_of_eq_map (h.legs_eq c top), Fin.cast_cast, Fin.cast_eq_self,
    Fin.val_cast, hn] at h₂
  have hj := RibbonGraph.joint_mem i ((Γ.legs c top).get i).2 top (s := 1 / 2) (z := 0)
    (by norm_num) (by norm_num)
  have hz : ∀ (n i : ℕ) (e top : Bool), joint n i e top (1 / 2) 0 0 =
      ((joint n i e top (1 / 2) 0 0).1, (joint n i e top (1 / 2) 0 0).2.1, 0) := fun n i e top => by
    unfold joint
    split_ifs <;> rfl
  rw [hz] at h₁ h₂
  exact (congrArg f h₁).trans ((h.coupon_eq c (_, _) ⟨hj.1, hj.2.1⟩).1.trans h₂.symm)

/-- The framing of an arc is carried to that of a framed line. -/
theorem velocity_mem {r : Fin Γ.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (velocity fun z => f (Γ.rise (.inl r) (1 / 2, t) z)) ∈
      threading Γ' (coupon '' B) (f (Γ.rise (.inl r) (1 / 2, t) 0)) := by
  have hp : ((1 / 2, t) : ℝ × ℝ) ∈ Γ.face (.inl r) := ⟨rfl, ht⟩
  have hv : velocity (Γ.rise (.inl r) (1 / 2, t)) ∈ threading Γ B (Γ.rise (.inl r) (1 / 2, t) 0) :=
    threading_arc ht ▸ ⟨Γ.velocity_rise_ne_zero _ hp, SameRay.refl _⟩
  rw [velocity_comp f (Γ.mdifferentiableAt_rise _ hp), ← h.carries]
  exact mem_image_of_mem _ hv

/-- An arc is carried into its image. -/
theorem exists_arc_eq {r : Fin Γ.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ t' ∈ Icc (0 : ℝ) 1, Γ'.arc (arc r) (1 / 2, t', 0) = f (Γ.arc r (1 / 2, t, 0)) := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  · exact ⟨0, by simp, (h.tip_eq' (r, false)).symm⟩
  · exact ⟨1, by simp, (h.tip_eq' (r, true)).symm⟩
  let L : Fin Γ'.arcs → Set V'.W := fun r => (fun t => Γ'.arc r (1 / 2, t, 0)) '' Icc (0 : ℝ) 1
  have hL : ∀ r, IsClosed (L r) := fun r => (isCompact_Icc.image_of_continuousOn
    ((Γ'.continuousOn_thick (.inl r)).comp (by fun_prop) fun t ht => mem_box ht)).isClosed
  have hm : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r', f (Γ.arc r (1 / 2, t, 0)) ∈ L r' := fun t ht => by
    have ht₀ := Ioo_subset_Icc_self ht
    obtain ⟨-, r', t', ht', h', -⟩ | ⟨-, _, ⟨c, -, rfl⟩, t', ht', h', -⟩ :=
      h.velocity_mem (r := r) ht₀
    · exact ⟨r', t', ht', h'⟩
    · have hq : ((1 / 2, t') : ℝ × ℝ) ∈ Γ.face (.inr c) := ⟨by norm_num, ht'⟩
      have hp : ((1 / 2, t) : ℝ × ℝ) ∈ Γ.face (.inl r) := ⟨rfl, ht₀⟩
      cases Γ.eq_of_rise_eq hq hp ht (f.injective ((h.coupon_eq c _ hq).1.trans h'))
  obtain ⟨r', hr'⟩ := hm t ht
  by_cases hr : r' = arc r
  · exact hr ▸ hr'
  have hc : ContinuousOn (fun t => f (Γ.arc r (1 / 2, t, 0))) (Ioo (0 : ℝ) 1) :=
    f.continuous.comp_continuousOn ((Γ.continuousOn_thick (.inl r)).comp (by fun_prop)
      fun t ht => mem_box (Ioo_subset_Icc_self ht))
  obtain ⟨_, -, ⟨s, hs, rfl⟩, hw⟩ := isPreconnected_closed_iff.1 (isPreconnected_Ioo.image _ hc)
    (L (arc r)) (⋃ r' ∈ ({arc r}ᶜ : Set _), L r') (hL _)
    ((toFinite _).isClosed_biUnion fun r' _ => hL r') (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r', hr'⟩ := hm t ht
      by_cases hr : r' = arc r
      · exact .inl (hr ▸ hr')
      · exact .inr (mem_biUnion hr hr'))
    ⟨_, mem_image_of_mem _ (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1), 1 / 2, by norm_num,
      (h.mid_eq r).symm⟩
    ⟨_, mem_image_of_mem _ ht, mem_biUnion hr hr'⟩
  obtain ⟨r'', hr'', s', hs', he⟩ := mem_iUnion₂.1 hw
  exact ((Γ'.arc_disjoint _ _ hr'').ne_of_mem (mem_image_of_mem _ (mem_box hs'))
    (mem_image_of_mem _ (mem_box hs)) he).elim

theorem image_face_subset (e : Γ.Stratum) : f '' ((Γ.rise e · 0) '' Γ.face e) ⊆
    (Γ'.rise (e.map arc coupon) · 0) '' Γ'.face (e.map arc coupon) := by
  rintro _ ⟨_, ⟨⟨s, t⟩, hp, rfl⟩, rfl⟩
  rcases e with r | c
  · obtain ⟨rfl : s = 1 / 2, ht⟩ := hp
    obtain ⟨t', ht', h'⟩ := h.exists_arc_eq (r := r) ht
    exact ⟨(1 / 2, t'), ⟨rfl, ht'⟩, h'⟩
  · exact ⟨(s, t), hp, (h.coupon_eq c _ hp).1.symm⟩

/-- **It carries every stratum.** -/
theorem image_face (e : Γ.Stratum) : f '' ((Γ.rise e · 0) '' Γ.face e) =
    (Γ'.rise (e.map arc coupon) · 0) '' Γ'.face (e.map arc coupon) := by
  refine (h.image_face_subset e).antisymm fun w hw => ⟨f.symm w, ?_, f.apply_symm_apply w⟩
  have he : (e.map arc coupon).map arc.symm coupon.symm = e := by cases e <;> simp
  exact he ▸ h.symm.image_face_subset _ (mem_image_of_mem _ hw)

/-- It carries the points of the graph. -/
theorem image_support : f '' Γ.support = Γ'.support := by
  have hs : ∀ {V : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph V),
      Γ.support = ⋃ e, (Γ.rise e · 0) '' Γ.face e := fun Γ => by
    ext w
    simp only [Γ.mem_support_iff, mem_iUnion, mem_image]
  rw [hs, hs, image_iUnion]
  exact iUnion_congr_of_surjective _ (Equiv.sumCongr arc coupon).surjective
    fun e => (h.image_face e).symm

/-- **It keeps the ends of the arcs and the framing.** -/
theorem framing_eq (e : Γ.Stratum) {p q : ℝ × ℝ} (hp : p ∈ Γ.face e)
    (hq : q ∈ Γ'.face (e.map arc coupon)) (hf : f (Γ.rise e p 0) = Γ'.rise (e.map arc coupon) q 0) :
    (∀ b, p.2 = level b ↔ q.2 = level b) ∧ SameRay ℝ (velocity fun z => f (Γ.rise e p z))
      (velocity (Γ'.rise (e.map arc coupon) q)) := by
  obtain ⟨s, t⟩ := p
  obtain ⟨s', t'⟩ := q
  rcases e with r | c
  · obtain ⟨rfl : s = 1 / 2, ht⟩ := hp
    obtain ⟨rfl : s' = 1 / 2, ht'⟩ := hq
    refine ⟨fun b => ⟨?_, ?_⟩, ?_⟩
    · rintro (rfl : t = level b)
      exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ'.injOn_thick (.inl (arc r)) (mem_box ht')
        (mem_box ht) (hf.symm.trans (h.tip_eq' (r, b))))
    · rintro (rfl : t' = level b)
      exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ.injOn_thick (.inl r) (mem_box ht) (mem_box ht')
        (f.injective (hf.trans (h.tip_eq' (r, b)).symm)))
    · have hv := h.velocity_mem (r := r) ht
      rw [hf] at hv
      exact ((threading_arc ht').subset hv).2.symm
  · obtain ⟨h₁, h₂⟩ := h.coupon_eq c _ hp
    have h₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    cases Γ'.injOn_thick (.inr (coupon c)) ⟨hp.1, hp.2, h₀⟩ ⟨hq.1, hq.2, h₀⟩ (h₁.symm.trans hf)
    exact ⟨fun _ => Iff.rfl, h₂⟩

end MatchesGraph

end Supplements.GraphHQFT
