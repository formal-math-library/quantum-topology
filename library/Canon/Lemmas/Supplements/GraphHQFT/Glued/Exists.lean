/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Indexed
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Neck
import Canon.Lemmas.FurtherTheorems.GraphHQFT.ImageGraph

/-!
# The ribbon graph of a composite exists

## Main definitions

* `Supplements.GraphHQFT.Neck.graph`: the ribbon graph.

## Main results

* `Supplements.GraphHQFT.nonempty_gluedGraph`: two coloured cobordisms have a glued ribbon graph.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT Manifold Clasper
open FurtherTheory.GraphHQFT RibbonGraphB
open FurtherTheorems.GraphHQFT (inward inward_inward inward_mem lift)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}

namespace Neck

variable (D : Neck P R)

/-- **The heights of a shortened arc**: it is shortened where it ends at the surface. -/
theorem exists_heights (b : Bool) (r : Fin (half P R b).graph.arcs) : ∃ τ : ℝ → ℝ,
    ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ τ (1 / 2) = 1 / 2 ∧
    (∀ e, (∀ a, (sideEnd P R b).tip a ≠ (r, e)) → ∀ t, inward e t ≤ 1 / 2 → τ t = t) ∧
    ∀ e, (∃ a, (sideEnd P R b).tip a = (r, e)) → ∃ δ > 0, ∀ t, inward e t < δ →
      τ t = inward e ((D.collar b).height (1 + 6 * inward e t)) := by
  set κ := (D.collar b).height
  have hκ := (D.collar b).contDiff_height
  have hκm := D.strictMono_height b
  have h₄ := (D.collar b).height_lt 4
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + 6 * t) 6 t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (6 : ℝ)).const_add 1
  obtain ⟨g, hg, hgd, hg₀, hg₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := (κ 4 + 1 / 2) / 2) (b := 1 / 2) (by linarith) (f₀ := fun t => κ (1 + 6 * t)) (f₁ := id)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) (hκ.comp (by fun_prop)).contDiffOn
    contDiff_id.contDiffOn (fun t _ => by
      exact (mul_pos ((D.collar b).deriv_height_pos _) (by norm_num)).trans_eq
        ((hκ.differentiable (by simp) _).hasDerivAt.comp t (hl t)).deriv.symm)
    (fun t _ => by simp) fun t ht => by
      have h := hκm.monotone (show 1 + 6 * t ≤ 4 by linarith [ht.2])
      show κ _ ≤ t
      linarith [ht.1]
  -- the change at one end
  classical
  let T : Bool → ℝ → ℝ := fun e =>
    if ∃ a, (sideEnd P R b).tip a = (r, e) then fromTip e g else id
  have hT : ∀ e, ContDiff ℝ ∞ (T e) ∧ (∀ t, 0 < deriv (T e) t) ∧
      ∀ t, 1 / 2 ≤ inward e t → T e t = t := fun e => by
    by_cases h : ∃ a, (sideEnd P R b).tip a = (r, e)
    · simp only [T, if_pos h]
      exact ⟨contDiff_fromTip e hg, deriv_fromTip_pos e hg hgd, fun t ht => by
        rw [fromTip, hg₁ _ ht, id, inward_inward]⟩
    · simp only [T, if_neg h]
      exact ⟨contDiff_id, fun t => by simp, fun _ _ => rfl⟩
  have hm : ∀ e, StrictMono (T e) := fun e => strictMono_of_deriv_pos (hT e).2.1
  have h₂ : ∀ e, T e (1 / 2) = 1 / 2 := fun e => (hT e).2.2 _ (by cases e <;> norm_num [inward])
  have key : ∀ e t, inward e t ≤ 1 / 2 → T true (T false t) = T e t := fun e t ht => by
    cases e
    · refine (hT true).2.2 _ ?_
      have := (hm false).monotone (show t ≤ 1 / 2 from ht)
      rw [h₂] at this
      show 1 / 2 ≤ 1 - T false t
      linarith
    · rw [(hT false).2.2 t (show 1 / 2 ≤ t by linarith [show 1 - t ≤ 1 / 2 from ht])]
  refine ⟨T true ∘ T false, (hT true).1.comp (hT false).1, fun t => ?_, ?_, fun e he t ht => ?_,
    fun e he => ⟨min ((κ 4 + 1 / 2) / 2) (1 / 2), ?_, fun t ht => ?_⟩⟩
  · have hd : ∀ e t, HasDerivAt (T e) (deriv (T e) t) t := fun e t =>
      ((hT e).1.differentiable (by simp) t).hasDerivAt
    rw [((hd true _).comp t (hd false t)).deriv]
    exact mul_pos ((hT true).2.1 _) ((hT false).2.1 _)
  · rw [comp_apply, h₂, h₂]
  · exact (key e t ht).trans (congrFun (if_neg fun ⟨a, ha⟩ => he a ha) t)
  · have := (D.collar b).height_zero.symm.trans_lt (hκm (show (0 : ℝ) < 4 by norm_num))
    positivity
  · refine (key e t (ht.le.trans (min_le_right _ _))).trans ((congrFun (if_pos he) t).trans ?_)
    rw [fromTip, hg₀ _ (ht.le.trans (min_le_left _ _))]

/-- The heights of a shortened arc in the old one. -/
def heights (b : Bool) (r : Fin (half P R b).graph.arcs) : ℝ → ℝ :=
  (D.exists_heights b r).choose

variable {D} {b : Bool} {r : Fin (half P R b).graph.arcs} {e : Bool}

theorem contDiff_heights : ContDiff ℝ ∞ (D.heights b r) :=
  (D.exists_heights b r).choose_spec.1

theorem deriv_heights_pos : ∀ t, 0 < deriv (D.heights b r) t :=
  (D.exists_heights b r).choose_spec.2.1

theorem strictMono_heights : StrictMono (D.heights b r) :=
  strictMono_of_deriv_pos deriv_heights_pos

theorem heights_half : D.heights b r (1 / 2) = 1 / 2 :=
  (D.exists_heights b r).choose_spec.2.2.1

theorem heights_of_ne (h : ∀ a, (sideEnd P R b).tip a ≠ (r, e)) {t : ℝ} (ht : inward e t ≤ 1 / 2) :
    D.heights b r t = t :=
  (D.exists_heights b r).choose_spec.2.2.2.1 e h t ht

theorem exists_heights_eq (h : ∃ a, (sideEnd P R b).tip a = (r, e)) : ∃ δ > 0, ∀ t, inward e t < δ →
    D.heights b r t = inward e ((D.collar b).height (1 + 6 * inward e t)) :=
  (D.exists_heights b r).choose_spec.2.2.2.2 e h

theorem inward_level_self (e : Bool) : inward e (level e) = 0 := by
  cases e <;> simp [inward, level]

theorem heights_level (h : ∃ a, (sideEnd P R b).tip a = (r, e)) :
    D.heights b r (level e) = inward e ((D.collar b).height 1) := by
  obtain ⟨δ, hδ, H⟩ := exists_heights_eq h
  rw [H _ ((inward_level_self e).trans_lt hδ), inward_level_self, mul_zero, add_zero]

theorem heights_level_of_not (h : ¬∃ a, (sideEnd P R b).tip a = (r, e)) :
    D.heights b r (level e) = level e :=
  heights_of_ne (fun a ha => h ⟨a, ha⟩) (by rw [inward_level_self]; norm_num)

theorem inward_lt_iff {s t : ℝ} : inward e (D.heights b r s) < inward e (D.heights b r t) ↔
    inward e s < inward e t := by
  cases e
  · exact strictMono_heights.lt_iff_lt
  · exact (sub_lt_sub_iff_left 1).trans (strictMono_heights.lt_iff_lt.trans
      (sub_lt_sub_iff_left 1).symm)

theorem height_le_inward (h : ∃ a, (sideEnd P R b).tip a = (r, e)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (D.collar b).height 1 ≤ inward e (D.heights b r t) := by
  rw [← inward_inward e ((D.collar b).height 1), ← heights_level h]
  exact not_lt.1 fun h => (inward_lt_iff.1 h).not_ge
    ((inward_level_self e).trans_le (inward_mem ht).1)

theorem eq_level (h : ∃ a, (sideEnd P R b).tip a = (r, e)) {t : ℝ}
    (ht : inward e (D.heights b r t) = (D.collar b).height 1) : t = level e := by
  rw [← inward_inward e ((D.collar b).height 1), ← heights_level h] at ht
  refine (strictMono_heights (D := D) (r := r)).injective ?_
  rw [← inward_inward e (D.heights b r t), ht, inward_inward]

theorem heights_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : D.heights b r t ∈ Icc (0 : ℝ) 1 := by
  have key : ∀ e, 0 ≤ inward e (D.heights b r (level e)) := fun e => by
    by_cases h : ∃ a, (sideEnd P R b).tip a = (r, e)
    · rw [heights_level h, inward_inward]
      exact (D.collar b).height_zero.symm.trans_le ((D.strictMono_height b).monotone zero_le_one)
    · rw [heights_level_of_not h, inward_level_self]
  exact ⟨(key false).trans (strictMono_heights.monotone ht.1),
    (strictMono_heights.monotone ht.2).trans (sub_nonneg.1 (key true))⟩

theorem mapsTo_lift : MapsTo (lift (D.heights b r)) box box := fun _ hp =>
  ⟨hp.1, heights_mem hp.2.1, hp.2.2⟩

theorem lift_notMem_range {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (half P R b).graph.arc r (lift (D.heights b r) p) ∉ range (sideEnd P R b).toFun := by
  refine arc_notMem_range (D.collar b) (mapsTo_lift hp) fun a ha h => ?_
  have h₁ := height_le_inward (D := D) ⟨a, Prod.ext ha rfl⟩ hp.2.1
  have h₂ := (D.collar b).height_zero.symm.trans_lt (D.strictMono_height b zero_lt_one)
  rw [show D.heights b r p.2.1 = _ from h, inward_level_self] at h₁
  exact h₁.not_gt h₂

theorem isThick_sideMap {F : Set Bool} {f : ℝ × ℝ × ℝ → (half P R b).space.W}
    (hf : IsThick (half P R b).space F f)
    (h : ∀ p ∈ box, f p ∉ range (sideEnd P R b).toFun) :
    IsThick D.bare.toCobordism F (sideMap D.gluing b ∘ f) := by
  refine FurtherTheorems.GraphHQFT.isThick_comp hf (O := (range (sideEnd P R b).toFun)ᶜ) ?_
    (fun w hw => (isLocalDiffeomorphAt_sideMap D.gluing hw).1.contMDiffAt.contMDiffWithinAt)
    (fun w hw => (isLocalDiffeomorphAt_sideMap D.gluing hw).2)
    (isClosedEmbedding_sideMap D.gluing b).injective.injOn
    (fun w hw =>
      ((isLocalDiffeomorphAt_sideMap D.gluing hw).1.isBoundaryPoint_iff (by simp)).symm) h
  exact (isCompact_range (sideEnd P R b).contMDiff.continuous).isClosed.isOpen_compl

/-- Off the surface between both manifolds, the base points of the glued manifold are old ones. -/
theorem mem_boundaryPoints {w : (half P R b).space.W} (hw : w ∉ range (sideEnd P R b).toFun)
    (h : sideMap D.gluing b w ∈ boundaryPoints D.bare.toCobordism) :
    w ∈ boundaryPoints (half P R b).space := by
  rcases h with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · obtain ⟨m, hm', rfl⟩ := D.gluing.base₀.image_basepoints.superset hm
    have h := (D.gluing.incl₀_comp m).trans h
    cases b
    · exact .inl ⟨m, hm', D.gluing.isClosedEmbedding₀.injective h⟩
    · obtain ⟨m', h, -⟩ := exists_sideEnd_eq D.gluing (b := true) h.symm
      exact (hw ⟨m', h⟩).elim
  · obtain ⟨m, hm', rfl⟩ := D.gluing.base₁.image_basepoints.superset hm
    have h := (D.gluing.incl₁_comp m).trans h
    cases b
    · obtain ⟨m', h, -⟩ := exists_sideEnd_eq D.gluing (b := false) h.symm
      exact (hw ⟨m', h⟩).elim
    · exact .inr ⟨m, hm', D.gluing.isClosedEmbedding₁.injective h⟩

variable (D)

/-- The arcs of the glued graph. -/
abbrev Arc (_ : Neck P R) : Type :=
  Σ b, Fin (half P R b).graph.arcs

/-- The coupons of the glued graph. -/
abbrev Coupon (_ : Neck P R) : Type :=
  M.marks ⊕ Σ b, Fin (half P R b).graph.coupons

/-- A shortened arc in the glued manifold. -/
def arc (r : D.Arc) : ℝ × ℝ × ℝ → D.bare.W :=
  sideMap D.gluing r.1 ∘ (half P R r.1).graph.arc r.2 ∘ lift (D.heights r.1 r.2)

/-- An old or a new coupon in the glued manifold. -/
def coupon : D.Coupon → ℝ × ℝ × ℝ → D.bare.W :=
  Sum.elim D.bead fun c => sideMap D.gluing c.1 ∘ (half P R c.1).graph.coupon c.2

/-- The ends of arcs on the bases of the coupons. -/
def legs : D.Coupon → Bool → List (D.Arc × Bool)
  | .inl a, b => [(⟨b, ((sideEnd P R b).tip a).1⟩, ((sideEnd P R b).tip a).2)]
  | .inr c, top => ((half P R c.1).graph.legs c.2 top).map (Prod.map (Sigma.mk c.1) id)

theorem mem_legs {r : D.Arc} {e : Bool} {a : M.marks} {top : Bool} :
    (r, e) ∈ D.legs (.inl a) top ↔ r = ⟨top, ((sideEnd P R top).tip a).1⟩ ∧
      e = ((sideEnd P R top).tip a).2 := by
  rw [legs, List.mem_singleton, Prod.ext_iff]

variable {D}

/-- The free ends of the arcs are the old ones that do not end at the surface. -/
theorem free_iff {r : D.Arc} {e : Bool} : (∀ c top, (r, e) ∉ D.legs c top) ↔
    (∀ c top, (r.2, e) ∉ (half P R r.1).graph.legs c top) ∧
      ¬∃ a, (sideEnd P R r.1).tip a = (r.2, e) := by
  obtain ⟨b, r⟩ := r
  refine ⟨fun h => ⟨fun c top hc => h (.inr ⟨b, c⟩) top (List.mem_map.2 ⟨_, hc, rfl⟩),
    fun ⟨a, ha⟩ => h (.inl a) b (D.mem_legs.2 ?_)⟩, fun ⟨h, h'⟩ c top hc => ?_⟩
  · rw [ha]
    exact ⟨rfl, rfl⟩
  · rcases c with a | ⟨b', c⟩
    · obtain ⟨h₁, h₂⟩ := D.mem_legs.1 hc
      cases h₁
      exact h' ⟨a, Prod.ext rfl h₂.symm⟩
    · obtain ⟨⟨r', e'⟩, hr, he⟩ := List.mem_map.1 hc
      cases he
      exact h _ _ hr

variable (D)

theorem isThick_arc (r : D.Arc) :
    IsThick D.bare.toCobordism {e | ∀ c top, (r, e) ∉ D.legs c top} (D.arc r) := by
  refine isThick_sideMap (((half P R r.1).graph.isThick_arc r.2).comp_lift contDiff_heights
    deriv_heights_pos fun e => ?_) fun p hp => lift_notMem_range hp
  simp only [mem_ofPred_eq, free_iff]
  by_cases h : ∃ a, (sideEnd P R r.1).tip a = (r.2, e)
  · refine .inl ⟨fun h' => h'.2 h, ?_⟩
    rw [heights_level h, inward_inward]
    exact (D.collar r.1).height_zero.symm.trans_lt (D.strictMono_height r.1 zero_lt_one)
  · exact .inr ⟨(and_iff_left h).symm, heights_level_of_not h⟩

theorem isThick_coupon (c : D.Coupon) : IsThick D.bare.toCobordism ∅ (D.coupon c) := by
  rcases c with a | c
  · exact D.isThick_bead a
  · exact isThick_sideMap ((half P R c.1).graph.isThick_coupon c.2) fun p hp =>
      coupon_notMem_range (D.collar c.1) c.2 hp

/-- Points of strata on different sides are different. -/
theorem sideMap_ne {b b' : Bool} (hb : b ≠ b') {w : (half P R b).space.W}
    {w' : (half P R b').space.W} (hw : w ∉ range (sideEnd P R b).toFun) :
    sideMap D.gluing b w ≠ sideMap D.gluing b' w' := fun h => by
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
  obtain ⟨m, hm, -⟩ := exists_sideEnd_eq D.gluing h
  exact hw ⟨m, hm⟩

theorem disjoint_coupon :
    Pairwise fun c c' => Disjoint (D.coupon c '' box) (D.coupon c' '' box) := by
  intro c c' h
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
  rcases c with a | ⟨b, c⟩ <;> rcases c' with a' | ⟨b', c'⟩
  · exact h (congrArg _ (D.eq_of_bead_eq hq hp h').1.symm)
  · exact D.bead_ne_coupon hq c' h'.symm
  · exact D.bead_ne_coupon hp c h'
  · by_cases hb : b = b'
    · subst hb
      exact ((half P R b).graph.coupon_disjoint c c' fun hc => h (by rw [hc])).ne_of_mem
        (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
          ((isClosedEmbedding_sideMap D.gluing b).injective h'.symm)
    · exact D.sideMap_ne hb (coupon_notMem_range (D.collar b) c hp) h'.symm

theorem disjoint_arc : Pairwise fun r r' => Disjoint (D.arc r '' box) (D.arc r' '' box) := by
  intro r r' h
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
  obtain ⟨b, r⟩ := r
  obtain ⟨b', r'⟩ := r'
  by_cases hb : b = b'
  · subst hb
    exact ((half P R b).graph.arc_disjoint r r' fun hr => h (by rw [hr])).ne_of_mem
      (mem_image_of_mem _ (mapsTo_lift hp)) (mem_image_of_mem _ (mapsTo_lift hq))
        ((isClosedEmbedding_sideMap D.gluing b).injective h'.symm)
  · exact D.sideMap_ne hb (lift_notMem_range hp) h'.symm

/-- An arc meets a coupon only where it is attached. -/
theorem arc_coupon (r : D.Arc) (c : D.Coupon) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : D.arc r p = D.coupon c q) : ∃ e top, (r, e) ∈ D.legs c top ∧ p.2.1 = level e := by
  obtain ⟨b, r⟩ := r
  rcases c with a | ⟨b', c⟩
  · obtain ⟨a', ha, h₁, h₂⟩ := D.exists_of_bead_eq_arc hq (mapsTo_lift hp) h.symm
    have h₃ := height_le_inward (D := D) ⟨a', Prod.ext ha rfl⟩ hp.2.1
    obtain rfl := h₂ h₃
    exact ⟨_, b, D.mem_legs.2 ⟨by rw [ha], rfl⟩,
      eq_level (D := D) ⟨a', Prod.ext ha rfl⟩ (h₁.antisymm h₃)⟩
  · by_cases hb : b = b'
    · subst hb
      obtain ⟨e, top, hm, he⟩ := (half P R b).graph.arc_coupon r c _ (mapsTo_lift hp) q hq
        ((isClosedEmbedding_sideMap D.gluing b).injective h)
      exact ⟨e, top, List.mem_map.2 ⟨_, hm, rfl⟩, (strictMono_heights (D := D) (r := r)).injective
        (Eq.trans he (heights_level_of_not fun ⟨a, ha⟩ =>
          (sideEnd P R b).tip_notMem a c top (ha ▸ hm)).symm)⟩
    · exact (D.sideMap_ne hb (lift_notMem_range hp) h).elim

/-- Attached arcs continue the coupons. -/
theorem arc_eq_coupon (c : D.Coupon) (top : Bool) (i : Fin (D.legs c top).length) : ∃ δ > 0,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      D.arc ((D.legs c top).get i).1 (s, level ((D.legs c top).get i).2 + t, z) =
        D.coupon c (joint (D.legs c top).length i ((D.legs c top).get i).2 top s t z) := by
  have hl : ∀ e t, inward e (level e + t) ≤ |t| := fun e t => by
    cases e <;> simp [inward, level, le_abs_self, neg_le_abs]
  rcases c with a | ⟨b, c⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    obtain ⟨δ, hδ, H⟩ := exists_heights_eq (D := D) (b := top) ⟨a, rfl⟩
    refine ⟨min δ (1 / 12), by positivity, fun s hs z hz t ht => ?_⟩
    refine Eq.trans ?_ (D.bead_joint top a hs hz (ht.trans_le (min_le_right _ _))).symm
    exact congrArg (fun t => sideMap D.gluing top ((half P R top).graph.arc _ (s, t, z)))
      (H _ ((hl _ t).trans_lt (ht.trans_le (min_le_left _ _))))
  · let l := (half P R b).graph.legs c top
    have hi : (D.legs (.inr ⟨b, c⟩) top).length = l.length := List.length_map _
    have h : (D.legs (.inr ⟨b, c⟩) top).get i =
        (⟨b, (l.get (i.cast hi)).1⟩, (l.get (i.cast hi)).2) := get_map _ _ i
    obtain ⟨δ, hδ, H⟩ := (half P R b).graph.arc_eq_coupon c top (i.cast hi)
    refine ⟨min δ (1 / 2), by positivity, fun s hs z hz t ht => ?_⟩
    have h₁ : D.heights b (l.get (i.cast hi)).1 (level (l.get (i.cast hi)).2 + t) =
        level (l.get (i.cast hi)).2 + t :=
      heights_of_ne (fun a ha => (sideEnd P R b).tip_notMem a c top (ha ▸ List.get_mem _ _))
        ((hl _ t).trans (ht.le.trans (min_le_right _ _)))
    rw [h]
    refine (congrArg (fun t => sideMap D.gluing b ((half P R b).graph.arc _ (s, t, z))) h₁).trans ?_
    exact (congrArg (sideMap D.gluing b) (H s hs z hz t (ht.trans_le (min_le_left _ _)))).trans
      (congrArg (fun n => sideMap D.gluing b ((half P R b).graph.coupon c (joint n i _ top s t z)))
        hi.symm)

theorem end_notMem (r : D.Arc) (e : Bool) (h : ∀ c top, (r, e) ∉ D.legs c top) :
    D.arc r (1 / 2, level e, 0) ∉ boundaryPoints D.bare.toCobordism := fun h' => by
  obtain ⟨h₁, h₂⟩ := free_iff.1 h
  have h₃ := mem_boundaryPoints (lift_notMem_range
    ⟨by norm_num, RibbonGraph.level_mem e, by norm_num⟩) h'
  rw [lift, heights_level_of_not h₂] at h₃
  exact (half P R r.1).graph.end_notMem r.2 e h₁ h₃

instance : Finite D.Coupon :=
  have := M.finite_marks.to_subtype
  inferInstance

/-- **The glued ribbon graph.** -/
def graph : RibbonGraph D.bare.toCobordism :=
  indexedGraph D.legs D.arc D.coupon D.isThick_arc D.isThick_coupon D.arc_eq_coupon
    D.disjoint_coupon D.disjoint_arc (fun r c _ hp _ hq h => D.arc_coupon r c hp hq h) D.end_notMem

theorem graph_arc (r : D.Arc) : D.graph.arc (Finite.equivFin D.Arc r) = D.arc r :=
  congrArg D.arc (Equiv.symm_apply_apply _ _)

theorem graph_coupon (c : D.Coupon) : D.graph.coupon (Finite.equivFin D.Coupon c) = D.coupon c :=
  congrArg D.coupon (Equiv.symm_apply_apply _ _)

theorem graph_legs (c : D.Coupon) (top : Bool) : D.graph.legs (Finite.equivFin D.Coupon c) top =
    (D.legs c top).map (Prod.map (Finite.equivFin D.Arc) id) :=
  congrArg (fun c => (D.legs c top).map _) (Equiv.symm_apply_apply _ _)

theorem isCarried (b : Bool) : IsCarried (half P R b).graph D.graph (sideMap D.gluing b)
    (fun r => Finite.equivFin D.Arc ⟨b, r⟩) fun c => Finite.equivFin D.Coupon (.inr ⟨b, c⟩) := by
  refine ⟨fun c top => ?_, fun c p hp => ?_, fun r p hp => ?_⟩
  · exact (D.graph_legs _ top).trans (List.map_map ..)
  · exact congrFun (D.graph_coupon _) p
  · refine ⟨D.heights b r p.2.1, heights_mem hp.2.1, congrFun (D.graph_arc _) p, ?_⟩
    obtain ⟨e, he⟩ : ∃ e, inward e p.2.1 ≤ 1 / 2 := by
      rcases le_total p.2.1 (1 / 2) with h | h
      exacts [⟨false, h⟩, ⟨true, show 1 - p.2.1 ≤ 1 / 2 by linarith⟩]
    by_cases h : ∃ a, (sideEnd P R b).tip a = (r, e)
    swap
    · exact .inl (heights_of_ne (fun a ha => h ⟨a, ha⟩) he)
    obtain ⟨a, ha⟩ := h
    rcases he.eq_or_lt with he | he
    · have : p.2.1 = 1 / 2 := by rw [← inward_inward e p.2.1, he, inward_half]
      rw [this]
      exact .inl heights_half
    have hl : ∀ t ∈ Icc (0 : ℝ) 1, |t - level e| = inward e t := fun t ht => by
      cases e
      · exact (congrArg _ (sub_zero t)).trans (abs_of_nonneg ht.1)
      · exact (abs_of_nonpos (sub_nonpos.2 ht.2)).trans (neg_sub _ _)
    have h₁ : (half P R b).graph.tip (r, e) = (sideEnd P R b).toFun a :=
      ha ▸ ((sideEnd P R b).apply_mark a).symm
    refine .inr ⟨e, h₁ ▸ (sideEnd P R b).mem_boundary a, ?_, (hl _ hp.2.1).trans_lt he,
      (hl _ (heights_mem hp.2.1)).trans_lt ?_⟩
    · rw [h₁, sideMap_toFun, ← D.bead_mid]
      exact ((D.isLocalDiffeomorphAt_bead a
        ⟨by norm_num, by norm_num, by norm_num⟩).isInteriorPoint_iff (by simp)).1
          BoundarylessManifold.isInteriorPoint
    · have h₂ := (inward_lt_iff (D := D) (r := r) (t := 1 / 2)).2
        (he.trans_eq (inward_half e).symm)
      rwa [heights_half, inward_half] at h₂

theorem isInserted (a : M.marks) : IsInserted P R D.gluing D.graph
    (fun r => Finite.equivFin D.Arc ⟨false, r⟩) (fun r => Finite.equivFin D.Arc ⟨true, r⟩) a
      (Finite.equivFin D.Coupon (.inl a)) := by
  have h : ∀ t, D.graph.rise (.inr (Finite.equivFin D.Coupon (.inl a))) (1 / 2, t) =
      fun z => D.bead a (1 / 2, t, z) := fun t =>
    funext fun z => congrFun (D.graph_coupon (.inl a)) _
  refine ⟨(congrFun (D.graph_coupon _) _).trans (D.bead_mid a), D.graph_legs _ _, D.graph_legs _ _,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [h]
    exact D.exists_bead_middle false a (show 0 ≤ -(2 * t - 1) by linarith [ht.2])
  · rw [h]
    exact D.exists_bead_middle true a (show 0 ≤ 2 * t - 1 by linarith [ht.1])

/-- The points of the glued graph. -/
theorem notMem_support {w : D.bare.W}
    (hc : ∀ c, w ∉ D.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}))
    (ha : ∀ r, w ∉ D.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) : w ∉ D.graph.support := by
  rintro (h | h) <;> obtain ⟨c, h⟩ := mem_iUnion.1 h
  exacts [hc _ h, ha _ h]

theorem sheet_subset_box : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ box :=
  prod_mono subset_rfl (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num)))

theorem line_subset_box : {(1 / 2 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ box :=
  prod_mono (singleton_subset_iff.2 (by norm_num))
    (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num)))

theorem notMem_basepoints {m : M.M} (hm : m ∈ M.basepoints) :
    D.gluing.j₀ (P.target.toFun m) ∉ D.graph.support := by
  refine D.notMem_support ?_ ?_
  · rintro (a | ⟨b, c⟩) ⟨p, hp, h⟩
    · exact D.bead_ne_basepoint (sheet_subset_box hp) hm h
    · exact coupon_notMem_range (D.collar b) c (sheet_subset_box hp) ⟨m,
        (isClosedEmbedding_sideMap D.gluing b).injective
          ((sideMap_toFun D.gluing b m).trans h.symm)⟩
  · rintro ⟨b, r⟩ ⟨p, hp, h⟩
    exact lift_notMem_range (line_subset_box hp) ⟨m,
      (isClosedEmbedding_sideMap D.gluing b).injective ((sideMap_toFun D.gluing b m).trans h.symm)⟩

theorem notMem_points (b : Bool) {w : (half P R b).space.W} (hw : w ∈ (half P R b).points) :
    sideMap D.gluing b w ∉ D.graph.support := by
  have h₀ := ((half P R b).point_mem w hw).1
  refine D.notMem_support ?_ ?_
  · rintro (a | ⟨b', c⟩) ⟨p, hp, h⟩
    · exact D.bead_ne_point hw h
    · by_cases hb : b' = b
      · subst hb
        exact h₀ (.inl (mem_iUnion.2
          ⟨c, p, hp, (isClosedEmbedding_sideMap D.gluing b').injective h⟩))
      · exact D.sideMap_ne hb (coupon_notMem_range (D.collar b') c (sheet_subset_box hp)) h
  · rintro ⟨b', r⟩ ⟨p, hp, h⟩
    by_cases hb : b' = b
    · subst hb
      exact h₀ (.inr (mem_iUnion.2 ⟨r, lift (D.heights b' r) p, ⟨hp.1, heights_mem hp.2.1, hp.2.2⟩,
        (isClosedEmbedding_sideMap D.gluing b').injective h⟩))
    · exact D.sideMap_ne hb (lift_notMem_range (line_subset_box hp)) h

end Neck

theorem bijective_elim_sigmaMk {A : Bool → Type*} :
    Bijective (Sum.elim (Sigma.mk false) (Sigma.mk true) : A false ⊕ A true → Σ b, A b) := by
  refine ⟨sigma_mk_injective.sumElim sigma_mk_injective fun _ _ h => ?_, ?_⟩
  · cases congrArg Sigma.fst h
  · rintro ⟨_ | _, a⟩
    exacts [⟨.inl a, rfl⟩, ⟨.inr a, rfl⟩]

variable (P R) in
/-- **Two coloured cobordisms have a glued ribbon graph.** -/
theorem nonempty_gluedGraph : Nonempty (GluedGraph P R) := by
  obtain ⟨D⟩ := nonempty_neck P R
  let E := Finite.equivFin D.Coupon
  have h₁ := (Finite.equivFin D.Arc).bijective.comp bijective_elim_sigmaMk
  have h₂ : Bijective
      (Sum.elim (E ∘ .inl) ((E ∘ .inr) ∘ Sum.elim (Sigma.mk false) (Sigma.mk true))) := by
    have h := E.bijective.comp (bijective_id.sumMap bijective_elim_sigmaMk)
    rwa [← Sum.elim_comp_inl_inr (_ ∘ _)] at h
  rw [Sum.comp_elim] at h₁ h₂
  exact ⟨{
    bare := D.bare
    gluing := D.gluing
    graph := D.graph
    arc₀ := fun r => Finite.equivFin D.Arc ⟨false, r⟩
    arc₁ := fun r => Finite.equivFin D.Arc ⟨true, r⟩
    coupon₀ := fun c => Finite.equivFin D.Coupon (.inr ⟨false, c⟩)
    coupon₁ := fun c => Finite.equivFin D.Coupon (.inr ⟨true, c⟩)
    inserted := fun a => Finite.equivFin D.Coupon (.inl a)
    isCarried₀ := D.isCarried false
    isCarried₁ := D.isCarried true
    isInserted := D.isInserted
    bijective_arc := h₁
    bijective_coupon := h₂
    notMem_basepoints := fun _ => D.notMem_basepoints
    notMem_points₀ := fun _ => D.notMem_points false
    notMem_points₁ := fun _ => D.notMem_points true }⟩

end Supplements.GraphHQFT
