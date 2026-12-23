import Canon.Lemmas.WFoam.Symbol.Relations
import Canon.Lemmas.WFoam.Symbol.FourT
import Canon.Lemmas.WFoam.Symbol.VertexInvariance
import Canon.Lemmas.WFoam.Symbol.OnOwnSkeleton
import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.RelSpan.Stable
import Canon.Lemmas.WFoam.SameOps
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# From arrow diagrams to the associated graded structure

An arrow diagram with `m` arrows stands for the foam with `m` singular positive crossings, and
the relations of arrow diagrams hold among these modulo the foams with `m + 1` singular
crossings (`WFoamB.IsFoamData.singularLin_mem`). So arrow diagrams on a skeleton map onto the
piece `I ^ m / I ^ (m + 1)` of the associated graded structure, a diagram going to the class of
its resolution (`WFoamB.exists_resolutionProjection_wTF`,
`WFoamB.exists_resolutionProjection_wTFo`).
-/

namespace WFoamB

open Diagram AlgStructure

namespace Diagram

variable {σ : Type}

/-- Replacing the other marks by words without wens keeps the presence of wens. -/
theorem wen_mem_bindMarks_iff {d : Diagram σ} {f : Mark → List Mark}
    (h1 : f Mark.wen = [Mark.wen]) (h2 : ∀ z, z ≠ Mark.wen → Mark.wen ∉ f z) :
    Mark.wen ∈ (d.bindMarks f).marks ↔ Mark.wen ∈ d.marks := by
  rw [marks_bindMarks, List.mem_flatMap]
  refine ⟨fun ⟨z, hz, hw⟩ => ?_, fun h => ⟨_, h, by rw [h1]; exact List.mem_singleton_self _⟩⟩
  by_contra hd
  exact h2 z (fun e => hd (e ▸ hz)) hw

/-- Moving one arrow end next to another keeps the presence of wens. -/
theorem wen_mem_reattach_iff {d : Diagram Unit} {x y : Mark} (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) (b : Bool) :
    Mark.wen ∈ (ArrowRel.reattach d x y b).marks ↔ Mark.wen ∈ d.marks := by
  refine wen_mem_bindMarks_iff ?_ fun z hz => ?_
  · rw [if_neg hx.symm, if_neg hy.symm]
  · cases b <;> split_ifs <;> simp [hx.symm, hy.symm, Ne.symm hz]

/-- Putting an arrow end on an edge keeps the wens. -/
theorem wen_mem_insertAt_of_mem {d : Diagram σ} {ε : End} {x : Mark} (h : Mark.wen ∈ d.marks) :
    Mark.wen ∈ (insertAt ε x d).marks := by
  rw [mem_marks] at h ⊢
  refine h.imp (fun ⟨s, hs, hw⟩ => ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩) id
  split_ifs <;> simp [hw]

/-- The diagram without crossings has a wen exactly when the diagram has one. -/
theorem wen_mem_skeleton_iff {τ : Type} (d : Diagram σ) :
    Mark.wen ∈ (d.skeleton : Diagram τ).marks ↔ Mark.wen ∈ d.marks := by
  simp only [mem_marks, Diagram.skeleton, strands_mk, loops_mk, List.mem_map]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, hw⟩
    exact ⟨s, hs, (List.mem_filter.1 hw).1⟩
  · rintro ⟨s, hs, hw⟩
    exact ⟨_, ⟨s, hs, rfl⟩, List.mem_filter.2 ⟨hw, by simp⟩⟩
  · rintro ⟨_, ⟨w, hw', rfl⟩, hw⟩
    exact ⟨w, hw', (List.mem_filter.1 hw).1⟩
  · rintro ⟨w, hw', hw⟩
    exact ⟨_, ⟨w, hw', rfl⟩, List.mem_filter.2 ⟨hw, by simp⟩⟩

end Diagram

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {A : Diagram Bool → Prop}
  {K : Type*} [Field K]

open Classical in
/-- The linear map that sends a valid arrow diagram with `m` arrows in the class `A` to its
singular foam and every other diagram to zero. -/
noncomputable def singularLin (K : Type*) [Field K] (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (A : Diagram Bool → Prop) (m : ℕ) :
    (Diagram Unit →₀ K) →ₗ[K] (FoamClass M u →₀ K) :=
  Finsupp.linearCombination K fun d : Diagram Unit =>
    if d.Valid ∧ A (d.mapChords fun _ => true) ∧ d.chords.length = m then
      altClass K M u (d.mapChords fun _ => true) else 0

/-- A diagram with `m` arrows goes to its singular foam. -/
theorem singularLin_single {m : ℕ} {d : Diagram Unit} (hd : d.Valid)
    (hA : A (d.mapChords fun _ => true))
    (hm : d.chords.length = m) (c : K) :
    singularLin K M u A m (Finsupp.single d c) =
      c • altClass K M u (d.mapChords fun _ => true) := by
  rw [singularLin, Finsupp.linearCombination_single, if_pos ⟨hd, hA, hm⟩]

/-- A diagram outside of the class goes to zero. -/
theorem singularLin_single_of_not {m : ℕ} {d : Diagram Unit}
    (h : ¬(A (d.mapChords fun _ => true) ∧ d.chords.length = m))
    (c : K) : singularLin K M u A m (Finsupp.single d c) = 0 := by
  rw [singularLin, Finsupp.linearCombination_single, if_neg fun h' => h h'.2, smul_zero]

/-- Two diagrams with wens in both or in neither are both in the class or both outside. -/
theorem IsFoamData.adm_iff (h : IsFoamData M u G A) {d d' : Diagram Unit}
    (hw : Mark.wen ∈ d'.marks ↔ Mark.wen ∈ d.marks) :
    A (d'.mapChords fun _ => true) ↔ A (d.mapChords fun _ => true) :=
  ⟨fun h' => h.adm_mono _ _ h' hw.2, fun h' => h.adm_mono _ _ h' hw.1⟩

/-- **The relations of arrow diagrams hold among singular foams**, modulo the singular foams
with one more singular crossing. -/
theorem IsFoamData.singularLin_mem (h : IsFoamData M u G A) {o : Bool}
    (hM : o = false → M = WRel) (hall : o = false → ∀ d, A d) (m : ℕ) {r : Diagram Unit →₀ K}
    (hr : r ∈ ArrowRel K o) : singularLin K M u A m r ∈ singPart K M u A (m + 1) := by
  -- `a` and `b` are in the class together, so it is enough to treat the diagrams in it
  have two : ∀ (c : K) (a b : Diagram Unit), a.Valid → b.Valid →
      b.chords.length = a.chords.length →
      (A (b.mapChords fun _ => true) ↔ A (a.mapChords fun _ => true)) →
      (A (a.mapChords fun _ => true) →
        altClass K M u (a.mapChords fun _ => true) +
          c • altClass K M u (b.mapChords fun _ => true) ∈
            singPart K M u A (a.chords.length + 1)) →
      singularLin K M u A m (Finsupp.single a 1 + c • Finsupp.single b 1) ∈
        singPart K M u A (m + 1) := by
    intro c a b ha hb hl hi H
    rw [map_add, map_smul]
    by_cases hg : A (a.mapChords fun _ => true) ∧ a.chords.length = m
    · rw [singularLin_single ha hg.1 hg.2, singularLin_single hb (hi.2 hg.1) (hl.trans hg.2),
        one_smul, one_smul]
      exact hg.2 ▸ H hg.1
    · rw [singularLin_single_of_not hg, singularLin_single_of_not
        fun hg' => hg ⟨hi.1 hg'.1, hl.symm.trans hg'.2⟩, smul_zero, add_zero]
      exact Submodule.zero_mem _
  have sub : ∀ a b : Diagram Unit, a.Valid → b.Valid → b.chords.length = a.chords.length →
      (A (b.mapChords fun _ => true) ↔ A (a.mapChords fun _ => true)) →
      (A (a.mapChords fun _ => true) →
        altClass K M u (a.mapChords fun _ => true) = altClass K M u (b.mapChords fun _ => true)) →
      singularLin K M u A m (Finsupp.single a 1 - Finsupp.single b 1) ∈
        singPart K M u A (m + 1) := fun a b ha hb hl hi H => by
    rw [sub_eq_add_neg, ← neg_one_smul K (Finsupp.single b (1 : K))]
    refine two (-1) a b ha hb hl hi fun hA => ?_
    rw [H hA, neg_one_smul, add_neg_cancel]
    exact Submodule.zero_mem _
  have fsum : ∀ t t' : Diagram Unit,
      ArrowRel.formalSum K [(1, t), (-1, t')] = Finsupp.single t 1 - Finsupp.single t' 1 :=
    fun t t' => by simp [ArrowRel.formalSum, sub_eq_add_neg]
  refine ArrowSpace.forall_mem_arrowRel K o
    (P := fun r => singularLin K M u A m r ∈ singPart K M u A (m + 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro d d' hd hd' hs
    exact sub d d' hd hd' (congrArg List.length hs.2.2.2.1) (h.adm_iff (hs.mem_marks_iff _))
      fun _ => h.altClass_positive_of_same hd hd' hs
  · intro d σ hd hd'
    refine sub d _ hd hd' rfl (h.adm_iff ?_) fun _ =>
      (h.altClass_positive_of_rename hd hd').symm
    rw [marks_mapMarks, List.mem_map]
    exact ⟨fun ⟨z, hz, e⟩ => (Mark.map_eq_wen_iff σ z).1 e ▸ hz, fun hw => ⟨_, hw, rfl⟩⟩
  · intro d a b hd ha hb hab
    have hv := ArrowFlow.valid_reattach hd
      (fun e : Mark.over a = Mark.over b => hab (Sum.inl.inj (Sum.inl.inj e)))
      (over_ne_wen a) (over_ne_wen b) (hd.mem_marks ha).1 (hd.mem_marks hb).1
    rw [ArrowRel.tcTerms, fsum]
    exact sub _ _ (hv true) (hv false) (congrArg List.length
      ((ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.trans
        (ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.symm)) (h.adm_iff <| by
      rw [wen_mem_reattach_iff (over_ne_wen a) (over_ne_wen b),
        wen_mem_reattach_iff (over_ne_wen a) (over_ne_wen b)]) fun _ => h.altClass_tc hd ha hb hab
  · intro d a b hd ha hb hab
    have hwa := under_ne_wen a
    have hmu := (hd.mem_marks ha).2
    have hv : ∀ β, (ArrowRel.reattach d (Mark.under a) (Mark.over b) β).Valid :=
      ArrowFlow.valid_reattach hd (ArrowFlow.over_ne_under b a).symm hwa (over_ne_wen b) hmu
        (hd.mem_marks hb).1
    have hv' : ∀ β, (ArrowRel.reattach d (Mark.under a) (Mark.under b) β).Valid :=
      ArrowFlow.valid_reattach hd
        (fun e : Mark.under a = Mark.under b => hab (Sum.inr.inj (Sum.inl.inj e)))
        hwa (under_ne_wen b) hmu (hd.mem_marks hb).2
    have hi : ∀ y β, y ≠ Mark.wen → (A ((ArrowRel.reattach d (Mark.under a) y β).mapChords
        fun _ => true) ↔ A (d.mapChords fun _ => true)) :=
      fun y β hy => h.adm_iff (wen_mem_reattach_iff hwa hy β)
    rw [show ArrowRel.formalSum K (ArrowRel.fourTTerms d a b) =
        (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) true) 1 -
          Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) false) 1) +
        (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) true) 1 -
          Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) false) 1) by
      simp [ArrowRel.formalSum, ArrowRel.fourTTerms, sub_eq_add_neg, add_assoc]]
    rw [map_add, map_sub, map_sub]
    by_cases hg : A (d.mapChords fun _ => true) ∧ d.chords.length = m
    · rw [singularLin_single (hv true) ((hi _ _ (over_ne_wen b)).2 hg.1) hg.2,
        singularLin_single (hv false) ((hi _ _ (over_ne_wen b)).2 hg.1) hg.2,
        singularLin_single (hv' true) ((hi _ _ (under_ne_wen b)).2 hg.1) hg.2,
        singularLin_single (hv' false) ((hi _ _ (under_ne_wen b)).2 hg.1) hg.2]
      simp only [one_smul]
      exact hg.2 ▸ h.altClass_fourT_mem hd hg.1 ha hb hab
    · rw [singularLin_single_of_not fun hg' => hg ⟨(hi _ _ (over_ne_wen b)).1 hg'.1, hg'.2⟩,
        singularLin_single_of_not fun hg' => hg ⟨(hi _ _ (over_ne_wen b)).1 hg'.1, hg'.2⟩,
        singularLin_single_of_not fun hg' => hg ⟨(hi _ _ (under_ne_wen b)).1 hg'.1, hg'.2⟩,
        singularLin_single_of_not fun hg' => hg ⟨(hi _ _ (under_ne_wen b)).1 hg'.1, hg'.2⟩]
      simp
  · intro d a hd ha
    have hv : ∀ β, (ArrowRel.reattach d (Mark.under a) (Mark.over a) β).Valid :=
      ArrowFlow.valid_reattach hd (ArrowFlow.over_ne_under a a).symm (under_ne_wen a)
        (over_ne_wen a) (hd.mem_marks ha).2 (hd.mem_marks ha).1
    rw [ArrowRel.riTerms, fsum]
    exact sub _ _ (hv true) (hv false) (congrArg List.length
      ((ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.trans
        (ArrowFlow.fields_bindMarks _ d).2.2.2.2.1.symm)) (h.adm_iff <| by
      rw [wen_mem_reattach_iff (under_ne_wen a) (over_ne_wen a),
        wen_mem_reattach_iff (under_ne_wen a) (over_ne_wen a)]) fun _ => h.altClass_ri hd ha
  · intro d v x hd hv hmem hx
    have hval : ∀ l : Leg, (insertAt (End.leg v l) x (d.bindMarks (ArrowFlow.rmF x))).Valid :=
      fun l => ArrowFlow.valid_insertAt_rmF hd hx hmem (hd.exists_strand_leg hv l)
    have hi : ∀ l : Leg, (A ((insertAt (End.leg v l) x
        (d.bindMarks (ArrowFlow.rmF x))).mapChords fun _ => true) ↔
          A (d.mapChords fun _ => true)) := fun l => h.adm_iff <| by
      refine Iff.trans ⟨wen_mem_insertAt hx, wen_mem_insertAt_of_mem⟩ (wen_mem_bindMarks_iff ?_ ?_)
      · rw [ArrowFlow.rmF, if_neg hx.symm]
      · intro z hz
        unfold ArrowFlow.rmF
        split_ifs <;> simp [Ne.symm hz]
    rw [show ArrowRel.formalSum K (ArrowRel.viTerms d v x) =
        ∑ l : Leg, (if d.isOut (End.leg v l) then (1 : K) else -1) • Finsupp.single
          (insertAt (End.leg v l) x (d.bindMarks (ArrowFlow.rmF x))) (1 : K) by
      rw [Fin.sum_univ_three]
      simp only [ArrowRel.formalSum, ArrowRel.viTerms, List.finRange_succ, List.finRange_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finsupp.smul_single,
        smul_eq_mul, mul_one, apply_ite (Int.cast : ℤ → K), Int.cast_one, Int.cast_neg]
      rw [add_assoc]
      rfl]
    rw [map_sum]
    by_cases hg : A (d.mapChords fun _ => true) ∧ d.chords.length = m
    · rw [Finset.sum_congr rfl fun l _ => by
        rw [map_smul, singularLin_single (hval l) ((hi l).2 hg.1) hg.2, one_smul]]
      exact hg.2 ▸ h.altClass_vi_mem hd hg.1 hv hmem hx
    · rw [Finset.sum_eq_zero fun l _ => by
        rw [map_smul, singularLin_single_of_not (fun hg' => hg ⟨(hi l).1 hg'.1, hg'.2⟩),
          smul_zero]]
      exact Submodule.zero_mem _
  · intro d k a hd hk ha
    by_cases hg : A ((ArrowRel.cpTerm d k a).mapChords fun _ => true) ∧
        (ArrowRel.cpTerm d k a).chords.length = m
    · rw [singularLin_single (ArrowSpace.valid_cpTerm hd hk ha) hg.1 hg.2, one_smul,
        h.altClass_cp hd hk ha]
      exact Submodule.zero_mem _
    · rw [singularLin_single_of_not hg]
      exact Submodule.zero_mem _
  · intro ho d c hd hc hv
    obtain rfl := hM ho
    exact sub d _ hd hv rfl (iff_of_true (hall ho _) (hall ho _)) fun _ =>
      altClass_frHead (fun _ _ => id) hd hc
  · intro ho d hd hv
    obtain rfl := hM ho
    exact sub d _ hd hv rfl (iff_of_true (hall ho _) (hall ho _)) fun _ => altClass_w2 hd
  · intro ho d k hd hk hn hv
    obtain rfl := hM ho
    exact sub d _ hd hv rfl (iff_of_true (hall ho _) (hall ho _)) fun _ =>
      altClass_cw (fun _ _ => id) hd hk hn hv
  · intro ho d v hd hv h0 h1 h2 hd'
    obtain rfl := hM ho
    exact sub d _ hd hd' rfl (iff_of_true (hall ho _) (hall ho _)) fun _ =>
      altClass_tv (fun _ _ => id) hd hv h0 h1 h2 hd'
  · intro ho d c hd hc hb
    obtain rfl := hM ho
    rw [← one_smul K (Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.over c))) (1 : K))]
    refine two 1 d _ hd (ArrowFlow.valid_mapWords_swapAdj hd _ _) rfl
      (iff_of_true (hall ho _) (hall ho _)) fun hA => ?_
    rw [one_smul]
    exact h.altClass_frTail_mem (fun _ _ => id) hd hA hc hb

/-- A combination of the foams of one skeleton that maps into the singular foams with `m + 1`
singular crossings lies in `I ^ (m + 1)`. -/
theorem IsFoamData.augPow_succ_of_mem (h : IsFoamData M u G A) {m : ℕ}
    {α : (presentedSig M u G).Kind} {f : (presented M u G).Obj α →₀ K}
    (hf : Finsupp.mapDomain Subtype.val f ∈ singPart K M u A (m + 1)) :
    AugPow (presented M u G) K (m + 1) α f :=
  augPow_of_mapDomain_mem ((h.augPart_eq_singPart (K := K) (m + 1)).symm ▸ hf)

/-- The resolution of an arrow diagram in the class lies in the power of the augmentation ideal
given by its number of arrows. -/
theorem IsFoamData.augPow_resolution (h : IsFoamData M u G A) {m : ℕ}
    {α : (presentedSig M u G).Kind}
    (g : IsHomomorphicExpansion.ArrowGen M u G m α.1)
    (hA : A (g.1.mapChords fun _ => true)) :
    AugPow (presented M u G) K m α
      (IsHomomorphicExpansion.resolution M u G K m α.1 g) := by
  refine augPow_of_mapDomain_mem ?_
  rw [mapDomain_resolution_eq_altClass g (g.2.1.mapChords _)]
  have := h.altClass_mem_augPart (K := K) (g.2.1.mapChords fun _ => true) hA
  rwa [show (g.1.mapChords fun _ => true).chords.length = m from
    (List.length_map _).trans g.2.2.1] at this

/-- A valid arrow diagram in the class on a skeleton has resolutions on this skeleton. -/
theorem IsFoamData.resolve_on (h : IsFoamData M u G A) {d : Diagram Unit} (hd : d.Valid)
    (hA : A (d.mapChords fun _ => true)) {α : (presentedSig M u G).Kind}
    (hs : (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = α.1) (S : Finset ℕ) :
    IsGenerated M u G (Quot.mk _ (IsHomomorphicExpansion.resolve d S)) ∧
      FoamClass.skeleton (Quot.mk _ (IsHomomorphicExpansion.resolve d S) : FoamClass M u) =
        α.1 := by
  have e : IsHomomorphicExpansion.resolve d S =
      IsHomomorphicExpansion.resolve d (S ∩ Finset.range d.chords.length) := by
    unfold IsHomomorphicExpansion.resolve
    congr 1
    exact List.filter_congr fun c hc => by simp [List.mem_range.1 hc]
  have hd' : (d.mapChords fun _ => true).Valid := hd.mapChords _
  rw [e, resolve_eq_kept hd' Finset.inter_subset_right]
  exact ⟨h.generated _ (hd'.kept _) (h.adm_kept _ _ hA),
    (skeleton_classOf_kept hd' _).trans hs⟩

section Projection

variable {o : Bool} {m : ℕ} {α : (presentedSig M u G).Kind}

set_option maxSynthPendingDepth 5 in
/-- **The projection onto the associated graded structure**: on a space `N` of arrow diagrams
spanned by diagrams of the class with `m` arrows on the skeleton `α` there is a linear map onto
`I ^ m / I ^ (m + 1)` that sends the class of a diagram to the class of its resolution. -/
theorem IsFoamData.exists_projection (h : IsFoamData M u G A) (hM : o = false → M = WRel)
    (hall : o = false → ∀ d, A d)
    (hgen : ∀ d : Diagram Unit, d.Valid →
      IsGenerated M u G (classOf M u ((d.mapChords fun _ => true).kept ∅)) →
        A (d.mapChords fun _ => true))
    (N : Submodule K (ArrowSpace.Raw K o))
    (hrep : ∀ x ∈ N, ∃ y : Diagram Unit →₀ K, ArrowSpace.mk K o y = x ∧ ∀ d ∈ y.support,
      d.Valid ∧ d.chords.length = m ∧ A (d.mapChords fun _ => true) ∧
        (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = α.1)
    (hmem : ∀ d : Diagram Unit, d.Valid → d.chords.length = m → A (d.mapChords fun _ => true) →
      (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = α.1 → ArrowSpace.of K o d ∈ N) :
    ∃ π : N →ₗ[K] (presented M u G).GradPiece K m α,
      (∀ (g : IsHomomorphicExpansion.ArrowGen M u G m α.1) (hg : ArrowSpace.of K o g.1 ∈ N),
        ∃ hr : IsHomomorphicExpansion.resolution M u G K m α.1 g ∈
            (presented M u G).augSubmodule K m α,
          π ⟨ArrowSpace.of K o g.1, hg⟩ = (presented M u G).gradMk K m α ⟨_, hr⟩) ∧
      Function.Surjective π := by
  let Q : Submodule K (FoamClass M u →₀ K) := singPart K M u A (m + 1)
  have hle : ArrowSpace.ideal K o ≤ LinearMap.ker (Q.mkQ.comp (singularLin K M u A m)) := by
    rw [ArrowSpace.ideal_eq_span, Submodule.span_le]
    intro r hr
    exact (Submodule.Quotient.mk_eq_zero Q).2 (h.singularLin_mem hM hall m hr)
  let θ : ArrowSpace.Raw K o →ₗ[K] (FoamClass M u →₀ K) ⧸ Q :=
    Submodule.liftQ _ (Q.mkQ.comp (singularLin K M u A m)) hle
  let ι₀ : (presented M u G).augSubmodule K m α →ₗ[K] (FoamClass M u →₀ K) ⧸ Q :=
    Q.mkQ.comp ((Finsupp.lmapDomain K K Subtype.val).comp
      ((presented M u G).augSubmodule K m α).subtype)
  have hker : LinearMap.ker ι₀ =
      ((presented M u G).augSubmodule K (m + 1) α).comap
        ((presented M u G).augSubmodule K m α).subtype := by
    ext f
    refine (Submodule.Quotient.mk_eq_zero Q).trans ⟨fun hf => h.augPow_succ_of_mem hf,
      fun hf => ?_⟩
    exact (SetLike.ext_iff.1 (h.augPart_eq_singPart (K := K) (m + 1)) _).1
      (mapDomain_mem_augPart hf)
  let ι : (presented M u G).GradPiece K m α →ₗ[K] (FoamClass M u →₀ K) ⧸ Q :=
    Submodule.liftQ _ ι₀ hker.ge
  have hι : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ hker.le
  have hιmk : ∀ f, ι ((presented M u G).gradMk K m α f) = ι₀ f := fun f => rfl
  -- the image of an arrow diagram in the class
  have hθ : ∀ (d : Diagram Unit) (hd : d.Valid) (hm : d.chords.length = m)
      (hA : A (d.mapChords fun _ => true))
      (g : IsHomomorphicExpansion.ArrowGen M u G m α.1) (_ : g.1 = d),
      θ (ArrowSpace.of K o d) = ι ((presented M u G).gradMk K m α
        ⟨IsHomomorphicExpansion.resolution M u G K m α.1 g,
          h.augPow_resolution g (by subst d; exact hA)⟩) := by
    rintro d hd hm hA g rfl
    rw [hιmk]
    change Q.mkQ (singularLin K M u A m (Finsupp.single g.1 1)) = Q.mkQ _
    rw [singularLin_single hd hA hm, one_smul]
    exact congrArg _ (mapDomain_resolution_eq_altClass g (hd.mapChords _)).symm
  have hrange : ∀ x : N, θ x.1 ∈ LinearMap.range ι := by
    intro x
    obtain ⟨y, hy, hys⟩ := hrep x.1 x.2
    rw [← hy, ← y.sum_single, Finsupp.sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    obtain ⟨hv, hm, hA, hs⟩ := hys d hd
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    exact Submodule.smul_mem _ _
      ⟨_, (hθ d hv hm hA ⟨d, hv, hm, h.resolve_on hv hA hs⟩ rfl).symm⟩
  let π : N →ₗ[K] (presented M u G).GradPiece K m α :=
    (LinearEquiv.ofInjective ι hι).symm.toLinearMap.comp
      ((θ.comp N.subtype).codRestrict (LinearMap.range ι) hrange)
  have hπ : ∀ x : N, ι (π x) = θ x.1 := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective ι hι).apply_symm_apply ⟨θ x.1, hrange x⟩)
  refine ⟨π, fun g hg => ?_, ?_⟩
  · have hA : A (g.1.mapChords fun _ => true) := by
      refine hgen g.1 g.2.1 ?_
      have := (g.2.2.2 ∅).1
      rwa [resolve_eq_kept (g.2.1.mapChords _) (Finset.empty_subset _)] at this
    exact ⟨h.augPow_resolution g hA, hι ((hπ ⟨_, hg⟩).trans (hθ g.1 g.2.1 g.2.2.1 hA g rfl))⟩
  · intro p
    obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.mkQ_surjective _ p
    -- the part on `α` of the projection of a singular foam with at least `m` crossings
    classical
    let r : (FoamClass M u →₀ K) →ₗ[K] ((presented M u G).Obj α →₀ K) :=
      Finsupp.lcomapDomain Subtype.val Subtype.val_injective
    have hrinv : ∀ f', r (Finsupp.mapDomain Subtype.val f') = f' := fun f' =>
      Finsupp.comapDomain_mapDomain _ Subtype.val_injective f'
    let L : (FoamClass M u →₀ K) →ₗ[K] (FoamClass M u →₀ K) :=
      (Finsupp.lmapDomain K K
        (Subtype.val : (presented M u G).Obj α → FoamClass M u)).comp r
    have hrQ : ∀ q ∈ Q, Finsupp.mapDomain Subtype.val (r q) ∈ Q := by
      intro q hq
      have hq' : q ∈ augPart K M u G (m + 1) := (h.augPart_eq_singPart (K := K) (m + 1)).symm ▸ hq
      refine (SetLike.ext_iff.1 (h.augPart_eq_singPart (K := K) (m + 1)) _).1 ?_
      suffices H : augPart K M u G (m + 1) ≤ (augPart K M u G (m + 1)).comap L from H hq'
      refine augPart_le fun β f' hf' => ?_
      change L (Finsupp.mapDomain Subtype.val f') ∈ augPart K M u G (m + 1)
      change Finsupp.mapDomain Subtype.val (r (Finsupp.mapDomain Subtype.val f')) ∈ _
      by_cases hβ : β = α
      · subst hβ
        rw [show r (Finsupp.mapDomain Subtype.val f') = f' from hrinv f']
        exact mapDomain_mem_augPart hf'
      · rw [show r (Finsupp.mapDomain Subtype.val f') = 0 from Finsupp.ext fun x =>
          Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ =>
            hβ (Subtype.ext (z.2.2.symm.trans ((congrArg FoamClass.skeleton hz).trans x.2.2)))]
        exact (congrArg (· ∈ augPart K M u G (m + 1)) Finsupp.mapDomain_zero).mpr
          (Submodule.zero_mem _)
    let ρ : (FoamClass M u →₀ K) ⧸ Q →ₗ[K] (FoamClass M u →₀ K) ⧸ Q :=
      Submodule.mapQ Q Q L hrQ
    suffices key : ∀ q ∈ singPart K M u A m, ρ (Q.mkQ q) ∈ LinearMap.range (θ.comp N.subtype) by
      have hq : Finsupp.mapDomain Subtype.val f ∈ singPart K M u A m :=
        (SetLike.ext_iff.1 (h.augPart_eq_singPart (K := K) m) _).1 (mapDomain_mem_augPart hf)
      obtain ⟨x, hx⟩ := key _ hq
      refine ⟨x, hι ((hπ x).trans (hx.trans ?_))⟩
      change Q.mkQ (Finsupp.mapDomain Subtype.val (r (Finsupp.mapDomain Subtype.val f))) = _
      exact congrArg (fun v => Q.mkQ (Finsupp.mapDomain Subtype.val v)) (hrinv f)
    refine fun q hq => (Submodule.span_le (p := (LinearMap.range (θ.comp N.subtype)).comap
      (ρ.comp Q.mkQ))).2 ?_ hq
    rintro _ ⟨e, he, hAe, hlen, rfl⟩
    change ρ (Q.mkQ (altClass K M u e)) ∈ LinearMap.range (θ.comp N.subtype)
    rcases hlen.eq_or_lt with hl | hl
    · -- modulo more singular crossings only positive crossings are needed
      subst hl
      set d : Diagram Unit := e.mapChords fun _ => ()
      have hdv : d.Valid := he.mapChords _
      have hdA : A (d.mapChords fun _ => true) := h.adm_mono e _ hAe fun hw => hw
      have hdl : d.chords.length = e.chords.length := List.length_map _
      have hpos : d.mapChords (fun _ => true) = e.mapChords fun _ => true :=
        congrArg e.setChords (List.map_map ..)
      have hval : Q.mkQ (altClass K M u e) =
          (-1 : K) ^ e.chords.count false • Q.mkQ (altClass K M u (d.mapChords fun _ => true)) := by
        rw [← map_smul, hpos]
        exact (Submodule.Quotient.eq Q).2 (h.altClass_sub_positive_mem he hAe)
      rw [hval, map_smul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hs : (Quot.mk _ (d.skeleton : Diagram Bool) : Skeleton M u) = α.1
      · refine ⟨⟨ArrowSpace.of K o d, hmem d hdv hdl hdA hs⟩, ?_⟩
        change θ (ArrowSpace.of K o d) = _
        let g : IsHomomorphicExpansion.ArrowGen M u G e.chords.length α.1 :=
          ⟨d, hdv, hdl, h.resolve_on hdv hdA hs⟩
        rw [hθ d hdv hdl hdA g rfl, hιmk,
          ← mapDomain_resolution_eq_altClass g (hdv.mapChords _)]
        change _ = Q.mkQ (Finsupp.mapDomain Subtype.val (r (Finsupp.mapDomain Subtype.val _)))
        rw [hrinv]
        rfl
      · refine ⟨0, ?_⟩
        rw [map_zero]
        change _ = Q.mkQ (Finsupp.mapDomain Subtype.val (r _))
        suffices hr0 : r (altClass K M u (d.mapChords fun _ => true)) = 0 by
          rw [hr0]
          exact ((congrArg Q.mkQ Finsupp.mapDomain_zero).trans (map_zero Q.mkQ)).symm
        ext x
        by_contra hx
        change altClass K M u _ x.1 ≠ 0 at hx
        rw [altClass, altSum, Finsupp.finsetSum_apply] at hx
        obtain ⟨S, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        rw [Finsupp.smul_apply, keptClass, Finsupp.single_apply] at hne
        split_ifs at hne with hcl
        · exact hs ((skeleton_classOf_kept (hdv.mapChords _) S).symm.trans
            ((congrArg FoamClass.skeleton hcl).trans x.2.2))
        · exact hne (smul_zero _)
    · rw [show Q.mkQ (altClass K M u e) = 0 from
        (Submodule.Quotient.mk_eq_zero Q).2 (altClass_mem_singPart he hAe hl), map_zero]
      exact Submodule.zero_mem _

end Projection

/-- **The projection of arrow diagrams onto the associated graded structure of the orientable
foams**: there are surjective linear maps that send an arrow diagram to the class of its
resolution. -/
theorem exists_resolutionProjection_wTFo (K : Type*) [Field K] :
    ∃ π : ∀ m α, ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) m α.1)
        (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
      ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) K m α.1 g ∈ wTFo.augSubmodule K m α,
        π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
          wTFo.gradMk K m α ⟨_, h⟩) ∧ ∀ m α, Function.Surjective (π m α) := by
  have hwf : ∀ d : Diagram Unit,
      (d.mapChords fun _ => true).WenFree ↔ d.WenFree := fun _ => Iff.rfl
  choose π hπ hsurj using fun (m : ℕ) (α : oSkeletonSig.Kind) =>
    isFoamData_wTFo.exists_projection (K := K) (o := true) (m := m) (α := α)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (fun d hd hgen => by
        obtain ⟨d', hd', hw', e⟩ := isFoamData_wTFo.exists_rep hgen
        have hk := (hd.mapChords fun _ => true).kept ∅
        have hs : Same (d'.skeleton : Diagram Bool)
            ((d.mapChords fun _ => true).kept ∅).skeleton :=
          Skeleton.same_skeleton_of_mk_eq_orientable hd' hk (congrArg FoamClass.skeleton e)
        intro hw
        refine hw' ?_
        rw [← wen_mem_skeleton_iff (τ := Bool), ← hs.mem_marks_iff, wen_mem_skeleton_iff,
          kept_empty, wen_mem_skeleton_iff]
        exact hw)
      (ArrowSpace.part K true α m)
      (fun x hx => by
        obtain ⟨y, hy, hys⟩ := ArrowSpace.exists_wenFree_of_mem_part_true K α m hx
        exact ⟨y, hy, fun d hd => ⟨(hys d hd).1, (hys d hd).2.1, (hwf d).2 (hys d hd).2.2.1,
          (hys d hd).2.2.2⟩⟩)
      (fun d hd hm hw hs => hm ▸
        (ArrowSpace.onPart_of_valid hd (Or.inr ((hwf d).1 hw))).mem_part hs)
  exact ⟨π, hπ, hsurj⟩

/-- **The projection of arrow diagrams onto the associated graded structure of the w-tangled
foams**: there are surjective linear maps that send an arrow diagram to the class of its
resolution. -/
theorem exists_resolutionProjection_wTF (K : Type*) [Field K] :
    ∃ π : ∀ m α, ArrowSpace K false α m →ₗ[K] wTF.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen m α.1)
        (hg : ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m),
      ∃ h : IsHomomorphicExpansion.resolution WRel foamAux foamGen K m α.1 g ∈
          wTF.augSubmodule K m α,
        π m α (⟨ArrowSpace.of K false g.1, hg⟩ : ArrowSpace K false α m) =
          wTF.gradMk K m α ⟨_, h⟩) ∧ ∀ m α, Function.Surjective (π m α) := by
  choose π hπ hsurj using fun (m : ℕ) (α : skeletonSig.Kind) =>
    isFoamData_wTF.exists_projection (K := K) (o := false) (m := m) (α := α)
      (fun _ => rfl) (fun _ _ => trivial) (fun _ _ _ => trivial)
      (ArrowSpace.part K false α m)
      (fun x hx => by
        obtain ⟨y, hy, hys⟩ := ArrowSpace.exists_mk_eq_of_mem_part_false K α m hx
        exact ⟨y, hy, fun d hd => ⟨(hys d hd).1, (hys d hd).2.1, trivial, (hys d hd).2.2⟩⟩)
      (fun d hd hm _ hs => hm ▸ (ArrowSpace.onPart_of_valid hd (Or.inl rfl)).mem_part hs)
  exact ⟨π, hπ, hsurj⟩

end WFoamB
