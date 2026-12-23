/-
Slides and paths of polygons inside an open set are chains of labelled moves.
-/
import Canon.Lemmas.Reidemeister.EventInduction
import Canon.Lemmas.Reidemeister.EventSlide
import Canon.Lemmas.Reidemeister.GenericityShadow
import Canon.Lemmas.Reidemeister.IncidenceRegular
import Canon.Lemmas.Reidemeister.PatternMoves
import Canon.Lemmas.Reidemeister.RegularStability
import Canon.Lemmas.Reidemeister.VertexIncidence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Slides of polygons as chains of labelled moves

Families of closed polygons in space that are joined inside an open set `U` of configurations
give labelled codes joined by moves.  The chain of slides is replaced by a chain of nice slides
inside `U` (`Reidemeister.niceChain_within_of_slideChain`).  Between two events of a nice slide
the crossing pattern of the shadow does not change, and neither does the code; across an event
the pattern changes by one of the elementary changes, each of which is a move of the code.

As the chain stays inside `U`, a property of the codes read off the configurations of `U`, such
as the position of some of the components, is available for all codes of the chain.

## Main results

* `Reidemeister.labelledEquivalent_of_slideChain`: configurations joined by slides inside `U`.
* `Reidemeister.labelledChain_of_path`: configurations joined by a path inside `U`.
-/

open Set Filter Topology

namespace Reidemeister

/-! ### Two general tools -/

/-- A relation between the times of an interval that holds locally, and is symmetric and
transitive on the interval, holds between the two ends of the interval. -/
theorem rel_of_locally_rel {ρ : ℝ → ℝ → Prop} {s t : ℝ} (hst : s ≤ t)
    (hloc : ∀ u ∈ Icc s t, ∃ δ > 0, ∀ u' ∈ Icc s t, |u' - u| < δ → ρ u u')
    (hsymm : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, ρ x y → ρ y x)
    (htrans : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, ∀ z ∈ Icc s t, ρ x y → ρ y z → ρ x z) : ρ s t := by
  have hs : s ∈ Icc s t := left_mem_Icc.2 hst
  have hsub : Icc s t ⊆ {x | ρ s x} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · refine isClosed_of_closure_subset fun x hx => ?_
      have hxI : x ∈ Icc s t :=
        (isClosed_Icc.closure_subset_iff.2 inter_subset_right) hx
      obtain ⟨δ, hδ, H⟩ := hloc x hxI
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := Metric.mem_closure_iff.1 hx δ hδ
      have hxy : ρ x y := H y hy2 (by rw [Real.dist_eq, abs_sub_comm] at hy3; exact hy3)
      exact ⟨htrans s hs y hy2 x hxI hy1 (hsymm x hxI y hy2 hxy), hxI⟩
    · obtain ⟨δ, hδ, H⟩ := hloc s hs
      exact H s hs (by simpa using hδ)
    · rintro x ⟨hx1, hx2⟩
      have hxI : x ∈ Icc s t := ⟨hx2.1, hx2.2.le⟩
      obtain ⟨δ, hδ, H⟩ := hloc x hxI
      refine mem_nhdsGT_iff_exists_Ioo_subset.2
        ⟨min (x + δ) t, lt_min (by linarith) hx2.2, fun y hy => ?_⟩
      have hyI : y ∈ Icc s t := ⟨le_trans hx2.1 hy.1.le, le_trans hy.2.le (min_le_right _ _)⟩
      have hyδ : |y - x| < δ := by
        rw [abs_lt]
        constructor
        · linarith [hy.1]
        · linarith [hy.2, min_le_left (x + δ) t]
      exact htrans s hs x hxI y hyI hx1 (H y hyI hyδ)
  exact hsub (right_mem_Icc.2 hst)

/-- The elements of a finite set of real numbers other than a given number keep a positive
distance from it. -/
theorem exists_pos_forall_mem_finset_ne (T : Finset ℝ) (e : ℝ) :
    ∃ δ > 0, ∀ x ∈ T, x ≠ e → δ ≤ |x - e| := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T _ ih =>
    obtain ⟨δ, hδ, H⟩ := ih
    by_cases hae : a = e
    · refine ⟨δ, hδ, fun x hx hxe => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact absurd hae hxe
      · exact H x hx hxe
    · refine ⟨min δ |a - e|, lt_min hδ (abs_pos.2 (sub_ne_zero.2 hae)), fun x hx hxe => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (H x hx hxe)

/-! ### Slides -/

/-- On closed polygons with at least four vertices no vertex is its own third successor. -/
theorem cyclicNext_cyclicNext_cyclicNext_ne (κ : Type*) {m : ℕ} (hm : 4 ≤ m) (a : κ × ZMod m) :
    cyclicNext κ m (cyclicNext κ m (cyclicNext κ m a)) ≠ a := by
  intro h
  have h2 : a.2 + 1 + 1 + 1 = a.2 := congrArg Prod.snd h
  have h3 : ((3 : ℕ) : ZMod m) = 0 := by
    have e : a.2 + ((3 : ℕ) : ZMod m) = a.2 + 0 :=
      calc a.2 + ((3 : ℕ) : ZMod m) = a.2 + 1 + 1 + 1 := by push_cast; ring
        _ = a.2 := h2
        _ = a.2 + 0 := (add_zero _).symm
    exact add_left_cancel e
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)

section Slides

variable {κ : Type*} [Finite κ] [DecidableEq κ] {m : ℕ}
  {U : Set (κ × ZMod m → EuclideanSpace ℝ (Fin 3))} {I : LabelledCode κ → Prop}

/-- **One nice slide is a chain of labelled moves.**  If a family of closed polygons with at least
four vertices each is carried to another one by a nice slide inside the set `U`, and all labelled
codes read off families of `U` in regular position have a property kept by triangle moves, then
the labelled codes of the two families are joined by moves through codes with this property. -/
theorem labelledEquivalent_of_niceSlide (hm : 4 ≤ m) (hI : KeptByTriangle I)
    (hmem : ∀ u ∈ U, Regular (cyclicNext κ m) u → IsEmbedded (cyclicNext κ m) u →
      HoldsOnReadOffs I u)
    {v w : κ × ZMod m → EuclideanSpace ℝ (Fin 3)} (h : NiceSlide shadowL (cyclicNext κ m) v w)
    (hU : segment ℝ v w ⊆ U) : LabelledEquivalent I v w := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨m₀, p, rfl, hemb, T, hfree, hT⟩ := h
  have hin : ∀ τ ∈ Icc (0 : ℝ) 1, slideAt v m₀ p τ ∈ U := segment_update_subset_iff.1 hU
  -- regular position at the times without events
  have hreg : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T → Regular (cyclicNext κ m) (slideAt v m₀ p τ) :=
    fun τ hτ hτT => (regular_iff_incidenceFree (cyclicNext_injective κ m) (hemb τ hτ)).2
      (hfree τ hτ hτT)
  have hall : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T → HoldsOnReadOffs I (slideAt v m₀ p τ) :=
    fun τ hτ hτT => hmem _ (hin τ hτ) (hreg τ hτ hτT) (hemb τ hτ)
  have hcont : ∀ (τ : ℝ) (a : κ × ZMod m), ContinuousAt (fun x => slideAt v m₀ p x a) τ :=
    fun τ a => (continuous_slideAt v m₀ p a).continuousAt
  suffices key : LabelledEquivalent I (slideAt v m₀ p 0) (slideAt v m₀ p 1) by
    rwa [slideAt_zero, slideAt_one] at key
  intro c c' pt sgn nxt loops pt' sgn' nxt' loops' h h' _ _
  refine rel_of_finite_events (r := LabelledChain I) (LabelledChain.equivalence I)
    (fun τ X => ∃ (c : ℕ) (pt : Fin c → Bool → κ × ℝ) (sgn : Fin c → Bool)
      (nxt : Fin c × Bool → Fin c × Bool) (loops : ℕ)
      (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve (slideAt v m₀ p τ)) pt sgn nxt loops)
      (_ : h.toGaussCode.Planar), X = h.labelledCode)
    (E := (T : Set ℝ)) T.finite_toSet (a := 0) (b := 1) ?_ ?_ ?_ zero_le_one ?_ ?_ _ _
    ⟨c, pt, sgn, nxt, loops, h, inferInstance, rfl⟩
    ⟨c', pt', sgn', nxt', loops', h', inferInstance, rfl⟩
  · -- a code is read off at every time without event
    intro τ h0 h1 hτT
    obtain ⟨c, pt, sgn, nxt, loops, hr⟩ :=
      (hreg τ ⟨h0, h1⟩ hτT).exists_gaussReadOff_fin (hemb τ ⟨h0, h1⟩)
    have := hr.planar_of_regular (hreg τ ⟨h0, h1⟩ hτT)
    exact ⟨_, c, pt, sgn, nxt, loops, hr, this, rfl⟩
  · -- no event between `s` and `t`
    rintro s t h0s hst ht1 hnone X X' ⟨c, pt, sgn, nxt, loops, hr, _, rfl⟩
      ⟨c', pt', sgn', nxt', loops', hr', _, rfl⟩
    have hI' : ∀ u ∈ Icc s t, u ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨le_trans h0s hu.1, le_trans hu.2 ht1⟩
    have hnot : ∀ u ∈ Icc s t, u ∉ T := fun u hu => hnone u hu.1 hu.2
    have hR : ∀ u ∈ Icc s t, Regular (cyclicNext κ m) (slideAt v m₀ p u) := fun u hu =>
      hreg u (hI' u hu) (hnot u hu)
    refine rel_of_locally_rel (ρ := fun x y => LabelledEquivalent I (slideAt v m₀ p x)
      (slideAt v m₀ p y)) hst (fun u hu => ?_) (fun x _ y _ hxy => hxy.symm)
      (fun x _ y hy z _ hxy hyz => hxy.trans_of_regular (hR y hy) (hemb y (hI' y hy)) hyz) hr hr'
    have hev := (hR u hu).eventually_agree (cyclicNext_injective κ m) (hcont u)
      (hemb u (hI' u hu))
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun u' hu' hd => ?_⟩
    obtain ⟨h1, h2⟩ := H (by rw [Real.dist_eq]; exact hd)
    exact labelledEquivalent_of_agree (hall u (hI' u hu) (hnot u hu))
      (hall u' (hI' u' hu') (hnot u' hu')) (hR u hu) h1 (hemb u (hI' u hu))
      (hemb u' (hI' u' hu')) h2
  · -- an event
    intro e heT _ _
    obtain ⟨he01, hev⟩ := hT e (Finset.mem_coe.1 heT)
    obtain ⟨δ₁, hδ₁, H₁⟩ := exists_event_step (cyclicNext_injective κ m)
      (cyclicNext_cyclicNext_cyclicNext_ne κ hm) v m₀ p T hemb hfree he01 hev
    obtain ⟨δ₂, hδ₂, H₂⟩ := exists_pos_forall_mem_finset_ne T e
    refine ⟨min (min δ₁ δ₂) (min e (1 - e)), lt_min (lt_min hδ₁ hδ₂)
      (lt_min he01.1 (by linarith [he01.2])), ?_⟩
    rintro s t hs1 hs2 ht1 ht2 X X' ⟨c, pt, sgn, nxt, loops, hr, _, rfl⟩
      ⟨c', pt', sgn', nxt', loops', hr', _, rfl⟩
    have hδa : min (min δ₁ δ₂) (min e (1 - e)) ≤ δ₁ :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hδb : min (min δ₁ δ₂) (min e (1 - e)) ≤ δ₂ :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hδc : min (min δ₁ δ₂) (min e (1 - e)) ≤ e :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hδd : min (min δ₁ δ₂) (min e (1 - e)) ≤ 1 - e :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [he01.2]⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [he01.1], by linarith⟩
    have hsT : s ∉ T := fun hsT => by
      have := H₂ s hsT hs2.ne
      rw [abs_of_neg (by linarith)] at this
      linarith
    have htT : t ∉ T := fun htT => by
      have := H₂ t htT ht1.ne'
      rw [abs_of_pos (by linarith)] at this
      linarith
    have hRs := hreg s hsI hsT
    have hRt := hreg t htI htT
    have hEs := hemb s hsI
    have hEt := hemb t htI
    have hAs := hall s hsI hsT
    have hAt := hall t htI htT
    have hstep : LabelledEquivalent I (slideAt v m₀ p s) (slideAt v m₀ p t) := by
      rcases H₁ s t (by linarith) hs2 ht1 (by linarith) with ⟨e, f, g, hp⟩ |
        ⟨u, b, hp | hp | hp | hp⟩ | ⟨g, hp | hp⟩ | ⟨f, hp | hp⟩
      · exact labelledEquivalent_of_tripleFlip hI hAs hAt hRs hRt hEs hEt hp
      · exact labelledEquivalent_of_poke hAs hAt hRs hRt hEs hEt hp
      · exact (labelledEquivalent_of_poke hAt hAs hRt hRs hEt hEs hp).symm
      · exact labelledEquivalent_of_migrate hAs hAt hRs hRt hEs hEt hp
      · exact (labelledEquivalent_of_migrate hAt hAs hRt hRs hEt hEs hp).symm
      · exact labelledEquivalent_of_fold hI hAs hAt hRs hRt hEs hEt hp
      · exact (labelledEquivalent_of_fold hI hAt hAs hRt hRs hEt hEs hp).symm
      · exact labelledEquivalent_of_foldBack hI hAs hAt hRs hRt hEs hEt hp
      · exact (labelledEquivalent_of_foldBack hI hAt hAs hRt hRs hEt hEs hp).symm
    exact hstep hr hr'
  · intro h0
    exact absurd (hT 0 (Finset.mem_coe.1 h0)).1.1 (lt_irrefl _)
  · intro h1
    exact absurd (hT 1 (Finset.mem_coe.1 h1)).1.2 (lt_irrefl _)

/-- **A chain of slides inside an open set is a chain of labelled moves.**  Let two families of
closed polygons with at least four vertices each, both in regular position, be joined by slides
inside the open set `U`, and let all labelled codes read off families of `U` in regular position
have a property kept by triangle moves.  Then the labelled codes of the two families are joined by
moves through codes with this property. -/
theorem labelledEquivalent_of_slideChain (hm : 4 ≤ m) (hU : IsOpen U) (hI : KeptByTriangle I)
    (hmem : ∀ u ∈ U, Regular (cyclicNext κ m) u → IsEmbedded (cyclicNext κ m) u →
      HoldsOnReadOffs I u)
    {v w : κ × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : Regular (cyclicNext κ m) v) (hev : IsEmbedded (cyclicNext κ m) v) (hvU : v ∈ U)
    (hw : Regular (cyclicNext κ m) w) (hew : IsEmbedded (cyclicNext κ m) w)
    (h : ChainWithin (Slide (cyclicNext κ m)) U v w) : LabelledEquivalent I v w := by
  have : NeZero m := ⟨by omega⟩
  have hinj := cyclicNext_injective κ m
  have hchain := niceChain_within_of_slideChain surjective_shadowL hinj hU hev hvU
    ((regular_iff_incidenceFree hinj hev).1 hv) ((regular_iff_incidenceFree hinj hew).1 hw) h
  clear h hw hew
  induction hchain with
  | refl => exact LabelledEquivalent.refl (hmem v hvU hv hev)
  | tail _ hbc ih =>
    have hstep := labelledEquivalent_of_niceSlide hm hI hmem hbc.1 hbc.2
    have hfree := hbc.1.incidenceFree_left
    obtain ⟨a, q, rfl, hemb, -⟩ := hbc.1
    have hE := hemb 0 (left_mem_Icc.2 zero_le_one)
    rw [slideAt_zero] at hE
    exact ih.trans_of_regular ((regular_iff_incidenceFree hinj hE).2 hfree) hE hstep

/-- **A path of polygons in an open set is a chain of labelled moves.**  Let a continuous path
join two families of closed polygons with at least four vertices each, both in regular position,
through embedded families of the open set `U`, and let all labelled codes read off families of
`U` in regular position have a property kept by triangle moves.  Then any labelled codes read off
the two families are joined by moves through codes with this property. -/
theorem labelledChain_of_path (hm : 4 ≤ m) (hU : IsOpen U) (hI : KeptByTriangle I)
    (hmem : ∀ u ∈ U, Regular (cyclicNext κ m) u → IsEmbedded (cyclicNext κ m) u →
      HoldsOnReadOffs I u)
    {γ : ℝ → κ × ZMod m → EuclideanSpace ℝ (Fin 3)} (hcont : ContinuousOn γ (Icc 0 1))
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedded (cyclicNext κ m) (γ u) ∧ γ u ∈ U)
    (h0 : Regular (cyclicNext κ m) (γ 0)) (h1 : Regular (cyclicNext κ m) (γ 1)) {c c' : ℕ}
    {pt : Fin c → Bool → κ × ℝ} {sgn : Fin c → Bool} {nxt : Fin c × Bool → Fin c × Bool}
    {loops : ℕ} {pt' : Fin c' → Bool → κ × ℝ} {sgn' : Fin c' → Bool}
    {nxt' : Fin c' × Bool → Fin c' × Bool} {loops' : ℕ}
    (h : GaussReadOff (fun _ => (m : ℝ)) (polyCurve (γ 0)) pt sgn nxt loops)
    (h' : GaussReadOff (fun _ => (m : ℝ)) (polyCurve (γ 1)) pt' sgn' nxt' loops')
    [h.toGaussCode.Planar] [h'.toGaussCode.Planar] :
    LabelledChain I h.labelledCode h'.labelledCode := by
  have : NeZero m := ⟨by omega⟩
  have hz := hin 0 (left_mem_Icc.2 zero_le_one)
  exact labelledEquivalent_of_slideChain hm hU hI hmem h0 hz.1 hz.2 h1
    (hin 1 (right_mem_Icc.2 zero_le_one)).1
    (slideChain_within_of_path (cyclicNext_injective κ m) hU hcont hin) h h'

end Slides

end Reidemeister
