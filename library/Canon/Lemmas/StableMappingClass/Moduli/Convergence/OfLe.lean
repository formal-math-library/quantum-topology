/-
Curves nearly within nodal data outside larger discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.CylinderGlue
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.NearlyWithin

/-!
# Enlarging the discs

A stable curve nearly within nodal data outside the discs of radius `r` is so outside larger
discs by the same map: the collars between the two radii join the necks and the marked discs.

## Main results

* `StableMappingClass.Moduli.IsNearlyWithinBy.of_collars`
* `StableMappingClass.Moduli.IsNearlyWithinBy.of_le`
-/

open Set Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {D : StableNodalCurve g n}

/-- A neck may be read from its other end. -/
theorem IsNeck.symm {A B N : Set D.carrier} (hN : IsNeck D A B N) : IsNeck D B A N := by
  obtain ⟨a, ha, hr, h0, h1, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, hU, hP, hQ⟩ := hN
  · obtain ⟨b, hb, hbr, hb0, hb1⟩ := exists_cylinder_reverse ha
    exact .inl ⟨b, hb, hbr.trans hr, hb0.trans h1, hb1.trans h0, hd⟩
  · exact .inr ⟨q, p, Q, P, by rwa [Sym2.eq_swap], hPQ.symm, by rwa [union_comm], hQ, hP⟩

/-- A marked disc with a collar free of special points round it is a marked disc. -/
theorem IsMarkedDisc.extend {A N : Set D.carrier} {p : D.carrier}
    (hN : IsMarkedDisc D A p N) {c : C(Circle × I, D.carrier)} (hc : Injective c)
    (h0 : c '' {w | w.2 = 0} = A) (hmeet : N ∩ range c ⊆ A)
    (hfree : Disjoint (range c) (D.branchSet ∪ range D.mark)) :
    IsMarkedDisc D (c '' {w | w.2 = 1}) p (N ∪ range c) := by
  obtain ⟨a, ha, rfl, rfl, rfl, hp⟩ := hN
  obtain ⟨e, he, her, he1, he0⟩ := exists_disc_append ha hc h0.symm hmeet
  refine ⟨e, he, her, he1, he0, ?_⟩
  rw [union_inter_distrib_right, hp, hfree.inter_eq, union_empty]

/-- A neck with a collar free of special points at one end is a neck. -/
theorem IsNeck.extend {A B N : Set D.carrier} (hN : IsNeck D A B N)
    {c : C(Circle × I, D.carrier)} (hc : Injective c) (h0 : c '' {w | w.2 = 0} = A)
    (hmeet : N ∩ range c ⊆ A) (hfree : Disjoint (range c) (D.branchSet ∪ range D.mark)) :
    IsNeck D (c '' {w | w.2 = 1}) B (N ∪ range c) := by
  obtain ⟨a, ha, rfl, ha0, ha1, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := hN
  · obtain ⟨b, hb, hbr, hb0, hb1⟩ := exists_cylinder_reverse hc
    obtain ⟨e, he, her, he0, he1⟩ := exists_cylinder_append hb ha
      (hb1.trans (h0.trans ha0.symm))
      (by rw [hbr, hb1, h0, inter_comm]; exact hmeet)
    refine .inl ⟨e, he, ?_, he0.trans hb0, he1.trans ha1, ?_⟩
    · rw [her, hbr, union_comm]
    · exact hd.union_left hfree
  · have hAP : A ⊆ P := by
      obtain ⟨a, -, rfl, rfl, -, -⟩ := hP
      exact image_subset_range _ _
    refine .inr ⟨p, q, P ∪ range c, Q, hpq, ?_, union_right_comm _ _ _, ?_, hQ⟩
    · refine disjoint_union_left.2 ⟨hPQ, Set.disjoint_left.2 fun y hy hyQ => ?_⟩
      exact Set.disjoint_left.1 hPQ (hAP (hmeet ⟨.inr hyQ, hy⟩)) hyQ
    · exact hP.extend hc h0 ((inter_subset_inter_left _ subset_union_left).trans hmeet) hfree

variable {X κ ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The closed ring between the radii `r` and `r'` of a coordinate. -/
def collar (z : OpenPartialHomeomorph X ℂ) (r r' : ℝ) : Set X :=
  z.symm '' (closedBall 0 r' \ ball 0 r)

omit [ChartedSpace ℂ X] in
/-- Outside larger discs there is less. -/
theorem core_antitone {z : κ → OpenPartialHomeomorph X ℂ} {r r' : ℝ} (hrr : r ≤ r') :
    core z r' ⊆ core z r :=
  fun _ hx s hs => hx s (image_mono (ball_subset_ball hrr) hs)

omit [ChartedSpace ℂ X] in
/-- The core of a radius is covered by the core of another and the collars between them. -/
theorem core_subset_union_collar (z : κ → OpenPartialHomeomorph X ℂ) (r r' : ℝ) :
    core z r ⊆ core z r' ∪ ⋃ s, collar (z s) r r' := by
  intro x hx
  by_cases h : x ∈ core z r'
  · exact .inl h
  obtain ⟨s, w, hw, rfl⟩ : ∃ s, x ∈ (z s).symm '' ball 0 r' := by
    simpa [core] using h
  exact .inr (mem_iUnion.2 ⟨s, w, ⟨ball_subset_closedBall hw, fun hw' =>
    hx s ⟨w, hw', rfl⟩⟩, rfl⟩)

namespace IsCoordinateSystem

variable {p : κ → X} {z : κ → OpenPartialHomeomorph X ℂ} {r r' : ℝ}

/-- In a coordinate system a point of the closed unit discs has one coordinate. -/
theorem eq_of_symm_eq (hz : IsCoordinateSystem p z) {s t : κ} {v w : ℂ} (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) (h : (z s).symm v = (z t).symm w) : s = t ∧ v = w := by
  have hst : s = t := by
    by_contra hne
    exact Set.disjoint_left.1 (hz.2 hne) ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
      ⟨w, mem_closedBall_zero_iff.2 hw, h.symm⟩
  subst hst
  have hT := (hz.1 s).2.2.2
  exact ⟨rfl, (z s).symm.injOn (hT (mem_closedBall_zero_iff.2 hv))
    (hT (mem_closedBall_zero_iff.2 hw)) h⟩

/-- A point of a closed unit disc lies in a core exactly when its coordinate is not small. -/
theorem symm_mem_core_iff (hz : IsCoordinateSystem p z) (hr : r ≤ 1) {s : κ} {v : ℂ}
    (hv : ‖v‖ ≤ 1) : (z s).symm v ∈ core z r ↔ r ≤ ‖v‖ := by
  refine ⟨fun h => not_lt.1 fun hlt => h s ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩, ?_⟩
  rintro h t ⟨w, hw, he⟩
  rw [mem_ball_zero_iff] at hw
  obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq (hw.le.trans hr) hv he
  exact hw.not_ge h

/-- The rims of a coordinate system lie in its core. -/
theorem rim_subset_core (hz : IsCoordinateSystem p z) (hr : r ≤ 1) (s : κ) :
    rim (z s) r ⊆ core z r := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hv
  exact (hz.symm_mem_core_iff hr (hv.le.trans hr)).2 hv.ge

/-- The collars lie in the core of the smaller radius. -/
theorem collar_subset_core (hz : IsCoordinateSystem p z) (hrr : r ≤ r') (hr' : r' ≤ 1) (s : κ) :
    collar (z s) r r' ⊆ core z r := by
  rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hv
  rw [mem_ball_zero_iff, not_lt] at hv'
  exact (hz.symm_mem_core_iff (hrr.trans hr') (hv.trans hr')).2 hv'

/-- A collar meets the core of the larger radius in the outer rim. -/
theorem collar_inter_core (hz : IsCoordinateSystem p z) (hrr : r ≤ r') (hr' : r' ≤ 1) (s : κ) :
    collar (z s) r r' ∩ core z r' = rim (z s) r' := by
  refine Subset.antisymm ?_ fun x hx => ⟨?_, hz.rim_subset_core hr' s hx⟩
  · rintro _ ⟨⟨v, ⟨hv, -⟩, rfl⟩, hc⟩
    rw [mem_closedBall_zero_iff] at hv
    exact ⟨v, mem_sphere_zero_iff_norm.2
      (le_antisymm hv ((hz.symm_mem_core_iff hr' (hv.trans hr')).1 hc)), rfl⟩
  · obtain ⟨v, hv, rfl⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hv
    exact ⟨v, ⟨mem_closedBall_zero_iff.2 hv.le, fun h =>
      (mem_ball_zero_iff.1 h).not_ge (hrr.trans hv.ge)⟩, rfl⟩

/-- The inner rim of a collar misses the other collars. -/
theorem eq_of_mem_rim_of_mem_collar (hz : IsCoordinateSystem p z) (hrr : r ≤ r') (hr' : r' ≤ 1)
    {s t : κ} {x : X} (hs : x ∈ rim (z s) r) (ht : x ∈ collar (z t) r r') : s = t := by
  obtain ⟨v, hv, rfl⟩ := hs
  obtain ⟨w, ⟨hw, -⟩, he⟩ := ht
  rw [mem_sphere_zero_iff_norm] at hv
  exact (hz.eq_of_symm_eq (hv.le.trans (hrr.trans hr'))
    ((mem_closedBall_zero_iff.1 hw).trans hr') he.symm).1

/-- Different collars are disjoint. -/
theorem eq_of_mem_collar (hz : IsCoordinateSystem p z) (hr' : r' ≤ 1) {s t : κ} {x : X}
    (hs : x ∈ collar (z s) r r') (ht : x ∈ collar (z t) r r') : s = t := by
  obtain ⟨v, ⟨hv, -⟩, rfl⟩ := hs
  obtain ⟨w, ⟨hw, -⟩, he⟩ := ht
  exact (hz.eq_of_symm_eq ((mem_closedBall_zero_iff.1 hv).trans hr')
    ((mem_closedBall_zero_iff.1 hw).trans hr') he.symm).1

/-- The image of a collar is a cylinder between the images of its rims. -/
theorem exists_cylinder_collar {Y : Type*} [TopologicalSpace Y] (hz : IsCoordinateSystem p z)
    (hr : 0 < r) (hlt : r < r') (hr' : r' ≤ 1) {h : X → Y} {U : Set X} (hh : ContinuousOn h U)
    (hinj : InjOn h U) (hU : core z r ⊆ U) (s : κ) :
    ∃ c : C(Circle × I, Y), Injective c ∧ range c = h '' collar (z s) r r' ∧
      c '' {w | w.2 = 0} = h '' rim (z s) r ∧ c '' {w | w.2 = 1} = h '' rim (z s) r' := by
  let ρ : Circle × I → ℝ := fun w => r + (w.2 : ℝ) * (r' - r)
  let q : Circle × I → ℂ := fun w => (ρ w : ℂ) * w.1
  have hρ : ∀ w, r ≤ ρ w ∧ ρ w ≤ r' := fun w =>
    ⟨le_add_of_nonneg_right (mul_nonneg w.2.2.1 (sub_nonneg.2 hlt.le)),
      by nlinarith [w.2.2.2]⟩
  have hn : ∀ w, ‖q w‖ = ρ w := fun w => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr.le.trans (hρ w).1)]
  have hq : ∀ w, q w ∈ closedBall (0 : ℂ) r' \ ball 0 r := fun w =>
    ⟨mem_closedBall_zero_iff.2 ((hn w).trans_le (hρ w).2), fun h =>
      ((hn w).symm.trans_lt (mem_ball_zero_iff.1 h)).not_ge (hρ w).1⟩
  have hmem : ∀ w, (z s).symm (q w) ∈ U := fun w =>
    hU (hz.collar_subset_core hlt.le hr' s ⟨_, hq w, rfl⟩)
  have hqc : Continuous q := by fun_prop
  have hT : ∀ w, q w ∈ (z s).target := fun w =>
    (hz.1 s).2.2.2 (closedBall_subset_closedBall hr' (hq w).1)
  let c : C(Circle × I, Y) := ⟨fun w => h ((z s).symm (q w)),
    hh.comp_continuous ((z s).continuousOn_symm.comp_continuous hqc hT) hmem⟩
  have hlift : ∀ v : ℂ, r ≤ ‖v‖ → ‖v‖ ≤ r' → ∃ w : Circle × I, q w = v ∧ ρ w = ‖v‖ :=
    fun v h1 h2 => by
    have hd : 0 < r' - r := sub_pos.2 hlt
    refine ⟨(Jordan.dir v, ⟨(‖v‖ - r) / (r' - r), div_nonneg (sub_nonneg.2 h1) hd.le,
      (div_le_one hd).2 (by linarith)⟩), ?_, ?_⟩
    · simp only [q, ρ, div_mul_cancel₀ _ hd.ne', add_sub_cancel, norm_mul_dir]
    · simp only [ρ, div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  have himage : ∀ (e : I) (a : ℝ), a = r + (e : ℝ) * (r' - r) →
      c '' {w | w.2 = e} = h '' rim (z s) a := fun e a ha => by
    have hra : r ≤ a ∧ a ≤ r' := ha ▸ hρ (1, e)
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨w, (hw : w.2 = e), rfl⟩
      exact ⟨_, ⟨q w, mem_sphere_zero_iff_norm.2 (by rw [hn, ha, ← hw]), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨w, rfl, hw⟩ := hlift v (hv ▸ hra.1) (hv ▸ hra.2)
      refine ⟨w, Subtype.ext (mul_right_cancel₀ (sub_pos.2 hlt).ne' ?_), rfl⟩
      have := hw.trans (hv.trans ha)
      exact add_left_cancel this
  refine ⟨c, fun v w hvw => ?_, ?_, himage 0 r (by simp), himage 1 r' (by simp)⟩
  · have h1 : q v = q w := (z s).symm.injOn (hT v) (hT w) (hinj (hmem v) (hmem w) hvw)
    have h2 : ρ v = ρ w := by rw [← hn, ← hn, h1]
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr.trans_le (hρ v).1).ne')
        (h1.trans (by simp only [q, h2]))
    · exact mul_right_cancel₀ (sub_pos.2 hlt).ne' (add_left_cancel h2)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨_, ⟨q w, hq w, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨v, ⟨hv, hv'⟩, rfl⟩, rfl⟩
      obtain ⟨w, hw, -⟩ := hlift v (not_lt.1 (mt mem_ball_zero_iff.2 hv'))
        (mem_closedBall_zero_iff.1 hv)
      exact ⟨w, congrArg (fun v => h ((z s).symm v)) hw⟩

end IsCoordinateSystem

/-- **Absorbing collars.**  Cylinders `K s` between the rims of one system of discs and those of
a larger one join the necks and the marked discs, so a curve nearly within nodal data outside the
first discs is so by the same map outside the second. -/
theorem IsNearlyWithinBy.of_collars {z z' : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
    {r r' ε : ℝ} {h : X → D.carrier} {K : (ι × Bool) ⊕ Fin n → Set X}
    (hKcore : ∀ s, K s ⊆ core z r) (hcore : core z' r' ⊆ core z r)
    (hsplit : core z r ⊆ core z' r' ∪ ⋃ s, K s) (hends : ∀ s, K s ∩ core z' r' = rim (z' s) r')
    (hinner : ∀ s, Disjoint (rim (z s) r) (core z' r'))
    (hrimK : ∀ s t x, x ∈ rim (z s) r → x ∈ K t → s = t)
    (hKK : ∀ s t x, x ∈ K s → x ∈ K t → s = t)
    (hcyl : ∀ s, ∃ c : C(Circle × I, X), Injective c ∧ range c = K s ∧
      c '' {w | w.2 = 0} = rim (z s) r ∧ c '' {w | w.2 = 1} = rim (z' s) r')
    (hD : IsNearlyWithinBy z r ε D h) : IsNearlyWithinBy z' r' ε D h := by
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcover⟩ := hD
  choose c₀ hc₀ hc₀r hc₀0 hc₀1 using hcyl
  have hcU : ∀ s w, c₀ s w ∈ U := fun s w =>
    hKU (hKcore s ((hc₀r s).subset (mem_range_self w)))
  let c : (ι × Bool) ⊕ Fin n → C(Circle × I, D.carrier) := fun s =>
    ⟨fun w => h (c₀ s w), hh.continuousOn.comp_continuous (c₀ s).continuous (hcU s)⟩
  have hc : ∀ s, Injective (c s) := fun s v w hvw => hc₀ s (hinj (hcU s v) (hcU s w) hvw)
  have hcr : ∀ s, range (c s) = h '' K s := fun s => by
    rw [← hc₀r s, ← range_comp]
    rfl
  have hc0 : ∀ s, c s '' {w | w.2 = 0} = h '' rim (z s) r := fun s => by
    rw [← hc₀0 s, image_image]
    rfl
  have hc1 : ∀ s, c s '' {w | w.2 = 1} = h '' rim (z' s) r' := fun s => by
    rw [← hc₀1 s, image_image]
    rfl
  have hrims : ∀ s, rim (z s) r ⊆ core z r := fun s =>
    (hc₀0 s).symm.subset.trans ((image_subset_range _ _).trans ((hc₀r s).subset.trans (hKcore s)))
  have hcfree : ∀ s, Disjoint (range (c s)) (D.branchSet ∪ range D.mark) := fun s => by
    rw [hcr]
    exact hfree.mono_left (image_mono (hKcore s))
  let idx : (ι × Bool) ⊕ Fin n → ι ⊕ Fin n := Sum.map Prod.fst id
  let neck' : ι → Set D.carrier := fun k =>
    neck k ∪ range (c (.inl (k, false))) ∪ range (c (.inl (k, true)))
  let cap' : Fin n → Set D.carrier := fun i => cap i ∪ range (c (.inr i))
  have hmeet : ∀ (N : Set D.carrier) (S : Set X) (s : (ι × Bool) ⊕ Fin n),
      N ∩ h '' core z r = h '' S → S ⊆ core z r →
        N ∩ range (c s) ⊆ h '' (S ∩ K s) := fun N S s hN hS y hy => by
    obtain ⟨x, hx, rfl⟩ := (hcr s).subset hy.2
    obtain ⟨x', hx', he⟩ := hN.subset ⟨hy.1, x, hKcore s hx, rfl⟩
    obtain rfl := hinj (hKU (hS hx')) (hKU (hKcore s hx)) he
    exact ⟨x', ⟨hx', hx⟩, rfl⟩
  have hneck_rims : ∀ k s, neck k ∩ range (c s) ⊆
      h '' ((rim (z (.inl (k, false))) r ∪ rim (z (.inl (k, true))) r) ∩ K s) :=
    fun k s => hmeet _ _ s ((hneck k).2.trans (image_union h _ _).symm)
      (union_subset (hrims _) (hrims _))
  have hcap_rims : ∀ i s, cap i ∩ range (c s) ⊆ h '' (rim (z (.inr i)) r ∩ K s) :=
    fun i s => hmeet _ _ s (hcap i).2 (hrims _)
  have hcc : ∀ s t y, y ∈ range (c s) → y ∈ range (c t) → s = t := fun s t y hs ht => by
    obtain ⟨x, hx, rfl⟩ := (hcr s).subset hs
    obtain ⟨x', hx', he⟩ := (hcr t).subset ht
    obtain rfl := hinj (hKU (hKcore t hx')) (hKU (hKcore s hx)) he
    exact hKK s t _ hx hx'
  have hold : ∀ j s y, y ∈ Sum.elim neck cap j → y ∈ range (c s) → idx s = j := by
    rintro (k | i) s y hy hys
    · obtain ⟨x, ⟨hx | hx, hxs⟩, -⟩ := hneck_rims k s ⟨hy, hys⟩ <;>
        (obtain rfl := hrimK _ _ _ hx hxs; rfl)
    · obtain ⟨x, ⟨hx, hxs⟩, -⟩ := hcap_rims i s ⟨hy, hys⟩
      obtain rfl := hrimK _ _ _ hx hxs
      rfl
  have hnew : ∀ j y, y ∈ Sum.elim neck' cap' j →
      y ∈ Sum.elim neck cap j ∨ ∃ s, idx s = j ∧ y ∈ range (c s) := by
    rintro (k | i) y hy
    · obtain (hy | hy) | hy := hy
      exacts [.inl hy, .inr ⟨_, rfl, hy⟩, .inr ⟨_, rfl, hy⟩]
    · obtain hy | hy := hy
      exacts [.inl hy, .inr ⟨_, rfl, hy⟩]
  have hout : ∀ s y, y ∈ range (c s) → y ∈ h '' core z' r' → y ∈ h '' rim (z' s) r' :=
    fun s y hs hy => by
    obtain ⟨x, hx, rfl⟩ := (hcr s).subset hs
    obtain ⟨x', hx', he⟩ := hy
    obtain rfl := hinj (hKU (hcore hx')) (hKU (hKcore s hx)) he
    exact ⟨x', (hends s).subset ⟨hx, hx'⟩, rfl⟩
  have hin : ∀ s, h '' rim (z' s) r' ⊆ range (c s) ∩ h '' core z' r' := fun s =>
    subset_inter ((hc1 s).symm.subset.trans (image_subset_range _ _))
      (image_mono ((hends s).symm.subset.trans inter_subset_right))
  have hgone : ∀ j y, y ∈ Sum.elim neck cap j → y ∉ h '' core z' r' := by
    rintro (k | i) y hy ⟨x, hx, rfl⟩
    · obtain ⟨x', hx', he⟩ | ⟨x', hx', he⟩ := (hneck k).2.subset ⟨hy, x, hcore hx, rfl⟩ <;>
        (obtain rfl := hinj (hKU (hrims _ hx')) (hKU (hcore hx)) he
         exact Set.disjoint_left.1 (hinner _) hx' hx)
    · obtain ⟨x', hx', he⟩ := (hcap i).2.subset ⟨hy, x, hcore hx, rfl⟩
      obtain rfl := hinj (hKU (hrims _ hx')) (hKU (hcore hx)) he
      exact Set.disjoint_left.1 (hinner _) hx' hx
  refine ⟨U, neck', cap', hU, hcore.trans hKU, hh, hinj, hdil.mono hcore le_rfl,
    hfree.mono_left (image_mono hcore), fun k => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩,
    fun j j' hne => Set.disjoint_left.2 fun y hy hy' => hne ?_, ?_⟩
  · have h1 := (hneck k).1.extend (hc (.inl (k, false))) (hc0 _) (fun y hy => by
      obtain ⟨x, ⟨hx | hx, hxs⟩, rfl⟩ := hneck_rims k _ hy
      · exact ⟨x, hx, rfl⟩
      · simpa using hrimK _ _ _ hx hxs) (hcfree _)
    have h2 := (h1.symm.extend (hc (.inl (k, true))) (hc0 _) (fun y hy => by
      obtain ⟨hy1 | hy1, hy2⟩ := hy
      · obtain ⟨x, ⟨hx | hx, hxs⟩, rfl⟩ := hneck_rims k _ ⟨hy1, hy2⟩
        · simpa using hrimK _ _ _ hx hxs
        · exact ⟨x, hx, rfl⟩
      · simpa using hcc _ _ y hy1 hy2) (hcfree _)).symm
    rwa [hc1, hc1] at h2
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨(hy | hy) | hy, hK''⟩
      exacts [absurd hK'' (hgone (.inl k) y hy), .inl (hout _ _ hy hK''), .inr (hout _ _ hy hK'')]
    · exact union_subset (fun y hy => ⟨.inl (.inr (hin _ hy).1), (hin _ hy).2⟩)
        fun y hy => ⟨.inr (hin _ hy).1, (hin _ hy).2⟩
  · have h1 := (hcap i).1.extend (hc (.inr i)) (hc0 _) (fun y hy => by
      obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hcap_rims i _ hy
      exact ⟨x, hx, rfl⟩) (hcfree _)
    rwa [hc1] at h1
  · refine Subset.antisymm ?_ fun y hy => ⟨.inr (hin _ hy).1, (hin _ hy).2⟩
    rintro y ⟨hy | hy, hK''⟩
    exacts [absurd hK'' (hgone (.inr i) y hy), hout _ _ hy hK'']
  · obtain h₁ | ⟨s, rfl, h₁⟩ := hnew j y hy <;> obtain h₂ | ⟨t, rfl, h₂⟩ := hnew j' y hy'
    · by_contra hne'
      exact Set.disjoint_left.1 (hdisj hne') h₁ h₂
    · exact (hold _ _ y h₁ h₂).symm
    · exact hold _ _ y h₂ h₁
    · exact congrArg idx (hcc s t y h₁ h₂)
  · refine eq_univ_of_forall fun y => ?_
    obtain (⟨x, hx, rfl⟩ | hy) | hy := hcover.symm.subset (mem_univ y)
    · obtain hx | hx := hsplit hx
      · exact .inl (.inl ⟨x, hx, rfl⟩)
      obtain ⟨s, hx⟩ := mem_iUnion.1 hx
      have hy : h x ∈ range (c s) := (hcr s).symm.subset ⟨x, hx, rfl⟩
      obtain ⟨k, b⟩ | i := s
      · refine .inl (.inr (mem_iUnion.2 ⟨k, ?_⟩))
        cases b
        exacts [.inl (.inr hy), .inr hy]
      · exact .inr (mem_iUnion.2 ⟨i, .inr hy⟩)
    · obtain ⟨k, hy⟩ := mem_iUnion.1 hy
      exact .inl (.inr (mem_iUnion.2 ⟨k, .inl (.inl hy)⟩))
    · obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      exact .inr (mem_iUnion.2 ⟨i, .inl hy⟩)

/-- **Enlarging the discs**: a curve nearly within nodal data outside the discs of radius `r` is so
by the same map outside those of radius `r'`. -/
theorem IsNearlyWithinBy.of_le {p : (ι × Bool) ⊕ Fin n → X}
    {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r r' ε : ℝ} {h : X → D.carrier}
    (hz : IsCoordinateSystem p z) (hr : 0 < r) (hrr : r ≤ r') (hr' : r' ≤ 1)
    (hD : IsNearlyWithinBy z r ε D h) : IsNearlyWithinBy z r' ε D h := by
  obtain rfl | hlt := hrr.eq_or_lt
  · exact hD
  refine hD.of_collars (K := fun s => collar (z s) r r') (hz.collar_subset_core hrr hr')
    (core_antitone hrr) (core_subset_union_collar z r r') (hz.collar_inter_core hrr hr')
    (fun s => Set.disjoint_left.2 fun x hx hc => ?_)
    (fun _ _ _ hx hxs => hz.eq_of_mem_rim_of_mem_collar hrr hr' hx hxs)
    (fun _ _ _ hx hx' => hz.eq_of_mem_collar hr' hx hx') fun s => ?_
  · obtain ⟨v, hv, rfl⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hv
    exact hlt.not_ge (hv ▸ (hz.symm_mem_core_iff hr' (hv.le.trans (hrr.trans hr'))).1 hc)
  · simpa only [image_id] using
      hz.exists_cylinder_collar hr hlt hr' continuousOn_id (injOn_id (core z r)) Subset.rfl s

end StableMappingClass.Moduli
