/-
Generic chains of slides of polygonal configurations.
-/
import Canon.Lemmas.PLMarkov.Bridge
import Canon.Lemmas.PLMarkov.Defs
import Canon.Lemmas.Reidemeister.PolynomialAvoid

/-!
# Generic chains of slides

A chain of slides between two positive embedded configurations of polygons in 3-space passes
through arbitrary embedded configurations.  This file replaces it by a chain in general position
with respect to the vertical axis.

A configuration `v : ι → ℝ³` with successor map `next` is *generic* (`PolyLink.Config.IsGeneric`)
when no edge and no chord between second neighbours lies in a plane through the axis and no three
consecutive vertices have collinear projections.  A *generic slide*
(`PolyLink.Config.GenericSlide`) moves one vertex of a generic configuration to a new position
such that the new configuration is generic, the segment between the two positions is not in a
plane through the axis, the two edges at the moving vertex are never in planes through the axis
at the same time, and the two positions and the two neighbours are not coplanar.

* `PolyLink.exists_forall_ne_zero_of_affine`: finitely many functions that are affine along
  segments and not identically zero are simultaneously nonzero somewhere in every ball.
* `PolyLink.Config.IsGeneric.exists_target`: generic targets for the slide of one vertex are
  dense; all the conditions are affine in the new position.
* `PolyLink.Config.exists_isGeneric_near`: generic configurations are dense.
* `PolyLink.Config.exists_genericChain_of_slideChain`: a chain of slides is shadowed by generic
  slides.
* `PolyLink.Config.exists_generic_chain`: two embedded positive configurations joined by a chain
  of slides are joined by slides between positive configurations, then generic slides, then
  slides between positive configurations.
* `PolyLink.Config.GenericSlide.exists_list_data`: a generic slide in terms of vertex lists.
* `PolyLink.GenericSlideStep`: a generic slide of polygonal links, in terms of vertex lists.
* `PolyLink.MarkovRel.of_slideChain`, `PolyLink.MarkovRel.of_slideChain_ofConfig`: if generic
  slides do not change the class of a link with respect to a Markov relation `E`, then two
  embedded positive configurations joined by a chain of slides have `E`-related links.
-/

open Set Filter Topology

namespace PolyLink

/-- **Avoiding finitely many affine conditions.**  Finitely many real functions on a normed
space, each affine along segments and none identically zero, are simultaneously nonzero at some
point of every ball. -/
theorem exists_forall_ne_zero_of_affine {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset J) (f : J → E → ℝ)
    (hf : ∀ j ∈ s, (∀ x y : E, ∀ t : ℝ, f j ((1 - t) • x + t • y) = (1 - t) * f j x + t * f j y) ∧
      ∃ y, f j y ≠ 0) (p₀ : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist p p₀ < ε ∧ ∀ j ∈ s, f j p ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p₀, by simpa using hε, by simp⟩
  | insert j₀ s hj₀ ih =>
    obtain ⟨p, hp, hps⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    by_cases h0 : f j₀ p ≠ 0
    · exact ⟨p, hp, fun j hj => by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact h0
        · exact hps j hj⟩
    rw [not_not] at h0
    obtain ⟨haff, y, hy⟩ := hf j₀ (Finset.mem_insert_self _ _)
    set q : ℝ → E := fun t => (1 - t) • p + t • y with hq
    have hq0 : q 0 = p := by simp [hq]
    have hqc : Continuous q := by fun_prop
    have ha : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (q t) p₀ < ε := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (q t) p₀ < ε := by
        have h2 : ContinuousAt (fun t => dist (q t) p₀) 0 := by fun_prop
        exact h2.eventually_lt continuousAt_const (by rw [hq0]; exact hp)
      exact h1.filter_mono nhdsWithin_le_nhds
    have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), f j₀ (q t) ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hq, haff, h0, mul_zero, zero_add]
      exact mul_ne_zero (ne_of_gt ht) hy
    have hc : ∀ j ∈ s, ∀ᶠ t in 𝓝[>] (0 : ℝ), f j (q t) ≠ 0 := by
      intro j hj
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (1 - t) * f j p + t * f j y ≠ 0 := by
        have h2 : ContinuousAt (fun t : ℝ => (1 - t) * f j p + t * f j y) 0 := by fun_prop
        exact h2.eventually_ne (by simpa using hps j hj)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with t ht
      rw [hq, (hf j (Finset.mem_insert_of_mem hj)).1]
      exact ht
    obtain ⟨t, hta, htb, htc⟩ := (ha.and (hb.and ((eventually_all_finset s).2 hc))).exists
    exact ⟨q t, hta, fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact htb
      · exact htc j hj⟩

/-! ### Generic configurations and generic slides -/

namespace Config

variable {ι : Type*} (next : ι → ι)

/-- A configuration is positive: every edge runs counterclockwise about the vertical axis, seen
from above. -/
def IsPositive (v : ι → R3) : Prop := ∀ a, 0 < cross2 (v a) (v (next a))

/-- A configuration is generic with respect to the vertical axis: no edge and no chord between
second neighbours lies in a plane through the axis, and no three consecutive vertices have
collinear projections to the horizontal plane. -/
def IsGeneric (v : ι → R3) : Prop :=
  ∀ b, cross2 (v b) (v (next b)) ≠ 0 ∧ cross2 (v b) (v (next (next b))) ≠ 0 ∧
    area2 (v b) (v (next b)) (v (next (next b))) ≠ 0

/-- The resultant of the two affine functions `τ ↦ cross2 A (V + τ • (p - V))` and
`τ ↦ cross2 (V + τ • (p - V)) B`: when it is not zero, the two edges at a vertex that slides from
`V` to `p` between the neighbours `A` and `B` are never in planes through the axis at the same
time. -/
def eventResultant (A V p B : R3) : ℝ :=
  cross2 A V * cross2 (p - V) B - cross2 V B * cross2 A (p - V)

/-- The determinant of the vectors `V - A`, `p - A`, `B - A`: it is not zero exactly when the four
points are not coplanar. -/
def vol (A V p B : R3) : ℝ :=
  (V 0 - A 0) * ((p 1 - A 1) * (B 2 - A 2) - (p 2 - A 2) * (B 1 - A 1)) -
    (V 1 - A 1) * ((p 0 - A 0) * (B 2 - A 2) - (p 2 - A 2) * (B 0 - A 0)) +
    (V 2 - A 2) * ((p 0 - A 0) * (B 1 - A 1) - (p 1 - A 1) * (B 0 - A 0))

/-- A generic slide: one vertex `a` of a generic configuration moves along a straight segment to
a new position `p` through embedded configurations, the new configuration is generic, the
segment from the old to the new position is not in a plane through the axis, the two edges at
the moving vertex are never in planes through the axis at the same time, and the old position,
the new position and the two neighbours are not coplanar. -/
def GenericSlide [DecidableEq ι] (v w : ι → R3) : Prop :=
  ∃ (a : ι) (p : R3), w = Function.update v a p ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      Reidemeister.IsEmbedded next (Function.update v a ((1 - τ) • v a + τ • p))) ∧
    IsGeneric next v ∧ IsGeneric next w ∧ cross2 (v a) p ≠ 0 ∧
    ∀ c, next c = a → eventResultant (v c) (v a) p (v (next a)) ≠ 0 ∧
      vol (v c) (v a) p (v (next a)) ≠ 0

variable {next}

section Affine

variable [DecidableEq ι] (v : ι → R3) (a : ι)

/-- `cross2` is affine in its first point. -/
theorem cross2_affine_left (x y Z : R3) (t : ℝ) :
    cross2 ((1 - t) • x + t • y) Z = (1 - t) * cross2 x Z + t * cross2 y Z := by
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `cross2` is affine in its second point. -/
theorem cross2_affine_right (Z x y : R3) (t : ℝ) :
    cross2 Z ((1 - t) • x + t • y) = (1 - t) * cross2 Z x + t * cross2 Z y := by
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The value of `cross2` at two different vertices is an affine function of the position of one
vertex. -/
theorem cross2_update_affine {b c : ι} (hbc : b ≠ c) (x y : R3) (t : ℝ) :
    cross2 (Function.update v a ((1 - t) • x + t • y) b)
        (Function.update v a ((1 - t) • x + t • y) c) =
      (1 - t) * cross2 (Function.update v a x b) (Function.update v a x c) +
        t * cross2 (Function.update v a y b) (Function.update v a y c) := by
  by_cases hb : b = a
  · subst hb
    have hc : c ≠ b := hbc.symm
    simp only [Function.update_self, Function.update_of_ne hc, cross2_affine_left]
  · by_cases hc : c = a
    · subst hc
      simp only [Function.update_self, Function.update_of_ne hb, cross2_affine_right]
    · simp only [Function.update_of_ne hb, Function.update_of_ne hc]
      ring

/-- The value of `area2` at three different vertices is an affine function of the position of
one vertex. -/
theorem area2_update_affine {b c d : ι} (hbc : b ≠ c) (hcd : c ≠ d) (hbd : b ≠ d) (x y : R3)
    (t : ℝ) :
    area2 (Function.update v a ((1 - t) • x + t • y) b)
        (Function.update v a ((1 - t) • x + t • y) c)
        (Function.update v a ((1 - t) • x + t • y) d) =
      (1 - t) * area2 (Function.update v a x b) (Function.update v a x c)
          (Function.update v a x d) +
        t * area2 (Function.update v a y b) (Function.update v a y c)
          (Function.update v a y d) := by
  by_cases hb : b = a
  · subst hb
    have hc : c ≠ b := hbc.symm
    have hd : d ≠ b := hbd.symm
    simp only [Function.update_self, Function.update_of_ne hc, Function.update_of_ne hd, area2,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · by_cases hc : c = a
    · subst hc
      have hd : d ≠ c := hcd.symm
      simp only [Function.update_self, Function.update_of_ne hb, Function.update_of_ne hd, area2,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · by_cases hd : d = a
      · subst hd
        simp only [Function.update_self, Function.update_of_ne hb, Function.update_of_ne hc,
          area2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · simp only [Function.update_of_ne hb, Function.update_of_ne hc, Function.update_of_ne hd]
        ring

/-- The resultant of a slide is an affine function of the new position. -/
theorem eventResultant_affine (A V B x y : R3) (t : ℝ) :
    eventResultant A V ((1 - t) • x + t • y) B =
      (1 - t) * eventResultant A V x B + t * eventResultant A V y B := by
  simp only [eventResultant, cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The determinant of a slide is an affine function of the new position. -/
theorem vol_affine (A V B x y : R3) (t : ℝ) :
    vol A V ((1 - t) • x + t • y) B = (1 - t) * vol A V x B + t * vol A V y B := by
  simp only [vol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end Affine

/-- The conditions on the new position of one vertex of a generic configuration that make its
slide generic, as a family of functions of the new position: the genericity conditions of the new
configuration, and the three conditions on the slide itself, for the predecessor `c` of the
moving vertex `a`. -/
def slideCondition [DecidableEq ι] (next : ι → ι) (v : ι → R3) (a c : ι) :
    (ι × Fin 3) ⊕ Fin 3 → R3 → ℝ
  | Sum.inl (b, 0), p => cross2 (Function.update v a p b) (Function.update v a p (next b))
  | Sum.inl (b, 1), p =>
      cross2 (Function.update v a p b) (Function.update v a p (next (next b)))
  | Sum.inl (b, 2), p =>
      area2 (Function.update v a p b) (Function.update v a p (next b))
        (Function.update v a p (next (next b)))
  | Sum.inr 0, p => cross2 (v a) p
  | Sum.inr 1, p => eventResultant (v c) (v a) p (v (next a))
  | Sum.inr 2, p => vol (v c) (v a) p (v (next a))

/-- **Generic targets are dense.**  In a generic configuration, every vertex can slide
generically to a point in any given ball: there the new configuration is generic and the three
conditions on the slide hold. -/
theorem IsGeneric.exists_target [Finite ι] [DecidableEq ι] (hnext : Function.Injective next)
    (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a) {v : ι → R3} (hv : IsGeneric next v)
    (a : ι) (p₀ : R3) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist p p₀ < ε ∧ IsGeneric next (Function.update v a p) ∧ cross2 (v a) p ≠ 0 ∧
      ∀ c, next c = a → eventResultant (v c) (v a) p (v (next a)) ≠ 0 ∧
        vol (v c) (v a) p (v (next a)) ≠ 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨c₀, hc₀⟩ : ∃ c, next c = a := (Finite.injective_iff_surjective.1 hnext) a
  have hself : Function.update v a (v a) = v := Function.update_eq_self a v
  have h12 : ∀ b, next b ≠ next (next b) := fun b h => h1 (next b) h.symm
  have hcond : ∀ j ∈ (Finset.univ : Finset ((ι × Fin 3) ⊕ Fin 3)),
      (∀ x y : R3, ∀ t : ℝ, slideCondition next v a c₀ j ((1 - t) • x + t • y) =
        (1 - t) * slideCondition next v a c₀ j x + t * slideCondition next v a c₀ j y) ∧
      ∃ y, slideCondition next v a c₀ j y ≠ 0 := by
    intro j _
    rcases j with ⟨b, k⟩ | k
    · fin_cases k
      · exact ⟨fun x y t => cross2_update_affine v a (h1 b).symm x y t, v a, by
          show cross2 (Function.update v a (v a) b) (Function.update v a (v a) (next b)) ≠ 0
          rw [hself]
          exact (hv b).1⟩
      · exact ⟨fun x y t => cross2_update_affine v a (h2 b).symm x y t, v a, by
          show cross2 (Function.update v a (v a) b)
            (Function.update v a (v a) (next (next b))) ≠ 0
          rw [hself]
          exact (hv b).2.1⟩
      · exact ⟨fun x y t => area2_update_affine v a (h1 b).symm (h12 b) (h2 b).symm x y t,
          v a, by
          show area2 (Function.update v a (v a) b) (Function.update v a (v a) (next b))
            (Function.update v a (v a) (next (next b))) ≠ 0
          rw [hself]
          exact (hv b).2.2⟩
    · fin_cases k
      · exact ⟨fun x y t => cross2_affine_right (v a) x y t, v (next a), (hv a).1⟩
      · refine ⟨fun x y t => eventResultant_affine _ _ _ x y t, v a + v (next a), ?_⟩
        show eventResultant (v c₀) (v a) (v a + v (next a)) (v (next a)) ≠ 0
        have e1 : cross2 (v a) (v (next a)) ≠ 0 := (hv a).1
        have e2 : cross2 (v c₀) (v (next a)) ≠ 0 := by
          have := (hv c₀).2.1
          rwa [hc₀] at this
        have e3 : eventResultant (v c₀) (v a) (v a + v (next a)) (v (next a)) =
            -(cross2 (v a) (v (next a)) * cross2 (v c₀) (v (next a))) := by
          simp only [eventResultant, cross2, PiLp.add_apply, PiLp.sub_apply]
          ring
        rw [e3]
        exact neg_ne_zero.2 (mul_ne_zero e1 e2)
      · refine ⟨fun x y t => vol_affine _ _ _ x y t, v c₀ + EuclideanSpace.single 2 1, ?_⟩
        show vol (v c₀) (v a) (v c₀ + EuclideanSpace.single 2 1) (v (next a)) ≠ 0
        have e1 : area2 (v c₀) (v a) (v (next a)) ≠ 0 := by
          have := (hv c₀).2.2
          rwa [hc₀] at this
        have e3 : vol (v c₀) (v a) (v c₀ + EuclideanSpace.single 2 1) (v (next a)) =
            -area2 (v c₀) (v a) (v (next a)) := by
          simp [vol, area2]
          ring
        rw [e3]
        exact neg_ne_zero.2 e1

  obtain ⟨p, hp, hne⟩ := exists_forall_ne_zero_of_affine Finset.univ
    (slideCondition next v a c₀) hcond p₀ hε
  refine ⟨p, hp, fun b => ⟨hne (Sum.inl (b, 0)) (Finset.mem_univ _),
    hne (Sum.inl (b, 1)) (Finset.mem_univ _), hne (Sum.inl (b, 2)) (Finset.mem_univ _)⟩,
    hne (Sum.inr 0) (Finset.mem_univ _), fun c hc => ?_⟩
  obtain rfl : c = c₀ := hnext (hc.trans hc₀.symm)
  exact ⟨hne (Sum.inr 1) (Finset.mem_univ _), hne (Sum.inr 2) (Finset.mem_univ _)⟩

/-! ### Shadowing a chain of slides by generic slides -/

/-- Around the configurations of a slide there is a tube of embedded configurations. -/
theorem exists_tube [Finite ι] [DecidableEq ι] (hnext : Function.Injective next) {v : ι → R3}
    {a : ι} {p : R3}
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1,
      Reidemeister.IsEmbedded next (Function.update v a ((1 - τ) • v a + τ • p))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u : ι → R3,
      (∀ b, dist (u b) (Function.update v a ((1 - τ) • v a + τ • p) b) < δ) →
      Reidemeister.IsEmbedded next u := by
  have := Fintype.ofFinite ι
  set c : ℝ → ι → R3 := fun τ => Function.update v a ((1 - τ) • v a + τ • p) with hc
  have hcc : Continuous c := by
    refine continuous_pi fun b => ?_
    by_cases hb : b = a
    · subst hb
      simp only [hc, Function.update_self]
      fun_prop
    · simp only [hc, Function.update_of_ne hb]
      exact continuous_const
  have hK : IsCompact (c '' Icc 0 1) := isCompact_Icc.image hcc
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open
    (Reidemeister.isOpen_setOf_isEmbedded (E := R3) hnext)
    (by rintro _ ⟨τ, hτ, rfl⟩; exact hemb τ hτ)
  refine ⟨δ, hδ, fun τ hτ u hu => hsub ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨c τ, ⟨τ, hτ, rfl⟩, (dist_pi_lt_iff hδ).2 hu⟩

/-- **Generic moves inside a ball of embedded configurations.**  If all configurations within
`δ` of `c` are embedded, then a generic configuration in this ball is joined by generic slides to
a generic configuration as close as we please to any given configuration of the ball. -/
theorem exists_genericChain_of_ball [Finite ι] [DecidableEq ι] (hnext : Function.Injective next)
    (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a) {c : ι → R3} {δ : ℝ}
    (hball : ∀ u : ι → R3, (∀ b, dist (u b) (c b) < δ) → Reidemeister.IsEmbedded next u)
    {u₀ : ι → R3} (hu₀ : IsGeneric next u₀) (hu₀c : ∀ b, dist (u₀ b) (c b) < δ)
    {w₀ : ι → R3} (hw₀ : ∀ b, dist (w₀ b) (c b) < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w, (∀ b, dist (w b) (w₀ b) < ε) ∧ IsGeneric next w ∧
      Relation.ReflTransGen (GenericSlide next) u₀ w := by
  have := Fintype.ofFinite ι
  have key : ∀ S : Finset ι, ∃ u, IsGeneric next u ∧
      (∀ b ∈ S, dist (u b) (w₀ b) < ε ∧ dist (u b) (c b) < δ) ∧ (∀ b, b ∉ S → u b = u₀ b) ∧
      Relation.ReflTransGen (GenericSlide next) u₀ u := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨u₀, hu₀, by simp, fun _ _ => rfl, Relation.ReflTransGen.refl⟩
    | insert a S ha ih =>
      obtain ⟨u, hu, huS, hunS, hchain⟩ := ih
      have hε' : 0 < min ε (δ - dist (w₀ a) (c a)) := lt_min hε (by linarith [hw₀ a])
      obtain ⟨p, hp, hgen, hcr, hcond⟩ := hu.exists_target hnext h1 h2 a (w₀ a) hε'
      have hpc : dist p (c a) < δ := by
        have h3 := dist_triangle p (w₀ a) (c a)
        have h4 := lt_of_lt_of_le hp (min_le_right _ _)
        linarith
      have huc : ∀ b, dist (u b) (c b) < δ := by
        intro b
        by_cases hb : b ∈ S
        · exact (huS b hb).2
        · rw [hunS b hb]
          exact hu₀c b
      refine ⟨Function.update u a p, hgen, fun b hb => ?_, fun b hb => ?_,
        hchain.tail ⟨a, p, rfl, fun τ hτ => hball _ fun b => ?_, hu, hgen, hcr, hcond⟩⟩
      · by_cases hba : b = a
        · subst hba
          rw [Function.update_self]
          exact ⟨lt_of_lt_of_le hp (min_le_left _ _), hpc⟩
        · rw [Function.update_of_ne hba]
          exact huS b ((Finset.mem_insert.1 hb).resolve_left hba)
      · have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne hba]
        exact hunS b fun h => hb (Finset.mem_insert_of_mem h)
      · by_cases hba : b = a
        · subst hba
          rw [Function.update_self]
          have h5 : (1 - τ) • u b + τ • p ∈ Metric.ball (c b) δ :=
            (convex_ball (c b) δ) (Metric.mem_ball.2 (huc b)) (Metric.mem_ball.2 hpc)
              (by linarith [hτ.2]) hτ.1 (by ring)
          exact Metric.mem_ball.1 h5
        · rw [Function.update_of_ne hba]
          exact huc b
  obtain ⟨w, hw, hwS, -, hchain⟩ := key Finset.univ
  exact ⟨w, fun b => (hwS b (Finset.mem_univ b)).1, hw, hchain⟩

/-- **A chain of slides is shadowed by generic slides.**  If two configurations are joined by a
chain of slides, then every generic configuration close enough to the first is joined by generic
slides to a generic configuration as close as we please to the second. -/
theorem exists_genericChain_of_slideChain [Finite ι] [DecidableEq ι]
    (hnext : Function.Injective next) (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    {v v' : ι → R3} (h : Reidemeister.SlideChain next v v')
    (hv' : Reidemeister.IsEmbedded next v') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ι → R3, (∀ b, dist (u b) (v b) < δ) → IsGeneric next u →
      ∀ ε : ℝ, 0 < ε → ∃ u', (∀ b, dist (u' b) (v' b) < ε) ∧ IsGeneric next u' ∧
        Relation.ReflTransGen (GenericSlide next) u u' := by
  have := Fintype.ofFinite ι
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (Reidemeister.isOpen_setOf_isEmbedded (E := R3) hnext) v' hv'
    refine ⟨δ, hδ, fun u hu hgen ε hε => ?_⟩
    exact exists_genericChain_of_ball hnext h1 h2
      (fun x hx => hball (Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 hx))) hgen hu
      (fun b => by simpa using hδ) hε
  | @head v v₁ hslide _ ih =>
    obtain ⟨δ₂, hδ₂, ih⟩ := ih
    obtain ⟨a, p, rfl, hemb⟩ := hslide
    obtain ⟨δ₁, hδ₁, htube⟩ := exists_tube hnext hemb
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hgen ε hε => ?_⟩
    obtain ⟨q, hq, hgen', hcr, hcond⟩ :=
      hgen.exists_target hnext h1 h2 a p (lt_min hδ₁ hδ₂)
    have hslide' : GenericSlide next u (Function.update u a q) := by
      refine ⟨a, q, rfl, fun τ hτ => htube τ hτ _ fun b => ?_, hgen, hgen', hcr, hcond⟩
      by_cases hba : b = a
      · subst hba
        rw [Function.update_self, Function.update_self, dist_eq_norm]
        have h3 : (1 - τ) • u b + τ • q - ((1 - τ) • v b + τ • p) =
            (1 - τ) • (u b - v b) + τ • (q - p) := by module
        rw [h3]
        have h4 : (1 - τ) • (u b - v b) + τ • (q - p) ∈ Metric.ball (0 : R3) δ₁ :=
          (convex_ball (0 : R3) δ₁)
            (by rw [mem_ball_zero_iff, ← dist_eq_norm]
                exact lt_of_lt_of_le (hu b) (min_le_left _ _))
            (by rw [mem_ball_zero_iff, ← dist_eq_norm]
                exact lt_of_lt_of_le hq (min_le_left _ _))
            (by linarith [hτ.2]) hτ.1 (by ring)
        exact mem_ball_zero_iff.1 h4
      · rw [Function.update_of_ne hba, Function.update_of_ne hba]
        exact lt_of_lt_of_le (hu b) (min_le_left _ _)
    obtain ⟨u', hu', hgen'', hchain⟩ := ih (Function.update u a q) (fun b => by
      by_cases hba : b = a
      · subst hba
        rw [Function.update_self, Function.update_self]
        exact lt_of_lt_of_le hq (min_le_right _ _)
      · rw [Function.update_of_ne hba, Function.update_of_ne hba]
        exact lt_of_lt_of_le (hu b) (min_le_right _ _)) hgen' ε hε
    exact ⟨u', hu', hgen'', Relation.ReflTransGen.head hslide' hchain⟩

/-! ### Generic configurations are dense -/

/-- The configuration with given coordinates. -/
def ofCoords (x : ι × Fin 3 → ℝ) (b : ι) : R3 := !₂[x (b, 0), x (b, 1), x (b, 2)]

/-- The genericity conditions of a configuration, as functions of its coordinates. -/
def genericCondition (next : ι → ι) : ι × Fin 3 → (ι × Fin 3 → ℝ) → ℝ
  | (b, 0), x => cross2 (ofCoords x b) (ofCoords x (next b))
  | (b, 1), x => cross2 (ofCoords x b) (ofCoords x (next (next b)))
  | (b, 2), x => area2 (ofCoords x b) (ofCoords x (next b)) (ofCoords x (next (next b)))

/-- `cross2` at two different vertices is a polynomial in the coordinates of the configuration
that does not vanish identically. -/
theorem exists_polynomial_cross2 [DecidableEq ι] {b c : ι} (hbc : b ≠ c) :
    ∃ P : MvPolynomial (ι × Fin 3) ℝ,
      (∀ x, MvPolynomial.eval x P = cross2 (ofCoords x b) (ofCoords x c)) ∧
      ∃ y : ι × Fin 3 → ℝ, cross2 (ofCoords y b) (ofCoords y c) ≠ 0 := by
  refine ⟨MvPolynomial.X (b, 0) * MvPolynomial.X (c, 1) -
    MvPolynomial.X (b, 1) * MvPolynomial.X (c, 0), fun x => by simp [cross2, ofCoords],
    fun q => if q = (b, 0) ∨ q = (c, 1) then 1 else 0, ?_⟩
  have e1 : ((b, 1) : ι × Fin 3) ≠ (b, 0) := by simp
  have e2 : ((b, 1) : ι × Fin 3) ≠ (c, 1) := by simp [hbc]
  simp [cross2, ofCoords, e1, e2]

/-- `area2` at three different vertices is a polynomial in the coordinates of the configuration
that does not vanish identically. -/
theorem exists_polynomial_area2 [DecidableEq ι] {b c d : ι} (hbc : b ≠ c) (hcd : c ≠ d)
    (hbd : b ≠ d) :
    ∃ P : MvPolynomial (ι × Fin 3) ℝ,
      (∀ x, MvPolynomial.eval x P = area2 (ofCoords x b) (ofCoords x c) (ofCoords x d)) ∧
      ∃ y : ι × Fin 3 → ℝ, area2 (ofCoords y b) (ofCoords y c) (ofCoords y d) ≠ 0 := by
  refine ⟨(MvPolynomial.X (c, 0) - MvPolynomial.X (b, 0)) *
      (MvPolynomial.X (d, 1) - MvPolynomial.X (b, 1)) -
    (MvPolynomial.X (c, 1) - MvPolynomial.X (b, 1)) *
      (MvPolynomial.X (d, 0) - MvPolynomial.X (b, 0)), fun x => by simp [area2, ofCoords],
    fun q => if q = (c, 0) ∨ q = (d, 1) then 1 else 0, ?_⟩
  have e1 : ((b, 0) : ι × Fin 3) ≠ (c, 0) := by simp [hbc]
  have e2 : ((b, 0) : ι × Fin 3) ≠ (d, 1) := by simp
  have e3 : ((b, 1) : ι × Fin 3) ≠ (c, 0) := by simp
  have e4 : ((b, 1) : ι × Fin 3) ≠ (d, 1) := by simp [hbd]
  have e5 : ((c, 1) : ι × Fin 3) ≠ (c, 0) := by simp
  have e6 : ((c, 1) : ι × Fin 3) ≠ (d, 1) := by simp [hcd]
  have e7 : ((d, 0) : ι × Fin 3) ≠ (c, 0) := by simp [hcd.symm]
  have e8 : ((d, 0) : ι × Fin 3) ≠ (d, 1) := by simp
  simp [area2, ofCoords, e1, e2, e3, e4, e5, e6, e7, e8]

/-- **Generic configurations are dense**: every configuration has a generic configuration in
every neighbourhood. -/
theorem exists_isGeneric_near [Finite ι] (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a)
    (v : ι → R3) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ι → R3, (∀ b, dist (u b) (v b) < ε) ∧ IsGeneric next u := by
  classical
  have := Fintype.ofFinite ι
  have h12 : ∀ b, next b ≠ next (next b) := fun b h => h1 (next b) h.symm
  have hF : ∀ k ∈ (Finset.univ : Finset (ι × Fin 3)), ∃ P : MvPolynomial (ι × Fin 3) ℝ,
      (∀ x, MvPolynomial.eval x P = genericCondition next k x) ∧
      ∃ y, genericCondition next k y ≠ 0 := by
    rintro ⟨b, k⟩ -
    fin_cases k
    · exact exists_polynomial_cross2 (h1 b).symm
    · exact exists_polynomial_cross2 (h2 b).symm
    · exact exists_polynomial_area2 (h1 b).symm (h12 b) (h2 b).symm
  obtain ⟨x, hx, hne⟩ := Reidemeister.exists_forall_ne_zero_of_polynomial Finset.univ
    (genericCondition next) hF (fun q => v q.1 q.2) (half_pos hε)
  refine ⟨ofCoords x, fun b => ?_, fun b => ⟨hne (b, 0) (Finset.mem_univ _),
    hne (b, 1) (Finset.mem_univ _), hne (b, 2) (Finset.mem_univ _)⟩⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
  have e : ∀ i : Fin 3, dist (ofCoords x b i) (v b i) ^ 2 < (ε / 2) ^ 2 := by
    intro i
    have h3 : ofCoords x b i = x (b, i) := by
      fin_cases i <;> simp [ofCoords]
    rw [h3, Real.dist_eq]
    exact pow_lt_pow_left₀ (hx (b, i)) (abs_nonneg _) two_ne_zero
  nlinarith [e 0, e 1, e 2]

/-! ### Positive configurations -/

/-- A slide between positive configurations. -/
def PositiveSlide [DecidableEq ι] (next : ι → ι) (v w : ι → R3) : Prop :=
  Reidemeister.Slide next v w ∧ IsPositive next v ∧ IsPositive next w

/-- Positivity is an open condition: around a positive configuration there is a ball of positive
configurations. -/
theorem IsPositive.exists_ball [Finite ι] {v : ι → R3} (hv : IsPositive next v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ι → R3, (∀ b, dist (u b) (v b) < δ) → IsPositive next u := by
  have := Fintype.ofFinite ι
  have hopen : IsOpen {u : ι → R3 | IsPositive next u} := by
    have h : {u : ι → R3 | IsPositive next u} =
        ⋂ a, {u : ι → R3 | 0 < cross2 (u a) (u (next a))} := by
      ext u
      simp [IsPositive]
    rw [h]
    refine isOpen_iInter_of_finite fun a => isOpen_lt continuous_const ?_
    unfold cross2
    fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen v hv
  exact ⟨δ, hδ, fun u hu => hball (Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 hu))⟩

/-- In a ball of embedded positive configurations any two configurations are joined by slides
through positive configurations: move the vertices one after the other. -/
theorem exists_positiveChain_of_ball [Finite ι] [DecidableEq ι] {c : ι → R3} {δ : ℝ}
    (hball : ∀ u : ι → R3, (∀ b, dist (u b) (c b) < δ) →
      Reidemeister.IsEmbedded next u ∧ IsPositive next u)
    {v w : ι → R3} (hv : ∀ b, dist (v b) (c b) < δ) (hw : ∀ b, dist (w b) (c b) < δ) :
    Relation.ReflTransGen (PositiveSlide next) v w := by
  have := Fintype.ofFinite ι
  have hmix : ∀ S : Finset ι, ∀ b, dist ((fun a => if a ∈ S then w a else v a) b) (c b) < δ := by
    intro S b
    by_cases hb : b ∈ S
    · simpa [hb] using hw b
    · simpa [hb] using hv b
  have key : ∀ S : Finset ι,
      Relation.ReflTransGen (PositiveSlide next) v (fun a => if a ∈ S then w a else v a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using Relation.ReflTransGen.refl
    | insert a S ha ih =>
      have hupd : (fun b => if b ∈ insert a S then w b else v b) =
          Function.update (fun b => if b ∈ S then w b else v b) a (w a) := by
        funext b
        by_cases hb : b = a
        · subst hb
          simp
        · simp [Finset.mem_insert, hb]
      refine ih.tail ⟨⟨a, w a, hupd, fun τ hτ => (hball _ fun b => ?_).1⟩, (hball _ (hmix S)).2,
        (hball _ (hmix (insert a S))).2⟩
      by_cases hb : b = a
      · subst hb
        simp only [Function.update_self, if_neg ha]
        exact Metric.mem_ball.1 ((convex_ball (c b) δ) (Metric.mem_ball.2 (hv b))
          (Metric.mem_ball.2 (hw b)) (by linarith [hτ.2]) hτ.1 (by ring))
      · rw [Function.update_of_ne hb]
        exact hmix S b
  simpa using key Finset.univ

/-- **Generic chains.**  If two embedded positive configurations are joined by a chain of slides
(through arbitrary embedded configurations), then they are joined by a chain that consists of
slides between positive configurations, then generic slides, then slides between positive
configurations. -/
theorem exists_generic_chain [Finite ι] [DecidableEq ι] (hnext : Function.Injective next)
    (h1 : ∀ a, next a ≠ a) (h2 : ∀ a, next (next a) ≠ a) {v v' : ι → R3}
    (h : Reidemeister.SlideChain next v v') (hv : Reidemeister.IsEmbedded next v)
    (hv' : Reidemeister.IsEmbedded next v') (hpos : IsPositive next v)
    (hpos' : IsPositive next v') :
    ∃ u u' : ι → R3, Relation.ReflTransGen (PositiveSlide next) v u ∧
      Relation.ReflTransGen (GenericSlide next) u u' ∧
      Relation.ReflTransGen (PositiveSlide next) u' v' := by
  have := Fintype.ofFinite ι
  have hball : ∀ {x : ι → R3}, Reidemeister.IsEmbedded next x → IsPositive next x →
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : ι → R3, (∀ b, dist (u b) (x b) < δ) →
        Reidemeister.IsEmbedded next u ∧ IsPositive next u := by
    intro x hx hxpos
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1
      (Reidemeister.isOpen_setOf_isEmbedded (E := R3) hnext) x hx
    obtain ⟨δ₂, hδ₂, hb₂⟩ := hxpos.exists_ball
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu => ⟨hb₁ (Metric.mem_ball.2
      ((dist_pi_lt_iff hδ₁).2 fun b => lt_of_lt_of_le (hu b) (min_le_left _ _))),
      hb₂ u fun b => lt_of_lt_of_le (hu b) (min_le_right _ _)⟩⟩
  obtain ⟨δ, hδ, hshadow⟩ := exists_genericChain_of_slideChain hnext h1 h2 h hv'
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hball hv hpos
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hball hv' hpos'
  obtain ⟨u, hu, hgen⟩ := exists_isGeneric_near h1 h2 v (lt_min hδ hδ₁)
  obtain ⟨u', hu', -, hchain⟩ := hshadow u
    (fun b => lt_of_lt_of_le (hu b) (min_le_left _ _)) hgen δ₂ hδ₂
  exact ⟨u, u', exists_positiveChain_of_ball hb₁ (fun b => by simpa using hδ₁)
    (fun b => lt_of_lt_of_le (hu b) (min_le_right _ _)), hchain,
    exists_positiveChain_of_ball hb₂ hu' (fun b => by simpa using hδ₂)⟩

/-! ### Vertex lists -/

section Lists

variable {n : ℕ} {k : Fin n → ℕ}

/-- A configuration of shape `k` is positive if and only if all edges of its polygonal link run
counterclockwise about the axis. -/
theorem isPositive_shapeNext_iff {v : (Σ i, Fin (k i)) → R3} :
    IsPositive (shapeNext k) v ↔ ∀ e ∈ (ofVertices k v).edges, 0 < cross2 e.1 e.2 := by
  constructor
  · intro h e he
    obtain ⟨a, rfl⟩ := mem_edges_ofVertices.1 he
    exact h a
  · intro h a
    exact h _ (mem_edges_ofVertices.2 ⟨a, rfl⟩)

/-- No edge of the polygonal link of a generic configuration lies in a plane through the axis. -/
theorem IsGeneric.cross2_ne_zero {v : (Σ i, Fin (k i)) → R3} (h : IsGeneric (shapeNext k) v)
    {e : R3 × R3} (he : e ∈ (ofVertices k v).edges) : cross2 e.1 e.2 ≠ 0 := by
  obtain ⟨a, rfl⟩ := mem_edges_ofVertices.1 he
  exact (h a).1

/-- **A generic slide in terms of vertex lists.**  After a rotation of the vertex list of the
component of the moving vertex, the link is `A :: V :: B :: l` there and the moved link is
`A :: V' :: B :: l`; all the links `A :: W :: B :: l` with `W` between `V` and `V'` are embedded;
no edge of the two links lies in a plane through the axis; and the three genericity conditions
of the slide hold for `A`, `V`, `V'`, `B`. -/
theorem GenericSlide.exists_list_data (hk : ∀ i, 3 ≤ k i) {v w : (Σ i, Fin (k i)) → R3}
    (h : GenericSlide (shapeNext k) v w) :
    ∃ (i : Fin n) (A V V' B : R3) (l : List R3),
      (ofVertices k v i).IsRotated (A :: V :: B :: l) ∧
      (ofVertices k w i).IsRotated (A :: V' :: B :: l) ∧
      (∀ i', i' ≠ i → ofVertices k w i' = ofVertices k v i') ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        Embedded (Function.update (ofVertices k v) i
          (A :: AffineMap.lineMap V V' τ :: B :: l))) ∧
      (∀ e ∈ (ofVertices k v).edges, cross2 e.1 e.2 ≠ 0) ∧
      (∀ e ∈ (ofVertices k w).edges, cross2 e.1 e.2 ≠ 0) ∧
      cross2 V V' ≠ 0 ∧ eventResultant A V V' B ≠ 0 ∧ vol A V V' B ≠ 0 := by
  obtain ⟨a, p, rfl, hp, hgen, hgen', hcr, hcond⟩ := h
  obtain ⟨A, B, l, ⟨c, hca, rfl⟩, rfl, h1, h2, h3, h4⟩ := exists_slide_data_of_embedded hk hp
  exact ⟨a.1, v c, v a, p, v (shapeNext k a), l, h1, h2, h3, h4, fun e he => hgen.cross2_ne_zero he,
    fun e he => hgen'.cross2_ne_zero he, hcr, (hcond c hca).1, (hcond c hca).2⟩

end Lists

end Config

/-! ### From generic slides to a Markov relation -/

section Markov

variable {n : ℕ}

/-- A generic slide of polygonal links: after rotations of the vertex list of one component, the
link `Q` is `A :: V :: B :: l` there and `Q'` is `A :: V' :: B :: l`; the other components
agree; all the links `A :: W :: B :: l` with `W` between `V` and `V'` are embedded; no edge of `Q`
or `Q'` lies in a plane through the axis; the segment `V V'` does not lie in a plane through the
axis; the edges `A W` and `W B` are never in planes through the axis for the same `W`; and `A`,
`V`, `V'`, `B` are not coplanar. -/
def GenericSlideStep (Q Q' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A V V' B : R3) (l : List R3),
    (Q i).IsRotated (A :: V :: B :: l) ∧ (Q' i).IsRotated (A :: V' :: B :: l) ∧
    (∀ i', i' ≠ i → Q' i' = Q i') ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      Embedded (Function.update Q i (A :: AffineMap.lineMap V V' τ :: B :: l))) ∧
    Q.AxisGeneric ∧ Q'.AxisGeneric ∧ cross2 V V' ≠ 0 ∧
    Config.eventResultant A V V' B ≠ 0 ∧ Config.vol A V V' B ≠ 0

/-- A generic slide of configurations of shape `k` is a generic slide of their polygonal
links. -/
theorem Config.GenericSlide.genericSlideStep {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i)
    {v w : (Σ i, Fin (k i)) → R3} (h : Config.GenericSlide (shapeNext k) v w) :
    GenericSlideStep (ofVertices k v) (ofVertices k w) :=
  h.exists_list_data hk

/-- No sawtooth step starts at a positive link. -/
theorem Positive.not_sawStep {P P' : PolyLink n} (hP : P.Positive) : ¬ P.SawStep P' := by
  rintro ⟨i, A, B, l, ts, D, hrot, hneg, -, -⟩
  exact absurd (hP (A, B) (mem_edges_of_isRotated hrot)) (not_lt.2 hneg.le)

/-- A positive link is its only resolution. -/
theorem Positive.eq_of_resolves {P R : PolyLink n} (hP : P.Positive) (h : P.Resolves R) :
    R = P := by
  rcases Relation.ReflTransGen.cases_head h.1 with h1 | ⟨c, h1, -⟩
  · exact h1.symm
  · exact absurd h1 hP.not_sawStep

/-- The class of a positive link consists of the links related to it. -/
theorem Positive.class_iff {E : PolyLink n → PolyLink n → Prop} {P R₀ : PolyLink n}
    (hP : P.Positive) : Class E P R₀ ↔ E P R₀ := by
  constructor
  · rintro ⟨R, hR, hE⟩
    rwa [hP.eq_of_resolves hR] at hE
  · intro hE
    exact ⟨P, ⟨Relation.ReflTransGen.refl, hP⟩, hE⟩

/-- A slide between positive configurations of shape `k` relates their polygonal links. -/
theorem MarkovRel.of_positiveSlide {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) {v w : (Σ i, Fin (k i)) → R3}
    (h : Config.PositiveSlide (shapeNext k) v w) : E (ofVertices k v) (ofVertices k w) := by
  obtain ⟨hslide, hv, hw⟩ := h
  have hv' : (ofVertices k v).Positive := Config.isPositive_shapeNext_iff.1 hv
  have hw' : (ofVertices k w).Positive := Config.isPositive_shapeNext_iff.1 hw
  obtain ⟨i, A, V, V', B, l, h1, h2, h3, h4⟩ := exists_slide_data hk hslide
  set X : PolyLink n := Function.update (ofVertices k v) i (A :: V' :: B :: l) with hX
  have hrot : X.Rot (ofVertices k w) := by
    intro i'
    by_cases hi' : i' = i
    · subst hi'
      rw [hX, Function.update_self]
      exact h2.symm
    · rw [hX, Function.update_of_ne hi', h3 i' hi']
  have hXemb : X.Embedded := by
    have h5 := h4 1 (right_mem_Icc.2 zero_le_one)
    rwa [AffineMap.lineMap_apply_one] at h5
  have hXpos : X.Positive := fun e he => hw' e (by rwa [← edges_eq_of_isRotated hrot])
  have hvemb : (ofVertices k v).Embedded := by
    have h5 := h4 0 (left_mem_Icc.2 zero_le_one)
    rw [AffineMap.lineMap_apply_zero] at h5
    refine h5.of_isRotated fun i' => ?_
    by_cases hi' : i' = i
    · subst hi'
      rw [Function.update_self]
      exact h1.symm
    · rw [Function.update_of_ne hi']
  exact hE.trans (hE.slide hvemb hv' hXpos ⟨i, A, V, V', B, l, h1, h4, rfl⟩)
    (hE.rot hXemb hXpos hrot)

/-- **The polygonal Markov theorem, from the slide lemma.**  Let `E` be a Markov relation such
that generic slides do not change the class of a link.  Then two embedded positive
configurations of shape `k` that are joined by a chain of slides, through arbitrary embedded
configurations, have `E`-related polygonal links. -/
theorem MarkovRel.of_slideChain {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    (hSL : ∀ Q Q' : PolyLink n, GenericSlideStep Q Q' → ∀ R₀, Class E Q R₀ → Class E Q' R₀)
    {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) {v v' : (Σ i, Fin (k i)) → R3}
    (h : Reidemeister.SlideChain (shapeNext k) v v')
    (hv : (ofVertices k v).Embedded) (hpos : (ofVertices k v).Positive)
    (hv' : (ofVertices k v').Embedded) (hpos' : (ofVertices k v').Positive) :
    E (ofVertices k v) (ofVertices k v') := by
  have h1 : ∀ a, shapeNext k a ≠ a := fun a ha =>
    (embedded_ofVertices_iff.1 hv).2.ne_next a (by rw [ha])
  have h2 : ∀ a, shapeNext k (shapeNext k a) ≠ a := by
    intro a ha
    have hemb := (embedded_ofVertices_iff.1 hv).2
    have hne : v a ≠ v (shapeNext k a) := fun h => h1 a (hemb.injective h).symm
    have hx : midpoint ℝ (v a) (v (shapeNext k a)) ∈ segment ℝ (v a) (v (shapeNext k a)) :=
      midpoint_mem_segment _ _
    have hx' : midpoint ℝ (v a) (v (shapeNext k a)) ∈
        segment ℝ (v (shapeNext k a)) (v (shapeNext k (shapeNext k a))) := by
      rw [ha, segment_symm]
      exact hx
    rcases (hemb.eq_of_mem_segment (shapeNext_injective k) (h1 a).symm hx hx').1 with h4 | h4
    · exact hne ((midpoint_eq_left_iff ℝ).1 h4)
    · exact hne ((midpoint_eq_right_iff ℝ).1 h4)
  obtain ⟨u, u', hc1, hc2, hc3⟩ := Config.exists_generic_chain (shapeNext_injective k) h1 h2 h
    (embedded_ofVertices_iff.1 hv).2 (embedded_ofVertices_iff.1 hv').2
    (Config.isPositive_shapeNext_iff.2 hpos) (Config.isPositive_shapeNext_iff.2 hpos')
  -- chains of slides between positive configurations
  have hposChain : ∀ {x y : (Σ i, Fin (k i)) → R3}, (ofVertices k x).Embedded →
      (ofVertices k x).Positive →
      Relation.ReflTransGen (Config.PositiveSlide (shapeNext k)) x y →
      E (ofVertices k x) (ofVertices k y) ∧ (ofVertices k y).Embedded ∧
        (ofVertices k y).Positive := by
    intro x y hx hxpos hxy
    induction hxy with
    | refl => exact ⟨hE.refl hx hxpos, hx, hxpos⟩
    | tail _ hstep ih =>
      refine ⟨hE.trans ih.1 (hE.of_positiveSlide hk hstep), ?_,
        Config.isPositive_shapeNext_iff.1 hstep.2.2⟩
      obtain ⟨a, p, rfl, hp⟩ := hstep.1
      have h5 := hp 1 (right_mem_Icc.2 zero_le_one)
      simp only [sub_self, zero_smul, one_smul, zero_add] at h5
      exact embedded_ofVertices_iff.2 ⟨hk, h5⟩
  obtain ⟨hE1, hu, hupos⟩ := hposChain hv hpos hc1
  -- the generic part
  have hgenChain : ∀ {x y : (Σ i, Fin (k i)) → R3},
      Relation.ReflTransGen (Config.GenericSlide (shapeNext k)) x y →
      ∀ R₀, Class E (ofVertices k x) R₀ → Class E (ofVertices k y) R₀ := by
    intro x y hxy
    induction hxy with
    | refl => exact fun R₀ h => h
    | tail _ hstep ih => exact fun R₀ h => hSL _ _ (hstep.genericSlideStep hk) R₀ (ih R₀ h)
  have hu'pos : (ofVertices k u').Positive := by
    rcases Relation.ReflTransGen.cases_head hc3 with h3 | ⟨c, h3, -⟩
    · rw [h3]
      exact hpos'
    · exact Config.isPositive_shapeNext_iff.1 h3.2.1
  have hu'emb : (ofVertices k u').Embedded := by
    rcases Relation.ReflTransGen.cases_head hc3 with h3 | ⟨c, ⟨⟨a, p, -, hp⟩, -, -⟩, -⟩
    · rw [h3]
      exact hv'
    · have h5 := hp 0 (left_mem_Icc.2 zero_le_one)
      simp only [sub_zero, one_smul, zero_smul, add_zero, Function.update_eq_self] at h5
      exact embedded_ofVertices_iff.2 ⟨hk, h5⟩
  have hE2 : E (ofVertices k u') (ofVertices k u) :=
    hu'pos.class_iff.1 (hgenChain hc2 _ (hupos.class_iff.2 (hE.refl hu hupos)))
  obtain ⟨hE3, -, -⟩ := hposChain hu'emb hu'pos hc3
  exact hE.trans hE1 (hE.trans (hE.symm hE2) hE3)

/-- **The polygonal Markov theorem for cyclically indexed configurations, from the slide
lemma**; see `PolyLink.MarkovRel.of_slideChain`. -/
theorem MarkovRel.of_slideChain_ofConfig {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    (hSL : ∀ Q Q' : PolyLink n, GenericSlideStep Q Q' → ∀ R₀, Class E Q R₀ → Class E Q' R₀)
    {m : ℕ} (hm : 3 ≤ m) {w w' : Fin n × ZMod m → R3}
    (h : Reidemeister.SlideChain (Reidemeister.cyclicNext (Fin n) m) w w')
    (hw : (ofConfig w).Embedded) (hpos : (ofConfig w).Positive)
    (hw' : (ofConfig w').Embedded) (hpos' : (ofConfig w').Positive) :
    E (ofConfig w) (ofConfig w') := by
  have : NeZero m := ⟨by omega⟩
  have hchain : ∀ {x y : Fin n × ZMod m → R3},
      Reidemeister.SlideChain (Reidemeister.cyclicNext (Fin n) m) x y →
      Reidemeister.SlideChain (shapeNext fun _ => m) (x ∘ configEquiv n m)
        (y ∘ configEquiv n m) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.tail (hstep.comp_equiv (configEquiv n m) (configEquiv_shapeNext n m))
  exact hE.of_slideChain hSL (fun _ => hm) (hchain h) hw hpos hw' hpos'

end Markov

end PolyLink
