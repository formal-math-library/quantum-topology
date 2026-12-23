/-
The manifold of an abstract open book has a flow that turns the pages.
-/
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.StatementNotions.ContactElement.AbstractBook

/-!
# Turning the pages of an abstract open book

The translations of the second coordinate of `S × ℝ` descend to the manifold of an abstract open
book `(S, h)`.  They turn the pages and fix the binding.

## Main results

* `StatementNotions.AbstractOpenBook.exists_extension`: the quotient map extends to `S × ℝ`.
* `StatementNotions.AbstractOpenBook.exists_turn`: the flow.
* `StatementNotions.AbstractOpenBook.exists_isPageTurn`: the flow turns the pages of an open book that
  comes from `(S, h)`.
-/

open Set Function Topology MappingTorusB
open scoped Manifold unitInterval

noncomputable section

namespace StatementNotions.AbstractOpenBook

variable (B : AbstractOpenBook) {M : Type*} [TopologicalSpace M] {q : B.Page × I → M}

/-- **The quotient map extends to the product with the line.** -/
theorem exists_extension (hq : IsQuotientMap q)
    (hB : ∀ y y', Relation.EqvGen B.Glues y y' → q y = q y') :
    ∃ Q : B.Page × ℝ → M, IsQuotientMap Q ∧ (∀ x (t : I), Q (x, t) = q (x, t)) ∧
      (∀ x t, Q (x, t + 1) = Q (B.monodromy x, t)) ∧
      ∀ x ∈ (𝓡∂ 2).boundary B.Page, ∀ t t', Q (x, t) = Q (x, t') := by
  set φ := B.monodromy.toHomeomorph.symm
  have hp := isPresentation_mk φ
  have hc := hp.isQuotientMap_restrict_Icc
  have hfac : FactorsThrough q fun a : B.Page × I => MappingTorusB.mk φ (a.1, (a.2 : ℝ)) := by
    intro a b h
    obtain ⟨x, t⟩ := a
    obtain ⟨y, s⟩ := b
    rcases (hp.apply_eq_iff_of_mem_Icc t.2 s.2).1 h with ⟨rfl, h2⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · rw [Subtype.ext h2]
    · rw [show t = 0 from Subtype.ext h1, show s = 1 from Subtype.ext h2]
      have := hB _ _ (.rel _ _ (.monodromy (φ x)))
      rwa [show B.monodromy (φ x) = x from B.monodromy.toHomeomorph.apply_symm_apply x,
        eq_comm] at this
    · rw [show t = 1 from Subtype.ext h1, show s = 0 from Subtype.ext h2]
      have := hB _ _ (.rel _ _ (.monodromy (φ y)))
      rwa [show B.monodromy (φ y) = y from B.monodromy.toHomeomorph.apply_symm_apply y] at this
  let g : C(MappingTorusB φ, M) := hc.lift (f := ⟨_, hc.continuous⟩) ⟨q, hq.continuous⟩ hfac
  have hg : ∀ x (t : I), g (MappingTorusB.mk φ (x, t)) = q (x, t) := fun x t =>
    congrArg (fun F : C(B.Page × I, M) => F (x, t))
      (hc.lift_comp (f := ⟨_, hc.continuous⟩) ⟨q, hq.continuous⟩ hfac)
  have hgq : IsQuotientMap g := IsQuotientMap.of_comp hc.continuous g.continuous
    (by rwa [show (g ∘ fun a : B.Page × I => MappingTorusB.mk φ (a.1, (a.2 : ℝ))) = q from
      funext fun a => hg a.1 a.2])
  have h1 : ∀ x t,
      g (MappingTorusB.mk φ (x, t + 1)) = g (MappingTorusB.mk φ (B.monodromy x, t)) := by
    intro x t
    rw [← hp.apply_apply_add_one (B.monodromy x) t,
      show φ (B.monodromy x) = x from B.monodromy.toHomeomorph.symm_apply_apply x]
  refine ⟨g ∘ MappingTorusB.mk φ, hgq.comp hp.isQuotientMap, hg, h1, fun x hx => ?_⟩
  have h2 : Periodic (fun t => g (MappingTorusB.mk φ (x, t))) 1 := fun t =>
    (h1 x t).trans (by rw [B.monodromy_apply x hx])
  have h3 : ∀ t, g (MappingTorusB.mk φ (x, t)) = q (x, 0) := fun t => by
    have h4 := h2.sub_int_mul_eq ⌊t⌋ (x := t)
    simp only [mul_one, Int.self_sub_floor] at h4
    rw [← h4]
    exact (hg x ⟨_, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans
      (hB _ _ (.rel _ _ (.boundary x hx _ _)))
  exact fun t t' => (h3 t).trans (h3 t').symm

variable {B} in
/-- A property of the points of `S × ℝ` that does not change when `(x, t + 1)` is replaced by
`(h x, t)` has to be shown on `S × [0, 1]` only. -/
theorem forall_of_unitInterval {P : B.Page → ℝ → Prop} (h0 : ∀ x (r : I), P x r)
    (h1 : ∀ x t, P x (t + 1) ↔ P (B.monodromy x) t) (x : B.Page) (t : ℝ) : P x t := by
  have h2 : ∀ (n : ℤ) x (r : I), P x (r + n) := fun n => by
    induction n using Int.induction_on with
    | zero => exact fun x r => by simpa using h0 x r
    | succ n ih =>
      intro x r
      have h3 := (h1 _ _).2 (ih (B.monodromy x) r)
      rwa [add_assoc, ← Int.cast_one, ← Int.cast_add] at h3
    | pred n ih =>
      intro x r
      obtain ⟨y, rfl⟩ : ∃ y, B.monodromy y = x := B.monodromy.surjective x
      refine (h1 _ _).1 ?_
      rw [Int.cast_sub, Int.cast_one, add_assoc, sub_add_cancel]
      exact ih y r
  simpa only [Int.fract_add_floor] using
    h2 ⌊t⌋ x ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

variable [T2Space M]

/-- **The flow that turns the pages.**  The translations of the second coordinate descend to the
manifold of the book. -/
theorem exists_turn {Q : B.Page × ℝ → M} (hQ : IsQuotientMap Q) (hq : IsQuotientMap q)
    (hB : ∀ y y', q y = q y' ↔ Relation.EqvGen B.Glues y y')
    (hQq : ∀ x (t : I), Q (x, t) = q (x, t)) (h1 : ∀ x t, Q (x, t + 1) = Q (B.monodromy x, t))
    (h2 : ∀ x ∈ (𝓡∂ 2).boundary B.Page, ∀ t t', Q (x, t) = Q (x, t')) :
    ∃ H : ℝ → M ≃ₜ M, Continuous (fun p : ℝ × M => H p.1 p.2) ∧
      ∀ t x s, H t (Q (x, s)) = Q (x, s + t) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ → M → M, ∀ t x (r : I), T t (q (x, r)) = Q (x, r + t) := by
    refine ⟨fun t m => Q ((surjInv hq.surjective m).1, (surjInv hq.surjective m).2 + t),
      fun t x r => ?_⟩
    have h3 : ∀ y y' : B.Page × I, Relation.EqvGen B.Glues y y' →
        Q (y.1, y.2 + t) = Q (y'.1, y'.2 + t) := fun y y' h => by
      induction h with
      | rel _ _ h =>
        cases h with
        | monodromy x => simpa [add_comm] using h1 x t
        | boundary x hx => exact h2 x hx _ _
      | refl => rfl
      | symm _ _ _ h => exact h.symm
      | trans _ _ _ _ _ h h' => exact h.trans h'
    exact h3 _ (x, r) ((hB _ _).1 (surjInv_eq hq.surjective (q (x, r))))
  have hTQ : ∀ t x s, T t (Q (x, s)) = Q (x, s + t) := fun t =>
    forall_of_unitInterval (fun x r => by rw [hQq, hT]) fun x s => by
      rw [h1, add_right_comm, h1]
  have hT0 : ∀ t m, T (-t) (T t m) = m := fun t m => by
    obtain ⟨⟨x, s⟩, rfl⟩ := hQ.surjective m
    rw [hTQ, hTQ, add_neg_cancel_right]
  have hTc : Continuous fun p : ℝ × M => T p.1 p.2 := by
    have hm : IsQuotientMap (Prod.map (id : ℝ → ℝ) q) :=
      ((Homeomorph.refl ℝ).isProperMap.prodMap hq.continuous.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap hq.continuous) (surjective_id.prodMap hq.surjective)
    rw [hm.continuous_iff]
    have : (fun p : ℝ × M => T p.1 p.2) ∘ Prod.map (id : ℝ → ℝ) q =
        fun p : ℝ × (B.Page × I) => Q (p.2.1, p.2.2 + p.1) := funext fun p => hT p.1 p.2.1 p.2.2
    rw [this]
    exact hQ.continuous.comp (by fun_prop)
  exact ⟨fun t => ⟨⟨T t, T (-t), hT0 t, fun m => by simpa using hT0 (-t) m⟩,
    hTc.comp (by fun_prop : Continuous fun m : M => (t, m)),
    hTc.comp (by fun_prop : Continuous fun m : M => (-t, m))⟩, hTc, hTQ⟩

/-- The monodromy keeps the boundary. -/
theorem monodromy_mem_boundary_iff {x : B.Page} :
    B.monodromy x ∈ (𝓡∂ 2).boundary B.Page ↔ x ∈ (𝓡∂ 2).boundary B.Page := by
  refine ⟨fun h => ?_, fun h => by rwa [B.monodromy_apply x h]⟩
  rwa [← B.monodromy.injective (B.monodromy_apply _ h)]

/-- **An abstract open book has a page turn.**  Half a turn carries the page at `0` to the page at
`1/2`, and this one to the page at `1`. -/
theorem exists_isPageTurn [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} (hq : IsQuotientMap q)
    (hB : ∀ y y', q y = q y' ↔ Relation.EqvGen B.Glues y y')
    (hL : ∀ x t, q (x, t) ∈ ⋃ i, range (L i) ↔ x ∈ (𝓡∂ 2).boundary B.Page)
    (hρ : ∀ x ∈ (𝓡∂ 2).interior B.Page, ∀ t : I, ρ (q (x, t)) = Circle.exp (2 * Real.pi * t)) :
    ∃ H : ℝ → M ≃ₜ M, HeegaardFloer.IsContactDiagram.IsPageTurn L ρ H ∧
      ∀ x (s t : I), (t : ℝ) = s + 1 / 2 → H Real.pi (q (x, s)) = q (x, t) := by
  obtain ⟨Q, hQ, hQq, h1, h2⟩ := B.exists_extension hq fun y y' => (hB y y').2
  obtain ⟨H, hHc, hH⟩ := B.exists_turn hQ hq hB hQq h1 h2
  have hp := Real.pi_pos
  have hQρ : ∀ x t, x ∈ (𝓡∂ 2).interior B.Page → ρ (Q (x, t)) = Circle.exp (2 * Real.pi * t) :=
    forall_of_unitInterval (fun x r hx => by rw [hQq, hρ x hx]) fun x t => by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_compl_iff,
        B.monodromy_mem_boundary_iff, h1, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi,
        mul_one]
  have hQL : ∀ x t, Q (x, t) ∈ ⋃ i, range (L i) ↔ x ∈ (𝓡∂ 2).boundary B.Page :=
    forall_of_unitInterval (fun x r => by rw [hQq, hL]) fun x t => by
      rw [h1, B.monodromy_mem_boundary_iff]
  refine ⟨fun t => H (t / (2 * Real.pi)), ⟨?_, fun m => ?_, fun t m hm => ?_, fun t m hm => ?_⟩,
    fun x s t hst => ?_⟩
  · exact hHc.comp (by fun_prop : Continuous fun p : ℝ × M => (p.1 / (2 * Real.pi), p.2))
  · obtain ⟨⟨x, s⟩, rfl⟩ := hQ.surjective m
    exact (hH _ x s).trans (by rw [zero_div, add_zero])
  · obtain ⟨⟨x, s⟩, rfl⟩ := hQ.surjective m
    rw [hH]
    exact h2 x ((hQL x s).1 hm) _ _
  · obtain ⟨⟨x, s⟩, rfl⟩ := hQ.surjective m
    have hx : x ∈ (𝓡∂ 2).interior B.Page := by
      rw [← ModelWithCorners.compl_boundary]
      exact fun h => hm ((hQL x s).2 h)
    rw [hH, hQρ x _ hx, hQρ x _ hx, mul_add, mul_div_cancel₀ _ (by positivity), Circle.exp_add,
      Circle.coe_mul, mul_comm]
  · rw [← hQq, hH, ← hQq, hst]
    congr 3
    field_simp

end StatementNotions.AbstractOpenBook
