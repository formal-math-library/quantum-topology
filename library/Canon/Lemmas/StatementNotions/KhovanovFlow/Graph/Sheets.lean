/-
Factors of the sheets of a flow category.
-/
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.KhovanovFlow.Dropped

/-!
# Factors of the sheets of a flow category

The sheets of the flow category of a diagram on the cube are the arrows of a category, in which an
arrow has exactly one factorisation through every vertex of the cube on its way. A sheet is
therefore determined by its factors along a chain of vertices.

## Main definitions

* `StatementNotions.FlowCategory.Sheet.IsFactor e γ`: the sheet `e` is a factor of the sheet `γ`.

## Main results

* `StatementNotions.FlowCategory.Sheet.exists_comp_eq`, `StatementNotions.FlowCategory.Sheet.comp_inj`:
  a sheet has exactly one factorisation through every vertex on its way.
* `StatementNotions.FlowCategory.Sheet.eq_of_isFactor`: a sheet is determined by its factors along a
  chain of vertices.
-/

universe u

open CategoryTheory Finset Burnside

namespace StatementNotions.FlowCategory.Sheet

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {a b w x x' y y' z : FlowCategory F}

/-- A sheet has a factorisation through every vertex on its way. -/
theorem exists_comp_eq (γ : x.Sheet y) {v : Cube n} (f : x.vertex ⟶ v) (g : v ⟶ y.vertex) :
    ∃ (z : FlowCategory F) (α : x.Sheet z) (β : z.Sheet y), z.vertex = v ∧ α.comp β = γ := by
  obtain ⟨⟨⟨t, s⟩, hts⟩, h⟩ := (F.mapComp f.toLoc g.toLoc).toEquiv.surjective γ.2.1
  have hs := (F.mapComp f.toLoc g.toLoc).source_comm ⟨(t, s), hts⟩
  have ht := (F.mapComp f.toLoc g.toLoc).target_comm ⟨(t, s), hts⟩
  rw [h] at hs ht
  exact ⟨⟨v, (F.map f.toLoc).target s⟩, ⟨f, s, hs.symm.trans γ.2.2.1, rfl⟩,
    ⟨g, t, hts.symm, ht.symm.trans γ.2.2.2⟩, rfl, mk_eq_mk h⟩

/-- The factorisation of a sheet through a vertex is unique. -/
theorem comp_inj (α : x.Sheet z) (β : z.Sheet y) (α' : x.Sheet w) (β' : w.Sheet y)
    (h : z.vertex = w.vertex) (e : α.comp β = α'.comp β') :
    (⟨z, α, β⟩ : Σ z : FlowCategory F, x.Sheet z × z.Sheet y) = ⟨w, α', β'⟩ := by
  obtain ⟨v, c⟩ := z
  obtain ⟨v', c'⟩ := w
  obtain rfl : v = v' := h
  obtain ⟨⟨⟨f⟩⟩, s, hs, hs'⟩ := α
  obtain ⟨⟨⟨g⟩⟩, t, ht, ht'⟩ := β
  obtain ⟨⟨⟨f'⟩⟩, s₁, hs₁, hs₁'⟩ := α'
  obtain ⟨⟨⟨g'⟩⟩, t₁, ht₁, ht₁'⟩ := β'
  have e₁ := (F.mapComp _ _).toEquiv.injective
    (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2))
  obtain rfl : t = t₁ := congrArg (fun p => p.1.1) e₁
  obtain rfl : s = s₁ := congrArg (fun p => p.1.2) e₁
  obtain rfl : c = c' := hs'.symm.trans hs₁'
  rfl

/-- A sheet between two objects of the same weight is an identity. -/
theorem eq_id (γ : x.Sheet y) (h : x.vertex.weight = y.vertex.weight) :
    (⟨y, γ⟩ : Σ y : FlowCategory F, x.Sheet y) = ⟨x, id x⟩ := by
  have h₁ := FlowCategory.card_dropped_add_weight γ.1
  have h₂ : dropped x.vertex y.vertex = ∅ := card_eq_zero.mp (by omega)
  have h₃ := (eq_id_or_weight_lt (show x ⟶ y from
    (γ, ⟨0, h₂ ▸ zero_mem_permutohedron_empty⟩))).resolve_right h.not_gt
  exact congrArg (fun f : Σ y : FlowCategory F, x ⟶ y => (⟨f.1, f.2.1⟩ : Σ y, x.Sheet y)) h₃

/-- The sheet `e` is a factor of the sheet `γ`. -/
def IsFactor (e : a.Sheet b) (γ : x.Sheet y) : Prop :=
  ∃ (α : x.Sheet a) (β : b.Sheet y), α.comp (e.comp β) = γ

/-- A factor of a composite that lies below the object in the middle is a factor of the second
sheet. -/
theorem isFactor_comp_iff_right (e : a.Sheet b) (γ : x.Sheet z) (δ : z.Sheet y)
    (h : z.vertex ⟶ a.vertex) : e.IsFactor (γ.comp δ) ↔ e.IsFactor δ := by
  refine ⟨fun ⟨α, β, e₁⟩ => ?_, fun ⟨α, β, e₁⟩ => ⟨γ.comp α, β, ?_⟩⟩
  · obtain ⟨w, α₁, α₂, hw, rfl⟩ := α.exists_comp_eq γ.1 h
    rw [comp_assoc] at e₁
    obtain rfl : w = z := congrArg Sigma.fst (comp_inj _ _ _ _ hw e₁)
    exact ⟨α₂, β, congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (comp_inj _ _ _ _ hw e₁)).2)⟩
  · rw [comp_assoc, e₁]

/-- A factor of a composite that lies above the object in the middle is a factor of the first
sheet. -/
theorem isFactor_comp_iff_left (e : a.Sheet b) (γ : x.Sheet z) (δ : z.Sheet y)
    (h : b.vertex ⟶ z.vertex) : e.IsFactor (γ.comp δ) ↔ e.IsFactor γ := by
  refine ⟨fun ⟨α, β, e₁⟩ => ?_, fun ⟨α, β, e₁⟩ => ⟨α, β.comp δ, ?_⟩⟩
  · obtain ⟨w, β₁, β₂, hw, rfl⟩ := β.exists_comp_eq h δ.1
    rw [← comp_assoc, ← comp_assoc] at e₁
    obtain rfl : w = z := congrArg Sigma.fst (comp_inj _ _ _ _ hw e₁)
    refine ⟨α, β₁, ?_⟩
    rw [← comp_assoc]
    exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj (comp_inj _ _ _ _ hw e₁)).2)
  · rw [← e₁, comp_assoc, comp_assoc]

/-- **A sheet is determined by its factors along a chain of vertices.**  The chain is given by an
order `r` of the coordinates that drop from `x` to `y`. -/
theorem eq_of_isFactor (γ : x.Sheet y) (γ' : x'.Sheet y')
    (hx : x.vertex.weight = x'.vertex.weight) (hy : y.vertex.weight = y'.vertex.weight)
    (hxy : y.vertex.weight < x.vertex.weight) {r : Fin n → ℕ}
    (hr : Set.BijOn r (dropped x.vertex y.vertex) (range (dropped x.vertex y.vertex).card))
    (h : ∀ ⦃a b : FlowCategory F⦄ (e : a.Sheet b), ∀ i < (dropped x.vertex y.vertex).card,
      dropped a.vertex y.vertex = {c ∈ dropped x.vertex y.vertex | r c < i + 1} →
      dropped b.vertex y.vertex = {c ∈ dropped x.vertex y.vertex | r c < i} →
        e.IsFactor γ → e.IsFactor γ') :
    (⟨x, y, γ⟩ : Σ x y : FlowCategory F, x.Sheet y) = ⟨x', y', γ'⟩ := by
  set S := dropped x.vertex y.vertex
  have hcard : S.card + y.vertex.weight = x.vertex.weight :=
    FlowCategory.card_dropped_add_weight γ.1
  have hsub : ∀ i, ({c ∈ S | r c < i} : Finset (Fin n)) ⊆ S := fun i => filter_subset _ _
  have hzero : ({c ∈ S | r c < 0} : Finset (Fin n)) = ∅ :=
    filter_eq_empty_iff.mpr fun _ _ => Nat.not_lt_zero _
  obtain rfl : y' = y := by
    obtain ⟨v, f, g, hv⟩ := KhovanovFlow.exists_dropped_eq γ.1 (hsub 1)
    obtain ⟨a, α, β, rfl, hγ⟩ := γ.exists_comp_eq f g
    obtain ⟨α', δ, -⟩ := h β 0 (by omega) hv ((dropped_self _).trans hzero.symm)
      ⟨α, id y, by rw [comp_id, hγ]⟩
    exact congrArg Sigma.fst (eq_id δ hy)
  have key : ∀ i ≤ S.card, ∀ (a : FlowCategory F) (α : x.Sheet a) (β : a.Sheet y'),
      dropped a.vertex y'.vertex = {c ∈ S | r c < i} → α.comp β = γ →
        ∃ α' : x'.Sheet a, α'.comp β = γ' := by
    intro i
    induction i with
    | zero =>
      intro _ a α β ha _
      have h₁ := FlowCategory.card_dropped_add_weight β.1
      rw [ha, hzero, card_empty, zero_add] at h₁
      have h₂ := eq_id β h₁.symm
      obtain rfl : y' = a := congrArg Sigma.fst h₂
      exact ⟨γ', by rw [eq_of_heq (Sigma.mk.inj h₂).2, comp_id]⟩
    | succ i ih =>
      intro hi a α β ha hγ
      obtain ⟨v, f, g, hv⟩ := KhovanovFlow.exists_dropped_eq β.1
        (ha ▸ monotone_filter_right S fun c _ hc => Nat.lt_succ_of_lt hc :
          ({c ∈ S | r c < i} : Finset (Fin n)) ⊆ _)
      obtain ⟨b, e, β, rfl, rfl⟩ := β.exists_comp_eq f g
      obtain ⟨α', β', h₁⟩ := h e i hi ha hv ⟨α, β, hγ⟩
      obtain ⟨α'', h₂⟩ := ih (Nat.le_of_succ_le hi) b (α.comp e) β hv (by rw [comp_assoc, hγ])
      rw [← comp_assoc, ← h₂] at h₁
      have h₃ : α'.comp e = α'' :=
        congrArg Prod.fst (eq_of_heq (Sigma.mk.inj (comp_inj _ _ _ _ rfl h₁)).2)
      exact ⟨α', by rw [← comp_assoc, h₃, h₂]⟩
  obtain ⟨α, h₁⟩ := key S.card le_rfl x (id x) γ
    (filter_true_of_mem fun c hc => mem_range.mp (hr.mapsTo hc)).symm (id_comp γ)
  have h₂ := eq_id α hx.symm
  obtain rfl : x = x' := congrArg Sigma.fst h₂
  rw [← h₁, eq_of_heq (Sigma.mk.inj h₂).2, id_comp]

end StatementNotions.FlowCategory.Sheet
