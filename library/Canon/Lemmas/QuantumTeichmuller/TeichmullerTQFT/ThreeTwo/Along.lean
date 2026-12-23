/-
3-2 moves along an edge.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Angles
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Edges

/-!
# 3-2 moves along an edge

A 3-2 move is made along an edge, which it removes.  This edge determines its result up to
isomorphism.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMoveAlong`

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.isThreeTwoMove_iff_exists_along`
* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMoveAlong.exists_edge`: the other edges
  are kept.
* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMoveAlong.exists_isIsomorphism`: the
  result is unique.
-/

open Set TuraevViro
open scoped Real

noncomputable section

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X Y Y₁ Y₂ : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}
  {B₁ : X.BoundaryFace ≃ Y₁.BoundaryFace} {B₂ : X.BoundaryFace ≃ Y₂.BoundaryFace}

/-- The leveled shaped triangulation `(β, ℓ')` is obtained from `(α, ℓ)` by a **3-2 move along the
edge** `e`: a 3-2 move that removes `e`. -/
def OrderedTriangulation.Shape.IsThreeTwoMoveAlong (α : X.Shape) (e : X.Edge) (β : Y.Shape)
    (ℓ ℓ' : ℝ) (B : X.BoundaryFace ≃ Y.BoundaryFace) : Prop :=
  ∃ (D : ThreeTwoData X Y B) (σ : ℤˣ), D.pivot = e ∧
    (∀ r, X.sign (D.u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ)) ∧
    (∀ r, Y.sign (D.v (.inl r)) = σ * (-1) ^ (r.1 : ℕ)) ∧
    (∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o))) ∧
    ∑ r, fiveAngle r.1 D.p D.q (α.angle (D.u (.inl r))) = 2 * π ∧
    (∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
      ∑ r, fiveAngle r.1 i j (α.angle (D.u (.inl r))) =
        ∑ r, fiveAngle r.1 i j (β.angle (D.v (.inl r)))) ∧
    ℓ' = ℓ - (6 * π)⁻¹ * ∑ r,
      fiveAngle r.1 D.p D.q (X.cyclicDiff (D.u (.inl r)) (α.angle (D.u (.inl r))))

/-- Every 3-2 move is one along an edge. -/
theorem OrderedTriangulation.Shape.isThreeTwoMove_iff_exists_along {α : X.Shape} {β : Y.Shape}
    {ℓ ℓ' : ℝ} : α.IsThreeTwoMove β ℓ ℓ' B ↔ ∃ e, α.IsThreeTwoMoveAlong e β ℓ ℓ' B := by
  constructor
  · intro h
    obtain ⟨D, σ, h⟩ := h.exists_data
    exact ⟨D.pivot, D, σ, rfl, h⟩
  · rintro ⟨e, D, σ, -, h1, h2, h3, h4, h5, h6⟩
    exact ⟨D.Rest, D.p, D.q, σ, D.u, D.v, D.pq_lt, h1, h2, fun o => ⟨D.sign_rest o, h3 o⟩,
      D.glue_three, D.glue_two, D.corr_partner, D.corr_boundary, h4, h5, h6⟩

/-- The edge along which a 3-2 move is made is internal and balanced.  The other edges correspond,
with their weights, to the edges after the move. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMoveAlong.exists_edge {α : X.Shape} {e : X.Edge}
    {β : Y.Shape} {ℓ ℓ' : ℝ} (h : α.IsThreeTwoMoveAlong e β ℓ ℓ' B) :
    X.IsInternalEdge e ∧ α.weight e = 2 * π ∧ ∃ f : Y.Edge → X.Edge, Function.Injective f ∧
      range f = {e}ᶜ ∧ ∀ d, α.weight (f d) = β.weight d := by
  obtain ⟨D, σ, rfl, -, -, hang, h2π, hedge, -⟩ := h
  exact ⟨D.isInternalEdge_pivot, (D.weight_pivot α).trans h2π, D.edgeThree,
    D.edgeThree_injective, D.range_edgeThree, D.weight_edgeThree hang hedge⟩

namespace ThreeTwoData

/-- The place of the edge `pq` in a tetrahedron determines the places of its end points. -/
theorem succAbove_eq_iff : ∀ p q r : Fin 5, p < q → ∀ s : TetEdge,
    s.1.image r.succAbove = {p, q} → ∀ k : Fin 4,
      (r.succAbove k = p ↔ k ∈ s.1 ∧ ∃ l ∈ s.1, k < l) ∧
        (r.succAbove k = q ↔ k ∈ s.1 ∧ ∃ l ∈ s.1, l < k) := by
  decide +kernel

variable (D₁ : ThreeTwoData X Y₁ B₁) (D₂ : ThreeTwoData X Y₂ B₂)

variable {D₁ D₂} in
/-- The tetrahedra around the removed edge are the same. -/
theorem exists_same_tetrahedron (h : D₁.pivot = D₂.pivot) (r : {r : Fin 5 // r ≠ D₁.p ∧ r ≠ D₁.q}) :
    ∃ (r' : {r : Fin 5 // r ≠ D₂.p ∧ r ≠ D₂.q}) (s : TetEdge), D₂.u (.inl r') = D₁.u (.inl r) ∧
      s.1.image r.1.succAbove = {D₁.p, D₁.q} ∧ s.1.image r'.1.succAbove = {D₂.p, D₂.q} := by
  have key : ∀ p q r : Fin 5, p < q → (r ≠ p ∧ r ≠ q) →
      ∃ s : TetEdge, s.1.image r.succAbove = {p, q} := by
    decide +kernel
  obtain ⟨s, hs⟩ := key _ _ _ D₁.pq_lt r.2
  have h1 : X.edge (D₁.u (.inl r)) s = D₂.pivot := by
    rw [← h]
    exact D₁.edge_eq_pivot_iff.2 ((D₁.labelThree_inl r s).trans (congrArg _ hs))
  obtain ⟨r' | o, hr'⟩ := D₂.u.surjective (D₁.u (.inl r))
  · refine ⟨r', s, hr', hs, ?_⟩
    rw [← hr'] at h1
    simpa using (D₂.edge_eq_pivot_iff (x := (_, s))).1 h1
  · rw [← hr'] at h1
    have h2 := (D₂.edge_eq_pivot_iff (x := (_, s))).1 h1
    simp at h2

/-- **The removed edge determines the five points**: the tetrahedra around it have the same labels
in all moves that remove it. -/
theorem eq_of_pivot_eq (h : D₁.pivot = D₂.pivot) : D₁.p = D₂.p ∧ D₁.q = D₂.q ∧
    ∀ r h₁ h₂, D₂.u (.inl ⟨r, h₂⟩) = D₁.u (.inl ⟨r, h₁⟩) := by
  choose ψ s hψ hs hs' using exists_same_tetrahedron h
  let φ (i : Fin 5) : Fin 5 :=
    if hp : i = D₁.p then D₂.p else if hq : i = D₁.q then D₂.q else ψ ⟨i, hp, hq⟩
  have hφ (r : {r : Fin 5 // r ≠ D₁.p ∧ r ≠ D₁.q}) : φ r.1 = ψ r := by
    simp only [φ, r.2.1, r.2.2, dif_neg, not_false_eq_true]
  have hφ' (r k) : φ (r.1.succAbove k) = (ψ r).1.succAbove k := by
    have h1 := succAbove_eq_iff _ _ _ D₁.pq_lt (s r) (hs r) k
    have h2 := succAbove_eq_iff _ _ _ D₂.pq_lt (s r) (hs' r) k
    by_cases hp : r.1.succAbove k = D₁.p
    · rw [h2.1.2 (h1.1.1 hp), hp]
      exact dif_pos rfl
    by_cases hq : r.1.succAbove k = D₁.q
    · rw [h2.2.2 (h1.2.1 hq), hq]
      exact (dif_neg D₁.pq_lt.ne').trans (dif_pos rfl)
    have hp' : (ψ r).1.succAbove k ≠ D₂.p := fun e => hp (h1.1.2 (h2.1.1 e))
    have hq' : (ψ r).1.succAbove k ≠ D₂.q := fun e => hq (h1.2.2 (h2.2.1 e))
    have h3 := D₁.glue_three r ⟨_, hp, hq⟩ k _ rfl (succAbove_sidePos (Fin.succAbove_ne _ _))
    have h4 := D₂.glue_three (ψ r) ⟨_, hp', hq'⟩ k _ rfl (succAbove_sidePos (Fin.succAbove_ne _ _))
    rw [hψ, h3] at h4
    have h5 := congrArg Prod.fst h4
    simp only at h5
    rw [← hψ, D₂.u.injective.eq_iff, Sum.inl.injEq] at h5
    rw [hφ ⟨_, hp, hq⟩, h5]
  have hmono : StrictMono φ := by
    intro i j hij
    have key : ∀ p q i j : Fin 5, ∃ r, (r ≠ p ∧ r ≠ q) ∧ i ≠ r ∧ j ≠ r := by decide
    obtain ⟨r, hr, hir, hjr⟩ := key D₁.p D₁.q i j
    obtain ⟨k, rfl⟩ := (Fin.eq_self_or_eq_succAbove r i).resolve_left hir
    obtain ⟨l, rfl⟩ := (Fin.eq_self_or_eq_succAbove r j).resolve_left hjr
    rw [hφ' ⟨r, hr⟩, hφ' ⟨r, hr⟩]
    exact Fin.strictMono_succAbove _ ((Fin.strictMono_succAbove r).lt_iff_lt.1 hij)
  have hid : φ = id := (hmono.range_inj strictMono_id).1 (by
    rw [(Finite.injective_iff_surjective.1 hmono.injective).range_eq, range_id])
  have hp : D₁.p = D₂.p := (congrFun hid D₁.p).symm.trans (dif_pos rfl)
  have hq : D₁.q = D₂.q :=
    (congrFun hid D₁.q).symm.trans ((dif_neg D₁.pq_lt.ne').trans (dif_pos rfl))
  refine ⟨hp, hq, fun r h₁ h₂ => ?_⟩
  rw [← hψ]
  congr 2
  exact Subtype.ext ((congrFun hid r).symm.trans (hφ ⟨r, h₁⟩))

/-- The angles of one of the two tetrahedra are sums at edges to the point that it omits not. -/
theorem exists_sum_fiveAngle_eq (D : ThreeTwoData X Y B) (c : {r : Fin 5 // r = D.p ∨ r = D.q})
    (k : Fin 3) : ∃ i j : Fin 5, i ≠ j ∧ ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} ∧
      ∀ w : {r : Fin 5 // r = D.p ∨ r = D.q} → Fin 3 → ℝ, ∑ a, fiveAngle a.1 i j (w a) = w c k := by
  have key : ∀ c d : Fin 5, c ≠ d → ∀ k : Fin 3, ∃ r, r ≠ c ∧ d ≠ r ∧
      oppositeIndex c d r = some k := by decide +kernel
  obtain ⟨d, hd, hcd, hpq⟩ : ∃ d, c.1 ≠ d ∧ (∀ a : {r : Fin 5 // r = D.p ∨ r = D.q}, a ≠ c →
      a.1 = d) ∧ ({D.p, D.q} : Finset (Fin 5)) = {c.1, d} := by
    have hne := D.pq_lt.ne
    rcases c with ⟨_, rfl | rfl⟩
    · exact ⟨D.q, hne, fun a ha => a.2.resolve_left fun h => ha (Subtype.ext h), rfl⟩
    · exact ⟨D.p, hne.symm, fun a ha => a.2.resolve_right fun h => ha (Subtype.ext h),
        Finset.pair_comm _ _⟩
  obtain ⟨r, hrc, hrd, hr⟩ := key _ _ hd k
  refine ⟨d, r, hrd, fun h => ?_, fun w => ?_⟩
  · have h1 : r ∈ ({c.1, d} : Finset (Fin 5)) := by
      rw [← hpq, ← h]
      simp
    simp [hrc, hrd.symm] at h1
  · rw [Fintype.sum_eq_single c fun a ha => by rw [hcd a ha, fiveAngle_omitted],
      fiveAngle_eq_oppositeIndex _ _ _ hrd, hr]
    rfl

end ThreeTwoData

/-- **The result of a 3-2 move along an edge is unique** up to isomorphism. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMoveAlong.exists_isIsomorphism {α : X.Shape}
    {e : X.Edge} {β₁ : Y₁.Shape} {β₂ : Y₂.Shape} {ℓ ℓ₁ ℓ₂ : ℝ}
    (h₁ : α.IsThreeTwoMoveAlong e β₁ ℓ ℓ₁ B₁) (h₂ : α.IsThreeTwoMoveAlong e β₂ ℓ ℓ₂ B₂) :
    ℓ₁ = ℓ₂ ∧ ∃ E, β₁.IsIsomorphism β₂ E (B₁.symm.trans B₂) := by
  obtain ⟨D₁, σ₁, hD₁, hX₁, hY₁, hr₁, -, hs₁, rfl⟩ := h₁
  obtain ⟨D₂, σ₂, hD₂, hX₂, hY₂, hr₂, -, hs₂, rfl⟩ := h₂
  obtain ⟨hp, hq, hu⟩ := D₁.eq_of_pivot_eq D₂ (hD₁.trans hD₂.symm)
  let c₃ : {r : Fin 5 // r ≠ D₁.p ∧ r ≠ D₁.q} ≃ {r : Fin 5 // r ≠ D₂.p ∧ r ≠ D₂.q} :=
    Equiv.subtypeEquivRight fun r => by rw [hp, hq]
  let c₂ : {r : Fin 5 // r = D₁.p ∨ r = D₁.q} ≃ {r : Fin 5 // r = D₂.p ∨ r = D₂.q} :=
    Equiv.subtypeEquivRight fun r => by rw [hp, hq]
  have hc₃ (r) : D₂.u (.inl (c₃ r)) = D₁.u (.inl r) := hu r.1 r.2 _
  have hsum (g : Fin 5 → X.Tet → ℝ) :
      ∑ r, g r.1 (D₂.u (.inl r)) = ∑ r, g r.1 (D₁.u (.inl r)) := by
    rw [← c₃.sum_comp]
    simp only [hc₃]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hsum fun r t => fiveAngle r D₂.p D₂.q (X.cyclicDiff t (α.angle t)), ← hp, ← hq]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : D₁.Rest ≃ D₂.Rest, ∀ o, D₂.u (.inr (ρ o)) = D₁.u (.inr o) := by
    have h1 (o : D₁.Rest) : ∃ o', D₂.u (.inr o') = D₁.u (.inr o) := by
      obtain ⟨r | o', h⟩ := D₂.u.surjective (D₁.u (.inr o))
      · rw [← c₃.apply_symm_apply r, hc₃] at h
        simp at h
      · exact ⟨o', h⟩
    have h2 (o : D₂.Rest) : ∃ o', D₁.u (.inr o') = D₂.u (.inr o) := by
      obtain ⟨r | o', h⟩ := D₁.u.surjective (D₂.u (.inr o))
      · rw [← hc₃] at h
        simp at h
      · exact ⟨o', h⟩
    choose f hf using h1
    choose g hg using h2
    exact ⟨⟨f, g, fun o => by simpa [hf] using hg (f o), fun o => by simpa [hg] using hf (g o)⟩, hf⟩
  let E : Y₁.Tet ≃ Y₂.Tet := D₁.v.symm.trans ((Equiv.sumCongr c₂ ρ).trans D₂.v)
  have hE (c) : E (D₁.v (.inl c)) = D₂.v (.inl (c₂ c)) := by simp [E]
  have hE' (o) : E (D₁.v (.inr o)) = D₂.v (.inr (ρ o)) := by simp [E]
  -- corresponding sides
  have hcorr (x s) (h : D₁.Corr x s) : D₂.Corr x (E s.1, s.2) := by
    rw [D₁.corr_iff] at h
    rw [D₂.corr_iff]
    rcases h with ⟨r, c, k, l, hk, hl, rfl, rfl⟩ | ⟨o, i, rfl, rfl⟩
    · exact Or.inl ⟨c₃ r, c₂ c, k, l, hk, hl, by rw [hc₃], by rw [hE]⟩
    · exact Or.inr ⟨ρ o, i, by rw [hρ], by rw [hE']⟩
  have hσ : σ₁ = σ₂ := by
    have h1 := hX₂ (c₃ ⟨D₁.a, D₁.mem_a⟩)
    rw [hc₃, hX₁] at h1
    have key : ∀ a b s : ℤˣ, -a * s = -b * s → a = b := by decide
    exact key _ _ _ h1
  refine ⟨E, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨c | o, rfl⟩ := D₁.v.surjective t
    · rw [hE, hY₁, hY₂, hσ]
      refine ⟨rfl, funext fun k => ?_⟩
      obtain ⟨i, j, hij, hpq, h⟩ := D₁.exists_sum_fiveAngle_eq c k
      rw [← h fun a => β₁.angle (D₁.v (.inl a)), ← hs₁ i j hij hpq,
        ← hsum fun r t => fiveAngle r i j (α.angle t), hs₂ i j hij (by rwa [← hp, ← hq]),
        ← c₂.sum_comp]
      exact (h fun a => β₂.angle (D₂.v (.inl (c₂ a)))).symm
    · rw [hE', D₁.sign_rest, D₂.sign_rest, hr₁, hr₂, hρ]
      exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx⟩ | ⟨c, c', k, l, hk, hl, rfl⟩ : (∃ x, D₁.Corr x s) ∨
        ∃ (c c' : {r : Fin 5 // r = D₁.p ∨ r = D₁.q}) (k l : Fin 4), c.1.succAbove k = c'.1 ∧
          c'.1.succAbove l = c.1 ∧ s = (D₁.v (.inl c), k) := by
      obtain ⟨t, k⟩ := s
      obtain ⟨c | o, rfl⟩ := D₁.v.surjective t
      · have hl := succAbove_sidePos (Fin.succAbove_ne c.1 k)
        by_cases h : c.1.succAbove k = D₁.p ∨ c.1.succAbove k = D₁.q
        · exact Or.inr ⟨c, ⟨_, h⟩, k, _, rfl, hl, rfl⟩
        · exact Or.inl ⟨_, (D₁.corr_iff _ _).2 (Or.inl ⟨⟨_, not_or.1 h⟩, c, _, k, hl, rfl, rfl,
            rfl⟩)⟩
      · exact Or.inl ⟨_, (D₁.corr_iff _ _).2 (Or.inr ⟨o, k, rfl, rfl⟩)⟩
    · have hx' := hcorr x s hx
      by_cases h : X.partner x = x
      · rw [(D₁.corr_partner x s hx).1 h, (D₂.corr_partner x _ hx').1 h]
      · exact (D₂.corr_unique ((D₂.corr_partner x _ hx').2 h).2
          (hcorr _ _ ((D₁.corr_partner x s hx).2 h).2)).1 rfl
    · rw [D₁.glue_two c c' k l hk hl, hE, hE]
      exact D₂.glue_two (c₂ c) (c₂ c') k l hk hl
  · obtain ⟨x, rfl⟩ := B₁.surjective s
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (D₂.corr_unique (D₂.corr_boundary x) (hcorr _ _ (D₁.corr_boundary x))).1 rfl

end QuantumTeichmuller

end
