import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.Move

/-!
# Connected sums: change of representatives and order

A connected sum may be changed by isotopies of the summands and of the sum, and a half turn of
space exchanges the two summands.
-/

noncomputable section

open Set

namespace Canon

open CapMoves (halfTurn halfTurn_apply)

/-- A connected sum is unchanged by isotopies of the three links. -/
theorem Link.IsConnectedSum.congr {L₁ L₂ L M₁ M₂ M : Link} (H : Link.IsConnectedSum L₁ L₂ L)
    (h₁ : L₁.IsIsotopic M₁) (h₂ : L₂.IsIsotopic M₂) (h : L.IsIsotopic M) :
    Link.IsConnectedSum M₁ M₂ M := by
  obtain ⟨A, B, C, hA, hB, hC, hs⟩ := H
  exact ⟨A, B, C, h₁.symm.trans hA, h₂.symm.trans hB, h.symm.trans hC, hs⟩

/-- A linear map agreeing with the half turn. -/
lemma CapMoves.halfTurn_linear : ∃ f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
    ⇑f = halfTurn.toFun 1 := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := halfTurn.toFun 1, map_add' := ?_, map_smul' := ?_ }, rfl⟩
  · intro p q; ext i; fin_cases i <;> simp [halfTurn_apply] <;> ring
  · intro c p; ext i; fin_cases i <;> simp [halfTurn_apply]

/-- The half turn exchanges the planar closures on the two sides. -/
lemma Link.IsPlanarClosure.move_halfTurn {σ : ℝ} {L₁ L : Link} (h : Link.IsPlanarClosure σ L₁ L) :
    Link.IsPlanarClosure (-σ) (L₁.move halfTurn) (L.move halfTurn) := by
  obtain ⟨hr, hd, hz, hm⟩ := h
  have hside : ∀ p : EuclideanSpace ℝ (Fin 3),
      0 < -σ * (halfTurn.toFun 1 p) 0 ↔ 0 < σ * p 0 := fun p => by simp [halfTurn_apply]
  have himg : ∀ J : Link, (J.move halfTurn).image = halfTurn.toFun 1 '' J.image := fun J => by
    simp only [Link.image, image_iUnion, ← range_comp]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [himg, himg]
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨⟨p, ((Set.ext_iff.1 hr p).1 ⟨hp, (hside p).1 hq⟩).1, rfl⟩, hq⟩
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨⟨p, ((Set.ext_iff.1 hr p).2 ⟨hp, (hside p).1 hq⟩).1, rfl⟩, hq⟩
  · intro i j s t hst hq
    obtain ⟨c, hc, he⟩ := hd i j s t (halfTurn.injective_at 1 hst) ((hside _).1 hq)
    obtain ⟨f, hf⟩ := CapMoves.halfTurn_linear
    refine ⟨c, hc, ?_⟩
    have hK : ∀ (J : Link) (k : Fin J.numComponents) (u : ℝ),
        deriv ((J.move halfTurn).curve k) u = f (deriv (J.curve k) u) := fun J k u => by
      have hJ : HasDerivAt (J.curve k) (deriv (J.curve k) u) u :=
        ((J.smooth k).differentiable (by simp) u).hasDerivAt
      rw [show (J.move halfTurn).curve k = fun v => f (J.curve k v) from funext fun v => by
        rw [hf]; rfl]
      exact (f.hasFDerivAt.comp_hasDerivAt u hJ).deriv
    rw [hK L j t, hK L₁ i s, he, map_smul]
  · intro i s hs
    have hs' : σ * L₁.curve i s 0 ≤ 0 :=
      le_of_not_gt fun h => absurd ((hside _).2 h) (not_lt.2 hs)
    change (halfTurn.toFun 1 (L₁.curve i s)) 2 = 0
    simpa [halfTurn_apply] using hz i s hs'
  · intro i
    obtain ⟨s, hs⟩ := hm i
    exact ⟨s, (hside _).2 hs⟩

/-- The half turn carries a plane sum to one with the summands in the other order. -/
theorem Link.IsPlaneSum.move_halfTurn {L₁ L₂ L : Link} (H : Link.IsPlaneSum L₁ L₂ L) :
    Link.IsPlaneSum (L₂.move halfTurn) (L₁.move halfTurn) (L.move halfTurn) := by
  obtain ⟨hn, ht, hl, hr⟩ := H
  have hx : ∀ i u, (L.move halfTurn).curve i u 0 = -L.curve i u 0 := fun i u => by
    change (halfTurn.toFun 1 (L.curve i u)) 0 = _
    simp [halfTurn_apply]
  refine ⟨?_, ?_, hr.move_halfTurn, by simpa using hl.move_halfTurn⟩
  · simp only [hx, neg_eq_zero]; exact hn
  · intro i s hs
    rw [show (fun u => (L.move halfTurn).curve i u 0) = fun u => -L.curve i u 0 from
      funext (hx i), deriv.fun_neg]
    simpa using ht i s (by simpa [hx] using hs)

/-- A connected sum does not depend on the order of the summands. -/
theorem Link.IsConnectedSum.comm {L₁ L₂ L : Link} (H : Link.IsConnectedSum L₁ L₂ L) :
    Link.IsConnectedSum L₂ L₁ L := by
  obtain ⟨A, B, C, hA, hB, hC, hs⟩ := H
  exact ⟨B.move halfTurn, A.move halfTurn, C.move halfTurn, hB.trans (B.isIsotopic_move _),
    hA.trans (A.isIsotopic_move _), hC.trans (C.isIsotopic_move _), hs.move_halfTurn⟩

end Canon
