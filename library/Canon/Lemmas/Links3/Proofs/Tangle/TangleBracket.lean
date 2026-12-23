import Canon.Lemmas.Links3.Proofs.Tangle.PlanarCode
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Lemmas.Tangle.ResolveSemantics
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ClassesSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Basic
import Canon.Tangle.EvenBracket

/-!
# State sums of tangle diagrams

The proofs about tangles sum over the states of a code `D : Canon.UnorientedVirtualTangleDiagram`:
`D.khovanovBracket` is the Kauffman bracket in the variable `q`, and `D.matchingSum u v δ` is the
same sum with any weights `u`, `v` of the two smoothings and any value `δ` of a circle.  For a
planar code `planarCode` gives the official code of the same diagram.  Both codes have the same
states, with the same arcs and as many circles, so the bracket of the proofs is the official one.

## Main results

* `Published3.Links.TangleBracket.homEquiv_bracket`, `homEquiv_kauffmanBracket`: the Kauffman
  brackets agree as morphisms of the Temperley–Lieb category.
* `Published3.Links.TangleBracket.homEquiv_kauffmanBracket_eq_matchingSum`: the official bracket is
  the state sum `matchingSum` with the weights `1` and `-q⁻¹` and the value `q + q⁻¹` of a circle.
* `Published3.Links.TangleBracket.repr_matchingSum`: for all weights the coefficients of the state
  sum are the sums over the states of the official code.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Published3.Links.TangleBracket

open PlanarCode

/-- Joining related points, in a map that moves every point to a related one, gives a map that moves
every point to a related one. -/
private theorem rel_foldl_joinStep {W : Type*} [DecidableEq W] (r : Setoid W) (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ), (∀ y ∈ L, r y.1 y.2) → (∀ w, r w (σ w)) →
      ∀ w, r w ((L.foldl TemperleyLiebB.joinStep (σ, n)).1 w) := by
  induction L with
  | nil => exact fun σ n _ h => h
  | cons y L ih =>
    intro σ n hL h w
    refine ih _ _ (fun z hz => hL z (List.mem_cons_of_mem _ hz)) (fun w => ?_) w
    have hy := hL y List.mem_cons_self
    show r w (TemperleyLiebB.splice σ y.1 y.2 w)
    unfold TemperleyLiebB.splice
    split_ifs with h₁ h₂ h₃
    · exact r.refl w
    · exact r.trans (h₂ ▸ h w) (r.trans hy (h _))
    · exact r.trans (h₃ ▸ h w) (r.trans (r.symm hy) (h _))
    · exact h w

/-- The numbers of classes under two pairs of maps that correspond under a bijection agree. -/
private theorem card_quotient_eq_numCircles {α β : Type*} (e : α ≃ β) {f g : α → α} {f' g' : β → β}
    (hf : ∀ x, e (f x) = f' (e x)) (hg : ∀ x, e (g x) = g' (e x)) :
    Nat.card (Quotient (Canon.generatedSetoid f g)) = StateCircles.numCircles f' g' := by
  have h : StateCircles.numCircles f' g' = Nat.card (Quotient (Canon.generatedSetoid f' g')) :=
    congrArg (fun R => Nat.card (Quotient (Relation.EqvGen.setoid R)))
      (funext₂ fun _ _ => propext (or_congr eq_comm eq_comm))
  exact h ▸ Nat.card_congr
    (Quotient.congr e fun x y => (Canon.generatedSetoid_map_iff e hf hg).symm)

/-- The set of the crossings with the `1`-resolution in a state. -/
def stateSet {k : ℕ} (s : Fin k → Bool) : Finset (Fin k) := univ.filter fun c => s c = true

variable {a b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram (a + b))

section State

variable (s : Fin D.numCrossings → Bool)

/-- The arcs that replace a crossing in a state are the same in both codes. -/
theorem smooth_rawCode (c : Fin D.numCrossings) (i : Fin 4) :
    (rawCode D).smooth s (c, i) =
      (c, if c ∈ stateSet s then ![3, 2, 1, 0] i else ![1, 0, 3, 2] i) := by
  have key : ∀ (t : Bool) (i : Fin 4), (if t = true then ![3, 2, 1, 0] i else ![1, 0, 3, 2] i) =
      (if (decide (i = 1 ∨ i = 3) == true) = t then i + 1 else i - 1) := by decide
  have h : (rawCode D).smooth s (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == true) = s c then i + 1 else i - 1) := by
    unfold TangleB.RawPD.smooth
    split_ifs with h₁ h₂ h₂
    exacts [rfl, absurd h₁ h₂, absurd h₂ h₁, rfl]
  exact h.trans (congrArg (Prod.mk c)
    ((key (s c) i).symm.trans (if_congr (by simp [stateSet]) rfl rfl)))

/-- The arcs of a state are the same in both codes. -/
theorem place_smoothPartner (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    place D (D.smoothPartner (stateSet s) x) = Sum.map ((rawCode D).smooth s) id (place D x) := by
  rcases x with ⟨c, i⟩ | i
  · exact congrArg Sum.inl (smooth_rawCode D s c i).symm
  · rfl

/-- Two end points that are partners in a state of the official code lie on one arc of the state. -/
theorem rel_partner (p : Fin a ⊕ Fin b) :
    Canon.generatedSetoid D.edge (D.smoothPartner (stateSet s))
      (.inr (Canon.stripBoundaryEquiv a b p))
      (.inr (Canon.stripBoundaryEquiv a b ((rawCode D).partner s p))) := by
  let r : Setoid (rawCode D).Dart :=
    (Canon.generatedSetoid D.edge (D.smoothPartner (stateSet s))).comap (place D).symm
  have hs : ∀ y, r (.inl y) (.inl ((rawCode D).smooth s y)) := fun y => by
    refine .rel _ _ (Or.inr ?_)
    refine (place D).injective ((place_smoothPartner D s _).trans ?_)
    exact (congrArg (Sum.map _ id) ((place D).apply_symm_apply (.inl y))).trans
      ((place D).apply_symm_apply (.inl _)).symm
  have h := rel_foldl_joinStep r ((rawCode D).joins s) (rawCode D).edge
    (rawCode D).loops (fun y hy => ?_) (fun w => .rel _ _ (Or.inl ?_)) (.inr p)
  · exact (congrArg (r (.inr p)) ((rawCode D).resolve_inr s p)).mp h
  · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact hs _
  · exact ((place D).symm_apply_apply _).symm

/-- The pairing of the end points by the arcs of a state of the official code, with the end points
numbered round the boundary of the strip. -/
def ends : Canon.EndPairing (a + b) :=
  ⟨fun i => Canon.stripBoundaryEquiv a b
      ((rawCode D).partner s ((Canon.stripBoundaryEquiv a b).symm i)),
    fun i => (congrArg (fun p => Canon.stripBoundaryEquiv a b ((rawCode D).partner s p))
      (Equiv.symm_apply_apply _ _)).trans ((congrArg (Canon.stripBoundaryEquiv a b)
        ((rawCode D).partner_partner s _)).trans (Equiv.apply_symm_apply _ i)),
    fun _ h => (rawCode D).partner_ne s _ (((Canon.stripBoundaryEquiv a b).eq_symm_apply).2 h)⟩

/-- The arcs of a state join the end points as in the official code. -/
theorem rel_ends (i : Fin (a + b)) :
    Canon.generatedSetoid D.edge (D.smoothPartner (stateSet s)) (.inr i)
      (.inr ((ends D s).1 i)) := by
  have := rel_partner D s ((Canon.stripBoundaryEquiv a b).symm i)
  rwa [Equiv.apply_symm_apply] at this

/-- A state has as many circles in the official code. -/
theorem numCircles_rawCode : (rawCode D).numCircles s =
    D.numClosed (D.smoothPartner (stateSet s)) + D.numFreeCircles := by
  have hh := D.isPartner_smoothPartner (stateSet s)
  have e₁ := hh.card_pairPartner (ends D s)
  rw [hh.endPairing_eq _ (rel_ends D s)] at e₁
  -- close the arcs of the state up by the pairing of the end points that they give
  have e₂ := (rawCode D).numCircles_add_numCircles s ((rawCode D).partnerPerm s)
    ((rawCode D).partner_partner s) ((rawCode D).partner_ne s)
  have e₃ : (ends D s).loops (ends D s) =
      StateCircles.numCircles ((rawCode D).partner s) ((rawCode D).partnerPerm s) :=
    card_quotient_eq_numCircles (Canon.stripBoundaryEquiv a b).symm
      (fun i => Equiv.symm_apply_apply _ _) fun i => Equiv.symm_apply_apply _ _
  have e₄ : Nat.card (Quotient (Canon.generatedSetoid D.edge
      (D.pairPartner (D.smoothPartner (stateSet s)) (ends D s)))) = StateCircles.numCircles
        (rawCode D).edge (Sum.map ((rawCode D).smooth s) ((rawCode D).partnerPerm s)) := by
    refine card_quotient_eq_numCircles (place D) (place_edge D) ?_
    rintro (y | i)
    · exact place_smoothPartner D s (.inl y)
    · exact congrArg Sum.inr (Equiv.symm_apply_apply _ _)
  rw [← e₃, ← e₄, e₁] at e₂
  have : (rawCode D).loops = D.numFreeCircles := rfl
  omega

/-- A planar matching describes the arcs of a state exactly when it pairs the end points as the
state of the official code does. -/
theorem rel_toEndPairing_iff (P : Canon.PlanarMatching a b) :
    (∀ i, Canon.generatedSetoid D.edge (D.smoothPartner (stateSet s)) (.inr i)
      (.inr ((Canon.UnorientedVirtualTangleDiagram.toEndPairing P).1 i))) ↔
      (rawCode D).partner s = P.partner := by
  have hh := D.isPartner_smoothPartner (stateSet s)
  constructor
  · intro h
    have e := (hh.endPairing_eq _ (rel_ends D s)).symm.trans (hh.endPairing_eq (ends D s) h)
    funext p
    have hp := congrFun (congrArg Subtype.val e) (Canon.stripBoundaryEquiv a b p)
    refine (Canon.stripBoundaryEquiv a b).injective (Eq.trans ?_ (hp.trans ?_))
    · exact congrArg (fun q => Canon.stripBoundaryEquiv a b ((rawCode D).partner s q))
        (Equiv.symm_apply_apply _ p).symm
    · exact congrArg (fun q => Canon.stripBoundaryEquiv a b (P.partner q))
        (Equiv.symm_apply_apply _ p)
  · intro h i
    have hi := rel_ends D s i
    have e : (ends D s).1 i = (Canon.UnorientedVirtualTangleDiagram.toEndPairing P).1 i :=
      congrArg (Canon.stripBoundaryEquiv a b) (congrFun h _)
    rwa [e] at hi

end State

/-- **The state sum with any weights.**  The coefficient of a planar matching `P` in the state sum
of a code is the sum over the states of the official code in which the arcs pair the end points as
`P` does; a state contributes a factor `u` for each `0`-resolution, `v` for each `1`-resolution and
`δ` for each circle. -/
theorem repr_matchingSum {R : Type*} [CommRing R] (u v δ : R) (P : Canon.PlanarMatching a b) :
    (Canon.TL.basis δ a b).repr (D.matchingSum u v δ) P = ∑ s : Fin D.numCrossings → Bool,
      if (rawCode D).partner s = P.partner then
        u ^ (univ.filter fun c => s c = false).card * v ^ (univ.filter fun c => s c = true).card *
          δ ^ (rawCode D).numCircles s
      else 0 := by
  classical
  have h : (Canon.TL.basis δ a b).repr (D.matchingSum u v δ) P =
      D.pairingSum u v δ (Canon.UnorientedVirtualTangleDiagram.toEndPairing P) := by
    simp only [Canon.UnorientedVirtualTangleDiagram.matchingSum, ← Canon.TL.basis_apply]
    rw [Module.Basis.repr_sum_self]
  rw [h, Canon.UnorientedVirtualTangleDiagram.pairingSum]
  let e : (Fin D.numCrossings → Bool) ≃ Finset (Fin D.numCrossings) :=
    { toFun := stateSet
      invFun := fun B c => decide (c ∈ B)
      left_inv := fun s => funext fun c => by simp [stateSet]
      right_inv := fun B => by ext c; simp [stateSet] }
  refine (Fintype.sum_equiv e _ _ fun s => ?_).symm
  refine if_congr (rel_toEndPairing_iff D s P).symm ?_ rfl
  have hc : (univ.filter fun c => s c = false).card = D.numCrossings - (stateSet s).card := by
    have hs : (univ.filter fun c => s c = false) = (stateSet s)ᶜ := by ext c; simp [stateSet]
    rw [hs, card_compl, Fintype.card_fin]
  rw [hc, numCircles_rawCode]
  rfl

variable {D}

/-- The official code of the tangle diagram of a planar code, with the over strands on the odd
ends. -/
def planarCode (hD : D.IsPlanar) : TangleB.PD a b where
  __ := rawCode D
  planar := (isPlanar_agreement D).1 hD

/-- **The Kauffman brackets agree**: the official bracket of a planar diagram with `a` end points on
the bottom line and `b` on the top line is the bracket of its code. -/
theorem homEquiv_bracket (hD : D.IsPlanar) :
    TemperleyLieb.homEquiv (T 1 + T (-1)) a b (planarCode hD).bracket = D.khovanovBracket := by
  classical
  have h : D.khovanovBracket = D.matchingSum 1 (-T (-1)) (T 1 + T (-1) : ℤ[T;T⁻¹]) :=
    D.khovanovBracket_eq_sum_pairingSum
  refine (Canon.TL.basis _ a b).repr.injective (Finsupp.ext fun P => ?_)
  have e : (Canon.TL.basis _ a b).repr
      (TemperleyLieb.homEquiv (T 1 + T (-1)) a b (planarCode hD).bracket) P =
      (planarCode hD).bracket (TemperleyLiebB.Diagram.toMatching.symm P) := rfl
  rw [h, repr_matchingSum, e, TangleB.PD.bracket, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (planarCode hD).partner s = (rawCode D).partner s := rfl
  have hn : (planarCode hD).numCircles s = (rawCode D).numCircles s := rfl
  have hP := (TemperleyLiebB.Diagram.toMatching.symm P).2
  by_cases hd : TemperleyLiebB.IsDiagram ((planarCode hD).partner s)
  · rw [dif_pos hd, Finsupp.single_apply]
    refine if_congr (Subtype.ext_iff.trans (by rw [← hs]; rfl)) ?_ rfl
    rw [one_pow, one_mul, hn]
    rfl
  · rw [dif_neg hd, if_neg fun h => hd ?_, Finsupp.zero_apply]
    rw [hs, h]
    exact hP

section Even

variable {m n : ℕ} {D : Canon.UnorientedVirtualTangleDiagram (2 * n + 2 * m)}

/-- **The Kauffman brackets agree** for the diagrams of `(m, n)`-tangles, with `2 * n` end points on
the bottom line and `2 * m` on the top line. -/
theorem homEquiv_kauffmanBracket (hD : D.IsPlanar) :
    TemperleyLieb.homEquiv (T 1 + T (-1)) (2 * n) (2 * m)
      (TangleB.PD.kauffmanBracket m n (planarCode hD)) = D.khovanovBracket :=
  homEquiv_bracket hD

/-- **The official Kauffman bracket is a special case of the state sum**: it has the weight `1` for
the `0`-resolution, `-q⁻¹` for the `1`-resolution and the value `q + q⁻¹` for a circle. -/
theorem homEquiv_kauffmanBracket_eq_matchingSum (hD : D.IsPlanar) :
    TemperleyLieb.homEquiv (T 1 + T (-1)) (2 * n) (2 * m)
      (TangleB.PD.kauffmanBracket m n (planarCode hD)) =
        D.matchingSum 1 (-T (-1)) (T 1 + T (-1) : ℤ[T;T⁻¹]) :=
  (homEquiv_bracket hD).trans D.khovanovBracket_eq_sum_pairingSum

end Even

end Published3.Links.TangleBracket
