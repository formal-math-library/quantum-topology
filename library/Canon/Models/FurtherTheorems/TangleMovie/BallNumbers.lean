/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Numbers.Components
import Canon.Models.FurtherTheorems.TangleMovie.BallEnds

/-!
# The circles of the boundary of a tangle cobordism

The boundary of a tangle cobordism consists of the circles of its two tangles and of the circles
glued from their arcs.  Their number is that of the circles of the boundary of a surface between
one-manifolds, so the parity and the degree of a cobordism are those of such surfaces.

## Main results

* `FurtherTheorems.TangleMovieBall.card_connectedComponents_boundary`: the number of the circles.
* `FurtherTheorems.TangleMovieBall.parityShift_eq`, `FurtherTheorems.TangleMovieBall.degreeShift_eq`:
  parity and degree.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie OneCobordism
open FurtherTheorems.TangleCobordism (EndsAgree)

namespace FurtherTheorems.TangleMovieBall

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'} {a b : Fin k' ≃ Fin k}

/-- The components of a tangle, as sets of points. -/
def component (T : TangleB k l) : Fin k ⊕ Fin l → Set (ℝ × ℝ × ℝ) :=
  Sum.elim (fun i => T.arc i '' Icc 0 1) fun j => range (T.circle j)

/-- The pieces of the boundary of a cobordism: the components of its two tangles and the end points
times `[0, 1]`. -/
def boundaryPiece (T₀ : TangleB k l) (T₁ : TangleB k' l') :
    ((Fin k ⊕ Fin l) ⊕ (Fin k' ⊕ Fin l')) ⊕ (Fin k ⊕ Fin k) → Set ((ℝ × ℝ × ℝ) × ℝ) :=
  Sum.elim (Sum.elim (fun x => component T₀ x ×ˢ {0}) fun x => component T₁ x ×ˢ {1})
    fun e => {endPoint T₀ e} ×ˢ Icc 0 1

theorem isCompact_component (T : TangleB k l) (x : Fin k ⊕ Fin l) :
    IsCompact (component T x) ∧ IsConnected (component T x) := by
  rcases x with i | j
  · have h := (T.arc_contDiff i).continuous
    exact ⟨isCompact_Icc.image h, (isConnected_Icc zero_le_one).image _ h.continuousOn⟩
  · have h := (T.circle_contDiff j).continuous
    exact ⟨(T.circle_periodic j).compact_of_continuous one_ne_zero h, isConnected_range h⟩

theorem isClosed_boundaryPiece (x) :
    IsClosed (boundaryPiece T₀ T₁ x) ∧ IsConnected (boundaryPiece T₀ T₁ x) := by
  rcases x with (x | x) | e
  · have h := isCompact_component T₀ x
    exact ⟨(h.1.prod isCompact_singleton).isClosed, h.2.prod isConnected_singleton⟩
  · have h := isCompact_component T₁ x
    exact ⟨(h.1.prod isCompact_singleton).isClosed, h.2.prod isConnected_singleton⟩
  · exact ⟨(isCompact_singleton.prod isCompact_Icc).isClosed,
      isConnected_singleton.prod (isConnected_Icc zero_le_one)⟩

theorem mem_carrier_iff_component {T : TangleB k l} {x : ℝ × ℝ × ℝ} :
    x ∈ T.carrier ↔ ∃ c, x ∈ component T c := by
  rw [TangleB.carrier, mem_union, mem_iUnion, mem_iUnion, Sum.exists]
  rfl

/-- The boundary of a cobordism is the union of its pieces. -/
theorem boundary_eq_iUnion (S : TangleMovie.TangleCobordism T₀ T₁) :
    S.boundary = ⋃ x, boundaryPiece T₀ T₁ x := by
  ext p
  rw [S.mem_boundary_iff, mem_carrier_iff_component, mem_carrier_iff_component, mem_iUnion]
  constructor
  · rintro (⟨ht, c, hc⟩ | ⟨ht, c, hc⟩ | ⟨ht, i, h | h⟩)
    exacts [⟨.inl (.inl c), hc, ht⟩, ⟨.inl (.inr c), hc, ht⟩, ⟨.inr (.inl i), h, ht⟩,
      ⟨.inr (.inr i), h, ht⟩]
  · rintro ⟨(c | c) | (i | i), h, ht⟩
    exacts [.inl ⟨ht, c, h⟩, .inr (.inl ⟨ht, c, h⟩), .inr (.inr ⟨ht, i, .inl h⟩),
      .inr (.inr ⟨ht, i, .inr h⟩)]

/-- Different components of a tangle do not meet. -/
theorem component_injective {T : TangleB k l} {x y : Fin k ⊕ Fin l} {p : ℝ × ℝ × ℝ}
    (hx : p ∈ component T x) (hy : p ∈ component T y) : x = y := by
  rcases x with i | j <;> rcases y with i' | j'
  · obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', h⟩ := hy
    rw [(T.arc_injective i' i s' hs' s hs h).1]
  · obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', h⟩ := hy
    exact absurd h.symm (T.arc_ne_circle i j' s hs s')
  · obtain ⟨s', hs', rfl⟩ := hy
    obtain ⟨s, h⟩ := hx
    exact absurd h.symm (T.arc_ne_circle i' j s' hs' s)
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨s', h⟩ := hy
    rw [(T.circle_eq_imp h).1]

theorem start_mem_component (T : TangleB k l) (i : Fin k) : T.arc i 0 ∈ component T (.inl i) :=
  ⟨0, by simp, rfl⟩

theorem stop_mem_component (T : TangleB k l) (i : Fin k) : T.arc i 1 ∈ component T (.inl i) :=
  ⟨1, by simp, rfl⟩

variable (l l' a b) in
/-- The circle of the boundary to which a piece belongs. -/
def circleOf : ((Fin k ⊕ Fin l) ⊕ (Fin k' ⊕ Fin l')) ⊕ (Fin k ⊕ Fin k) →
    (oneManifold l (Equiv.refl (Fin k)) (Equiv.refl _)).BoundaryCircle (oneManifold l' a b)
  | .inl (.inl (.inl i)) => .inr (.inr (Quotient.mk _ (tailEquiv.symm i)))
  | .inl (.inl (.inr j)) => .inl j
  | .inl (.inr (.inl i)) => .inr (.inr (Quotient.mk _ (tailEquiv.symm (a i))))
  | .inl (.inr (.inr j)) => .inr (.inl j)
  | .inr (.inl i) => .inr (.inr (Quotient.mk _ (tailEquiv.symm i)))
  | .inr (.inr i) => .inr (.inr (Quotient.mk _ (tailEquiv.symm i)))

theorem closing_apply (i : Fin k') :
    (oneManifold l (Equiv.refl (Fin k)) (Equiv.refl _)).closing (oneManifold l' a b)
      (tailEquiv.symm (b i)) = tailEquiv.symm (a i) := by
  simp [OneCobordism.closing, oneManifold]

theorem circleOf_stop (i : Fin k') : circleOf l l' a b (.inr (.inr (b i))) =
    circleOf l l' a b (.inl (.inr (.inl i))) := by
  refine congrArg (fun q => Sum.inr (Sum.inr q)) (Quotient.sound ?_)
  exact ⟨1, by rw [zpow_one, closing_apply]⟩

/-- Pieces of the boundary that meet belong to one circle. -/
theorem circleOf_eq (he : EndsAgree T₀ T₁ a b) {x y}
    (h : (boundaryPiece T₀ T₁ x ∩ boundaryPiece T₀ T₁ y).Nonempty) :
    circleOf l l' a b x = circleOf l l' a b y := by
  have key : ∀ x e, (boundaryPiece T₀ T₁ (.inl x) ∩ boundaryPiece T₀ T₁ (.inr e)).Nonempty →
      circleOf l l' a b (.inl x) = circleOf l l' a b (.inr e) := by
    rintro (x | x) e ⟨⟨p, t⟩, ⟨hx, -⟩, hp, -⟩
    · obtain rfl : p = endPoint T₀ e := hp
      rcases e with i | i
      · obtain rfl := component_injective hx (start_mem_component T₀ i)
        rfl
      · obtain rfl := component_injective hx (stop_mem_component T₀ i)
        rfl
    · obtain rfl : p = endPoint T₀ e := hp
      rcases e with i | i
      · obtain ⟨i, rfl⟩ := a.surjective i
        have h1 : endPoint T₀ (.inl (a i)) = T₁.arc i 0 := (he.start i).symm
        rw [h1] at hx
        obtain rfl := component_injective hx (start_mem_component T₁ i)
        rfl
      · obtain ⟨i, rfl⟩ := b.surjective i
        have h1 : endPoint T₀ (.inr (b i)) = T₁.arc i 1 := (he.stop i).symm
        rw [h1] at hx
        obtain rfl := component_injective hx (stop_mem_component T₁ i)
        exact (circleOf_stop i).symm
  rcases x with x | e <;> rcases y with y | e'
  · obtain ⟨⟨p, t⟩, hx, hy⟩ := h
    rcases x with x | x <;> rcases y with y | y
    · rw [component_injective hx.1 hy.1]
    · exact absurd (hx.2.symm.trans hy.2) zero_ne_one
    · exact absurd (hy.2.symm.trans hx.2) zero_ne_one
    · rw [component_injective hx.1 hy.1]
  · exact key x e' h
  · exact (key y e (by rwa [inter_comm])).symm
  · obtain ⟨⟨p, t⟩, hx, hy⟩ := h
    rw [endPoint_injective (hx.1.symm.trans hy.1)]

/-- The circles of the boundary are its pieces, up to having common points. -/
theorem nonempty_quot_equiv (he : EndsAgree T₀ T₁ a b) :
    Nonempty ((Quot fun x y => (boundaryPiece T₀ T₁ x ∩ boundaryPiece T₀ T₁ y).Nonempty) ≃
      (oneManifold l (Equiv.refl (Fin k)) (Equiv.refl _)).BoundaryCircle (oneManifold l' a b)) := by
  set r := fun x y => (boundaryPiece T₀ T₁ x ∩ boundaryPiece T₀ T₁ y).Nonempty
  -- an arc meets its two end points
  have h0 : ∀ i, Quot.mk r (.inr (.inl i)) = Quot.mk r (.inl (.inl (.inl i))) := fun i =>
    Quot.sound ⟨(T₀.arc i 0, 0), ⟨rfl, by simp⟩, start_mem_component T₀ i, rfl⟩
  have h1 : ∀ i, Quot.mk r (.inr (.inr i)) = Quot.mk r (.inl (.inl (.inl i))) := fun i =>
    Quot.sound ⟨(T₀.arc i 1, 0), ⟨rfl, by simp⟩, stop_mem_component T₀ i, rfl⟩
  have h2 : ∀ i, Quot.mk r (.inr (.inl (a i))) = Quot.mk r (.inl (.inr (.inl i))) := fun i =>
    Quot.sound ⟨(T₁.arc i 0, 1), ⟨he.start i, by simp⟩, start_mem_component T₁ i, rfl⟩
  have h3 : ∀ i, Quot.mk r (.inr (.inr (b i))) = Quot.mk r (.inl (.inr (.inl i))) := fun i =>
    Quot.sound ⟨(T₁.arc i 1, 1), ⟨he.stop i, by simp⟩, stop_mem_component T₁ i, rfl⟩
  set σ := (oneManifold l (Equiv.refl (Fin k)) (Equiv.refl _)).closing (oneManifold l' a b)
  let F : Tail (OrientedZeroManifold.std 0) (zeroManifold (endSign k) isBalanced_endSign) →
    Quot r := fun t => Quot.mk r (.inl (.inl (.inl (tailEquiv t))))
  have hF : ∀ t, F (σ t) = F t := by
    intro t
    obtain ⟨i, rfl⟩ := tailEquiv.symm.surjective t
    obtain ⟨i, rfl⟩ := b.surjective i
    have h4 : σ (tailEquiv.symm (b i)) = tailEquiv.symm (a i) := closing_apply i
    simp only [F, h4, Equiv.apply_symm_apply]
    rw [← h0, h2, ← h3, h1]
  have hz : ∀ (n : ℤ) t, F ((σ ^ n) t) = F t := by
    intro n
    induction n using Int.induction_on with
    | zero => exact fun t => rfl
    | succ n ih => exact fun t => by rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hF]
    | pred n ih =>
      intro t
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hF]
      exact congrArg F (σ.apply_symm_apply t)
  refine ⟨{
    toFun := Quot.lift (circleOf l l' a b) fun x y h => circleOf_eq he h
    invFun := Sum.elim (fun j => Quot.mk r (.inl (.inl (.inr j))))
      (Sum.elim (fun j => Quot.mk r (.inl (.inr (.inr j))))
        (Quotient.lift F fun t t' ⟨n, h⟩ => by rw [← h, hz]))
    left_inv := ?_
    right_inv := ?_ }⟩
  · rintro ⟨((i | j) | (i | j)) | (i | i)⟩
    · exact congrArg (fun i => Quot.mk r (.inl (.inl (.inl i)))) (tailEquiv.apply_symm_apply i)
    · rfl
    · exact (congrArg (fun i => Quot.mk r (.inl (.inl (.inl i))))
        (tailEquiv.apply_symm_apply (a i))).trans ((h0 _).symm.trans (h2 i))
    · rfl
    · exact (congrArg (fun i => Quot.mk r (.inl (.inl (.inl i))))
        (tailEquiv.apply_symm_apply i)).trans (h0 i).symm
    · exact (congrArg (fun i => Quot.mk r (.inl (.inl (.inl i))))
        (tailEquiv.apply_symm_apply i)).trans (h1 i).symm
  · rintro (j | j | q)
    · rfl
    · rfl
    · induction q using Quotient.inductionOn with | _ t
      exact congrArg (fun t => Sum.inr (Sum.inr (Quotient.mk _ t))) (tailEquiv.symm_apply_apply t)

/-- The boundary of a cobordism has as many components as the one-manifolds of its tangles, glued
along the end points. -/
theorem card_connectedComponents_boundary (S : TangleMovie.TangleCobordism T₀ T₁)
    (he : EndsAgree T₀ T₁ a b) :
    Nat.card (ConnectedComponents S.boundary) = Nat.card ((oneManifold l
      (Equiv.refl (Fin k)) (Equiv.refl _)).BoundaryCircle (oneManifold l' a b)) := by
  obtain ⟨f⟩ := nonempty_quot_equiv he
  obtain ⟨g⟩ := FurtherTheorems.TangleCobordism.nonempty_equiv_connectedComponents_of_eq_iUnion
    (fun x => (isClosed_boundaryPiece x).2) (fun x => (isClosed_boundaryPiece x).1)
    (boundary_eq_iUnion S)
  exact Nat.card_congr (g.symm.trans f)

theorem card_endPoints_div : Fintype.card (Fin k ⊕ Fin k) / 2 = k := by
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The parity of a cobordism is that of the surfaces between the one-manifolds of its tangles. -/
theorem parityShift_eq (S : TangleMovie.TangleCobordism T₀ T₁) (he : EndsAgree T₀ T₁ a b)
    (S' : TwoCobordism (oneManifold l (Equiv.refl (Fin k)) (Equiv.refl _)) (oneManifold l' a b)) :
    KhovanovRozansky.parityShift S' = S.parityShift := by
  rw [KhovanovRozansky.parityShift, TangleMovie.TangleCobordism.parityShift,
    card_connectedComponents_boundary S he, card_endPoints_div, Nat.cast_add]

/-- The degree of a cobordism is that of every surface between the one-manifolds of its tangles with
the same Euler characteristic. -/
theorem degreeShift_eq (S : TangleMovie.TangleCobordism T₀ T₁)
    {N₀ N₁ : OneManifold (Fin k ⊕ Fin k) (endSign k) isBalanced_endSign} {S' : TwoCobordism N₀ N₁}
    (h : eulerChar S' = AlgebraicTopology.eulerCharacteristic S.surface) (n : ℕ) :
    KhovanovRozansky.degreeShift n S' = S.degreeShift n := by
  rw [KhovanovRozansky.degreeShift, TangleMovie.TangleCobordism.degreeShift, h, card_endPoints_div]

end FurtherTheorems.TangleMovieBall
