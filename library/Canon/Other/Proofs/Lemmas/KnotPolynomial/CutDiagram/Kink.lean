import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Closure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.KinkWindow

/-!
# Cutting a knot diagram next to a kink

A knot diagram cut on one edge is a cut diagram whose closure is the diagram. Cut on the edge
leaving a kink it is related to the cut of the diagram without the kink as a kink removal.
-/

noncomputable section

namespace Canon.UnorientedDiagram

open Function Sum

variable {D D' : UnorientedDiagram}

/-- A knot diagram has a free circle exactly when it has no crossing. -/
theorem IsKnotDiagram.numFreeCircles_eq (hD : D.IsKnotDiagram) :
    D.numFreeCircles = if D.numCrossings = 0 then 1 else 0 := by
  rw [IsKnotDiagram, numComponents_eq_card_quotient] at hD
  split_ifs with h
  · have : IsEmpty (Fin D.numCrossings) := by rw [h]; infer_instance
    rw [Nat.card_of_isEmpty] at hD
    omega
  · have : Nonempty (Quotient (generatedSetoid D.edge D.opposite)) :=
      ⟨Quotient.mk _ (⟨0, Nat.pos_of_ne_zero h⟩, 0)⟩
    have : 0 < Nat.card (Quotient (generatedSetoid D.edge D.opposite)) := Nat.card_pos
    omega

/-- All slots of a knot diagram lie on one component. -/
theorem IsKnotDiagram.generatedSetoid_rel (hD : D.IsKnotDiagram)
    (x y : Fin D.numCrossings × Fin 4) : generatedSetoid D.edge D.opposite x y := by
  rw [IsKnotDiagram, numComponents_eq_card_quotient] at hD
  have : Nonempty (Quotient (generatedSetoid D.edge D.opposite)) := ⟨Quotient.mk _ x⟩
  have : 0 < Nat.card (Quotient (generatedSetoid D.edge D.opposite)) := Nat.card_pos
  exact Quotient.exact ((Nat.card_eq_one_iff_unique.1 (by omega)).1.elim _ _)

variable (D) in
/-- The edges after cutting the edge at `x₀`, with the second end at `x₀`. -/
def cutStep (x₀ : Fin D.numCrossings × Fin 4) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin 2 → (Fin D.numCrossings × Fin 4) ⊕ Fin 2
  | inl x => if x = x₀ then inr 1 else if x = D.edge x₀ then inr 0 else inl (D.edge x)
  | inr u => inl (![D.edge x₀, x₀] u)

variable {x₀ : Fin D.numCrossings × Fin 4}

theorem cutStep_inl_self : D.cutStep x₀ (inl x₀) = inr 1 := if_pos rfl

theorem cutStep_inl_edge : D.cutStep x₀ (inl (D.edge x₀)) = inr 0 :=
  (if_neg (D.edge_ne x₀)).trans (if_pos rfl)

theorem cutStep_inl_of_ne {x : Fin D.numCrossings × Fin 4} (h : x ≠ x₀) (h' : x ≠ D.edge x₀) :
    D.cutStep x₀ (inl x) = inl (D.edge x) :=
  (if_neg h).trans (if_neg h')

theorem cutStep_inl_eq {x z : Fin D.numCrossings × Fin 4} (h : D.cutStep x₀ (inl x) = inl z) :
    D.edge x = z := by
  simp only [cutStep] at h
  split_ifs at h
  exact inl_injective h

theorem cutStep_involutive : Involutive (D.cutStep x₀) := by
  rintro (x | u)
  · by_cases h : x = x₀
    · subst h; rw [cutStep_inl_self]; rfl
    by_cases h' : x = D.edge x₀
    · subst h'; rw [cutStep_inl_edge]; rfl
    rw [cutStep_inl_of_ne h h', cutStep_inl_of_ne, D.edge_edge]
    · exact fun e => h' (by rw [← e, D.edge_edge])
    · exact fun e => h (D.edge.injective e)
  · match u with
    | 0 => exact cutStep_inl_edge
    | 1 => exact cutStep_inl_self

theorem cutStep_ne : ∀ z, D.cutStep x₀ z ≠ z := by
  rintro (x | u) h
  · exact D.edge_ne x (cutStep_inl_eq h)
  · simp [cutStep] at h

/-- A knot diagram cut on the edge at `x₀`. -/
def cutAt (hD : D.IsKnotDiagram) (x₀ : Fin D.numCrossings × Fin 4) : CutDiagram where
  numCrossings := D.numCrossings
  edge := cutStep_involutive.toPerm (D.cutStep x₀)
  edge_edge := cutStep_involutive
  edge_ne := cutStep_ne
  connected := by
    set T := generatedSetoid (cutStep_involutive.toPerm (D.cutStep x₀))
      (Sum.map (fun y : Fin D.numCrossings × Fin 4 => (y.1, y.2 + 2)) id)
    let A : (Fin D.numCrossings × Fin 4) ⊕ Fin 2 → Prop := fun z => T (inr 0) z ∨ T (inr 1) z
    have hT : ∀ a b, T a b → A a → A b := fun a b h =>
      Or.imp (fun h' => .trans _ _ _ h' h) fun h' => .trans _ _ _ h' h
    have hx : A (inl x₀) := .inr (.rel _ _ (.inl rfl))
    have hy : A (inl (D.edge x₀)) := .inl (.rel _ _ (.inl rfl))
    have he : ∀ x, A (inl x) → A (inl (D.edge x)) := fun x hA => by
      by_cases h : x = x₀
      · exact h ▸ hy
      by_cases h' : x = D.edge x₀
      · rwa [h', D.edge_edge]
      exact hT _ _ (.rel _ _ (.inl (cutStep_inl_of_ne h h'))) hA
    have ho : ∀ x, A (inl x) → A (inl (D.opposite x)) := fun x =>
      hT _ _ (.rel _ _ (.inr rfl))
    rintro (x | u)
    · have key : ∀ a b, generatedSetoid D.edge D.opposite a b → (A (inl a) ↔ A (inl b)) := by
        intro a b hab
        induction hab with
        | rel a b r =>
          rcases r with rfl | rfl
          · exact ⟨he a, fun hb => D.edge_edge a ▸ he _ hb⟩
          · exact ⟨ho a, fun hb => D.opposite_involutive a ▸ ho _ hb⟩
        | refl a => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
      exact (key _ _ (hD.generatedSetoid_rel x₀ x)).1 hx
    · match u with
      | 0 => exact .inl (.refl _)
      | 1 => exact .inr (.refl _)

/-- Joining the ends of a cut knot diagram gives back the diagram. -/
theorem closeEdge_cutAt (hD : D.IsKnotDiagram) (x : Fin D.numCrossings × Fin 4) :
    (cutAt hD x₀).closeEdge x = D.edge x := by
  show Sum.elim _ (fun u => Sum.elim _ (fun _ => x) (D.cutStep x₀ (inr (Fin.rev u))))
    (D.cutStep x₀ (inl x)) = _
  by_cases h : x = x₀
  · subst h; rw [cutStep_inl_self]; rfl
  by_cases h' : x = D.edge x₀
  · subst h'; rw [cutStep_inl_edge]; exact (D.edge_edge _).symm
  rw [cutStep_inl_of_ne h h']
  rfl

section Kink

variable {c : Fin D.numCrossings} {s : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}
  (hD : D.IsKnotDiagram) (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)

variable (s) in
/-- The points of the smaller cut diagram among those of the diagram cut next to the kink. -/
def kinkLift (e : Fin D'.numCrossings → Fin D.numCrossings) (c : Fin D.numCrossings) :
    (Fin D'.numCrossings × Fin 4) ⊕ Fin 2 → (Fin D.numCrossings × Fin 4) ⊕ Fin 2 :=
  Sum.elim (fun y => inl (e y.1, y.2)) ![inr 0, inl (c, s + 3)]

open Classical in
/-- The inverse of `kinkLift`, sending everything of the kink to the second end. -/
def kinkDown (e : Fin D'.numCrossings → Fin D.numCrossings) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin 2 → (Fin D'.numCrossings × Fin 4) ⊕ Fin 2
  | inl x => if h : ∃ y, e y = x.1 then inl (h.choose, x.2) else inr 1
  | inr u => inr u

theorem kinkDown_inl_self (he : D.IsErasure {c} D' e) (r : Fin 4) :
    kinkDown e (inl (c, r)) = inr 1 :=
  dif_neg fun ⟨y, hy⟩ => he.apply_not_mem y (by simp [hy])

theorem kinkDown_lift (he : D.IsErasure {c} D' e) (z : (Fin D'.numCrossings × Fin 4) ⊕ Fin 2) :
    kinkDown e (kinkLift s e c z) = z := by
  rcases z with ⟨y, r⟩ | u
  · have h : ∃ y', e y' = e y := ⟨y, rfl⟩
    show (if h : ∃ y', e y' = e y then inl (h.choose, r) else inr 1) = _
    rw [dif_pos h, he.injective h.choose_spec]
  · match u with
    | 0 => rfl
    | 1 => exact kinkDown_inl_self he _

include he in
theorem slot_cases (x : Fin D.numCrossings × Fin 4) :
    (∃ y : Fin D'.numCrossings × Fin 4, (e y.1, y.2) = x) ∨ x.1 = c ∧
      (x.2 = s ∨ x.2 = s + 1 ∨ x.2 = s + 2 ∨ x.2 = s + 3) := by
  by_cases h : x.1 = c
  · refine .inr ⟨h, ?_⟩
    generalize x.2 = r
    clear * -
    revert r s
    decide
  · obtain ⟨y, hy⟩ := (he.mem_range x.1).2 (by simpa using h)
    exact .inl ⟨(y, x.2), Prod.ext hy rfl⟩

include hk in
/-- The loop of the kink and the edge to the second end stay within themselves. -/
theorem cutStep_kink :
    D.cutStep (c, s + 2) (inl (c, s)) = inl (c, s + 1) ∧
      D.cutStep (c, s + 2) (inl (c, s + 1)) = inl (c, s) := by
  have h : s ≠ s + 2 ∧ s + 1 ≠ s + 2 := by clear hk; revert s; decide
  have hk' : D.edge (c, s + 1) = (c, s) := by rw [← hk, D.edge_edge]
  have h2 : ∀ r, r ≠ s + 2 → D.edge (c, r) ≠ (c, s + 2) →
      D.cutStep (c, s + 2) (inl (c, r)) = inl (D.edge (c, r)) := fun r hr hr' =>
    cutStep_inl_of_ne (fun e => hr (congrArg Prod.snd e)) fun e =>
      hr' (by rw [e, D.edge_edge])
  constructor
  · rw [h2 s h.1 (by rw [hk]; simp [h.2]), hk]
  · rw [h2 (s + 1) h.2 (by rw [hk']; simp [h.1]), hk']

include hk he in
theorem kinkLift_kinkDown_cutStep (z : (Fin D'.numCrossings × Fin 4) ⊕ Fin 2) :
    kinkLift s e c (kinkDown e (D.cutStep (c, s + 2) (kinkLift s e c z))) =
      D.cutStep (c, s + 2) (kinkLift s e c z) := by
  set w := D.cutStep (c, s + 2) (kinkLift s e c z) with hw
  have hback : D.cutStep (c, s + 2) w = kinkLift s e c z := cutStep_involutive _
  have hnot : ∀ v, (v = inr 1 ∨ ∃ r, v = inl (c, r) ∧ r ≠ s + 3) →
      kinkLift s e c z ≠ v := by
    rintro v hv rfl
    rcases z with ⟨y, r⟩ | u
    · rcases hv with h | ⟨r', h, -⟩
      · simp [kinkLift] at h
      · simp only [kinkLift, elim_inl, inl.injEq, Prod.mk.injEq] at h
        exact he.apply_not_mem y (by simp [h.1])
    · match u with
      | 0 => simp [kinkLift] at hv
      | 1 => simp [kinkLift] at hv
  have hs : s ≠ s + 3 ∧ s + 1 ≠ s + 3 ∧ s + 2 ≠ s + 3 := by clear * -; revert s; decide
  obtain ⟨k₀, k₁⟩ := cutStep_kink hk
  rcases hwc : w with x | u
  · rcases slot_cases (s := s) he x with ⟨y, hy⟩ | ⟨hx, hr⟩
    · rw [show inl x = kinkLift s e c (inl y) from congrArg inl hy.symm]
      rw [kinkDown_lift he]
    · obtain ⟨x₁, r⟩ := x
      simp only at hx hr
      subst hx
      rw [hwc] at hback
      rcases hr with rfl | rfl | rfl | rfl
      · exact absurd hback.symm (k₀ ▸ hnot _ (.inr ⟨_, rfl, hs.2.1⟩))
      · exact absurd hback.symm (k₁ ▸ hnot _ (.inr ⟨_, rfl, hs.1⟩))
      · exact absurd hback.symm (cutStep_inl_self (D := D) ▸ hnot _ (.inl rfl))
      · rw [kinkDown_inl_self he]; rfl
  · match u with
    | 0 => rfl
    | 1 =>
      rw [hwc] at hback
      exact absurd hback.symm (hnot _ (.inr ⟨s + 2, rfl, hs.2.2⟩))

/-- The edges of the cut diagram without the kink. -/
def kinkStep (e : Fin D'.numCrossings → Fin D.numCrossings) (c : Fin D.numCrossings) (s : Fin 4)
    (z : (Fin D'.numCrossings × Fin 4) ⊕ Fin 2) : (Fin D'.numCrossings × Fin 4) ⊕ Fin 2 :=
  kinkDown e (D.cutStep (c, s + 2) (kinkLift s e c z))

include hk he in
theorem kinkStep_involutive : Involutive (kinkStep e c s) := fun z => by
  rw [kinkStep, kinkStep, kinkLift_kinkDown_cutStep hk he, cutStep_involutive, kinkDown_lift he]

include hk he in
theorem kinkStep_ne (z) : kinkStep e c s z ≠ z := fun h => cutStep_ne (kinkLift s e c z) <| by
  rw [← kinkLift_kinkDown_cutStep hk he z, show kinkDown e _ = z from h]

/-- The diagram without the kink, cut where the kink was. -/
def cutErased : CutDiagram where
  numCrossings := D'.numCrossings
  edge := (kinkStep_involutive hk he).toPerm (kinkStep e c s)
  edge_edge := kinkStep_involutive hk he
  edge_ne := kinkStep_ne hk he
  connected z := by
    set T := generatedSetoid ((kinkStep_involutive hk he).toPerm (kinkStep e c s))
      (Sum.map (fun y : Fin D'.numCrossings × Fin 4 => (y.1, y.2 + 2)) id)
    have hT : ∀ a b, generatedSetoid ((cutAt hD (c, s + 2)).edge)
        (Sum.map (fun y : Fin D.numCrossings × Fin 4 => (y.1, y.2 + 2)) id) a b →
          T (kinkDown e a) (kinkDown e b) := by
      intro a b hab
      refine generatedSetoid_map (kinkDown e) (fun w => ?_) (fun w => ?_) hab
      · obtain ⟨k₀, k₁⟩ := cutStep_kink hk
        show T (kinkDown e w) (kinkDown e (D.cutStep (c, s + 2) w))
        rcases w with x | u
        · rcases slot_cases (s := s) he x with ⟨y, hy⟩ | ⟨hx, hr⟩
          · rw [show inl x = kinkLift s e c (inl y) from congrArg inl hy.symm]
            rw [kinkDown_lift he]
            exact .rel _ _ (.inl rfl)
          · obtain ⟨x₁, r⟩ := x
            simp only at hx hr
            subst hx
            rw [kinkDown_inl_self he]
            rcases hr with rfl | rfl | rfl | rfl
            · rw [k₀, kinkDown_inl_self he]
            · rw [k₁, kinkDown_inl_self he]
            · rw [cutStep_inl_self]; exact .refl _
            · exact .rel _ _ (.inl rfl)
        · match u with
          | 0 => exact .rel _ _ (.inl rfl)
          | 1 =>
            show T (inr 1) (kinkDown e (inl (c, s + 2)))
            rw [kinkDown_inl_self he]
      · rcases w with x | u
        · by_cases hx : ∃ y, e y = x.1
          · obtain ⟨y, hy⟩ := hx
            obtain ⟨x₁, r⟩ := x
            obtain rfl : e y = x₁ := hy
            show T (kinkDown e (kinkLift s e c (inl (y, r))))
              (kinkDown e (kinkLift s e c (inl (y, r + 2))))
            rw [kinkDown_lift he, kinkDown_lift he]
            exact .rel _ _ (.inr rfl)
          · have h0 : ∀ r, kinkDown e (inl (x.1, r)) = inr 1 := fun r => dif_neg hx
            show T (kinkDown e (inl (x.1, x.2))) (kinkDown e (inl (x.1, x.2 + 2)))
            rw [h0, h0]
        · exact .refl _
    rcases (cutAt hD (c, s + 2)).connected (kinkLift s e c z) with h | h
    · exact .inl (kinkDown_lift (s := s) he z ▸ hT _ _ h)
    · exact .inr (kinkDown_lift (s := s) he z ▸ hT _ _ h)

/-- The cut without the kink is the cut with the kink, the kink taken out. -/
theorem isKinkRemoval_cutErased :
    CutDiagram.IsKinkRemoval (cutAt hD (c, s + 2)) (cutErased hD hk he) c s e where
  loop := (cutStep_kink hk).1
  end_one := rfl
  injective := he.injective
  mem_range x := (he.mem_range x).trans Finset.mem_singleton.not
  edge_lift z := (kinkLift_kinkDown_cutStep hk he z).symm

include hk in
/-- Through the kink the strand leaves where it entered. -/
theorem throughSetoid_kink :
    D.throughSetoid {c} (D.edge (c, s + 2)) (D.edge (c, s + 3)) := by
  have h : ∀ r, D.throughSetoid {c} (c, r) (c, r + 2) := fun r =>
    .rel _ _ (.inr (by simp [passThrough, opposite]))
  have hr : s + 2 + 2 = s ∧ s + 1 + 2 = s + 3 := by clear * -; revert s; decide
  refine .trans _ _ _ (.symm _ _ (.rel _ _ (.inl rfl))) (.trans _ _ _ ?_ (.rel _ _ (.inl rfl)))
  have h1 := h (s + 2)
  have h2 := h (s + 1)
  rw [hr.1] at h1
  rw [hr.2] at h2
  exact .trans _ _ _ h1 (.trans _ _ _ (.rel _ _ (.inl hk)) h2)

/-- Joining the ends of the cut without the kink gives the erased diagram. -/
theorem closeEdge_cutErased (x : Fin D'.numCrossings × Fin 4) :
    (cutErased hD hk he).closeEdge x = D'.edge x := by
  set K := cutErased hD hk he
  have hlift : ∀ z, D.cutStep (c, s + 2) (kinkLift s e c z) = kinkLift s e c (K.edge z) :=
    fun z => (kinkLift_kinkDown_cutStep hk he z).symm
  have hy : ∀ z, K.edge (inr 0) = inl z → D.edge (c, s + 2) = Prod.map e id z := fun z hz =>
    inl_injective ((hlift (inr 0)).trans (congrArg (kinkLift s e c) hz))
  have hq : ∀ z, K.edge (inr 1) = inl z → D.edge (c, s + 3) = Prod.map e id z := fun z hz =>
    cutStep_inl_eq ((hlift (inr 1)).trans (congrArg (kinkLift s e c) hz))
  have hx' : K.edge (K.edge (inl x)) = inl x := K.edge_edge _
  rcases hx : K.edge (inl x) with z | u
  · rw [show (cutErased hD hk he).closeEdge x = z by
      show Sum.elim id _ (K.edge (inl x)) = z
      rw [hx]; rfl]
    exact (he.edge_eq (fun h => K.edge_ne (inl x) (hx.trans (congrArg inl h)))
      (.rel _ _ (.inl (cutStep_inl_eq ((hlift (inl x)).trans
        (congrArg (kinkLift s e c) hx)))))).symm
  rw [hx] at hx'
  have hne : ∀ v, K.edge (inr u.rev) ≠ inr v := fun v hu => by
    have h := K.edge_edge (inr u.rev)
    rw [hu] at h
    have h2 : ∀ a b c : Fin 2, a ≠ b → c ≠ b → a = c := by decide
    have h3 : v = u := h2 v u.rev u (fun e => K.edge_ne _ (hu.trans (congrArg inr e))) (by
      clear * -; revert u; decide)
    rw [h3, hx'] at h
    exact inl_ne_inr h
  rcases hu : K.edge (inr u.rev) with z | v
  swap
  · exact absurd hu (hne v)
  rw [show (cutErased hD hk he).closeEdge x = z by
    show Sum.elim id (fun u => Sum.elim id _ (K.edge (inr (Fin.rev u)))) (K.edge (inl x)) = z
    rw [hx]
    show Sum.elim id _ (K.edge (inr u.rev)) = z
    rw [hu]; rfl]
  refine (he.edge_eq (fun h => ?_) ?_).symm
  · have h' : inr u = inr u.rev :=
      K.edge.injective (hx'.trans ((congrArg inl h.symm).trans hu.symm))
    have h2 : ∀ u : Fin 2, u ≠ u.rev := by decide
    exact h2 u (inr_injective h')
  · match u with
    | 0 => rw [← hy x hx', ← hq z hu]; exact throughSetoid_kink hk
    | 1 => rw [← hq x hx', ← hy z hu]; exact .symm _ _ (throughSetoid_kink hk)

end Kink

end Canon.UnorientedDiagram

end
