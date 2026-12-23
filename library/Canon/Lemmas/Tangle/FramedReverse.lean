import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramingPairs
import Canon.Lemmas.Tangle.ProductWords

/-!
# Reversing components of a framed tangle

The framed tangle `T.reverse s r` is `T` with some of its arcs and closed curves run backwards,
the framing vectors staying where they are.  Reversal is compatible with changes of
parametrisation, rescalings and smooth families, so an isotopy between two framed tangles can
be run with any components of the first reversed.  For tangles without closed curves the end
words fix the directions of all arcs, so an isotopy between two framed tangles gives an isotopy
between any two framed tangles with the same framing pairs and with matching end words: a
relation proved for one choice of directions of the strands holds for all of them.

## Main results

* `TangleB.IsReparam.eq_false_of_reverse_of_faceWord_eq`: a tangle that has the end words of
  another one, and is that one with some components reversed, has no arc reversed.
* `FramedTangleB.reverse`: the framed tangle with some components reversed.
* `FramedTangleB.FixedEndIsotopic.exists_reverse`, `FramedTangleB.IsotopicB.exists_reverse`,
  `FramedTangleB.FreeEndIsotopic.exists_reverse`: isotopies with components reversed.
* `FramedTangleB.exists_isReparam_reverse_of_pairs_eq`: framed tangles with the same framing
  pairs differ by reversals and a change of parametrisation.
* `FramedTangleB.FixedEndIsotopic.transfer`, `FramedTangleB.IsotopicB.transfer`,
  `FramedTangleB.FreeEndIsotopic.transfer`: transfer of an isotopy to other directions of the
  strands.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The velocity of a curve after the parameter change `negParam` is the velocity of the curve
at the new parameter, reversed when the parameter is. -/
theorem deriv_comp_negParam (b : Bool) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    deriv (fun t => γ (negParam b t)) t =
      (if b then (-1 : ℝ) else 1) • deriv γ (negParam b t) := by
  cases b
  · simp [negParam]
  · show deriv (fun t => γ (-t)) t = (-1 : ℝ) • deriv γ (-t)
    rw [deriv_comp_neg, neg_one_smul]

/-- A change of parametrisation between two tangles, conjugated by the reversals, is a change
of parametrisation between the first tangle with some components reversed and the second with
the matching components reversed. -/
theorem IsReparamVia.reverse {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).IsReparamVia (T'.reverse (fun i => s (σ.symm i)) fun j => r (τ.symm j)) σ τ
      (fun i t => revParam (s i) (φ i (revParam (s i) t)))
      fun j t => negParam (r j) (ψ j (negParam (r j) t)) := by
  refine IsReparamVia.of_forall h.width_eq h.height_eq
    (fun i => ⟨(h.arc_diffeo i).revParam_conj _, ?_, ?_, fun t ht => ?_⟩)
    (fun j => ⟨(h.circle_diffeo j).negParam_conj _, fun t => ?_, fun t => ?_⟩)
  · cases s i
    · exact h.arc_zero i
    · show 1 - φ i (1 - 0) = 0
      rw [sub_zero, h.arc_one i, sub_self]
  · cases s i
    · exact h.arc_one i
    · show 1 - φ i (1 - 1) = 1
      rw [sub_self, h.arc_zero i, sub_zero]
  · show T'.arc (σ i) (revParam (s (σ.symm (σ i))) t) =
      T.arc i (revParam (s i) (revParam (s i) (φ i (revParam (s i) t))))
    rw [Equiv.symm_apply_apply, revParam_revParam]
    exact h.arc_eq i (revParam_mem_Icc (s i) ht)
  · cases r j
    · exact h.circle_add_one j t
    · show -ψ j (-(t + 1)) = -ψ j (-t) + 1
      have e := h.circle_add_one j (-(t + 1))
      have e' : -(t + 1) + 1 = -t := by ring
      rw [e'] at e
      rw [e]
      ring
  · show T'.circle (τ j) (negParam (r (τ.symm (τ j))) t) =
      T.circle j (negParam (r j) (negParam (r j) (ψ j (negParam (r j) t))))
    rw [Equiv.symm_apply_apply, negParam_negParam]
    exact h.circle_eq j _

/-- Two lists of real numbers that increase strictly and have the same members are equal. -/
theorem list_eq_of_pairwise_lt {l₁ l₂ : List ℝ} (h₁ : l₁.Pairwise (· < ·))
    (h₂ : l₂.Pairwise (· < ·)) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  have n₁ : l₁.Nodup := h₁.imp ne_of_lt
  have n₂ : l₂.Nodup := h₂.imp ne_of_lt
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => absurd hab (lt_asymm hba))
    h₁ h₂ ((List.perm_ext_iff_of_nodup n₁ n₂).2 h)

/-- The end points of a tangle with some components reversed, up to a change of
parametrisation, are the end points of the tangle. -/
theorem IsReparam.exists_arc_end_iff_of_reverse {T T' : TangleB a c} {s : Fin a → Bool}
    {r : Fin c → Bool} (h : (T.reverse s r).IsReparam T') (p : ℝ × ℝ × ℝ) :
    (∃ k, T'.arc k 0 = p ∨ T'.arc k 1 = p) ↔ ∃ k, T.arc k 0 = p ∨ T.arc k 1 = p := by
  obtain ⟨σ, τ, φ, ψ, hv⟩ := h
  have e0 : ∀ k, T'.arc (σ k) 0 = T.arc k (revParam (s k) 0) := fun k => by
    rw [hv.arc_eq k (left_mem_Icc.2 zero_le_one), hv.arc_zero k]
    rfl
  have e1 : ∀ k, T'.arc (σ k) 1 = T.arc k (revParam (s k) 1) := fun k => by
    rw [hv.arc_eq k (right_mem_Icc.2 zero_le_one), hv.arc_one k]
    rfl
  have key : ∀ k, (T'.arc (σ k) 0 = p ∨ T'.arc (σ k) 1 = p) ↔ (T.arc k 0 = p ∨ T.arc k 1 = p) := by
    intro k
    rw [e0, e1]
    cases s k
    · exact Iff.rfl
    · show (T.arc k (1 - 0) = p ∨ T.arc k (1 - 1) = p) ↔ _
      rw [sub_zero, sub_self]
      exact or_comm
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨k, rfl⟩ := σ.surjective k
    exact ⟨k, (key k).1 hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨σ k, (key k).2 hk⟩

/-- **The end words fix the directions of the arcs.**  If a tangle `T'` is, up to a change of
parametrisation, the tangle `T` with some components reversed, and `T'` has the words of `T` on
the top line and on the bottom line, then no arc is reversed. -/
theorem IsReparam.eq_false_of_reverse_of_faceWord_eq {T T' : TangleB a c} {s : Fin a → Bool}
    {r : Fin c → Bool} (h : (T.reverse s r).IsReparam T')
    (hword : ∀ top, T'.faceWord top = T.faceWord top) (i : Fin a) : s i = false := by
  by_contra hs
  have hsi : s i = true := by simpa using hs
  have hends := h.exists_arc_end_iff_of_reverse
  obtain ⟨σ, τ, φ, ψ, hv⟩ := h
  have hht : T'.height = T.height := hv.height_eq.symm
  obtain ⟨-, -, p3, p4⟩ := T.arc_zero_mem i
  obtain ⟨top, hp⟩ : ∃ top : Bool,
      T.arc i 0 = ((T.arc i 0).1, 0, if top = true then T.height else 0) := by
    rcases p4 with p4 | p4
    · exact ⟨false, Prod.ext rfl (Prod.ext p3 (by simpa using p4))⟩
    · exact ⟨true, Prod.ext rfl (Prod.ext p3 (by simpa using p4))⟩
  obtain ⟨L, hL, hmem, hw⟩ := T.exists_list_faceWord_eq_map_snd top
  obtain ⟨L', hL', hmem', hw'⟩ := T'.exists_list_faceWord_eq_map_snd top
  rw [hht] at hmem'
  -- the members of the two lists have the same first coordinates
  have hex : ∀ (S : TangleB a c) (M : List (ℝ × Bool)),
      (∀ x b, (x, b) ∈ M ↔
        ∃ k, S.arc k (if b = top then 0 else 1) = (x, 0, if top = true then T.height else 0)) →
      ∀ x, x ∈ M.map Prod.fst ↔ ∃ k, S.arc k 0 = (x, 0, if top = true then T.height else 0) ∨
        S.arc k 1 = (x, 0, if top = true then T.height else 0) := by
    intro S M hM x
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨x', b⟩, hm, rfl⟩
      obtain ⟨k, hk⟩ := (hM _ _).1 hm
      by_cases hb : b = top
      · rw [if_pos hb] at hk
        exact ⟨k, Or.inl hk⟩
      · rw [if_neg hb] at hk
        exact ⟨k, Or.inr hk⟩
    · rintro ⟨k, hk | hk⟩
      · exact ⟨(x, top), (hM _ _).2 ⟨k, by rw [if_pos rfl]; exact hk⟩, rfl⟩
      · exact ⟨(x, !top), (hM _ _).2 ⟨k, by
          rw [if_neg (by cases top <;> simp)]
          exact hk⟩, rfl⟩
  have hfst : L.map Prod.fst = L'.map Prod.fst :=
    list_eq_of_pairwise_lt (List.pairwise_map.2 hL) (List.pairwise_map.2 hL') fun x => by
      rw [hex T L hmem x, hex T' L' hmem' x, hends]
  have hsnd : L.map Prod.snd = L'.map Prod.snd := by rw [← hw, ← hw', hword top]
  have hLL : L = L' := by
    rw [← List.zip_unzip L, ← List.zip_unzip L', List.unzip_eq_map, List.unzip_eq_map, hfst, hsnd]
  -- in `T` the arc starts at the point, in `T'` it ends there
  have m1 : ((T.arc i 0).1, top) ∈ L := (hmem _ _).2 ⟨i, by rw [if_pos rfl]; exact hp⟩
  have m2 : ((T.arc i 0).1, !top) ∈ L := by
    rw [hLL]
    refine (hmem' _ _).2 ⟨σ i, ?_⟩
    rw [if_neg (by cases top <;> simp), hv.arc_eq i (right_mem_Icc.2 zero_le_one), hv.arc_one i]
    show T.arc i (revParam (s i) 1) = _
    rw [hsi]
    show T.arc i (1 - 1) = _
    rw [sub_self]
    exact hp
  have hne : ((T.arc i 0).1, top) ≠ ((T.arc i 0).1, !top) := by
    intro e
    have := congrArg Prod.snd e
    cases top <;> simp at this
  exact hne (List.inj_on_of_nodup_map ((List.pairwise_map.2 hL).imp ne_of_lt) m1 m2 rfl)

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- The framed tangle obtained from `T` by reversing the orientation of the arcs `i` with `s i`
true and of the closed curves `j` with `r j` true: these components are run backwards, and the
framing vector at each point stays the same. -/
noncomputable def reverse (T : FramedTangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    FramedTangleB a c where
  toTangleB := T.toTangleB.reverse s r
  arcFrame i t := T.arcFrame i (TangleB.revParam (s i) t)
  circleFrame j t := T.circleFrame j (TangleB.negParam (r j) t)
  arcFrame_not_tangent i t ht k he := by
    have he' : T.arcFrame i (TangleB.revParam (s i) t) =
        k • deriv (fun t => T.arc i (TangleB.revParam (s i) t)) t := he
    rw [TangleB.deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t,
      smul_smul] at he'
    exact T.arcFrame_not_tangent i _ (TangleB.revParam_mem_Icc (s i) ht) _ he'
  arcFrame_zero i := by
    show T.arcFrame i (TangleB.revParam (s i) 0) = _
    cases s i
    · exact T.arcFrame_zero i
    · show T.arcFrame i (1 - 0) = _
      rw [sub_zero]
      exact T.arcFrame_one i
  arcFrame_one i := by
    show T.arcFrame i (TangleB.revParam (s i) 1) = _
    cases s i
    · exact T.arcFrame_one i
    · show T.arcFrame i (1 - 1) = _
      rw [sub_self]
      exact T.arcFrame_zero i
  arcFrame_contDiff i := (T.arcFrame_contDiff i).comp (TangleB.revParam_contDiff (s i))
  circleFrame_not_tangent j t k he := by
    have he' : T.circleFrame j (TangleB.negParam (r j) t) =
        k • deriv (fun t => T.circle j (TangleB.negParam (r j) t)) t := he
    rw [TangleB.deriv_comp_negParam, smul_smul] at he'
    exact T.circleFrame_not_tangent j _ _ he'
  circleFrame_periodic j t := by
    show T.circleFrame j (TangleB.negParam (r j) (t + 1)) =
      T.circleFrame j (TangleB.negParam (r j) t)
    cases r j
    · exact T.circleFrame_periodic j t
    · show T.circleFrame j (-(t + 1)) = T.circleFrame j (-t)
      rw [neg_add, ← sub_eq_add_neg, (T.circleFrame_periodic j).sub_eq]
  circleFrame_contDiff j := (T.circleFrame_contDiff j).comp (TangleB.negParam_contDiff (r j))

/-- The tangle under a reversed framed tangle is the reversed tangle. -/
theorem reverse_toTangle (T : FramedTangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).toTangleB = T.toTangleB.reverse s r :=
  rfl

/-- Reversing no component gives the framed tangle back. -/
theorem reverse_false (T : FramedTangleB a c) :
    T.reverse (fun _ => false) (fun _ => false) = T :=
  ext_of (TangleB.reverse_false _) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Reversing components does not change the pairs of a point of a framed tangle and the
framing vector there. -/
theorem pairs_reverse (T : FramedTangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = ((T.reverse s r).arc i t, (T.reverse s r).arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = ((T.reverse s r).circle j t, (T.reverse s r).circleFrame j t)} :
      Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)} := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact Or.inl ⟨i, _, TangleB.revParam_mem_Icc (s i) ht, rfl⟩
    · exact Or.inr ⟨j, _, rfl⟩
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · refine Or.inl ⟨i, _, TangleB.revParam_mem_Icc (s i) ht, ?_⟩
      show (T.arc i t, T.arcFrame i t) =
        (T.arc i (TangleB.revParam (s i) (TangleB.revParam (s i) t)),
          T.arcFrame i (TangleB.revParam (s i) (TangleB.revParam (s i) t)))
      rw [TangleB.revParam_revParam]
    · refine Or.inr ⟨j, TangleB.negParam (r j) t, ?_⟩
      show (T.circle j t, T.circleFrame j t) =
        (T.circle j (TangleB.negParam (r j) (TangleB.negParam (r j) t)),
          T.circleFrame j (TangleB.negParam (r j) (TangleB.negParam (r j) t)))
      rw [TangleB.negParam_negParam]

/-- A change of parametrisation between two framed tangles remains one after reversing
components of the first, if the matching components of the second are reversed as well. -/
theorem IsReparam.exists_reverse {T T' : FramedTangleB a c} (h : T.IsReparam T')
    (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ (s' : Fin a → Bool) (r' : Fin c → Bool), (T.reverse s r).IsReparam (T'.reverse s' r') := by
  obtain ⟨σ, τ, φ, ψ, hv, hA, hC⟩ := h
  refine ⟨fun i => s (σ.symm i), fun j => r (τ.symm j), σ, τ, _, _, hv.reverse s r,
    fun i t ht => ?_, fun j t => ?_⟩
  · show T'.arcFrame (σ i) (TangleB.revParam (s (σ.symm (σ i))) t) =
      T.arcFrame i (TangleB.revParam (s i) (TangleB.revParam (s i) (φ i (TangleB.revParam (s i) t))))
    rw [Equiv.symm_apply_apply, TangleB.revParam_revParam]
    exact hA i _ (TangleB.revParam_mem_Icc (s i) ht)
  · show T'.circleFrame (τ j) (TangleB.negParam (r (τ.symm (τ j))) t) =
      T.circleFrame j
        (TangleB.negParam (r j) (TangleB.negParam (r j) (ψ j (TangleB.negParam (r j) t))))
    rw [Equiv.symm_apply_apply, TangleB.negParam_negParam]
    exact hC j _

/-- A rescaling of a framed tangle is a rescaling of the framed tangle with some components
reversed onto the image with the same components reversed. -/
theorem IsRescaling.reverse {T T' : FramedTangleB a c} (h : T.IsRescaling T') (s : Fin a → Bool)
    (r : Fin c → Bool) : (T.reverse s r).IsRescaling (T'.reverse s r) := by
  obtain ⟨f, g, hv, hA, hC⟩ := h
  exact ⟨f, g, TangleB.IsRescalingVia.of_forall hv.diffeo_fst hv.diffeo_snd hv.fst_zero
    hv.fst_width hv.snd_zero hv.snd_height (fun i t => hv.arc_eq i _) (fun j t => hv.circle_eq j _),
    fun i t => hA i _, fun j t => hC j _⟩

/-- Reversing the same components in all members of a smooth family of framed tangles gives a
smooth family. -/
theorem IsSmoothFamily.reverse {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (s : Fin a → Bool) (r : Fin c → Bool) : IsSmoothFamily fun u => (F u).reverse s r :=
  ⟨TangleB.IsSmoothFamily.reverse hF.1 s r,
    fun i => (hF.2.1 i).comp
      (contDiff_fst.prodMk ((TangleB.revParam_contDiff (s i)).comp contDiff_snd)),
    fun j => (hF.2.2 j).comp
      (contDiff_fst.prodMk ((TangleB.negParam_contDiff (r j)).comp contDiff_snd))⟩

/-- A fixed-end isotopy between two framed tangles can be run with any components of the first
reversed: it ends at the second framed tangle with the matching components reversed. -/
theorem FixedEndIsotopic.exists_reverse {T T' : FramedTangleB a c} (h : T.FixedEndIsotopic T')
    (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ (s' : Fin a → Bool) (r' : Fin c → Bool),
      (T.reverse s r).FixedEndIsotopic (T'.reverse s' r') := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  obtain ⟨s₁, r₁, h0'⟩ := h0.exists_reverse s r
  obtain ⟨s₂, r₂, h1'⟩ := h1.exists_reverse s₁ r₁
  exact ⟨s₂, r₂, fun u => (F u).reverse s₁ r₁, hF.reverse s₁ r₁,
    TangleB.HasFixedEnds.reverse hE s₁ r₁, h0', h1'⟩

/-- An isotopy between two framed tangles can be run with any components of the first
reversed. -/
theorem IsotopicB.exists_reverse {T T' : FramedTangleB a c} (h : T.IsotopicB T')
    (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ (s' : Fin a → Bool) (r' : Fin c → Bool), (T.reverse s r).IsotopicB (T'.reverse s' r') := by
  obtain ⟨T₁, hr, hf⟩ := h
  obtain ⟨s', r', hf'⟩ := hf.exists_reverse s r
  exact ⟨s', r', T₁.reverse s r, hr.reverse s r, hf'⟩

/-- An isotopy with free ends between two framed tangles can be run with any components of the
first reversed. -/
theorem FreeEndIsotopic.exists_reverse {T T' : FramedTangleB a c} (h : T.FreeEndIsotopic T')
    (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ (s' : Fin a → Bool) (r' : Fin c → Bool),
      (T.reverse s r).FreeEndIsotopic (T'.reverse s' r') := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  obtain ⟨s₁, r₁, h0'⟩ := h0.exists_reverse s r
  obtain ⟨s₂, r₂, h1'⟩ := h1.exists_reverse s₁ r₁
  exact ⟨s₂, r₂, T₁.reverse s r, hr.reverse s r, fun u => (F u).reverse s₁ r₁,
    hF.reverse s₁ r₁, h0', h1'⟩

/-! ### Framed tangles with the same framing pairs -/

/-- Two framed tangles in one box with the same pairs of a point and the framing vector there
differ by reversals of some components and a change of parametrisation. -/
theorem exists_isReparam_reverse_of_pairs_eq {T T' : FramedTangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (hp : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T'.arc i t, T'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (T'.circle j t, T'.circleFrame j t)}) :
    ∃ (s : Fin a → Bool) (r : Fin c → Bool), (T.reverse s r).IsReparam T' := by
  have hc : T.carrier = T'.carrier := by rw [← T.image_fst_pairs, ← T'.image_fst_pairs, hp]
  obtain ⟨s, r, h⟩ := TangleB.exists_isReparam_reverse_of_carrier_eq hw hh hc
  exact ⟨s, r, isReparam_of_pairs_subset h (by rw [pairs_reverse, hp])⟩

/-- A framed tangle without closed curves that has the framing pairs of another one, in the
same box, and the end words of that one with some arcs reversed, is that one with these arcs
reversed, up to a change of parametrisation. -/
theorem isReparam_reverse_of_pairs_eq_of_words {a : ℕ} {V V' : FramedTangleB a 0}
    (s : Fin a → Bool) (r : Fin 0 → Bool) (hw : V.width = V'.width) (hh : V.height = V'.height)
    (hp : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V.arc i t, V.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V.circle j t, V.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V'.arc i t, V'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V'.circle j t, V'.circleFrame j t)})
    (hb : V'.botWord = (V.reverse s r).botWord) (ht : V'.topWord = (V.reverse s r).topWord) :
    (V.reverse s r).IsReparam V' := by
  obtain ⟨s₀, r₀, h⟩ := exists_isReparam_reverse_of_pairs_eq (T := V.reverse s r) (T' := V') hw hh
    (by rw [pairs_reverse]; exact hp)
  have h' : ((V.reverse s r).toTangleB.reverse s₀ r₀).IsReparam V'.toTangleB := by
    obtain ⟨σ, τ, φ, ψ, hv, -, -⟩ := h
    exact ⟨σ, τ, φ, ψ, hv⟩
  have hs₀ : s₀ = fun _ => false := funext fun i =>
    h'.eq_false_of_reverse_of_faceWord_eq (fun top => by cases top <;> assumption) i
  have hr₀ : r₀ = fun _ => false := funext fun j => j.elim0
  rw [hs₀, hr₀, reverse_false] at h
  exact h

/-! ### Transfer of isotopies to other directions of the strands -/

/-- **Transfer of a fixed-end isotopy to other directions of the strands.**  Let `U` be
fixed-end isotopic to `V`, framed tangles without closed curves.  If `U'` has the framing pairs
of `U`, `V'` has those of `V`, in the same boxes, and `U'` and `V'` have the same end words,
then `U'` is fixed-end isotopic to `V'`. -/
theorem FixedEndIsotopic.transfer {a : ℕ} {U V U' V' : FramedTangleB a 0}
    (h : U.FixedEndIsotopic V) (hUw : U.width = U'.width) (hUh : U.height = U'.height)
    (hU : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (U.arc i t, U.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (U.circle j t, U.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (U'.arc i t, U'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (U'.circle j t, U'.circleFrame j t)})
    (hVw : V.width = V'.width) (hVh : V.height = V'.height)
    (hV : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V.arc i t, V.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V.circle j t, V.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V'.arc i t, V'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V'.circle j t, V'.circleFrame j t)})
    (hb : U'.botWord = V'.botWord) (ht : U'.topWord = V'.topWord) : U'.FixedEndIsotopic V' := by
  obtain ⟨s, r, hU'⟩ := exists_isReparam_reverse_of_pairs_eq hUw hUh hU
  obtain ⟨s', r', hiso⟩ := h.exists_reverse s r
  have hfree := (hU'.symm.fixedEndIsotopic.trans hiso).isotopic.freeEndIsotopic
  exact hU'.symm.fixedEndIsotopic.trans (hiso.trans
    (isReparam_reverse_of_pairs_eq_of_words s' r' hVw hVh hV (hb.symm.trans hfree.botWord_eq)
      (ht.symm.trans hfree.topWord_eq)).fixedEndIsotopic)

/-- **Transfer of an isotopy to other directions of the strands.**  Let `U` be isotopic to `V`,
framed tangles without closed curves.  If `U'` has the framing pairs of `U`, `V'` has those of
`V`, in the same boxes, and `U'` and `V'` have the same end words, then `U'` is isotopic to
`V'`. -/
theorem IsotopicB.transfer {a : ℕ} {U V U' V' : FramedTangleB a 0}
    (h : U.IsotopicB V) (hUw : U.width = U'.width) (hUh : U.height = U'.height)
    (hU : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (U.arc i t, U.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (U.circle j t, U.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (U'.arc i t, U'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (U'.circle j t, U'.circleFrame j t)})
    (hVw : V.width = V'.width) (hVh : V.height = V'.height)
    (hV : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V.arc i t, V.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V.circle j t, V.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V'.arc i t, V'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V'.circle j t, V'.circleFrame j t)})
    (hb : U'.botWord = V'.botWord) (ht : U'.topWord = V'.topWord) : U'.IsotopicB V' := by
  obtain ⟨s, r, hU'⟩ := exists_isReparam_reverse_of_pairs_eq hUw hUh hU
  obtain ⟨s', r', hiso⟩ := h.exists_reverse s r
  have hfree := (hU'.symm.fixedEndIsotopic.isotopic.trans hiso).freeEndIsotopic
  exact hU'.symm.fixedEndIsotopic.isotopic.trans (hiso.trans
    (isReparam_reverse_of_pairs_eq_of_words s' r' hVw hVh hV (hb.symm.trans hfree.botWord_eq)
      (ht.symm.trans hfree.topWord_eq)).fixedEndIsotopic.isotopic)

/-- **Transfer of an isotopy with free ends to other directions of the strands.**  Let `U` be
isotopic with free ends to `V`, framed tangles without closed curves.  If `U'` has the framing
pairs of `U`, `V'` has those of `V`, in the same boxes, and `U'` and `V'` have the same end
words, then `U'` is isotopic with free ends to `V'`. -/
theorem FreeEndIsotopic.transfer {a : ℕ} {U V U' V' : FramedTangleB a 0}
    (h : U.FreeEndIsotopic V) (hUw : U.width = U'.width) (hUh : U.height = U'.height)
    (hU : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (U.arc i t, U.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (U.circle j t, U.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (U'.arc i t, U'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (U'.circle j t, U'.circleFrame j t)})
    (hVw : V.width = V'.width) (hVh : V.height = V'.height)
    (hV : ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V.arc i t, V.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V.circle j t, V.circleFrame j t)} :
          Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (V'.arc i t, V'.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (V'.circle j t, V'.circleFrame j t)})
    (hb : U'.botWord = V'.botWord) (ht : U'.topWord = V'.topWord) : U'.FreeEndIsotopic V' := by
  obtain ⟨s, r, hU'⟩ := exists_isReparam_reverse_of_pairs_eq hUw hUh hU
  obtain ⟨s', r', hiso⟩ := h.exists_reverse s r
  have hfree := hU'.symm.fixedEndIsotopic.isotopic.freeEndIsotopic.trans hiso
  exact hfree.trans
    (isReparam_reverse_of_pairs_eq_of_words s' r' hVw hVh hV (hb.symm.trans hfree.botWord_eq)
      (ht.symm.trans hfree.topWord_eq)).fixedEndIsotopic.isotopic.freeEndIsotopic

end FramedTangleB
