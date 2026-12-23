/-
Markov's theorem for polygonal links: a generic slide does not change the class of a link.
-/
import Canon.Lemmas.PLMarkov.GTrick

/-!
# The slide lemma

The analysis of the events of a slide in `Canon.Lemmas.PLMarkov.Event` and
`Canon.Lemmas.PLMarkov.GTrick` rests on a short list of facts about the classes of polygonal
links with respect to a Markov relation.

* `PolyLink.classCalculus`: these facts hold for every Markov relation.
* `PolyLink.GenericSlideStep.sameClass`: a generic slide does not change the class of a link.
* `PolyLink.MarkovRel.class_of_genericSlideStep`: the same, for the members of the class.
-/

open Set Filter Topology

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop}

/-- **The calculus of classes holds for every Markov relation**: two resolutions of a link are
related, resolutions exist, subdivisions of positive edges and triangle moves of a positive edge
into a positive and a negative edge keep the class, and the class is continuous in families. -/
theorem classCalculus (hE : MarkovRel E) : ClassCalculus E where
  rel := fun hQ hg h h' => Resolves.rel hE hQ hg h h'
  exists_resolves := fun hQ hg => exists_resolves hQ hg
  subdiv := fun hQ hg hrot hpos hC => sameClass_of_subdiv hE hQ hg hrot hpos hC
  triMove := fun hQ hg hrot hpos hC hfree hsign => by
    have hAC : cross2 _ _ ≠ 0 := left_ne_zero_of_mul hsign.ne
    have hCB : cross2 _ _ ≠ 0 := right_ne_zero_of_mul hsign.ne
    refine sameClass_of_triMove hE hQ hg hrot hpos hC hfree hAC hCB ?_
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact absurd (mul_nonneg_of_nonpos_of_nonpos hcon.1 hcon.2) (not_le.2 hsign)
  eventually := fun Q i L hlen hcont s₀ R₀ hemb h =>
    Class.eventually hE ((ContFamily.const Q).update i ⟨hlen, hcont⟩) hemb h

/-- **The slide lemma.**  A generic slide does not change the class of a link with respect to a
Markov relation: the class is locally constant along the slide, also at the parameters at which
an edge at the sliding vertex lies in a plane through the axis, and the parameters at which the
link is in general position with respect to the axis form a dense set that contains the two
ends. -/
theorem GenericSlideStep.sameClass (hE : MarkovRel E) {Q Q' : PolyLink n}
    (h : GenericSlideStep Q Q') : SameClass E Q Q' := by
  have H := classCalculus hE
  obtain ⟨i, A, V, V', B, l, hrot, hrot', hother, hemb, hgen, hgen', hς, hres, hvol⟩ := h
  have hR₀ : Rot Q (Function.update Q i (A :: V :: B :: l)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hrot
    · rw [Function.update_of_ne hj]
  have hR₁ : Rot Q' (Function.update Q i (A :: V' :: B :: l)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hrot'
    · rw [Function.update_of_ne hj, hother j hj]
  have hemb₀ : Embedded (Function.update Q i (A :: V :: B :: l)) := by
    have h0 := hemb 0 (left_mem_Icc.2 zero_le_one)
    rwa [AffineMap.lineMap_apply_zero] at h0
  have hemb₁ : Embedded (Function.update Q i (A :: V' :: B :: l)) := by
    have h1 := hemb 1 (right_mem_Icc.2 zero_le_one)
    rwa [AffineMap.lineMap_apply_one] at h1
  have hQ : Q.Embedded := hR₀.symm.embedded hemb₀
  have hQ' : Q'.Embedded := hR₁.symm.embedded hemb₁
  have hg₀ : AxisGeneric (Function.update Q i (A :: V :: B :: l)) := hR₀.axisGeneric hgen
  have hg₁ : AxisGeneric (Function.update Q i (A :: V' :: B :: l)) := hR₁.axisGeneric hgen'
  obtain ⟨-, -, hrest, hrest'⟩ := (axisGeneric_update_cons₃ Q i A V B l).1 hg₀
  refine (hR₀.sameClass hE hQ).trans (SameClass.trans ?_ (hR₁.sameClass hE hQ').symm)
  exact sameClass_of_slide hg₀ hg₁ fun τ₀ hτ₀ =>
    exists_forall_sameClass_of_slide H hE hemb hvol hrest hrest' hς hres
      (fun τ₁ hτ₁ hf hg =>
        sameClass_of_radial_neg_fst H hE hemb hvol hrest hrest' hς hres hτ₁ hf hg)
      (fun τ₁ hτ₁ hg hf =>
        sameClass_of_radial_neg_snd H hE hemb hvol hrest hrest' hς hres hτ₁ hg hf) hτ₀

/-- A generic slide carries every member of the class of a link to the class of the result. -/
theorem MarkovRel.class_of_genericSlideStep (hE : MarkovRel E) (Q Q' : PolyLink n)
    (h : GenericSlideStep Q Q') (R₀ : PolyLink n) (hc : Class E Q R₀) : Class E Q' R₀ :=
  (h.sameClass hE R₀).1 hc

end PolyLink
