/-
Surgeries on the bindings of an open book with a twist of an annulus and of the one without it.
-/
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.RefinedNotions.ClosedTwist.FibreCore
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SurgerySquare
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SharedSurgery
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy

/-!
# Surgery on the binding and a twist

An open book with a twist of an annulus is a surgery on the one without it.  The core of the twist
lies off thin tubes of the binding.  So surgery on such a tube of one book and on the same tube of
the other one gives manifolds that differ by surgery on the core, and off its dual knot their
fibrations have one class.

## Main results

* `RefinedNotions.ClosedTwist.exists_bindingSquare_of_tube`: a surgery that changes the angle in a
  solid torus.
* `RefinedNotions.ClosedTwist.exists_bindingSquare`: a twist.
-/

open Set Filter Function HeegaardFloer FloerAnalysis Manifold3 Knot Knot.Tube
open FurtherProofs.ContactClass
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- The core lies in the closed tube. -/
theorem core_mem_closedTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Link (𝓡 3) M 1} (T : Tube L) (t : ℝ) :
    L 0 t ∈ T.closedTube :=
  T.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, T.core 0 t⟩

/-- Off the binding the angle of an open book is a smooth submersion to the circle. -/
theorem contMDiffAt_of_isOpenBook {N : BasedThreeManifold} {L : Link (𝓡 3) N.carrier 1}
    {τ : N.carrier → ℂ} (h : IsSupportingOpenBook.IsOpenBook N.orientation L τ) (x : N.carrier)
    (hx : x ∉ range (L 0)) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ τ x ∧ ‖τ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ x ≠ 0 :=
  h.1 x (by rwa [iUnion_range_knot])

section Angles

variable {X X' Y Z : BasedThreeManifold} {K : Link (𝓡 3) X.carrier 1} {T : Tube K}
  {K' C : Link (𝓡 3) X'.carrier 1} {T' : Tube K'} {S : Tube C} {C₁ : Link (𝓡 3) Y.carrier 1}
  {S₁ : Tube C₁} {E₁ : DualTube X' Y T'} {E : DualTube X' X S} {E₃ : DualTube Y Z S₁}
  {E₄ : DualTube X Z T} {ρ : X.carrier → ℂ} {ρ' : X'.carrier → ℂ}

/-- **The extended angles in a square** of the surgeries on the bindings of two open books differ by
a function off the other dual knot, if the angles agree off a solid torus. -/
theorem exists_dualAngle_eq (Q : IsSurgerySquare E₁ E E₃ E₄)
    (hTS : Disjoint (range (T' 0)) (range (S 0))) {V : Tube E.knot}
    (hVK : Disjoint (range (V 0)) (range (K 0))) (hEρ : ∀ x ∉ V.closedTube, ρ' (E.toBase x) = ρ x)
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) (hT : IsPageFramed K ρ T)
    (hB' : IsSupportingOpenBook.IsOpenBook X'.orientation K' ρ') (hT' : IsPageFramed K' ρ' T') :
    ∃ v : Z.carrier → ℝ, ContinuousOn v (range (E₃.knot 0))ᶜ ∧ ∀ z ∉ range (E₃.knot 0),
      dualAngle E₄ ρ z = dualAngle E₁ ρ' (E₃.toBase z) * Complex.exp (v z * Complex.I) := by
  have hρ := contMDiffAt_of_isOpenBook hB
  have hρ' := contMDiffAt_of_isOpenBook hB'
  have h1 := norm_dualAngle E₄ hT fun x hx => (hρ x hx).2.1
  have h1' := norm_dualAngle E₁ hT' fun x hx => (hρ' x hx).2.1
  have h0' : ∀ y, dualAngle E₁ ρ' y ≠ 0 := fun y =>
    norm_ne_zero_iff.1 ((h1' y).trans_ne one_ne_zero)
  have hE₁₄ : ∀ p, E₃.toBase (E₄.tube 0 p) = E₁.tube 0 p := Q.symm.toBase_tube hTS.symm
  obtain ⟨L, V₁, hV₁⟩ := exists_carriedTube E₄ hVK
  obtain rfl : L = E₃.knot := Link.ext fun i t => by
    obtain rfl := Subsingleton.elim i 0
    refine E₄.toBase.injective ?_
    rw [← V₁.core, hV₁, V.core, ← E₃.tube.core, Q.toBase_tube hTS, E.tube.core]
  obtain ⟨v, hv, -, hvq⟩ := exists_angle_of_eq_one V₁
    (q := fun z => dualAngle E₄ ρ z / dualAngle E₁ ρ' (E₃.toBase z))
    ((contMDiff_dualAngle E₄ hT fun x hx => (hρ x hx).1).continuous.continuousOn.div
      ((contMDiff_dualAngle E₁ hT' fun x hx => (hρ' x hx).1).continuous.comp_continuousOn
        fun z hz => (E₃.contMDiffAt_toBase z hz).continuousAt.continuousWithinAt) fun z _ => h0' _)
    (fun z _ => by rw [norm_div, h1, h1', div_one]) fun z hz => by
      have hzV : E₄.toBase z ∉ V.closedTube := fun h => hz <| by
        obtain ⟨p, hp, hpz⟩ := V.mem_closedTube_iff_one.1 h
        exact V₁.mem_closedTube_iff_one.2 ⟨p, hp, E₄.toBase.injective ((hV₁ p).trans hpz)⟩
      rw [div_eq_one_iff_eq (h0' _)]
      by_cases hzK : z ∈ range (E₄.knot 0)
      · obtain ⟨t, rfl⟩ := hzK
        rw [← E₄.tube.core, hE₁₄, dualAngle_apply E₄ hT, dualAngle_apply E₁ hT']
      · have h2 : E₃.toBase z ∉ range (E₁.knot 0) := fun ⟨t, ht⟩ => hzK ⟨t, by
          rw [← E₁.tube.core, ← hE₁₄] at ht
          rw [← E₃.toBase.injective ht, E₄.tube.core]⟩
        rw [dualAngle_of_notMem E₄ hzK, dualAngle_of_notMem E₁ h2, Q.symm.toBase_eq z ?_,
          hEρ _ hzV]
        rintro (h | ⟨t, ht⟩)
        · obtain ⟨t, ht⟩ := (E.toBase_mem_core_iff _).1 h
          exact hzV (ht ▸ core_mem_closedTube V t)
        · rw [← T'.core, ← Q.toBase_first, T.core] at ht
          exact hzK ((E₄.toBase_mem_core_iff z).1 ⟨t, E.toBase.injective ht⟩)
  exact ⟨v, hv, fun z hz => by rw [← hvq z hz, mul_div_cancel₀ _ (h0' _)]⟩

end Angles

variable {X X' : BasedThreeManifold} {K : Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {K' : Link (𝓡 3) X'.carrier 1} {ρ' : X'.carrier → ℂ} {C : Link (𝓡 3) X'.carrier 1} {P : Tube C}

/-- A tube off the dual knot has the orientation of its image. -/
theorem preservesOrientation_of_toBase {S : Tube C} (E : DualTube X' X S) {T : Tube K}
    {T' : Tube K'} (hT : ∀ p, E.toBase (T 0 p) = T' 0 p) (hTE : ∀ p, T 0 p ∉ range (E.knot 0))
    (ho : T'.PreservesOrientation X'.orientation) : T.PreservesOrientation X.orientation :=
  fun i p => by
    obtain rfl := Subsingleton.elim i 0
    have h1 : E.toBase ∘ T 0 = T' 0 := funext hT
    exact (E.preservesAt_toBase _ (hTE p)).of_comp_left (h1 ▸ ho 0 p)
      ((E.contMDiffAt_toBase _ (hTE p)).mdifferentiableAt (by simp))
      ((T.contMDiff_self 0).contMDiffAt.mdifferentiableAt (by simp))

/-- **The tube of a binding** in the surgered manifold, off a solid torus that contains the change
of the angle. -/
theorem exists_pageTube {S : Tube C} (E : DualTube X' X S) (V : Tube E.knot)
    (hEK : ∀ t, E.toBase (K 0 t) = K' 0 t) (hEρ : ∀ x ∉ V.closedTube, ρ' (E.toBase x) = ρ x)
    {T' : Tube K'} (hT' : IsPageFramed K' ρ' T') (ho : T'.PreservesOrientation X'.orientation)
    (hw : X'.basepoint ∉ T'.closedTube) (hV : ∀ p, E.toBase.symm (T' 0 p) ∉ V.closedTube) :
    ∃ T : Tube K, (∀ p, E.toBase (T 0 p) = T' 0 p) ∧ IsPageFramed K ρ T ∧
      T.PreservesOrientation X.orientation ∧ X.basepoint ∉ T.closedTube := by
  obtain ⟨K₂, T, hT⟩ := exists_carriedTube E (S := T') (disjoint_left.2 (by
    rintro _ ⟨p, rfl⟩ h
    rw [← E.toBase.apply_symm_apply (T' 0 p), E.toBase_mem_core_iff] at h
    obtain ⟨t, ht⟩ := h
    exact hV p (ht ▸ core_mem_closedTube V t)))
  obtain rfl : K₂ = K := Link.ext fun i t => by
    obtain rfl := Subsingleton.elim i 0
    exact E.toBase.injective (by rw [← T.core, hT, T'.core, hEK])
  have hTV : ∀ p, T 0 p ∉ V.closedTube := fun p => by
    have h := hV p
    rwa [← hT, E.toBase.symm_apply_apply] at h
  refine ⟨T, hT, fun i t w hw => ?_, preservesOrientation_of_toBase E hT (fun p ⟨t, ht⟩ =>
    hTV p (ht ▸ core_mem_closedTube V t)) ho, fun h => hw ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    rw [← hEρ _ (hTV _), hT, hT' 0 t w hw]
  · obtain ⟨p, hp, hpx⟩ := T.mem_closedTube_iff_one.1 h
    exact T'.mem_closedTube_iff_one.2 ⟨p, hp, by rw [← hT, hpx, E.toBase_basepoint]⟩

/-- **The square of a twist** that changes the angle in a solid torus. -/
theorem exists_bindingSquare_of_tube (E : DualTube X' X (backTurn P)) (V : Tube E.knot)
    (hVK : Disjoint (range (V 0)) (range (K 0))) (hEV : ∀ p, E.tube 0 p ∈ V.closedTube)
    (hEK : ∀ t, E.toBase (K 0 t) = K' 0 t) (hEρ : ∀ x ∉ V.closedTube, ρ' (E.toBase x) = ρ x)
    (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    (hB' : IsSupportingOpenBook.IsOpenBook X'.orientation K' ρ')
    {U : Set X.carrier} (hU : U ∈ 𝓝ˢ K.carrier) :
    ∃ U' ∈ 𝓝ˢ K'.carrier, ∀ (S' : BindingSurgery X' K' ρ')
      (E₁ : DualTube X' S'.result S'.tube.1), range (S'.tube.1 0) ⊆ U' →
      (∀ y, E₁.toBase y ∉ S'.tube.1.closedTube → S'.fibration y = ρ' (E₁.toBase y)) →
      ∃ (S : BindingSurgery X K ρ) (E₄ : DualTube X S.result S.tube.1)
        (C₁ : Link (𝓡 3) S'.result.carrier 1) (P₁ : Tube C₁)
        (E₃ : DualTube S'.result S.result (backTurn P₁)),
        range (S.tube.1 0) ⊆ U ∧ IsSurgerySquare E₁ E E₃ E₄ ∧
        (∀ y, E₄.toBase y ∉ S.tube.1.closedTube →
          S.cobordism.bordism.outEnd y = S.cylinder (E₄.toBase y, 1)) ∧
        (∀ p, P 0 p ∉ S'.tube.1.closedTube) ∧ (∀ p, E₁.toBase (P₁ 0 p) = P 0 p) ∧
        ∃ v : S.result.carrier → ℝ, ContinuousOn v (range (E₃.knot 0))ᶜ ∧
          ∀ z ∉ range (E₃.knot 0),
            S.fibration z = S'.fibration (E₃.toBase z) * Complex.exp (v z * Complex.I) := by
  have hKV : ∀ t, K 0 t ∉ V.closedTube := fun t h => by
    obtain ⟨p, -, hp⟩ := V.mem_closedTube_iff_one.1 h
    exact disjoint_left.1 hVK ⟨p, hp⟩ (mem_range_self t)
  refine ⟨{y | E.toBase.symm y ∈ U ∩ V.closedTubeᶜ}, mem_nhdsSet_iff_forall.2 fun y hy => ?_,
    fun S' E₁ hS' hE₁ => ?_⟩
  · rw [K'.carrier_eq_range] at hy
    obtain ⟨t, rfl⟩ := hy
    refine (DualTube.contMDiffAt_symm E fun h => ?_).continuousAt.preimage_mem_nhds ?_
    · obtain ⟨s, hs⟩ := (E.toBase_mem_core_iff _).1 ((hEK t).symm ▸ h)
      exact hKV t (hs ▸ core_mem_closedTube V s)
    · rw [← hEK, E.toBase.symm_apply_apply]
      exact inter_mem (mem_nhdsSet_iff_forall.1 hU _ (K.carrier_eq_range ▸ mem_range_self t))
        (V.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds (hKV t))
  obtain ⟨ho, hw, -⟩ := S'.isTwoHandle
  obtain ⟨T, hT, hπT, hoT, hwT⟩ := exists_pageTube E V hEK hEρ S'.tube.2 ho hw fun p =>
    (hS' (mem_range_self p)).2
  obtain ⟨Z, ⟨E₄⟩⟩ := exists_dualTube T hoT fun ⟨t, ht⟩ => hwT (ht ▸ core_mem_closedTube T t)
  obtain ⟨u⟩ := nonempty_crossField E₄ hB hπT
  -- the tube of the core
  have hTS : Disjoint (range (S'.tube.1 0)) (range (backTurn P 0)) := disjoint_left.2 <| by
    rintro _ ⟨p, rfl⟩ h
    rw [← E.toBase.apply_symm_apply (S'.tube.1 0 p)] at h
    obtain ⟨q, hq⟩ := (E.toBase_mem_range_iff _).1 h
    exact (hS' (mem_range_self p)).2 (hq ▸ hEV q)
  have hPT : ∀ p, P 0 p ∉ S'.tube.1.closedTube := fun ⟨t, w⟩ h => by
    obtain ⟨q, -, hq⟩ := S'.tube.1.mem_closedTube_iff_one.1 h
    refine disjoint_left.1 hTS ⟨q, hq⟩
      ⟨(-t, Complex.exp (-(t * Complex.I)) * starRingEnd ℂ w), ?_⟩
    rw [backTurn, twist_apply, rev_apply, ← mul_assoc, ← Complex.exp_add]
    simp
  obtain ⟨C₂, S₁, E₃, Q⟩ := exists_isSurgerySquare E₁ E E₄ hT hTS fun ⟨t, ht⟩ =>
    hw (ht ▸ core_mem_closedTube S'.tube.1 t)
  obtain ⟨C₁, P₁, hP₁⟩ := exists_carriedTube E₁ (S := P) <| disjoint_left.2 <| by
    rintro _ ⟨p, rfl⟩ ⟨t, ht⟩
    exact hPT p (ht ▸ core_mem_closedTube S'.tube.1 t)
  obtain rfl : C₂ = C₁.reverse := Link.ext fun i t => by
    obtain rfl := Subsingleton.elim i 0
    refine E₁.toBase.injective ?_
    rw [← S₁.core, Q.toBase_second, (backTurn P).core, Link.reverse_apply, Link.reverse_apply,
      ← P₁.core, hP₁, P.core]
  obtain rfl : S₁ = backTurn P₁ := Tube.ext fun i p => by
    obtain rfl := Subsingleton.elim i 0
    exact E₁.toBase.injective ((Q.toBase_second p).trans (hP₁ _).symm)
  -- the fibrations
  obtain ⟨v', hv', hfv⟩ := exists_fibration_eq S' (contMDiffAt_of_isOpenBook hB') E₁ hE₁
  obtain ⟨v, hv, hvq⟩ := exists_dualAngle_eq Q hTS hVK hEρ hB hπT hB' S'.tube.2
  have key : ∀ z ∉ range (E₃.knot 0), dualAngle E₄ ρ z = S'.fibration (E₃.toBase z) *
      Complex.exp ((v z - v' (E₃.toBase z) : ℝ) * Complex.I) := fun z hz => by
    rw [hfv, mul_assoc, ← Complex.exp_add, Complex.ofReal_sub, ← add_mul, add_sub_cancel, hvq z hz]
  refine ⟨dualSurgery E₄ hB hoT hπT hwT u, E₄, C₁, P₁, E₃, ?_, Q, fun y hy => ?_, hPT, hP₁,
    fun z => v z - v' (E₃.toBase z), hv.sub (hv'.comp_continuousOn fun z hz =>
    (E₃.contMDiffAt_toBase z hz).continuousAt.continuousWithinAt), key⟩
  · rintro _ ⟨p, rfl⟩
    have h := (hS' (mem_range_self p)).1
    rwa [← hT, E.toBase.symm_apply_apply] at h
  · exact (traceBordism_outEnd T E₄ y).trans
      (traceOut_of_notMem_closedTube T E₄ fun h => hy ((E₄.toBase_mem_closedTube_iff y).2 h))

variable {T : Tube K} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} {T' : Tube K'}
  {H' : ℝ → X'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {A : ℂ → X.carrier} {ι : X.carrier → X'.carrier}

/-- **The square of a twist.**  A surgery on a thin tube of the binding of the book without the
twist, and one on the same tube of the book with the twist. -/
theorem exists_bindingSquare (h : IsTurnedBook X.orientation T ρ H)
    (hA : IsTwistAnnulus X.orientation K ρ A) (h' : IsTurnedBook X'.orientation T' ρ' H')
    (hR : IsUntwisted X.orientation T ρ H X'.orientation T' ρ' H' A ι)
    (hw : X.basepoint ∉ sweep H A '' (Ioo (-π) 0 ×ˢ ring))
    (E : DualTube X' X (backTurn P)) {V : Tube E.knot}
    (hV : ∀ p, V 0 p ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring)) (hEV : ∀ p, E.tube 0 p ∈ V.closedTube)
    (hEι : ∀ q ∉ V.closedTube, E.toBase q = ι q)
    (hC : ∀ t, C 0 t = H' (-(π / 2)) (ι (A (3 / 2 * Circle.exp t))))
    (hP : ∀ t w, ρ' (P 0 (t, w)) = Complex.I *
      Complex.exp (Complex.I * (radialShrink 1 (2 * radialShrink 1 w)).re))
    {U : Set X.carrier} (hU : U ∈ 𝓝ˢ K.carrier) :
    X'.basepoint ∉ (backTurn P).closedTube ∧ ∃ U' ∈ 𝓝ˢ K'.carrier,
    ∀ (S' : BindingSurgery X' K' ρ') (E₁ : DualTube X' S'.result S'.tube.1),
      range (S'.tube.1 0) ⊆ U' → (∀ y, E₁.toBase y ∉ S'.tube.1.closedTube →
        S'.cobordism.bordism.outEnd y = S'.cylinder (E₁.toBase y, 1)) →
      ∃ (S : BindingSurgery X K ρ) (E₄ : DualTube X S.result S.tube.1)
        (C₁ : Link (𝓡 3) S'.result.carrier 1) (P₁ : Tube C₁)
        (E₃ : DualTube S'.result S.result (backTurn P₁)),
        range (S.tube.1 0) ⊆ U ∧ Disjoint S'.tube.1.closedTube (backTurn P).closedTube ∧
        IsSurgerySquare E₁ E E₃ E₄ ∧
        (∀ y, E₄.toBase y ∉ S.tube.1.closedTube →
          S.cobordism.bordism.outEnd y = S.cylinder (E₄.toBase y, 1)) ∧
        (∀ p, E₁.toBase (P₁ 0 p) = P 0 p) ∧ S'.result.basepoint ∉ (backTurn P₁).closedTube ∧
        (∀ t w, S'.fibration (P₁ 0 (t, w)) = Complex.I *
          Complex.exp (Complex.I * (radialShrink 1 (2 * radialShrink 1 w)).re)) ∧
        IsConnected ({y | S'.fibration y = Complex.I} \ range (C₁ 0)) ∧
        ∃ v : S.result.carrier → ℝ, ContinuousOn v (range (E₃.knot 0))ᶜ ∧
          ∀ z ∉ range (E₃.knot 0),
            S.fibration z = S'.fibration (E₃.toBase z) * Complex.exp (v z * Complex.I) := by
  have hVA : ∀ x ∈ V.closedTube, x ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring) := fun x hx => by
    obtain ⟨p, -, rfl⟩ := V.mem_closedTube_iff_one.1 hx
    exact hV p
  have hwP : X'.basepoint ∉ (backTurn P).closedTube := fun hc => by
    rw [← E.toBase_basepoint, E.toBase_mem_closedTube_iff, E.tube.mem_closedTube_iff_one] at hc
    obtain ⟨p, -, hp⟩ := hc
    exact hw (hVA _ (hp ▸ hEV p))
  have hVK : Disjoint (range (V 0)) (range (K 0)) := disjoint_left.2 (by
    rintro _ ⟨p, rfl⟩ hK
    obtain ⟨q, hq, hqp⟩ := hV p
    exact hA.sweep_notMem h.isPageTurn hq.2 (K.carrier_eq_range ▸ hqp ▸ hK))
  have hEK : ∀ t, E.toBase (K 0 t) = K' 0 t := fun t => by
    rw [hEι _ fun hc => ?_, ← T.core, ← hR.tube_apply, T'.core]
    obtain ⟨p, -, hp⟩ := V.mem_closedTube_iff_one.1 hc
    exact disjoint_left.1 hVK ⟨p, hp⟩ (mem_range_self t)
  obtain ⟨U', hU', hS⟩ := exists_bindingSquare_of_tube E V hVK hEV hEK
    (fun x hx => by rw [hEι x hx, hR.angle_apply]) h.isOpenBook h'.isOpenBook hU
  refine ⟨hwP, U', hU', fun S' E₁ hS' hE₁ => ?_⟩
  have hf : ∀ y, E₁.toBase y ∉ S'.tube.1.closedTube → S'.fibration y = ρ' (E₁.toBase y) :=
    fun y hy => S'.isExtended.2.2 _ hy y (hE₁ y hy)
  obtain ⟨S, E₄, C₁, P₁, E₃, hSU, Q, hE₄, hPT, hP₁, hv⟩ := hS S' E₁ hS' hf
  have hC₁ : ∀ t, E₁.toBase (C₁ 0 t) = C 0 t := fun t => by rw [← P₁.core, hP₁, P.core]
  have hC' : range (C 0) = H' (-(π / 2)) '' (ι ∘ A '' Metric.sphere 0 (3 / 2)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, ⟨3 / 2 * Circle.exp t, by simp, rfl⟩, (hC t).symm⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have e : 3 / 2 * (Circle.exp z.arg : ℂ) = z := by
        simpa [mem_sphere_zero_iff_norm.1 hz] using Complex.norm_mul_exp_arg_mul_I z
      exact ⟨z.arg, (hC _).trans (by rw [e]; rfl)⟩
  refine ⟨S, E₄, C₁, P₁, E₃, hSU, disjoint_right.2 fun x hx hx' => ?_, Q, hE₄, hP₁,
    fun hc => hwP ?_, fun t w => ?_, ?_, hv⟩
  · rw [closedTube_backTurn] at hx
    obtain ⟨p, -, rfl⟩ := P.mem_closedTube_iff_one.1 hx
    exact hPT p hx'
  · rw [closedTube_backTurn] at hc ⊢
    obtain ⟨p, hp, hpx⟩ := P₁.mem_closedTube_iff_one.1 hc
    exact P.mem_closedTube_iff_one.2 ⟨p, hp, by rw [← hP₁, hpx, E₁.toBase_basepoint]⟩
  · rw [hf _ (by rw [hP₁]; exact hPT _), hP₁, hP]
  · have h1 := isConnected_fibration_diff h' (hR.isTwistAnnulus h hA hA) S' E₁ hE₁ fun z hz => by
      obtain ⟨t, ht⟩ := hC'.ge ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, rfl⟩
      rw [← ht, ← P.core]
      exact hPT _
    rw [← hC'] at h1
    convert h1 using 2
    ext y
    exact ⟨fun ⟨t, ht⟩ => ⟨t, by rw [← ht, hC₁]⟩,
      fun ⟨t, ht⟩ => ⟨t, E₁.toBase.injective (by rw [hC₁, ht])⟩⟩

end RefinedNotions.ClosedTwist
