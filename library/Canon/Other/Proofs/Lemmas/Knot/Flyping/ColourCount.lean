import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipBound
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedColour
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The number of colours of a pushed state

The components of the pushed state off the link and the circles that the push leaves behind give
independent colours. The points in black faces of a state are those of the pushed state, the
joined and cancelled ones and twice those with their first side on the leaf.

## Main results

* `Canon.Flyping.Leaf.classCount_add_circles_le`
* `Canon.Flyping.Leaf.card_holeItem_pushed`
-/

namespace Canon.Flyping

open Relation

/-- A function kept by a first return through chords and joins is that of a function kept by the
chords and the joins, zero on the chains that no placed point meets. -/
theorem exists_extend_of_isFirstReturn {P X β : Type} [Finite P] [Zero β] {m J : Equiv.Perm P}
    {f : X → P} {g : Equiv.Perm X} (hg : IsFirstReturn (m.trans J) f g)
    (hm : ∀ p, m (m p) = p) (hJ : ∀ p, J (J p) = p) (hfix : ∀ x, J (f x) = f x) {u : X → β}
    (hu : ∀ x, u (g x) = u x) :
    ∃ U : P → β, (∀ p, U (m p) = U p ∧ U (J p) = U p) ∧ (∀ x, U (f x) = u x) ∧
      ∀ p, (∀ x, ¬ EqvGen (fun a b => m a = b ∨ J a = b) p (f x)) → U p = 0 := by
  classical
  let τ : Equiv.Perm P := m.trans J
  have hiter : ∀ n x y, τ^[n] (f x) = f y → u x = u y := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y h
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hg.injective h]
      obtain ⟨k, hk, hk', hj⟩ := hg.exists_iterate x
      have hkn : k ≤ n := not_lt.1 fun hlt => hj n hn hlt ⟨y, h.symm⟩
      rw [← hu x]
      refine ih (n - k) (by omega) _ _ ?_
      rw [← hk', ← Function.iterate_add_apply, Nat.sub_add_cancel hkn]
      exact h
  have hwd : ∀ x y, τ.SameCycle (f x) (f y) → u x = u y := fun x y h => by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact hiter n x y (by rwa [← Equiv.Perm.coe_pow])
  let U : P → β := fun p => if h : ∃ x, τ.SameCycle p (f x) then u h.choose else 0
  have hU : ∀ p x, τ.SameCycle p (f x) → U p = u x := fun p x h => by
    have he : ∃ x, τ.SameCycle p (f x) := ⟨x, h⟩
    simp only [U, dif_pos he]
    exact hwd _ _ (he.choose_spec.symm.trans h)
  have hcongr : ∀ p q, (∀ x, τ.SameCycle p (f x) ↔ τ.SameCycle q (f x)) → U p = U q :=
    fun p q h => by
      by_cases hp : ∃ x, τ.SameCycle p (f x)
      · obtain ⟨x, hx⟩ := hp
        rw [hU p x hx, hU q x ((h x).1 hx)]
      · have hq : ¬ ∃ x, τ.SameCycle q (f x) := fun ⟨x, hx⟩ => hp ⟨x, (h x).2 hx⟩
        simp only [U, dif_neg hp, dif_neg hq]
  have hconj : J * τ * J⁻¹ = τ⁻¹ := by
    refine Equiv.ext fun p => ((Equiv.symm_apply_eq _).2 ?_).symm
    simp [τ, Equiv.Perm.inv_def, hm, hJ,
      show J.symm p = J p from (Equiv.symm_apply_eq _).2 (hJ p).symm]
  have hswap : ∀ p x, τ.SameCycle p (f x) → τ.SameCycle (J p) (f x) := fun p x h => by
    have h' := h.conj (g := J)
    rw [hconj, Equiv.Perm.sameCycle_inv, hfix] at h'
    exact h'
  have hUJ : ∀ p, U (J p) = U p := fun p => hcongr _ _ fun x =>
    ⟨fun h => by simpa [hJ] using hswap _ x h, hswap p x⟩
  refine ⟨U, fun p => ⟨?_, hUJ p⟩, fun x => hU _ x (.refl _ _), fun p h => dif_neg ?_⟩
  · rw [show m p = J (τ p) from (hJ _).symm, hUJ]
    exact hcongr _ _ fun x => Equiv.Perm.sameCycle_apply_left
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
  refine h x (hn ▸ ?_)
  clear hn
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    refine .trans _ _ _ ih ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact .trans _ (m ((τ ^ n) p)) _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl))

namespace Leaf

open Module

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

/-- The components of the pushed state off the link and the circles left behind are at most one
more than the dimension of the colours. -/
theorem classCount_add_circles_le [Finite C] :
    classCount (fun a b => L.pushed.AnyStep a b ∨
        L.pushed.ReachesLink a ∧ L.pushed.ReachesLink b) +
      (Nat.card L.FaceCircle + Nat.card L.HoleCircle) ≤ finrank (ZMod 2) L.colours + 1 := by
  classical
  let P : State F := L.pushed
  let r : P.Point → P.Point → Prop := fun a b =>
    P.AnyStep a b ∨ P.ReachesLink a ∧ P.ReachesLink b
  have hreach : ∀ a b, EqvGen r a b → (P.ReachesLink a ↔ P.ReachesLink b) := fun a b h =>
    iff_of_eq <| Setoid.eqvGen_le (s := Setoid.ker P.ReachesLink) (fun a b h => propext <| by
      rcases h with h | ⟨ha, hb⟩
      · exact ⟨fun ⟨c, hc, he⟩ => ⟨c, hc, .trans _ _ _ (.symm _ _ (.rel _ _ h)) he⟩,
          fun ⟨c, hc, he⟩ => ⟨c, hc, .trans _ _ _ (.rel _ _ h) he⟩⟩
      · exact iff_of_true ha hb) h
  let Closed := {c : Quotient (EqvGen.setoid r) // ∀ a, ⟦a⟧ = c → ¬ P.ReachesLink a}
  have hone : classCount r ≤ Nat.card Closed + 1 := by
    let Open := {c : Quotient (EqvGen.setoid r) // ¬ ∀ a, ⟦a⟧ = c → ¬ P.ReachesLink a}
    have : Subsingleton Open := ⟨by
      rintro ⟨c, hc⟩ ⟨c', hc'⟩
      simp only [not_forall, not_not, exists_prop] at hc hc'
      obtain ⟨a, rfl, ha⟩ := hc
      obtain ⟨b, rfl, hb⟩ := hc'
      exact Subtype.ext (Quotient.sound (EqvGen.rel _ _ (.inr ⟨ha, hb⟩)))⟩
    calc classCount r = Nat.card Closed + Nat.card Open := by
          rw [← Nat.card_sum]
          exact Nat.card_congr (Equiv.sumCompl _).symm
      _ ≤ Nat.card Closed + 1 :=
          Nat.add_le_add_left (Finite.card_le_one_iff_subsingleton.2 this) _
  let val : P.Point → L.colours →ₗ[ZMod 2] ZMod 2
    | .inl (.inl p) =>
      (LinearMap.proj (L.origin p)).comp ((LinearMap.fst _ _ _).comp L.colours.subtype)
    | _ => 0
  let R : L.colours →ₗ[ZMod 2]
      (Closed → ZMod 2) × (L.FaceCircle → ZMod 2) × (L.HoleCircle → ZMod 2) :=
    (LinearMap.pi fun c => val c.1.out).prod
      ((LinearMap.pi fun c =>
          (LinearMap.proj c.1.out).comp ((LinearMap.fst _ _ _).comp L.colours.subtype)).prod
        (LinearMap.pi fun c =>
          (LinearMap.proj c.1.out).comp ((LinearMap.snd _ _ _).comp L.colours.subtype)))
  have hR : Function.Surjective R := by
    rintro ⟨φ, ψ, χ⟩
    let y : P.Point → ZMod 2 := fun a =>
      if h : ∀ b, (⟦b⟧ : Quotient (EqvGen.setoid r)) = ⟦a⟧ → ¬ P.ReachesLink b then
        φ ⟨⟦a⟧, h⟩ else 0
    have hy : ∀ a b, r a b → y a = y b := fun a b h => by
      have he : (⟦a⟧ : Quotient (EqvGen.setoid r)) = ⟦b⟧ := Quotient.sound (EqvGen.rel _ _ h)
      simp only [y]
      split_ifs with ha hb hb
      · exact congrArg φ (Subtype.ext he)
      · exact absurd (he ▸ ha) hb
      · exact absurd (he ▸ hb) ha
      · rfl
    have hy0 : ∀ a, P.IsBoundaryPoint a → y a = 0 := fun a ha =>
      dif_neg fun h => h a rfl ⟨a, ha, .refl _⟩
    obtain ⟨U, hU, hUx, hU0⟩ := exists_extend_of_isFirstReturn L.isFirstReturn_pushedMate
      S.faceMate_mate L.partner_partner (fun x => (L.origin_spec x).2)
      (u := fun p => y (.inl (.inl p))) fun p =>
        (hy _ _ (.inl (.inl (.inl ⟨p, rfl, rfl⟩)))).symm
    obtain ⟨V, hV, hVx, hV0⟩ := exists_extend_of_isFirstReturn L.isFirstReturn_pushedHoleMate
      S.holeMate_mate L.holePartner_holePartner
      (fun x => (L.holePartner_eq_self_iff (L.slotOrigin_spec _).1).1 ⟨x, rfl⟩)
      (u := fun q => y (.inl (L.pushedMarks.holeTop q))) fun q =>
        (hy _ _ (.inl (.inl (.inr (.inr ⟨q, rfl, rfl⟩))))).symm
    let a : S.FaceItem → ZMod 2 := fun p =>
      if h : ∀ p', (⟦p'⟧ : Quotient (EqvGen.setoid L.FaceChain)) = ⟦p⟧ →
          ¬ L.Curve (.inl p') ∧ ∀ x, L.origin x ≠ p' then ψ ⟨⟦p⟧, h⟩ else 0
    let b : S.HoleItem → ZMod 2 := fun q =>
      if h : ∀ q', (⟦q'⟧ : Quotient (EqvGen.setoid L.HoleChain)) = ⟦q⟧ →
          ¬ L.Curve (S.holeTop q') ∧ ∀ x, L.holeOrigin x ≠ q' then χ ⟨⟦q⟧, h⟩ else 0
    have ha : ∀ p p', L.FaceChain p p' → a p' = a p := fun p p' h => by
      have he : (⟦p⟧ : Quotient (EqvGen.setoid L.FaceChain)) = ⟦p'⟧ :=
        Quotient.sound (EqvGen.rel _ _ h)
      simp only [a]
      split_ifs with h₁ h₂ h₂
      · exact congrArg ψ (Subtype.ext he.symm)
      · exact absurd (he ▸ h₁) h₂
      · exact absurd (he ▸ h₂) h₁
      · rfl
    have hb : ∀ q q', L.HoleChain q q' → b q' = b q := fun q q' h => by
      have he : (⟦q⟧ : Quotient (EqvGen.setoid L.HoleChain)) = ⟦q'⟧ :=
        Quotient.sound (EqvGen.rel _ _ h)
      simp only [b]
      split_ifs with h₁ h₂ h₂
      · exact congrArg χ (Subtype.ext he.symm)
      · exact absurd (he ▸ h₁) h₂
      · exact absurd (he ▸ h₂) h₁
      · rfl
    have hcurve : ∀ p p', EqvGen L.FaceChain p p' → (L.Curve (.inl p) ↔ L.Curve (.inl p')) :=
      fun p p' h => iff_of_eq <| Setoid.eqvGen_le (s := Setoid.ker fun p => L.Curve (.inl p))
        (fun p p' h => propext <| by
          rcases h with rfl | rfl
          · exact (L.curve_faceMate p).symm
          · exact ⟨fun h => not_not.1 fun h' => (L.partner_partner p ▸ L.not_curve_partner h') h,
              fun h => not_not.1 fun h' => L.not_curve_partner h' h⟩) h
    have hcurve' : ∀ q q', EqvGen L.HoleChain q q' →
        (L.Curve (S.holeTop q) ↔ L.Curve (S.holeTop q')) :=
      fun q q' h => iff_of_eq <| Setoid.eqvGen_le (s := Setoid.ker fun q => L.Curve (S.holeTop q))
        (fun q q' h => propext <| by
          rcases h with rfl | rfl
          · exact (L.curve_holeMate q).symm
          · exact ⟨fun h => not_not.1 fun h' =>
                (L.holePartner_holePartner q ▸ L.not_curve_holePartner h') h,
              fun h => not_not.1 fun h' => L.not_curve_holePartner h' h⟩) h
    have hay : ∀ x, U (L.origin x) + a (L.origin x) = y (.inl (.inl x)) := fun x => by
      rw [show a (L.origin x) = 0 from dif_neg fun h => (h _ rfl).2 x rfl, add_zero]
      exact hUx x
    have hby : ∀ x, V (L.holeOrigin x) + b (L.holeOrigin x) =
        y (.inl (L.pushedMarks.holeTop x)) := fun x => by
      rw [show b (L.holeOrigin x) = 0 from dif_neg fun h => (h _ rfl).2 x rfl, add_zero]
      exact hVx x
    let G : (S.FaceItem → ZMod 2) × (S.HoleItem → ZMod 2) :=
      (fun p => U p + a p, fun q => V q + b q)
    have hG : G ∈ L.colours := by
      refine ⟨fun p => ⟨?_, ?_⟩, fun q => ⟨?_, ?_⟩, fun p hp => ?_, fun q hq => ?_,
        fun x => (hay _).trans (hy0 _ trivial), fun l => (hby _).trans (hy0 _ trivial),
        fun v => (hay _).trans (hby (.inr v)).symm,
        fun v => (hay _).trans (((hy _ _ (.inl (.inr (.inr ⟨v, rfl, rfl⟩)))).symm).trans
          (hay _).symm)⟩
      · exact congrArg₂ (· + ·) (hU p).1 (ha _ _ (.inl rfl))
      · exact congrArg₂ (· + ·) (hU p).2 (ha _ _ (.inr rfl))
      · exact congrArg₂ (· + ·) (hV q).1 (hb _ _ (.inl rfl))
      · exact congrArg₂ (· + ·) (hV q).2 (hb _ _ (.inr rfl))
      · show U p + a p = 0
        rw [hU0 p fun x h => (L.origin_spec x).1 ((hcurve _ _ h).1 hp),
          zero_add]
        exact dif_neg fun h => (h p rfl).1 hp
      · show V q + b q = 0
        rw [hV0 q fun x h => (L.slotOrigin_spec _).1 ((hcurve' _ _ h).1 hq), zero_add]
        exact dif_neg fun h => (h q rfl).1 hq
    have hval : ∀ c, val c ⟨G, hG⟩ = y c := by
      rintro ((p | l) | k)
      exacts [hay p, (hy0 (.inl (.inr l)) trivial).symm, (hy0 (.inr k) trivial).symm]
    refine ⟨⟨G, hG⟩, Prod.ext (funext fun c => ?_) (Prod.ext (funext fun c => ?_)
      (funext fun c => ?_))⟩
    · refine (hval _).trans ?_
      have hc : (⟦c.1.out⟧ : Quotient (EqvGen.setoid r)) = c.1 := Quotient.out_eq _
      exact (dif_pos fun b h => c.2 b (h.trans hc)).trans (congrArg φ (Subtype.ext hc))
    · show U c.1.out + a c.1.out = ψ c
      have hc : (⟦c.1.out⟧ : Quotient (EqvGen.setoid L.FaceChain)) = c.1 := Quotient.out_eq _
      rw [hU0 _ fun x h => (c.2 _ ((Quotient.sound h).symm.trans hc)).2 x rfl, zero_add]
      exact (dif_pos fun b h => c.2 b (h.trans hc)).trans (congrArg ψ (Subtype.ext hc))
    · show V c.1.out + b c.1.out = χ c
      have hc : (⟦c.1.out⟧ : Quotient (EqvGen.setoid L.HoleChain)) = c.1 := Quotient.out_eq _
      rw [hV0 _ fun x h => (c.2 _ ((Quotient.sound h).symm.trans hc)).2 x rfl, zero_add]
      exact (dif_pos fun b h => c.2 b (h.trans hc)).trans (congrArg χ (Subtype.ext hc))
  let := Fintype.ofFinite Closed
  let := Fintype.ofFinite L.FaceCircle
  let := Fintype.ofFinite L.HoleCircle
  have h := R.finrank_range_le
  rw [LinearMap.range_eq_top.2 hR, finrank_top, finrank_prod, finrank_prod] at h
  simp only [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h
  change classCount r + _ ≤ _
  omega

/-- The points in black faces: those of the pushed state, the joined and cancelled ones, and twice
those with their first side on the leaf. -/
theorem card_holeItem_pushed [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    {T : S.TopRegion} {γ : S.TopNode} (hL : ∀ g, L.Region g ↔ S.regionAt g = T)
    (hγ : S.IsBoundary T γ) :
    Nat.card L.pushed.HoleItem + Nat.card {q // L.holePartner q ≠ q} +
      2 * Nat.card {q // S.regionAt (S.holeBefore q) = T} = Nat.card S.HoleItem := by
  classical
  have hcurve : ∀ q, L.Curve (S.holeTop q) ↔ S.node (.inr q) = γ := fun q =>
    (curve_iff_node hF hS hL hγ _).trans (by rcases q with l | v <;> rfl)
  change Nat.card L.pushedMarks.HoleItem + _ + _ = _
  rw [State.two_mul_card_holeBefore_eq S hF hS hγ,
    ← Nat.card_congr (Equiv.subtypeEquivRight hcurve),
    ← Nat.card_range_of_injective (L.slotOrigin_injective.comp L.toSlot_injective), ← Nat.card_sum,
    ← Nat.card_sum]
  have hoff : ∀ q, L.holePartner q ≠ q → ¬ L.Curve (S.holeTop q) := fun q hq hc => by
    obtain ⟨r, hr⟩ : ∃ r, L.HoleJoined q r := by
      by_contra h
      exact hq (dif_neg h)
    rcases hr with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨v, w, rfl, -, hvw | hvw⟩
    · exact (L.slotOrigin_spec _).1 (h ▸ hc)
    · exact (L.slotOrigin_spec _).1 (h ▸ hc)
    · exact (L.not_curve_of_isJoin hvw).1 hc
    · exact (L.not_curve_of_isJoin hvw).2 hc
  refine Nat.card_eq_of_bijective (Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val)
    ⟨?_, fun q => ?_⟩
  · rintro ((⟨p, x, rfl⟩ | ⟨p, hp⟩) | ⟨p, hp⟩) ((⟨p', x', rfl⟩ | ⟨p', hp'⟩) | ⟨p', hp'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
    · exact absurd ((L.holePartner_eq_self_iff (L.slotOrigin_spec _).1).1 ⟨x, rfl⟩) (h ▸ hp')
    · exact absurd (h ▸ hp') (L.slotOrigin_spec _).1
    · exact absurd ((L.holePartner_eq_self_iff (L.slotOrigin_spec _).1).1 ⟨x', rfl⟩) (h ▸ hp)
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)
    · exact absurd (h ▸ hp') (hoff _ hp)
    · exact absurd (h ▸ hp) (L.slotOrigin_spec _).1
    · exact absurd (h ▸ hp) (hoff _ hp')
    · exact congrArg Sum.inr (Subtype.ext h)
  · by_cases hc : L.Curve (S.holeTop q)
    · exact ⟨.inr ⟨q, hc⟩, rfl⟩
    by_cases hq : L.holePartner q = q
    · exact ⟨.inl (.inl ⟨q, (L.holePartner_eq_self_iff hc).2 hq⟩), rfl⟩
    · exact ⟨.inl (.inr ⟨q, hq⟩), rfl⟩

end Leaf

end Canon.Flyping
