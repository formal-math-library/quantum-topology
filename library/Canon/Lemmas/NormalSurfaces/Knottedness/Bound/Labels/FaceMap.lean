/-
Signed faces along maps of flags.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags

/-!
# Signed faces along maps of flags

A map of flags that is injective on a face and commutes there with the three changes, the surface
being cut at a flow, takes the face to a face of the target. It has the same Euler characteristic,
and no more arcs in the lakes and marks inside them.

## Main results

* `NormalSurfaces.Knottedness.IsSignedFace.map`: the image of a signed face is one.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ Ψ : Type*} {r₀ r₁ r : Perm Φ} {q₀ q₁ q : Perm Ψ} {φ₀ : Φ} {ι : Φ → Ψ}

/-- A change of the target that goes back to the face comes from the face. -/
theorem exists_preimage_apply {p : Perm Φ} {p' : Perm Ψ} {K : Φ → Prop}
    (hK : ∀ x, K (p x) ↔ K x) (h : ∀ x, K x → ι (p x) = p' (ι x)) {y : Ψ} :
    (∃ x, K x ∧ ι x = p' y) ↔ ∃ x, K x ∧ ι x = y := by
  constructor
  · rintro ⟨x, hx, e⟩
    have hx' : K (p.symm x) := (hK _).1 (by rwa [apply_symm_apply])
    refine ⟨p.symm x, hx', p'.injective ?_⟩
    rw [← h _ hx', apply_symm_apply, e]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨p x, (hK x).2 hx, h x hx⟩

/-- The flags reached from the image of a face are its image. -/
theorem exists_preimage_of_flagSetoid
    (h₀ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r₀ x) = q₀ (ι x))
    (h₁ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r₁ x) = q₁ (ι x))
    (h₂ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r x) = q (ι x)) {y : Ψ}
    (hy : flagSetoid q₀ q₁ q (ι φ₀) y) :
    ∃ x, flagSetoid r₀ r₁ r φ₀ x ∧ ι x = y := by
  let R : Setoid Ψ := Setoid.ker fun y => ∃ x, flagSetoid r₀ r₁ r φ₀ x ∧ ι x = y
  have hle : flagSetoid q₀ q₁ q ≤ R := flagSetoid_le
    (fun y => propext (exists_preimage_apply
      (FlagMove.apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r) φ₀) h₀).symm)
    (fun y => propext (exists_preimage_apply
      (FlagMove.apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r) φ₀) h₁).symm)
    (fun y => propext (exists_preimage_apply
      (FlagMove.apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r) φ₀) h₂).symm)
  exact cast (hle hy) ⟨φ₀, Setoid.refl' _ φ₀, rfl⟩

/-- The image of a flag of a face is reached from the image of the face. -/
theorem flagSetoid_of_preimage
    (h₀ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r₀ x) = q₀ (ι x))
    (h₁ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r₁ x) = q₁ (ι x))
    (h₂ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r x) = q (ι x)) {x : Φ}
    (hx : flagSetoid r₀ r₁ r φ₀ x) : flagSetoid q₀ q₁ q (ι φ₀) (ι x) := by
  let S : Setoid Φ :=
    Setoid.ker fun x => flagSetoid r₀ r₁ r φ₀ x ∧ flagSetoid q₀ q₁ q (ι φ₀) (ι x)
  have step : ∀ (p : Perm Φ) (p' : Perm Ψ), (∀ x, flagSetoid r₀ r₁ r x (p x)) →
      (∀ y, flagSetoid q₀ q₁ q y (p' y)) →
      (∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (p x) = p' (ι x)) → ∀ x, S x (p x) := by
    intro p p' hp hp' h x
    refine propext ⟨fun ⟨hx, hy⟩ => ⟨Setoid.trans' _ hx (hp x), ?_⟩, fun ⟨hx, hy⟩ => ?_⟩
    · rw [h x hx]
      exact Setoid.trans' _ hy (hp' _)
    · have hx' := Setoid.trans' _ hx (Setoid.symm' _ (hp x))
      rw [h x hx'] at hy
      exact ⟨hx', Setoid.trans' _ hy (Setoid.symm' _ (hp' _))⟩
  have hle : flagSetoid r₀ r₁ r ≤ S := flagSetoid_le
    (step r₀ q₀ (flagSetoid_apply₀ r₀ r₁ r) (flagSetoid_apply₀ q₀ q₁ q) h₀)
    (step r₁ q₁ (flagSetoid_apply₁ r₀ r₁ r) (flagSetoid_apply₁ q₀ q₁ q) h₁)
    (step r q (flagSetoid_apply₂ r₀ r₁ r) (flagSetoid_apply₂ q₀ q₁ q) h₂)
  exact (cast (hle hx) ⟨Setoid.refl' _ φ₀, Setoid.refl' _ (ι φ₀)⟩).2

/-- A circle through the image of a flag of a face comes from a circle in the face. -/
theorem exists_preimage_of_circleSetoid
    (h₁ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r₁ x) = q₁ (ι x))
    (h₂ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r x) = q (ι x)) {x : Φ} {y : Ψ}
    (hx : flagSetoid r₀ r₁ r φ₀ x) (hy : circleSetoid q₁ q (ι x) y) :
    ∃ z, circleSetoid r₁ r x z ∧ flagSetoid r₀ r₁ r φ₀ z ∧ ι z = y := by
  let R : Setoid Ψ :=
    Setoid.ker fun y => ∃ z, (circleSetoid r₁ r x z ∧ flagSetoid r₀ r₁ r φ₀ z) ∧ ι z = y
  have hK : ∀ (p : Perm Φ), (∀ z, circleSetoid r₁ r z (p z)) →
      (∀ z, flagSetoid r₀ r₁ r z (p z)) → ∀ z,
      (circleSetoid r₁ r x (p z) ∧ flagSetoid r₀ r₁ r φ₀ (p z)) ↔
        (circleSetoid r₁ r x z ∧ flagSetoid r₀ r₁ r φ₀ z) := fun p hp hp' z =>
    ⟨fun e => ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (hp z)),
      Setoid.trans' _ e.2 (Setoid.symm' _ (hp' z))⟩,
      fun e => ⟨Setoid.trans' _ e.1 (hp z), Setoid.trans' _ e.2 (hp' z)⟩⟩
  have hle : circleSetoid q₁ q ≤ R := circleSetoid_le
    (fun y => propext (exists_preimage_apply (hK r₁ (circleSetoid_left r₁ r)
      (flagSetoid_apply₁ r₀ r₁ r)) fun z hz => h₁ z hz.2).symm)
    (fun y => propext (exists_preimage_apply (hK r (circleSetoid_right r₁ r)
      (flagSetoid_apply₂ r₀ r₁ r)) fun z hz => h₂ z hz.2).symm)
  obtain ⟨z, ⟨a, b⟩, e⟩ := cast (hle hy) ⟨x, ⟨Setoid.refl' _ x, hx⟩, rfl⟩
  exact ⟨z, a, b, e⟩

/-- The image of a circle in a face lies on one circle. -/
theorem circleSetoid_of_preimage
    (h₁ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r₁ x) = q₁ (ι x))
    (h₂ : ∀ x, flagSetoid r₀ r₁ r φ₀ x → ι (r x) = q (ι x)) {x z : Φ}
    (hxz : circleSetoid r₁ r x z) :
    flagSetoid r₀ r₁ r φ₀ x → circleSetoid q₁ q (ι x) (ι z) := by
  induction hxz with
  | rel x z e =>
    intro hx
    rcases e with rfl | rfl
    · exact h₁ x hx ▸ circleSetoid_left q₁ q _
    · exact h₂ x hx ▸ circleSetoid_right q₁ q _
  | refl x => exact fun _ => Setoid.refl' _ _
  | symm x z hxz ih =>
    intro hz
    exact Setoid.symm' _ (ih (Setoid.trans' _ hz (Setoid.symm' _
      ((circleSetoid_le (flagSetoid_apply₁ r₀ r₁ r) (flagSetoid_apply₂ r₀ r₁ r)) hxz))))
  | trans x z w hxz _ ih ih' =>
    exact fun hx => Setoid.trans' _ (ih hx) (ih' (Setoid.trans' _ hx
      ((circleSetoid_le (flagSetoid_apply₁ r₀ r₁ r) (flagSetoid_apply₂ r₀ r₁ r)) hxz)))

/-- **A signed face goes to a signed face** along a map that is injective on it and commutes with
the changes of the surface cut at the flow, when the lake sides, the zeros and the marks of the
target come from it and the values there have one sign. -/
theorem IsSignedFace.map [Finite Φ] {r₂ : Perm Φ} {q₂ : Perm Ψ} {hr : ∀ x, r₂ (r₂ x) = x}
    {hq : ∀ y, q₂ (q₂ y) = y} {c : Φ → ℤ} {d : Ψ → ℤ} {m : Φ → Prop} {n : Ψ → Prop}
    (h : IsSignedFace r₀ r₁ r₂ hr c m φ₀) (ι : Φ → Ψ)
    (h₀ : ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x → ι (r₀ x) = q₀ (ι x))
    (h₁ : ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x → ι (r₁ x) = q₁ (ι x))
    (h₂ : ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x →
      ι (cutPerm r₂ hr c x) = cutPerm q₂ hq d (ι x))
    (hinj : ∀ x y, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x →
      flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ y → ι x = ι y → x = y)
    (hfix : ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x → q₂ (ι x) = ι x → r₂ x = x)
    (hzero : ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x → (d (ι x) = 0 ↔ c x = 0))
    (hm : ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x →
      (∀ z, circleSetoid r₁ (cutPerm r₂ hr c) x z → c z = 0) → n (ι x) → m x)
    (hsign : (∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x → 0 ≤ d (ι x)) ∨
      ∀ x, flagSetoid r₀ r₁ (cutPerm r₂ hr c) φ₀ x → d (ι x) ≤ 0) :
    IsSignedFace q₀ q₁ q₂ hq d n (ι φ₀) := by
  set r := cutPerm r₂ hr c with hr'
  set q := cutPerm q₂ hq d with hq'
  have hpre := fun y => exists_preimage_of_flagSetoid (q := q) h₀ h₁ h₂ (y := y)
  have himg := fun x => flagSetoid_of_preimage (q := q) h₀ h₁ h₂ (x := x)
  have hlift : ∀ x y, flagSetoid r₀ r₁ r φ₀ x → circleSetoid q₁ q (ι x) y →
      ∃ z, circleSetoid r₁ r x z ∧ flagSetoid r₀ r₁ r φ₀ z ∧ ι z = y := fun x y =>
    exists_preimage_of_circleSetoid (q := q) h₁ h₂
  have hcirc : ∀ x z, circleSetoid r₁ r x z → flagSetoid r₀ r₁ r φ₀ x →
      circleSetoid q₁ q (ι x) (ι z) := fun x z =>
    circleSetoid_of_preimage (q := q) h₁ h₂
  have hcount : ∀ (V : Quotient (circleSetoid r₁ r) → Prop)
      (W : Quotient (circleSetoid q₁ q) → Prop),
      (∀ x, flagSetoid r₀ r₁ r φ₀ x → W (Quotient.mk _ (ι x)) → V (Quotient.mk _ x)) →
      Nat.card {v : Quotient (circleSetoid q₁ q) //
          W v ∧ ∃ y, flagSetoid q₀ q₁ q (ι φ₀) y ∧ Quotient.mk _ y = v} ≤
        Nat.card {v : Quotient (circleSetoid r₁ r) //
          V v ∧ ∃ x, flagSetoid r₀ r₁ r φ₀ x ∧ Quotient.mk _ x = v} := by
    intro V W hVW
    have key : ∀ v : {v : Quotient (circleSetoid q₁ q) //
        W v ∧ ∃ y, flagSetoid q₀ q₁ q (ι φ₀) y ∧ Quotient.mk _ y = v},
        ∃ x, flagSetoid r₀ r₁ r φ₀ x ∧ Quotient.mk _ (ι x) = v.1 := by
      rintro ⟨v, -, y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hpre y hy
      exact ⟨x, hx, rfl⟩
    choose f hf hfv using key
    refine Nat.card_le_card_of_injective
      (fun v => ⟨Quotient.mk _ (f v), hVW _ (hf v) ((hfv v).symm ▸ v.2.1), f v, hf v, rfl⟩)
      fun v w e => Subtype.ext ?_
    rw [← hfv v, ← hfv w]
    have e' : circleSetoid r₁ r (f v) (f w) := Quotient.exact (congrArg Subtype.val e)
    exact Quotient.sound (hcirc _ _ e' (hf v))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hc⟩ := h.exists_ne
    exact ⟨ι x, himg x hx, mt (hzero x hx).1 hc⟩
  · rcases hsign with hs | hs
    · exact Or.inl fun y hy => by obtain ⟨x, hx, rfl⟩ := hpre y hy; exact hs x hx
    · exact Or.inr fun y hy => by obtain ⟨x, hx, rfl⟩ := hpre y hy; exact hs x hx
  · let e : FlagMove.Component r₀ r₁ r φ₀ ≃ FlagMove.Component q₀ q₁ q (ι φ₀) :=
      Equiv.ofBijective (fun x => ⟨ι x.1, himg _ x.2⟩)
        ⟨fun x y e => Subtype.ext (hinj _ _ x.2 y.2 (congrArg Subtype.val e)),
          fun y => by obtain ⟨x, hx, e⟩ := hpre y.1 y.2; exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
    have e₀ : ∀ x, e (FlagMove.componentPerm₀ r₀ r₁ r φ₀ x) =
        FlagMove.componentPerm₀ q₀ q₁ q (ι φ₀) (e x) := fun x => Subtype.ext (h₀ x.1 x.2)
    have e₁ : ∀ x, e (FlagMove.componentPerm₁ r₀ r₁ r φ₀ x) =
        FlagMove.componentPerm₁ q₀ q₁ q (ι φ₀) (e x) := fun x => Subtype.ext (h₁ x.1 x.2)
    have e₂ : ∀ x, e (FlagMove.componentPerm₂ r₀ r₁ r φ₀ x) =
        FlagMove.componentPerm₂ q₀ q₁ q (ι φ₀) (e x) := fun x => Subtype.ext (h₂ x.1 x.2)
    rw [← h.eulerChar, ← hr', ← hq']
    simp only [FlagSurface.eulerChar, numCircles_congr e e₁ e₂, numCircles_congr e e₀ e₂,
      numCircles_congr e e₀ e₁]
  · refine (hcount _ (IsLakeEnd q₁ q₂ q d) fun x hx hW => ?_).trans h.ends
    obtain ⟨⟨y, hy, hy₂, hy₀⟩, ⟨z, hz, hz₀⟩⟩ := hW
    obtain ⟨y', a, b, rfl⟩ := hlift x y hx (Setoid.symm' _ (Quotient.exact hy))
    obtain ⟨z', a', b', rfl⟩ := hlift x z hx (Setoid.symm' _ (Quotient.exact hz))
    exact ⟨⟨y', Quotient.sound (Setoid.symm' _ a), hfix y' b hy₂, (hzero y' b).1 hy₀⟩,
      z', Quotient.sound (Setoid.symm' _ a'), mt (hzero z' b').2 hz₀⟩
  · refine (hcount _ (IsLakeMark q₁ q₂ q d n) fun x hx hW => ?_).trans h.marks
    obtain ⟨⟨y, hy, hy₂, hy₀, hyn⟩, hall⟩ := hW
    obtain ⟨y', a, b, rfl⟩ := hlift x y hx (Setoid.symm' _ (Quotient.exact hy))
    suffices key : ∀ z, Quotient.mk (circleSetoid r₁ r) z = Quotient.mk _ x → c z = 0 from
      ⟨⟨y', Quotient.sound (Setoid.symm' _ a), hfix y' b hy₂, (hzero y' b).1 hy₀,
        hm y' b (fun z hz => key z (Quotient.sound (Setoid.symm' _ (Setoid.trans' _ a hz)))) hyn⟩,
        key⟩
    intro z hz
    have hxz : circleSetoid r₁ r z x := Quotient.exact hz
    have hz' : flagSetoid r₀ r₁ r φ₀ z := Setoid.trans' _ hx (Setoid.symm' _
      ((circleSetoid_le (flagSetoid_apply₁ r₀ r₁ r) (flagSetoid_apply₂ r₀ r₁ r)) hxz))
    rw [← hzero z hz']
    refine hall (ι z) (Quotient.sound ?_)
    exact Setoid.symm' _ (hcirc x z (Setoid.symm' _ hxz) hx)

end NormalSurfaces.Knottedness
