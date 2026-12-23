/-
Surfaces of positive Euler characteristic have finite lifted classes.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Spherical
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# Positive Euler characteristic

A connected surface given by flags of positive Euler characteristic is a sphere, or its
orientation cover is one.  So its classes in any lift are finite, and a surface all of whose
lifted classes are infinite has Euler characteristic at most zero.

## Main results

* `LowDimensionalTopology.Tower.finite_liftClass_of_one_le_eulerChar`: the finite classes.
* `LowDimensionalTopology.Tower.eulerChar_nonpos_of_infinite`: the sign of the Euler characteristic.
-/

open Equiv StateCircles FlagSurface NormalSurfaces NormalSurfaces.FlagMove

namespace LowDimensionalTopology.Tower

variable {Φ Ψ : Type} {G : Type} [Group G] {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ}
  {shift U : Φ → G}

/-- A connected surface of Euler characteristic two is spherical. -/
theorem isSpherical_of_eulerChar_eq_two (hconn : IsConnected r₀ r₁ r₂) (φ₀ : Φ)
    (hχ : eulerChar r₀ r₁ r₂ = 2) : FlagMove.IsSpherical r₀ r₁ r₂ := by
  have hcard : Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Quotient.inductionOn₂ a b
      fun a b => Quotient.sound (hconn a b)⟩, ⟨⟦φ₀⟧⟩⟩
  unfold FlagMove.IsSpherical FlagMove.defect
  omega

/-- Two involutions without fixed points, both changing the sheet, lift every circle to two. -/
theorem numCircles_double [Finite Φ] {a b : Perm Φ} (ha : ∀ x, a (a x) = x) (ha' : ∀ x, a x ≠ x)
    (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x) :
    numCircles (liftPerm a fun _ => (1 : ZMod 2)) (liftPerm b fun _ => (1 : ZMod 2)) =
      2 * numCircles a b := by
  set A : Perm (Φ × ZMod 2) := liftPerm a fun _ => 1
  set B : Perm (Φ × ZMod 2) := liftPerm b fun _ => 1
  refine numCircles_eq_mul Prod.fst (fun _ => rfl) (fun _ => rfl) (fun x y e e' => ?_) fun φ => ?_
  · have hA : ∀ z, A (A z) = z := fun z => by
      simp [A, ha, add_assoc, CharTwo.add_self_eq_zero]
    have hB : ∀ z, B (B z) = z := fun z => by
      simp [B, hb, add_assoc, CharTwo.add_self_eq_zero]
    have hBA : ∀ z, ((B * A) z).2 = z.2 := fun z => by
      simp [A, B, add_assoc, CharTwo.add_self_eq_zero]
    have hstep : ∀ u v, (B * A).SameCycle u v →
        (b * a).SameCycle u.1 v.1 ∧ u.2 = v.2 := by
      rintro u _ ⟨k, rfl⟩
      induction k using Int.induction_on with
      | zero => exact ⟨Perm.SameCycle.refl _ _, rfl⟩
      | succ i ih =>
        rw [add_comm, zpow_one_add, Perm.mul_apply]
        exact ⟨(Perm.sameCycle_apply_right).2 ih.1, by rw [hBA]; exact ih.2⟩
      | pred i ih =>
        obtain ⟨w, hw⟩ : ∃ w, w = ((B * A) ^ (-(i : ℤ) - 1)) u := ⟨_, rfl⟩
        have e : (B * A) w = ((B * A) ^ (-(i : ℤ))) u := by
          rw [hw, ← Perm.mul_apply, ← zpow_one_add]
          congr 2
          ring
        rw [← hw]
        rw [← e] at ih
        exact ⟨(Perm.sameCycle_apply_right).1 ih.1, by rw [hBA] at ih; exact ih.2⟩
    rcases (circleSetoid_iff_sameCycle hA hB x y).1 e with k | k
    · exact Prod.ext e' (hstep _ _ k).2
    · have := (hstep _ _ k).1
      rw [← e'] at this
      exact absurd this.symm (not_sameCycle_alpha ha ha' hb hb' x.1)
  · rw [Nat.card_congr (β := ZMod 2)
      { toFun := fun z => z.1.2
        invFun := fun e => ⟨(φ, e), rfl⟩
        left_inv := fun z => Subtype.ext (Prod.ext z.2.symm rfl)
        right_inv := fun _ => rfl }, Nat.card_zmod]

/-- **The lifted classes of a connected surface of positive Euler characteristic are finite.** -/
theorem finite_liftClass_of_one_le_eulerChar [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hconn : IsConnected r₀ r₁ r₂) (hχ : 1 ≤ eulerChar r₀ r₁ r₂)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hUτ : ∀ φ, U (r₁ φ) = U φ)
    (hshift : ∀ φ, shift (r₀ φ) = shift φ) (π : Ψ → Φ × G) (hπ : Function.Injective π)
    (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1)) (ψ : Ψ) :
    {ψ' | flagSetoid s₀ s₁ s₂ ψ ψ'}.Finite := by
  classical
  let φ₀ := (π ψ).1
  let one {X : Type} : X → ZMod 2 := fun _ => 1
  let D₀ := liftPerm r₀ one
  let D₁ := liftPerm r₁ one
  let D₂ := liftPerm r₂ one
  set S := flagSetoid D₀ D₁ D₂
  have hD : IsFlagSurface D₀ D₁ D₂ :=
    { invol₀ := fun x => by simp [D₀, one, h.invol₀, add_assoc, CharTwo.add_self_eq_zero]
      invol₁ := fun x => by simp [D₁, one, h.invol₁, add_assoc, CharTwo.add_self_eq_zero]
      invol₂ := fun x => by simp [D₂, one, h.invol₂, add_assoc, CharTwo.add_self_eq_zero]
      ne₀ := fun x e => h.ne₀ x.1 (congrArg Prod.fst e)
      ne₁ := fun x e => h.ne₁ x.1 (congrArg Prod.fst e)
      ne₂ := fun x e => h.ne₂ x.1 (congrArg Prod.fst e)
      comm := fun x => by simp [D₀, D₂, one, h.comm]
      ne₀₂ := fun x e => h.ne₀₂ x.1 (congrArg Prod.fst e) }
  have hflip : ∀ {x y : Φ × ZMod 2}, S x y → S (x.1, x.2 + 1) (y.1, y.2 + 1) := fun {x y} e => by
    have hle : S ≤ S.comap fun z => (z.1, z.2 + 1) :=
      flagSetoid_le (fun z => flagSetoid_apply₀ D₀ D₁ D₂ (z.1, z.2 + 1))
        (fun z => flagSetoid_apply₁ D₀ D₁ D₂ (z.1, z.2 + 1))
        fun z => flagSetoid_apply₂ D₀ D₁ D₂ (z.1, z.2 + 1)
    exact hle e
  have hover : ∀ φ, ∃ e, S (φ₀, 0) (φ, e) := fun φ => by
    let R : Setoid Φ := Setoid.ker fun φ' => ∃ e, S (φ₀, 0) (φ', e)
    have hstep : ∀ r : Perm Φ, (∀ x, r (r x) = x) → (∀ x, S x (liftPerm r one x)) →
        ∀ x, R x (r x) := fun r hr hS x =>
      propext ⟨fun ⟨e, he⟩ => ⟨e + 1, Setoid.trans' S he (hS (x, e))⟩, fun ⟨e, he⟩ => ⟨e + 1, by
        have := Setoid.trans' S he (hS (r x, e))
        rwa [show liftPerm r one (r x, e) = (x, e + 1) from Prod.ext (hr x) rfl] at this⟩⟩
    have hle : flagSetoid r₀ r₁ r₂ ≤ R := flagSetoid_le
      (hstep r₀ h.invol₀ (flagSetoid_apply₀ D₀ D₁ D₂))
      (hstep r₁ h.invol₁ (flagSetoid_apply₁ D₀ D₁ D₂))
      (hstep r₂ h.invol₂ (flagSetoid_apply₂ D₀ D₁ D₂))
    exact (hle (hconn φ₀ φ)).mp ⟨0, Setoid.refl' S _⟩
  have htwo : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  by_cases hc : S (φ₀, 0) (φ₀, 1)
  · -- the orientation cover is a sphere
    have hDconn : IsConnected D₀ D₁ D₂ := by
      have hall : ∀ z, S (φ₀, 0) z := fun z => by
        obtain ⟨e, he⟩ := hover z.1
        rcases htwo (e + z.2) with hz | hz
        · rwa [show z = (z.1, e) from Prod.ext rfl (CharTwo.add_eq_zero.1 hz).symm]
        · have he' := hflip he
          rw [zero_add] at he'
          rw [show z = (z.1, e + 1) from Prod.ext rfl (by
            show z.2 = e + 1
            rw [← hz, ← add_assoc, CharTwo.add_self_eq_zero, zero_add])]
          exact Setoid.trans' S hc he'
      exact fun x y => Setoid.trans' S (Setoid.symm' S (hall x)) (hall y)
    have hsph := isSpherical_of_eulerChar_eq_two hDconn (φ₀, 0) (by
      refine le_antisymm (hD.eulerChar_le_two hDconn) ?_
      have hV := numCircles_double h.invol₁ h.ne₁ h.invol₂ h.ne₂
      have hE := numCircles_double h.invol₀ h.ne₀ h.invol₂ h.ne₂
      have hF := numCircles_double h.invol₀ h.ne₀ h.invol₁ h.ne₁
      unfold eulerChar at hχ ⊢
      simp only [D₀, D₁, D₂, one, hV, hE, hF]
      omega)
    let T₀ := liftPerm s₀ one
    let T₁ := liftPerm s₁ one
    let T₂ := liftPerm s₂ one
    have key := fun e : ZMod 2 => hsph.finite_liftClass hD (shift := fun z => shift z.1)
      (U := fun z => U z.1) (fun z => hU z.1) (fun z => hUτ z.1) (fun z => hshift z.1)
      (s₀ := T₀) (s₁ := T₁) (s₂ := T₂) (fun z => (((π z.1).1, z.2), (π z.1).2))
      (fun z w k => by
        simp only [Prod.mk.injEq] at k
        exact Prod.ext (hπ (Prod.ext k.1.1 k.2)) k.1.2)
      (fun z => by simp [T₀, D₀, one, h₀]) (fun z => by simp [T₁, D₁, one, h₁])
      (fun z => by simp [T₂, D₂, one, h₂]) (ψ, e)
    set S' := flagSetoid T₀ T₁ T₂
    let K : Set Ψ := {y | ∃ e e', S' (ψ, e) (y, e')}
    refine (((key 0).union (key 1)).image Prod.fst).subset fun y hy => ?_
    have hstep : ∀ s : Perm Ψ, (∀ z, S' z (liftPerm s one z)) →
        ∀ z, Setoid.ker (fun y => y ∈ K) z (s z) := fun s hs z =>
      propext ⟨fun ⟨e, e', k⟩ => ⟨e, e' + 1, Setoid.trans' S' k (hs (z, e'))⟩,
        fun ⟨e, e', k⟩ => ⟨e, e' - 1, Setoid.trans' S' k (Setoid.symm' S' (by
          simpa [one] using hs (z, e' - 1)))⟩⟩
    have hle : flagSetoid s₀ s₁ s₂ ≤ Setoid.ker fun y => y ∈ K :=
      flagSetoid_le (hstep s₀ (flagSetoid_apply₀ T₀ T₁ T₂))
        (hstep s₁ (flagSetoid_apply₁ T₀ T₁ T₂)) (hstep s₂ (flagSetoid_apply₂ T₀ T₁ T₂))
    obtain ⟨e, e', k⟩ : y ∈ K := (hle hy).mp ⟨0, 0, Setoid.refl' S' _⟩
    refine ⟨(y, e'), ?_, rfl⟩
    rcases htwo e with rfl | rfl
    exacts [Or.inl k, Or.inr k]
  · -- an orientation makes the surface itself a sphere
    choose sg hsg using hover
    have huniq : ∀ {φ e}, S (φ₀, 0) (φ, e) → e = sg φ := fun {φ e} he => by
      by_contra hne
      have e' : sg φ + 1 = e :=
        (by decide : ∀ e u : ZMod 2, e ≠ u → u + 1 = e) e (sg φ) hne
      have := hflip (hsg φ)
      rw [zero_add, e'] at this
      exact hc (Setoid.trans' S he (Setoid.symm' S this))
    let ε : Φ → Bool := fun φ => decide (sg φ = 0)
    have hε : ∀ (r : Perm Φ), (∀ x, S x (liftPerm r one x)) → ∀ φ, ε (r φ) = !ε φ :=
        fun r hr φ => by
      have := huniq (Setoid.trans' S (hsg φ) (hr (φ, sg φ)))
      simp only [ε, ← this, one]
      generalize sg φ = u
      revert u
      decide
    obtain ⟨m, hm⟩ := h.even_eulerChar hconn (hε r₀ (flagSetoid_apply₀ D₀ D₁ D₂))
      (hε r₁ (flagSetoid_apply₁ D₀ D₁ D₂)) (hε r₂ (flagSetoid_apply₂ D₀ D₁ D₂))
    have := h.eulerChar_le_two hconn
    exact (isSpherical_of_eulerChar_eq_two hconn φ₀ (by omega)).finite_liftClass h hU hUτ hshift
      π hπ h₀ h₁ h₂ ψ

/-- **When all lifted classes are infinite the Euler characteristic is not positive.** -/
theorem eulerChar_nonpos_of_infinite [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hUτ : ∀ φ, U (r₁ φ) = U φ)
    (hshift : ∀ φ, shift (r₀ φ) = shift φ) (π : Ψ ≃ Φ × G)
    (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1))
    (hinf : ∀ ψ, {ψ' | flagSetoid s₀ s₁ s₂ ψ ψ'}.Infinite) : eulerChar r₀ r₁ r₂ ≤ 0 := by
  induction hn : Nat.card Φ using Nat.strong_induction_on generalizing Φ Ψ with
  | _ n ih =>
  classical
  rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨φ₀⟩⟩
  · simp [eulerChar, numCircles]
  set S := flagSetoid r₀ r₁ r₂
  let K : Set Φ := Component r₀ r₁ r₂ φ₀
  have m₀ := apply_mem_class_iff (flagSetoid_apply₀ r₀ r₁ r₂) φ₀
  have m₁ := apply_mem_class_iff (flagSetoid_apply₁ r₀ r₁ r₂) φ₀
  have m₂ := apply_mem_class_iff (flagSetoid_apply₂ r₀ r₁ r₂) φ₀
  -- the lift of a closed set of flags
  have part : ∀ (L : Set Φ) (l₀ : ∀ x, r₀ x ∈ L ↔ x ∈ L) (l₁ : ∀ x, r₁ x ∈ L ↔ x ∈ L)
      (l₂ : ∀ x, r₂ x ∈ L ↔ x ∈ L), ∃ (Ψ' : Type) (π' : Ψ' ≃ L × G) (t₀ t₁ t₂ : Perm Ψ'),
        (∀ z, π' (t₀ z) = (r₀.subtypePerm l₀ (π' z).1, (π' z).2)) ∧
        (∀ z, π' (t₁ z) = (r₁.subtypePerm l₁ (π' z).1, (π' z).2)) ∧
        (∀ z, π' (t₂ z) = (r₂.subtypePerm l₂ (π' z).1, (π' z).2 * shift (π' z).1.1)) ∧
        ∀ z, {z' | flagSetoid t₀ t₁ t₂ z z'}.Infinite := by
    intro L l₀ l₁ l₂
    let M : Set Ψ := {y | (π y).1 ∈ L}
    have k₀ : ∀ y, s₀ y ∈ M ↔ y ∈ M := fun y => by simp [M, h₀, l₀]
    have k₁ : ∀ y, s₁ y ∈ M ↔ y ∈ M := fun y => by simp [M, h₁, l₁]
    have k₂ : ∀ y, s₂ y ∈ M ↔ y ∈ M := fun y => by simp [M, h₂, l₂]
    let π' : M ≃ L × G :=
      { toFun := fun y => (⟨(π y.1).1, y.2⟩, (π y.1).2)
        invFun := fun z => ⟨π.symm (z.1.1, z.2), by simp [M]⟩
        left_inv := fun y => Subtype.ext (π.symm_apply_apply y.1)
        right_inv := fun z => by simp }
    refine ⟨M, π', s₀.subtypePerm k₀, s₁.subtypePerm k₁, s₂.subtypePerm k₂,
      fun z => Prod.ext (Subtype.ext (congrArg Prod.fst (h₀ z.1))) (congrArg Prod.snd (h₀ z.1) :),
      fun z => Prod.ext (Subtype.ext (congrArg Prod.fst (h₁ z.1))) (congrArg Prod.snd (h₁ z.1) :),
      fun z => Prod.ext (Subtype.ext (congrArg Prod.fst (h₂ z.1))) (congrArg Prod.snd (h₂ z.1) :),
      fun z hfin => hinf z.1 ((hfin.image Subtype.val).subset fun y hy => ?_)⟩
    have hle : flagSetoid s₀ s₁ s₂ ≤ Setoid.ker fun y => y ∈ M :=
      flagSetoid_le (fun y => (propext (k₀ y)).symm) (fun y => (propext (k₁ y)).symm)
        fun y => (propext (k₂ y)).symm
    have hyM : y ∈ M := (hle hy).mp z.2
    refine ⟨⟨y, hyM⟩, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, flagSetoid_subtypePerm k₀ k₁ k₂]
    exact hy
  obtain ⟨Ψ₁, π₁, t₀, t₁, t₂, e₀, e₁, e₂, hinf₁⟩ := part K m₀ m₁ m₂
  have hK : eulerChar (componentPerm₀ r₀ r₁ r₂ φ₀) (componentPerm₁ r₀ r₁ r₂ φ₀)
      (componentPerm₂ r₀ r₁ r₂ φ₀) ≤ 0 := by
    by_contra hpos
    exact hinf₁ (π₁.symm (⟨φ₀, Setoid.refl' S φ₀⟩, 1))
      (finite_liftClass_of_one_le_eulerChar (isFlagSurface_component h φ₀)
        (isConnected_component r₀ r₁ r₂ φ₀) (by omega) (shift := fun φ => shift φ.1)
        (U := fun φ => U φ.1) (fun φ => hU φ.1) (fun φ => hUτ φ.1) (fun φ => hshift φ.1)
        π₁ π₁.injective e₀ e₁ e₂ _)
  obtain ⟨Ψ₂, π₂, u₀, u₁, u₂, g₀, g₁, g₂, hinf₂⟩ := part Kᶜ (apply_mem_compl_iff m₀)
    (apply_mem_compl_iff m₁) (apply_mem_compl_iff m₂)
  have hlt : Nat.card ↥Kᶜ < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (x := φ₀) fun k => k (Setoid.refl' S φ₀)
  have hR := ih _ hlt (isFlagSurface_subtypePerm h _ _ _) (shift := fun φ => shift φ.1)
    (U := fun φ => U φ.1) (fun φ => hU φ.1) (fun φ => hUτ φ.1) (fun φ => hshift φ.1) π₂
    g₀ g₁ g₂ hinf₂ rfl
  rw [eulerChar_eq_add m₀ m₁ m₂]
  unfold componentPerm₀ componentPerm₁ componentPerm₂ at hK
  omega

end LowDimensionalTopology.Tower
