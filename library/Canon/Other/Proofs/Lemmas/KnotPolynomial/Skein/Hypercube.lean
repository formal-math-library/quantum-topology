import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Skein equations on the cube of crossing patterns

For each crossing `x` and each pattern with `o x = false` a skein equation relates the values
before and after switching `x`, with unit coefficients `p` and `q`. Compatible right-hand sides
admit a solution with any value at one pattern, and the solution is then unique.
-/

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X] {R : Type*} [CommRing R]

/-- The pattern with the crossing `x` switched. -/
def switchAt (o : X → Bool) (x : X) : X → Bool := Function.update o x (!o x)

/-- Switching a crossing reverses the pattern there. -/
@[simp] lemma switchAt_apply_self (o : X → Bool) (x : X) : switchAt o x x = !o x := by
  simp [switchAt]

/-- Switching a crossing keeps the pattern at the other crossings. -/
lemma switchAt_apply_of_ne {o : X → Bool} {x y : X} (h : y ≠ x) : switchAt o x y = o y := by
  simp [switchAt, h]

/-- Switching a crossing twice changes nothing. -/
@[simp] lemma switchAt_switchAt (o : X → Bool) (x : X) : switchAt (switchAt o x) x = o := by
  simp [switchAt]

/-- Switches at two different crossings commute. -/
lemma switchAt_comm (o : X → Bool) {x y : X} (h : x ≠ y) :
    switchAt (switchAt o x) y = switchAt (switchAt o y) x := by
  simp [switchAt, Function.update_comm h, Function.update_of_ne h, Function.update_of_ne h.symm]

/-- The skein equations at the crossings in `T`. -/
def SolvesSkein (p q : Rˣ) (T : Finset X) (d : X → (X → Bool) → R) (f : (X → Bool) → R) : Prop :=
  ∀ x ∈ T, ∀ o, o x = false → (p : R) * f o + (q : R) * f (switchAt o x) = d x o

/-- The compatibility of the right-hand sides on every square of the cube. -/
def IsCompatible (p q : Rˣ) (T : Finset X) (d : X → (X → Bool) → R) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ o, o x = false → o y = false →
    (p : R) * d x o + (q : R) * d x (switchAt o y) =
      (p : R) * d y o + (q : R) * d y (switchAt o x)

variable {p q : Rˣ} {T U : Finset X} {d : X → (X → Bool) → R}

/-- Compatible skein equations have a solution with a prescribed value at one pattern. -/
lemma exists_solvesSkein (hTU : T ⊆ U) (hd : IsCompatible p q T d)
    (hdep : ∀ x ∈ T, DependsOn (d x) (U : Set X)) (o₀ : X → Bool) (a : R) :
    ∃ f, SolvesSkein p q T d f ∧ DependsOn f (U : Set X) ∧ f o₀ = a := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => a, by simp [SolvesSkein], fun _ _ _ => rfl, rfl⟩
  | @insert c T hc ih =>
    have hsub : T ⊆ insert c T := Finset.subset_insert c T
    have hcI : c ∈ insert c T := Finset.mem_insert_self c T
    obtain ⟨f, hf, hfdep, hfa⟩ := ih (hsub.trans hTU)
      (fun x hx y hy => hd x (hsub hx) y (hsub hy)) (fun x hx => hdep x (hsub hx))
    let f' : (X → Bool) → R := fun o =>
      if o c = o₀ c then f o
      else if o c = false then (↑p⁻¹ : R) * (d c o - (q : R) * f (switchAt o c))
      else (↑q⁻¹ : R) * (d c (switchAt o c) - (p : R) * f (switchAt o c))
    refine ⟨f', ?_, ?_, by simp [f', hfa]⟩
    · intro x hx o hox
      rcases Finset.mem_insert.1 hx with rfl | hxT
      · cases hb : o₀ x
        · have e₁ : f' o = f o := if_pos (hox.trans hb.symm)
          have e₂ : f' (switchAt o x) = (↑q⁻¹ : R) * (d x o - (p : R) * f o) := by
            simp [f', hb, hox]
          rw [e₁, e₂]
          linear_combination (d x o - (p : R) * f o) * q.mul_inv
        · have e₁ : f' o = (↑p⁻¹ : R) * (d x o - (q : R) * f (switchAt o x)) := by
            simp [f', hb, hox]
          have e₂ : f' (switchAt o x) = f (switchAt o x) := by simp [f', hb, hox]
          rw [e₁, e₂]
          linear_combination (d x o - (q : R) * f (switchAt o x)) * p.mul_inv
      · have hne : x ≠ c := fun e => hc (e ▸ hxT)
        have hsc : switchAt o x c = o c := switchAt_apply_of_ne hne.symm
        by_cases hoc : o c = o₀ c
        · simpa [f', hoc, hsc] using hf x hxT o hox
        · cases hb : o c
          · have e₁ : f' o = (↑p⁻¹ : R) * (d c o - (q : R) * f (switchAt o c)) := by
              simp [f', hb ▸ hoc, hb]
            have e₂ : f' (switchAt o x) = (↑p⁻¹ : R) * (d c (switchAt o x) -
                (q : R) * f (switchAt (switchAt o x) c)) := by
              simp [f', hsc, hb ▸ hoc, hb]
            have hsq := hd c hcI x hx hne.symm o hb hox
            have h' := hf x hxT (switchAt o c) (by rw [switchAt_apply_of_ne hne]; exact hox)
            rw [switchAt_comm o hne.symm] at h'
            rw [e₁, e₂]
            linear_combination (↑p⁻¹ : R) * hsq - (↑p⁻¹ : R) * (q : R) * h' + d x o * p.inv_mul
          · have e₁ : f' o =
                (↑q⁻¹ : R) * (d c (switchAt o c) - (p : R) * f (switchAt o c)) := by
              simp [f', hb ▸ hoc, hb]
            have e₂ : f' (switchAt o x) = (↑q⁻¹ : R) * (d c (switchAt (switchAt o x) c) -
                (p : R) * f (switchAt (switchAt o x) c)) := by
              simp [f', hsc, hb ▸ hoc, hb]
            have hsq := hd c hcI x hx hne.symm (switchAt o c) (by simp [hb])
              (by rw [switchAt_apply_of_ne hne]; exact hox)
            rw [switchAt_switchAt, switchAt_comm o hne.symm] at hsq
            have h' := hf x hxT (switchAt o c) (by rw [switchAt_apply_of_ne hne]; exact hox)
            rw [switchAt_comm o hne.symm] at h'
            rw [e₁, e₂]
            linear_combination (↑q⁻¹ : R) * hsq - (↑q⁻¹ : R) * (p : R) * h' + d x o * q.inv_mul
    · intro o o' h
      have hcU : c ∈ (U : Set X) := hTU hcI
      have hsw : ∀ i ∈ (U : Set X), switchAt o c i = switchAt o' c i := fun i hi => by
        rcases eq_or_ne i c with rfl | hne
        · simp [h i hi]
        · simp [switchAt_apply_of_ne hne, h i hi]
      simp only [f', h c hcU, hfdep h, hfdep hsw, hdep c hcI h, hdep c hcI hsw]

/-- Two solutions that agree at one pattern agree at any pattern reached from it by switching in
`M`, provided that they have the same right-hand sides on the way. -/
lemma eq_of_solvesSkein {M : Finset X} {f f' : (X → Bool) → R} {d' : X → (X → Bool) → R}
    (hMT : M ⊆ T) (hf : SolvesSkein p q T d f) (hf' : SolvesSkein p q T d' f')
    (hdep : DependsOn f (U : Set X)) (hdep' : DependsOn f' (U : Set X)) {o o' : X → Bool}
    (hdd : ∀ x ∈ M, ∀ r, (∀ y ∈ U, y ∉ M → r y = o y) → r x = false → d x r = d' x r)
    (ho : f o = f' o) (h : ∀ y ∈ U, y ∉ M → o' y = o y) : f o' = f' o' := by
  induction hn : (M.filter fun y => o' y ≠ o y).card using Nat.strong_induction_on
    generalizing o' with
  | _ n ih =>
    rcases (M.filter fun y => o' y ≠ o y).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · have : ∀ i ∈ (U : Set X), o' i = o i := fun i hi => by
        by_cases hiM : i ∈ M
        · simpa using (Finset.filter_eq_empty_iff.1 he) hiM
        · exact h i hi hiM
      rw [hdep this, hdep' this, ho]
    · obtain ⟨hxM, hxne⟩ := Finset.mem_filter.1 hx
      have hsx : ∀ y ∈ U, y ∉ M → switchAt o' x y = o y := fun y hy hyM => by
        rw [switchAt_apply_of_ne (fun e : y = x => hyM (e ▸ hxM))]; exact h y hy hyM
      have hlt : (M.filter fun y => switchAt o' x y ≠ o y).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
        · obtain ⟨hyM, hyne⟩ := Finset.mem_filter.1 hy
          rcases eq_or_ne y x with rfl | hne
          · exact hx
          · exact Finset.mem_filter.2 ⟨hyM, by rwa [switchAt_apply_of_ne hne] at hyne⟩
        · refine (Finset.mem_filter.1 (hsub hx)).2 ?_
          cases hb : o x <;> cases hb' : o' x <;> simp_all
      have hprev := ih _ hlt hsx rfl
      cases hb : o' x
      · have e := hf x (hMT hxM) o' hb
        have e' := hf' x (hMT hxM) o' hb
        rw [hprev, hdd x hxM o' h hb, ← e'] at e
        exact p.isUnit.mul_left_cancel (add_right_cancel e)
      · have hb' : switchAt o' x x = false := by simp [hb]
        have e := hf x (hMT hxM) _ hb'
        have e' := hf' x (hMT hxM) _ hb'
        rw [hprev, hdd x hxM _ hsx hb', switchAt_switchAt] at e
        rw [switchAt_switchAt, ← e] at e'
        exact (q.isUnit.mul_left_cancel (add_left_cancel e')).symm

end SkeinState

end Canon
