import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoverGeometry

/-!
# Coordinates on equivariant cochains

An equivariant cochain is determined by its values on the base tuples, those tuples of meeting
indices whose first group element is the identity. Spreading values on base tuples by translation
identifies the cochains with a power of the Lie algebra, linearly over `ℝ`, and over `ℂ` when
every element of the group acts complex-linearly.

## Main results

* `Canon.CoreCover.spread`
* `Canon.CoreCover.spread_mem_cochains`
* `Canon.CoreCover.spread_restrict`
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Canon.CoreCover

open UpperHalfSpace3

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {n : ℕ}

/-- Translations compose. -/
theorem translate_translate (γ δ : Γ) (s : Fin n → Γ × V) :
    translate γ (translate δ s) = translate (γ * δ) s :=
  funext fun _ => Prod.ext (mul_assoc γ δ _).symm rfl

/-- Translation by the identity. -/
theorem translate_one (s : Fin n → Γ × V) : translate 1 s = s :=
  funext fun _ => Prod.ext (one_mul _) rfl

/-- A tuple obtained by leaving out entries of a meeting tuple meets. -/
theorem Meets.comp {m : ℕ} {s : Fin (n + 1) → Γ × V} (hs : Meets g h c r s)
    (f : Fin (m + 1) → Fin (n + 1)) : Meets g h c r (s ∘ f) :=
  hs.mono fun _ hp => mem_iInter.2 fun j => mem_iInter.1 hp (f j)

variable (Γ g h c r) in
/-- The meeting tuples whose first group element is the identity. -/
abbrev baseTuples (n : ℕ) : Set (Fin (n + 1) → Γ × V) :=
  {s | Meets g h c r s ∧ (s 0).1 = 1}

/-- The base tuple in the orbit of a meeting tuple. -/
def baseOf {s : Fin (n + 1) → Γ × V} (hs : Meets g h c r s) : baseTuples Γ g h c r n :=
  ⟨translate (s 0).1⁻¹ s, (meets_translate_iff _ s).2 hs, inv_mul_cancel _⟩

/-- A base tuple is the base tuple of its orbit. -/
theorem baseOf_coe (s : baseTuples Γ g h c r n) : baseOf s.2.1 = s :=
  Subtype.ext (by simp [baseOf, s.2.2, translate_one])

open Classical in
/-- The cochain with given values on the base tuples. -/
def spread (u : baseTuples Γ g h c r n → Sl2) (s : Fin (n + 1) → Γ × V) : Sl2 :=
  if hs : Meets g h c r s then Sl2.adjoint (s 0).1.1 (u (baseOf hs)) else 0

/-- The value of a spread cochain on a meeting tuple. -/
theorem spread_of_meets (u : baseTuples Γ g h c r n → Sl2) {s : Fin (n + 1) → Γ × V}
    (hs : Meets g h c r s) : spread u s = Sl2.adjoint (s 0).1.1 (u (baseOf hs)) :=
  dif_pos hs

/-- A spread cochain vanishes on tuples that do not meet. -/
theorem spread_of_not_meets (u : baseTuples Γ g h c r n → Sl2) {s : Fin (n + 1) → Γ × V}
    (hs : ¬ Meets g h c r s) : spread u s = 0 :=
  dif_neg hs

/-- A spread cochain has the given values on base tuples. -/
theorem spread_coe (u : baseTuples Γ g h c r n → Sl2) (s : baseTuples Γ g h c r n) :
    spread u s.1 = u s := by
  rw [spread_of_meets u s.2.1, baseOf_coe, s.2.2]
  exact Sl2.adjoint_one _

/-- A spread cochain is equivariant. -/
theorem spread_translate (u : baseTuples Γ g h c r n → Sl2) (γ : Γ) (s : Fin (n + 1) → Γ × V) :
    spread u (translate γ s) = Sl2.adjoint γ.1 (spread u s) := by
  by_cases hs : Meets g h c r s
  · have hb : baseOf ((meets_translate_iff γ s).2 hs) = baseOf hs := by
      refine Subtype.ext ?_
      show translate (γ * (s 0).1)⁻¹ (translate γ s) = translate (s 0).1⁻¹ s
      rw [translate_translate, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [spread_of_meets u hs, spread_of_meets u ((meets_translate_iff γ s).2 hs), hb,
      ← Sl2.adjoint_mul]
    rfl
  · rw [spread_of_not_meets u hs,
      spread_of_not_meets u fun h' => hs ((meets_translate_iff γ s).1 h'), map_zero]

/-- A spread cochain is a cochain. -/
theorem spread_mem_cochains (u : baseTuples Γ g h c r n → Sl2) :
    spread u ∈ cochains (Γ := Γ) g h c r n :=
  ⟨fun _ hs => spread_of_not_meets u hs, spread_translate u⟩

/-- A cochain is the spread of its values on base tuples. -/
theorem spread_restrict {x : (Fin (n + 1) → Γ × V) → Sl2} (hx : x ∈ cochains g h c r n) :
    spread (fun s : baseTuples Γ g h c r n => x s.1) = x := by
  funext s
  by_cases hs : Meets g h c r s
  · rw [spread_of_meets _ hs, ← hx.2]
    exact congrArg x (by simp [baseOf, translate_translate, translate_one])
  · rw [spread_of_not_meets _ hs, hx.1 s hs]

/-- Spreading is additive. -/
theorem spread_add (u v : baseTuples Γ g h c r n → Sl2) : spread (u + v) = spread u + spread v := by
  funext s
  by_cases hs : Meets g h c r s <;> simp [spread, hs]

/-- Spreading commutes with the scalars that act linearly with every element of the group. -/
theorem spread_smul {R : Type*} [Zero R] [SMulZeroClass R Sl2]
    (hR : ∀ (γ : Γ) (a : R) (X : Sl2), Sl2.adjoint γ.1 (a • X) = a • Sl2.adjoint γ.1 X) (a : R)
    (u : baseTuples Γ g h c r n → Sl2) : spread (a • u) = a • spread u := by
  funext s
  by_cases hs : Meets g h c r s <;> simp [spread, hs, hR]

/-- The coboundary of a cochain is a cochain. -/
theorem coboundary_mem_cochains {x : (Fin (n + 1) → Γ × V) → Sl2}
    (hx : x ∈ cochains g h c r n) : coboundary g h c r n x ∈ cochains g h c r (n + 1) := by
  refine ⟨fun s hs => ?_, fun γ s => ?_⟩
  · simp [coboundary, hs]
  · have ht : ∀ j : Fin (n + 2), translate γ s ∘ j.succAbove = translate γ (s ∘ j.succAbove) :=
      fun _ => rfl
    by_cases hs : Meets g h c r s
    · simp [coboundary, hs, (meets_translate_iff γ s).2 hs, ht, hx.2, map_sum, map_smul]
    · simp [coboundary, hs, mt (meets_translate_iff γ s).1 hs]

end Canon.CoreCover

end
