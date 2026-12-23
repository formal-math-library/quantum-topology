import Canon.NumberTheory.PAdicHodge.TateSen.Inflation
import Mathlib.NumberTheory.Padics.RingHoms

open TateSen

namespace NT.Witnesses.NumberTheory.PAdicHodge.TateSen.Inflation

/-- `ℤ_3` acting on `ℚ_3^{ℤ/3}` by cyclic shift through `ℤ_3 → ℤ/3`:
`(g • f)(i) = f(i - (g mod 3))`. -/
noncomputable abbrev shiftAction : MulSemiringAction (Multiplicative ℤ_[3]) (ZMod 3 → ℚ_[3]) where
  smul g f i := f (i - PadicInt.toZMod (Multiplicative.toAdd g))
  one_smul f := by
    funext i
    change f (i - PadicInt.toZMod 0) = f i
    rw [map_zero, sub_zero]
  mul_smul g h f := by
    funext i
    change f (i - PadicInt.toZMod (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
      f (i - PadicInt.toZMod (Multiplicative.toAdd g) - PadicInt.toZMod (Multiplicative.toAdd h))
    rw [map_add, sub_add_eq_sub_sub]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

attribute [local instance] shiftAction

/-- `(g • f)(i) = f(i - (g mod 3))`. -/
theorem shiftAction_apply (g : Multiplicative ℤ_[3]) (f : ZMod 3 → ℚ_[3]) (i : ZMod 3) :
    (g • f) i = f (i - PadicInt.toZMod (Multiplicative.toAdd g)) :=
  rfl

/-- The constant functions `ℚ_3 ⊆ ℚ_3^{ℤ/3}`, as a `ℤ_3`-subalgebra. -/
def constSubalgebra : Subalgebra ℤ_[3] (ZMod 3 → ℚ_[3]) where
  carrier := {f | ∀ i, f i = f 0}
  mul_mem' {a b} ha hb i := by
    show a i * b i = a 0 * b 0
    rw [ha i, hb i]
  add_mem' {a b} ha hb i := by
    show a i + b i = a 0 + b 0
    rw [ha i, hb i]
  algebraMap_mem' _ _ := rfl

/-- `Λ̃^H = (ℚ_3^{ℤ/3})^H` as a `ℤ_3`-subalgebra. -/
def fixedSubalgebra (H : Subgroup (Multiplicative ℤ_[3])) : Subalgebra ℤ_[3] (ZMod 3 → ℚ_[3]) where
  carrier := {f | ∀ h ∈ H, h • f = f}
  mul_mem' {a b} ha hb h hh := by rw [smul_mul', ha h hh, hb h hh]
  add_mem' {a b} ha hb h hh := by rw [smul_add, ha h hh, hb h hh]
  algebraMap_mem' _ _ _ := rfl

/-- The constants are fixed by `ℤ_3`. -/
theorem smul_eq_of_mem_constSubalgebra {f : ZMod 3 → ℚ_[3]} (hf : f ∈ constSubalgebra)
    (g : Multiplicative ℤ_[3]) : g • f = f := by
  funext i
  rw [shiftAction_apply, hf, hf i]

/-- The normalized trace `R(f) = 3⁻¹ Σ_i f(i)` of `ℚ_3^{ℤ/3}/ℚ_3`. -/
noncomputable def avgThree (f : ZMod 3 → ℚ_[3]) : ZMod 3 → ℚ_[3] :=
  fun _ => (3 : ℚ_[3])⁻¹ * ∑ i, f i

/-- Tate's normalized traces on `ℚ_3^{ℤ/3}`: `Λ_{H,0} = ℚ_3`, `Λ_{H,n} = Λ̃^H` (`n ≥ 1`). -/
noncomputable def tateTracesThree :
    NormalizedTraces (Multiplicative ℤ_[3]) ℤ_[3] (ZMod 3 → ℚ_[3]) where
  c₂ := 1
  threshold _ := 0
  level H n := if n = 0 then constSubalgebra else fixedSubalgebra H
  trace _ n := if n = 0 then avgThree else id

/-- Tate's normalized-trace tower on the split `ℤ/3`-extension `ℚ_3^{ℤ/3}` of `ℚ_3` (`ℤ_3` acting
by cyclic shift through `ℤ_3 → ℤ/3`) satisfies the level laws of (TS2) for every subgroup. -/
theorem model : tateTracesThree.LevelLaws fun _ => True := by
  have hlev : ∀ H n, tateTracesThree.level H n =
      if n = 0 then constSubalgebra else fixedSubalgebra H := fun _ _ => rfl
  refine ⟨fun H _ n _ x hx h _ => ?_, fun H _ n _ g x hx => ?_, fun H _ n m _ hnm => ?_,
    fun H₁ H₂ _ _ hle n _ _ => ?_⟩
  · rw [hlev] at hx
    split_ifs at hx
    · exact smul_eq_of_mem_constSubalgebra hx h
    · exact hx h ‹_›
  · rw [hlev] at hx ⊢
    split_ifs at hx ⊢
    · rw [smul_eq_of_mem_constSubalgebra hx g]
      exact hx
    · intro h hh
      rw [← mul_smul, mul_comm, mul_smul, hx h hh]
  · rw [hlev, hlev]
    by_cases hn : n = 0
    · by_cases hm : m = 0
      · rw [if_pos hn, if_pos hm]
      · rw [if_pos hn, if_neg hm]
        exact fun f hf h _ => smul_eq_of_mem_constSubalgebra hf h
    · rw [if_neg hn, if_neg (by omega)]
  · rw [hlev, hlev]
    split_ifs
    · exact le_rfl
    · exact fun f hf h hh => hf h (hle hh)

/-- The tower is not constant: `(1, 0, 0) ∈ Λ_{1,1} = Λ̃`, `∉ Λ_{1,0} = ℚ_3`. -/
theorem tateTracesThree_level_ne :
    tateTracesThree.level ⊥ 1 ≠ tateTracesThree.level ⊥ 0 := by
  intro h
  have hx : (Pi.single 0 1 : ZMod 3 → ℚ_[3]) ∈ tateTracesThree.level ⊥ 1 := fun g hg => by
    rw [Subgroup.mem_bot.mp hg, one_smul]
  rw [h] at hx
  have := hx 1
  simp at this

/-- The shift action is non-trivial: `1 ∈ ℤ_3` moves `(1, 0, 0)`. -/
theorem shiftAction_ne :
    (Multiplicative.ofAdd (1 : ℤ_[3])) • (Pi.single 0 1 : ZMod 3 → ℚ_[3]) ≠ Pi.single 0 1 := by
  intro h
  have := congrFun h 1
  rw [shiftAction_apply, toAdd_ofAdd, map_one, sub_self] at this
  simp at this

end NT.Witnesses.NumberTheory.PAdicHodge.TateSen.Inflation
