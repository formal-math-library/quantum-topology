/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

/-!
# Families of paths with twisted ends in a contractible space

Let `Y` be a contractible space and `A` a locally compact space.  The space of maps `A → Y` is
contractible.  So is, for a map `T : A × Y → Y`, the space of the families `γ` of paths in `Y`
with parameter in `A` whose end is the twist of the start, `γ (1, a) = T (a, γ (0, a))`: a path
is first reparametrised to rest near both ends, then its middle is contracted, and finally its
start is contracted, the end following it.

* `ContinuousMap.contractibleSpace_of_contractibleSpace`: the space of maps.
* `ContinuousMap.TwistedPath T`: the space of families of paths with twisted ends.
* `ContinuousMap.TwistedPath.contractibleSpace`: it is contractible.
-/

universe u v

open unitInterval

noncomputable section

namespace ContinuousMap

variable {A : Type u} {Y : Type v} [TopologicalSpace A] [LocallyCompactSpace A]
  [TopologicalSpace Y] [ContractibleSpace Y]

/-- The space of maps from a locally compact space to a contractible space is contractible. -/
theorem contractibleSpace_of_contractibleSpace : ContractibleSpace C(A, Y) := by
  obtain ⟨p, ⟨L⟩⟩ := id_nullhomotopic Y
  refine (contractible_iff_id_nullhomotopic _).2 ⟨const A p, ⟨?_⟩⟩
  exact
    { toFun := fun x => ⟨fun a => L (x.1, x.2 a), by fun_prop⟩
      continuous_toFun := continuous_of_continuous_uncurry _
        (L.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).eval continuous_snd)))
      map_zero_left := fun f => ext fun a => L.apply_zero _
      map_one_left := fun f => ext fun a => L.apply_one _ }

/-- The families of paths `γ` in `Y` with parameter in `A` whose end is the twist of the start,
`γ (1, a) = T (a, γ (0, a))`, with the compact-open topology. -/
abbrev TwistedPath (T : C(A × Y, Y)) : Type max u v :=
  {γ : C(I × A, Y) // ∀ a, γ (1, a) = T (a, γ (0, a))}

namespace TwistedPath

/-- The reparametrisation of `[0, 1]` which rests on the first and on the last third. -/
def rest (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)

/-- The profile which rises on the first third, is `1` on the middle one and falls on the last
one. -/
def plateau (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))))

@[fun_prop]
theorem continuous_rest : Continuous rest :=
  continuous_projIcc.comp (by fun_prop)

@[fun_prop]
theorem continuous_plateau : Continuous plateau :=
  continuous_projIcc.comp (by fun_prop)

theorem rest_zero : rest 0 = 0 :=
  Set.projIcc_of_le_left _ (by norm_num)

theorem rest_one : rest 1 = 1 :=
  Set.projIcc_of_right_le _ (by norm_num)

theorem plateau_zero : plateau 0 = 0 :=
  Set.projIcc_of_le_left _ (by norm_num)

theorem plateau_one : plateau 1 = 0 :=
  Set.projIcc_of_le_left _ (by norm_num)

/-- In the first half, the profile is `1` wherever the reparametrisation has left `0`. -/
theorem rest_eq_zero_or_plateau_eq_one {t : I} (h : (t : ℝ) ≤ 1 / 2) :
    rest t = 0 ∨ plateau t = 1 := by
  rcases le_total (3 * (t : ℝ)) 1 with h' | h'
  · exact Or.inl (Set.projIcc_of_le_left _ (by linarith))
  · exact Or.inr (Set.projIcc_of_right_le _ (le_min h' (by linarith)))

/-- In the second half, the profile is `1` wherever the reparametrisation has not reached `1`. -/
theorem rest_eq_one_or_plateau_eq_one {t : I} (h : 1 / 2 ≤ (t : ℝ)) :
    rest t = 1 ∨ plateau t = 1 := by
  rcases le_total (3 * (t : ℝ)) 2 with h' | h'
  · exact Or.inr (Set.projIcc_of_right_le _ (le_min (by linarith) (by linarith)))
  · exact Or.inl (Set.projIcc_of_right_le _ (by linarith))

/-- The space of families of paths with twisted ends in a contractible space is contractible. -/
theorem contractibleSpace (T : C(A × Y, Y)) : ContractibleSpace (TwistedPath T) := by
  obtain ⟨p, ⟨L⟩⟩ := id_nullhomotopic Y
  have hL₀ : ∀ x, L (0, x) = x := fun x => L.apply_zero x
  have hL₁ : ∀ x, L (1, x) = p := fun x => L.apply_one x
  -- the first homotopy rests near both ends
  let move : I × I → I := fun x =>
    Set.projIcc 0 1 zero_le_one ((1 - (x.1 : ℝ)) * x.2 + x.1 * rest x.2)
  have hmove : Continuous move := continuous_projIcc.comp (by fun_prop)
  have move_zero : ∀ v, move (v, 0) = 0 := fun v =>
    Set.projIcc_of_le_left _ (by simp [rest_zero])
  have move_one : ∀ v, move (v, 1) = 1 := fun v =>
    Set.projIcc_of_right_le _ (by simp [rest_one])
  let F₁ : C(I × TwistedPath T, TwistedPath T) :=
    ⟨fun x => ⟨⟨fun q => x.2.1 (move (x.1, q.1), q.2), by fun_prop⟩, fun a => by
        simpa only [ContinuousMap.coe_mk, move_zero, move_one] using x.2.2 a⟩,
      Continuous.subtype_mk (continuous_of_continuous_uncurry _
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
          ((hmove.comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)))) _⟩
  -- the second contracts the middle
  let J : C((I × TwistedPath T) × (I × A), Y) :=
    ⟨fun z => L (z.1.1 * plateau z.2.1, z.1.2.1 (rest z.2.1, z.2.2)),
      L.continuous.comp ((Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (continuous_subtype_val.comp
            (continuous_plateau.comp (continuous_fst.comp continuous_snd)))) _).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
            ((continuous_rest.comp (continuous_fst.comp continuous_snd)).prodMk
              (continuous_snd.comp continuous_snd))))⟩
  let F₂ : C(I × TwistedPath T, TwistedPath T) :=
    ⟨fun x => ⟨J.curry x, fun a => by
        simp only [ContinuousMap.curry_apply, J, ContinuousMap.coe_mk, plateau_zero, plateau_one,
          rest_zero, rest_one, mul_zero, hL₀]
        exact x.2.2 a⟩, J.curry.continuous.subtype_mk _⟩
  -- the third contracts the start
  let K : (I × TwistedPath T) × (I × A) → Y := fun z =>
    if (z.2.1 : ℝ) ≤ 1 / 2 then L (plateau z.2.1, L (z.1.1, z.1.2.1 (0, z.2.2)))
    else L (plateau z.2.1, T (z.2.2, L (z.1.1, z.1.2.1 (0, z.2.2))))
  have hstart : Continuous fun z : (I × TwistedPath T) × (I × A) =>
      L (z.1.1, z.1.2.1 (0, z.2.2)) :=
    L.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hplateau : Continuous fun z : (I × TwistedPath T) × (I × A) => plateau z.2.1 :=
    continuous_plateau.comp (continuous_fst.comp continuous_snd)
  have hK : Continuous K := by
    refine Continuous.if_le (L.continuous.comp (hplateau.prodMk hstart))
      (L.continuous.comp (hplateau.prodMk (T.continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk hstart))))
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
      fun z hz => ?_
    have h₁ : plateau z.2.1 = 1 := Set.projIcc_of_right_le _ (by rw [hz]; norm_num)
    simp only [h₁, hL₁]
  let F₃ : C(I × TwistedPath T, TwistedPath T) :=
    ⟨fun x => ⟨(⟨K, hK⟩ : C((I × TwistedPath T) × (I × A), Y)).curry x, fun a => by
        have h₁ : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
        have h₀ : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
        simp only [ContinuousMap.curry_apply, ContinuousMap.coe_mk, K, if_neg h₁, if_pos h₀,
          plateau_zero, plateau_one, hL₀]⟩,
      (⟨K, hK⟩ : C((I × TwistedPath T) × (I × A), Y)).curry.continuous.subtype_mk _⟩
  have e₁ : ∀ γ, F₁ (0, γ) = γ := fun γ => Subtype.ext (ext fun q => by
    change γ.1 (move (0, q.1), q.2) = γ.1 q
    rw [show move (0, q.1) = q.1 by simp [move]])
  have e₁₂ : ∀ γ, F₁ (1, γ) = F₂ (0, γ) := fun γ => Subtype.ext (ext fun q => by
    change γ.1 (move (1, q.1), q.2) = L (0 * plateau q.1, γ.1 (rest q.1, q.2))
    rw [zero_mul, hL₀, show move (1, q.1) = rest q.1 by simp [move]])
  have e₂₃ : ∀ γ, F₂ (1, γ) = F₃ (0, γ) := fun γ => Subtype.ext (ext fun q => by
    change L (1 * plateau q.1, γ.1 (rest q.1, q.2)) = K ((0, γ), q)
    rw [one_mul]
    simp only [K, hL₀]
    split_ifs with h
    · rcases rest_eq_zero_or_plateau_eq_one h with e | e
      · rw [e]
      · rw [e, hL₁, hL₁]
    · rcases rest_eq_one_or_plateau_eq_one (le_of_not_ge h) with e | e
      · rw [e, γ.2]
      · rw [e, hL₁, hL₁])
  let γ₀ : TwistedPath T := F₃ (1, F₃ (0, ⟨⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then L (plateau q.1, p)
      else L (plateau q.1, T (q.2, p)),
    Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun q hq => by
      have h₁ : plateau q.1 = 1 := Set.projIcc_of_right_le _ (by rw [hq]; norm_num)
      simp only [h₁, hL₁]⟩, fun a => by
        have h₁ : ¬(((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
        have h₀ : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
        simp only [ContinuousMap.coe_mk, if_neg h₁, if_pos h₀, plateau_zero, plateau_one, hL₀]⟩))
  have e₃ : ∀ γ γ', F₃ (1, γ) = F₃ (1, γ') := fun γ γ' => Subtype.ext (ext fun q => by
    change K ((1, γ), q) = K ((1, γ'), q)
    simp only [K, hL₁])
  let H₁ : ContinuousMap.Homotopy (.id (TwistedPath T)) (F₁.comp ⟨fun γ => (1, γ), by fun_prop⟩) :=
    ⟨F₁, e₁, fun _ => rfl⟩
  let H₂ : ContinuousMap.Homotopy (F₁.comp ⟨fun γ => (1, γ), by fun_prop⟩)
      (F₂.comp ⟨fun γ => (1, γ), by fun_prop⟩) := ⟨F₂, fun γ => (e₁₂ γ).symm, fun _ => rfl⟩
  let H₃ : ContinuousMap.Homotopy (F₂.comp ⟨fun γ => (1, γ), by fun_prop⟩)
      (const _ γ₀) := ⟨F₃, fun γ => (e₂₃ γ).symm, fun γ => e₃ γ _⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨γ₀, ⟨(H₁.trans H₂).trans H₃⟩⟩

end TwistedPath

end ContinuousMap
