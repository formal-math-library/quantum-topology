import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Algebra

/-!
# Horizontal chords as tangential derivations

The chord between the strands `i` and `j` acts on series in the strand variables by the tangential
derivation `tⁱʲ`, with `xⱼ` at the place `i` and `xᵢ` at the place `j`. These derivations satisfy
the infinitesimal braid relations, so the completed algebra of horizontal chords acts on series,
and the strand maps correspond to the simplicial and coproduct maps.

## Main definitions

* `Canon.TangentialDerivation.chordDerivation i j`: the derivation `tⁱʲ`;
* `Canon.HorizontalChordAlgebra.seriesAction`: the action of the completed algebra of chords.
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

variable {R : Type*} [CommRing R] {m n : ℕ}

namespace TangentialDerivation

/-- The derivation `tⁱʲ`: the variable `i` receives `xⱼ`, the variable `j` receives `xᵢ`, the
others zero. It is zero for `i = j`. -/
def chordDerivation (i j : Fin m) : TangentialDerivation R m where
  coord l := if i = j then 0 else if l = i then var j else if l = j then var i else 0
  coord_mem l := by
    split_ifs <;> first | exact zero_mem _ | exact var_mem_lieSeries _
  coeff_self l := by
    split_ifs with h h₁ h₂
    · exact map_zero _
    · exact coeff_var_of_ne (h₁ ▸ h)
    · exact coeff_var_of_ne (h₂ ▸ Ne.symm h)
    · exact map_zero _

theorem coord_chordDerivation {i j : Fin m} (h : i ≠ j) (l : Fin m) :
    (chordDerivation i j : TangentialDerivation R m).coord l =
      if l = i then var j else if l = j then var i else 0 := if_neg h

theorem chordDerivation_comm (i j : Fin m) :
    (chordDerivation i j : TangentialDerivation R m) = chordDerivation j i := by
  refine TangentialDerivation.ext (funext fun l => ?_)
  rcases eq_or_ne i j with rfl | h
  · rfl
  rw [coord_chordDerivation h, coord_chordDerivation h.symm]
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.symm.trans h₂) h

@[simp]
theorem chordDerivation_self (i : Fin m) : (chordDerivation i i : TangentialDerivation R m) = 0 :=
  TangentialDerivation.ext (funext fun _ => if_pos rfl)

theorem chordDerivation_zero_one :
    (chordDerivation 0 1 : TangentialDerivation R 3) =
      exchange.pullback ![some 0, some 1, none] := by
  refine TangentialDerivation.ext (funext fun l => ?_)
  fin_cases l <;>
    simp [chordDerivation, pullback, exchange, mergeSeries_var_eq_sum, Finset.sum_filter,
      Fin.sum_univ_three]

theorem chordDerivation_one_two :
    (chordDerivation 1 2 : TangentialDerivation R 3) =
      exchange.pullback ![none, some 0, some 1] := by
  refine TangentialDerivation.ext (funext fun l => ?_)
  fin_cases l <;>
    simp [chordDerivation, pullback, exchange, mergeSeries_var_eq_sum, Finset.sum_filter,
      Fin.sum_univ_three]

theorem toEnd_chordDerivation_var {i j : Fin m} (h : i ≠ j) (l : Fin m) :
    (chordDerivation i j).toEnd (var l : FreeSeries R (Fin m)) =
      if l = i then var i * var j - var j * var i
      else if l = j then var j * var i - var i * var j else 0 := by
  rw [toEnd_var, coord_chordDerivation h]
  split_ifs with h₁ h₂
  · rw [h₁]
  · rw [h₂]
  · simp

theorem toEnd_chordDerivation_sum (i j : Fin m) :
    (chordDerivation i j).toEnd (∑ l, var l : FreeSeries R (Fin m)) = 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp
  rw [map_sum, sum_eq_add i j h]
  · simp [toEnd_chordDerivation_var h, h.symm]
  · intro l _ hl
    simp [toEnd_chordDerivation_var h, hl.1, hl.2]
  · simp
  · simp

theorem divergenceSeries_chordDerivation (i j : Fin m) :
    (chordDerivation i j : TangentialDerivation R m).divergenceSeries = 0 := by
  refine sum_eq_zero fun l _ => ?_
  suffices e : rightDeriv l ((chordDerivation i j : TangentialDerivation R m).coord l) = 0 by
    rw [e, mul_zero]
  refine ext_coeff fun w => ?_
  rw [rightDeriv, coeff_ofCoeff, map_zero]
  rcases w with _ | ⟨a, w⟩
  · exact (chordDerivation i j).coeff_self l
  · classical
    rcases eq_or_ne i j with rfl | h
    · simp
    rw [coord_chordDerivation h]
    split_ifs <;> simp [coeff_var]

theorem lie_chordDerivation_disjoint {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅(chordDerivation i j : TangentialDerivation R m),
      (chordDerivation k l : TangentialDerivation R m)⁆ = 0 := by
  refine TangentialDerivation.ext (funext fun p => ?_)
  rw [coord_lie, coord_chordDerivation hij, coord_chordDerivation hkl, coord_zero, Pi.zero_apply]
  by_cases hi : p = i
  · subst hi
    simp [toEnd_chordDerivation_var hkl, hik, hil, hjk, hjl]
  by_cases hj : p = j
  · subst hj
    simp [toEnd_chordDerivation_var hkl, hij.symm, hik, hil, hjk, hjl]
  by_cases hk : p = k
  · subst hk
    simp [toEnd_chordDerivation_var hij, hik.symm, hjk.symm, hil.symm, hjl.symm]
  by_cases hl : p = l
  · subst hl
    simp [toEnd_chordDerivation_var hij, hkl.symm, hil.symm, hjl.symm, hik.symm, hjk.symm]
  simp [hi, hj, hk, hl]

theorem lie_chordDerivation_fourTerm {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⁅(chordDerivation i j : TangentialDerivation R m),
      (chordDerivation i k + chordDerivation j k : TangentialDerivation R m)⁆ = 0 := by
  refine TangentialDerivation.ext (funext fun p => ?_)
  rw [coord_lie, coord_add, Pi.add_apply, coord_chordDerivation hij, coord_chordDerivation hik,
    coord_chordDerivation hjk, coord_zero, Pi.zero_apply, toEnd_add, LinearMap.add_apply]
  by_cases hi : p = i
  · subst hi
    simp [toEnd_chordDerivation_var hij, toEnd_chordDerivation_var hik,
      toEnd_chordDerivation_var hjk, hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
  by_cases hj : p = j
  · subst hj
    simp [toEnd_chordDerivation_var hij, toEnd_chordDerivation_var hik,
      toEnd_chordDerivation_var hjk, hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
  by_cases hk : p = k
  · subst hk
    simp [toEnd_chordDerivation_var hij, hij.symm, hik.symm, hjk.symm]
  simp [hi, hj, hk]

theorem isInfinitesimalBraidFamily_chordDerivation :
    IsInfinitesimalBraidFamily
      fun i j : Fin m => (chordDerivation i j : TangentialDerivation R m).toEnd where
  symm i j := by rw [chordDerivation_comm]
  diag i := by rw [chordDerivation_self, toEnd_zero]
  disjoint hij hkl hik hil hjk hjl := sub_eq_zero.1 <| by
    rw [← toEnd_lie, lie_chordDerivation_disjoint hij hkl hik hil hjk hjl, toEnd_zero]
  fourTerm hij hik hjk := sub_eq_zero.1 <| by
    rw [← toEnd_add, ← toEnd_lie, lie_chordDerivation_fourTerm hij hik hjk, toEnd_zero]

/-- Simplicial and coproduct maps send `tⁱʲ` to the sum over the lifts of the chord. -/
theorem pullback_chordDerivation (f : Fin n → Option (Fin m)) {i j : Fin m} (h : i ≠ j) :
    (chordDerivation i j : TangentialDerivation R m).pullback f =
      ∑ a with f a = some i, ∑ b with f b = some j, chordDerivation a b := by
  refine TangentialDerivation.ext (funext fun l => ?_)
  have hsum : ∀ (s : Finset (Fin n)) (u : Fin n → TangentialDerivation R n),
      (∑ a ∈ s, u a).coord l = ∑ a ∈ s, (u a).coord l := fun s u => by
    rw [show (∑ a ∈ s, u a).coord = coordHom (∑ a ∈ s, u a) from rfl, map_sum, Finset.sum_apply]
    rfl
  have hab : ∀ a ∈ univ.filter (fun a => f a = some i), ∀ b ∈ univ.filter (fun b => f b = some j),
      a ≠ b := fun a ha b hb e => by
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact h (Option.some_injective _ (ha.symm.trans (e ▸ hb)))
  simp only [hsum]
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => coord_chordDerivation (hab a ha b hb) l]
  cases hl : f l with
  | none =>
    rw [coord_pullback_of_none _ hl]
    refine (sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_).symm
    simp only [mem_filter, mem_univ, true_and] at ha hb
    rw [if_neg (by rintro rfl; simp [hl] at ha), if_neg (by rintro rfl; simp [hl] at hb)]
  | some p =>
    rw [coord_pullback_of_some _ hl, coord_chordDerivation h]
    by_cases hi : p = i
    · subst hi
      rw [if_pos rfl, mergeSeries_var_eq_sum]
      refine ((sum_eq_single l ?_ ?_).trans (sum_congr rfl fun b _ => if_pos rfl)).symm
      · intro a ha hal
        refine sum_eq_zero fun b hb => ?_
        simp only [mem_filter, mem_univ, true_and] at hb
        rw [if_neg hal.symm, if_neg (by rintro rfl; exact h (Option.some_injective _
          (hl.symm.trans hb)))]
      · simp [hl]
    by_cases hj : p = j
    · subst hj
      rw [if_neg hi, if_pos rfl, mergeSeries_var_eq_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_eq_single l]
      · simp only [mem_filter, mem_univ, true_and] at ha
        rw [if_neg (by rintro rfl; exact h (Option.some_injective _ (ha.symm.trans hl))),
          if_pos rfl]
      · intro b hb hbl
        simp only [mem_filter, mem_univ, true_and] at ha
        rw [if_neg (by rintro rfl; exact hi (Option.some_injective _ (hl.symm.trans ha))),
          if_neg hbl.symm]
      · simp [hl]
    rw [if_neg hi, if_neg hj, map_zero]
    refine (sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_).symm
    simp only [mem_filter, mem_univ, true_and] at ha hb
    rw [if_neg (by rintro rfl; exact hi (Option.some_injective _ (hl.symm.trans ha))),
      if_neg (by rintro rfl; exact hj (Option.some_injective _ (hl.symm.trans hb)))]

end TangentialDerivation

namespace HorizontalChordAlgebra

open TangentialDerivation

/-- The action of the algebra of horizontal chords on series in the strand variables, the chord
between `i` and `j` acting as `tⁱʲ`. -/
def action : HorizontalChordAlgebra R m →ₐ[R] Module.End R (FreeSeries R (Fin m)) :=
  lift (fun i j => (chordDerivation i j).toEnd) isInfinitesimalBraidFamily_chordDerivation

@[simp]
theorem action_chord (i j : Fin m) :
    action (chord i j : HorizontalChordAlgebra R m) = (chordDerivation i j).toEnd :=
  lift_chord _ _ i j

theorem action_mem_degreeGE {k : ℕ} {a : HorizontalChordAlgebra R m} (ha : a ∈ degree R m k)
    {d : ℕ} {s : FreeSeries R (Fin m)} (hs : s ∈ degreeGE d) : action a s ∈ degreeGE (d + k) := by
  induction ha using Submodule.pow_induction_on_left' generalizing d s with
  | algebraMap r => simpa [Module.algebraMap_end_apply] using Submodule.smul_mem _ r hs
  | add x y i hx hy ihx ihy =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ihx hs) (ihy hs)
  | mem_mul c hc i x hx ih =>
    rw [map_mul, Module.End.mul_apply]
    have h := ih hs
    generalize action x s = t at h
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hc
      rw [action_chord]
      exact (chordDerivation p q).raisesDegree_toEnd _ _ h
    | zero => simp
    | add c c' _ _ e e' => rw [map_add, LinearMap.add_apply]; exact add_mem e e'
    | smul r c _ e => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r e

/-- The action of the completed algebra of horizontal chords on series, degree by degree. -/
def seriesAction : gradedCompletion (degree R m) →ₐ[R] Module.End R (FreeSeries R (Fin m)) :=
  AlgHom.ofLinearMap
    { toFun := fun x =>
        { toFun := fun s => seriesSum fun k => action (component k x) s
          map_add' := fun s t => GradedCompletion.ext fun k => by
            simp [seriesSum, sum_add_distrib]
          map_smul' := fun r s => GradedCompletion.ext fun k => by simp [seriesSum, smul_sum] }
      map_add' := fun x y => LinearMap.ext fun s => GradedCompletion.ext fun k => by
        simp [seriesSum, sum_add_distrib]
      map_smul' := fun r x => LinearMap.ext fun s => GradedCompletion.ext fun k => by
        simp [seriesSum, smul_sum] }
    (by
      refine LinearMap.ext fun s => GradedCompletion.ext fun k => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, seriesSum, component_mk,
        Module.End.one_apply]
      rw [sum_eq_single 0 (fun j _ hj => by simp [component_one, hj]) (by simp)]
      simp [component_one])
    (by
      intro x y
      refine LinearMap.ext fun s => GradedCompletion.ext fun n => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
      set t : FreeSeries R (Fin m) := seriesSum fun k => action (component k y) s with ht
      have hy : ∀ (z : gradedCompletion (degree R m)) (u : FreeSeries R (Fin m)) (k : ℕ),
          action (component k z) u ∈ degreeGE k := fun z u k => by
        simpa using action_mem_degreeGE (component_mem k z) (mem_degreeGE_zero u)
      have hrest : t - ∑ b ∈ range (n + 1), action (component b y) s ∈ degreeGE (n + 1) := by
        intro j hj
        rw [map_sub, ht, component_seriesSum (hy y s) hj, map_sum, sub_self]
      have h : ∀ a, component n (action (component a x) t) =
          ∑ b ∈ range (n + 1), component n (action (component a x * component b y) s) := by
        intro a
        have h1 := action_mem_degreeGE (component_mem a x) hrest n (by omega)
        rw [map_sub, map_sub, sub_eq_zero] at h1
        rw [h1, map_sum, map_sum]
        simp [Module.End.mul_apply]
      simp only [seriesSum, component_mk, component_mul, map_sum, LinearMap.sum_apply, h]
      rw [← sum_product', sum_sigma']
      refine (sum_bij_ne_zero (fun p _ _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_).symm
      · intro p hp hne
        simp only [mem_sigma, mem_range, mem_antidiagonal, and_true]
        by_contra hlt
        apply hne
        simpa using action_mem_degreeGE (SetLike.mul_mem_graded (component_mem p.1 x)
          (component_mem p.2 y)) (mem_degreeGE_zero s) n (by omega)
      · intro p _ _ q _ _ e
        simpa using congrArg Sigma.snd e
      · rintro ⟨k, p⟩ hp hne
        simp only [mem_sigma, mem_range, mem_antidiagonal] at hp
        exact ⟨p, by simp only [mem_product, mem_range]; omega, hne, by rw [hp.2]⟩
      · intro p _ _; rfl)

theorem seriesAction_apply (x : gradedCompletion (degree R m)) (s : FreeSeries R (Fin m)) :
    seriesAction x s = seriesSum fun k => action (component k x) s := rfl

/-- A series evaluated at the derivations of elements of degree one acts as the substituted series
of chords. -/
theorem evalOperators_action {Y : Type*} (c : Y → HorizontalChordAlgebra R m)
    (φ : FreeSeries R Y) (x : gradedCompletion (degree R m))
    (hx : ∀ k, component k x = FreeAlgebra.lift R c (component k φ)) :
    evalOperators (fun y => action (c y)) φ = seriesAction x := by
  have e : (action : HorizontalChordAlgebra R m →ₐ[R] _).comp (FreeAlgebra.lift R c) =
      FreeAlgebra.lift R fun y => action (c y) := FreeAlgebra.hom_ext (funext fun y => by simp)
  refine LinearMap.ext fun s => ?_
  simp only [seriesAction_apply, evalOperators, LinearMap.coe_mk, AddHom.coe_mk]
  refine congrArg seriesSum (funext fun k => ?_)
  rw [hx, ← e, AlgHom.comp_apply]

end HorizontalChordAlgebra

end

end Canon
