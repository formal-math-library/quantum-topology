/-
At some root of unity the strong form of the handle slide fails for the trivial colour.
-/
import Canon.QuantumInvariant.WRT
import Canon.Lemmas.QuantumInvariant.LevelOne
import Canon.Lemmas.QuantumInvariant.LevelOneSimple
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.TrivialColour
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues

/-!
# The trivial colour and the strong form of the handle slide

The colour `V_0` gives every closed braid the invariant `1`
(`QuantumInvariant.braidValue_single_zero`).  So at every root of unity it is non-degenerate, its
invariant is one of framed links without orientation and it is unchanged by handle slides.

The strong form of the handle slide is a further condition.  For `sl₂`, slide a component with
the module `V_2`, whose highest weight is in the root lattice, over a component with `V_0`.  If
the link does not change up to isotopy, only the framing of the sliding component changes, say
by `d`, and the invariant is multiplied by the twist `s ^ (8 d)`.  The invariant before the slide
is a Laurent polynomial with the value `3` at `s = 1`, so at all but finitely many roots of unity
the strong form fails.

## Main results

* `WRT.Lie.value_single_zero`: the value of the trivial colour is `1` at every number `ζ`.
* `WRT.Lie.exists_not_isStrongKirbyColor_single_zero`: a slide that changes only a framing shows
  a root of unity at which the trivial colour of `sl₂` is not a strong Kirby colour.
-/

open scoped Manifold
open QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

section Value

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {N n : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I}

/-- The value of the trivial colour is `1` at every number `ζ`: it does not vanish on the
unknots with framing `±1`, and it depends neither on the link nor on its presentation. -/
theorem value_single_zero (ζ : ℂ) (hρ : IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (h0 : (0 : I → ℤ) ∈ Set.range col)
    (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyColor.value C ζ ρ col (braiding C ratParam ρ ρ w₀) (Pi.single 0 1) w = 1 := by
  unfold IsStrongKirbyColor.value
  rw [braidValue_single_zero C ratParam
    (pow_index_pow_ne_one C ratParam hw₀.isFiniteType not_isOfFinOrder_ratFuncX) hρ hw₀ h0 w]
  exact RatFunc.eval_one _ _

/-- Colours on the components that are single modules, read as the indicator of the weights: the
form in which `QuantumInvariant.IsLinkValue` reads them. -/
theorem colouredValue_single (ζ : ℂ) {m : ℕ} (w : List (Fin (n - 1) × Bool))
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Function.Bijective e)
    (wt : Fin m → I → ℤ) :
    colouredValue C ζ ρ col w₀ w e (fun a => Pi.single (wt a) 1) =
      RatFunc.eval (RingHom.id ℂ) ζ (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w
        fun k μ => if ∃ c, e c = k ∧ wt c = μ then 1 else 0) := by
  classical
  unfold colouredValue
  refine congrArg (fun ω => RatFunc.eval (RingHom.id ℂ) ζ
    (braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w ω)) ?_
  funext k μ
  obtain ⟨c, rfl⟩ := he.2 k
  rw [Finset.sum_eq_single c (fun a _ ha => if_neg fun h => ha (he.1 h))
    (fun h => absurd (Finset.mem_univ c) h), if_pos rfl]
  dsimp only
  rw [Pi.single_apply]
  by_cases h : μ = wt c
  · rw [if_pos h, if_pos ⟨c, rfl, h.symm⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨d, hd, hd'⟩
    exact h (he.1 hd ▸ hd'.symm)

end Value

/-- A Laurent polynomial that is not zero vanishes at finitely many numbers. -/
theorem finite_setOf_eval_eq_zero {x : RatFunc ℂ} (hx : x ∈ laurentRing ℂ) (h : x ≠ 0) :
    {ζ : ℂ | ζ ≠ 0 ∧ RatFunc.eval (RingHom.id ℂ) ζ x = 0}.Finite := by
  refine ((RatFunc.num x).roots.toFinset.finite_toSet).subset fun ζ hζ => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.num_ne_zero h)]
  have h1 := hζ.2
  rw [RatFunc.eval, div_eq_zero_iff] at h1
  exact h1.resolve_right (eval₂_denom_ne_zero_of_mem_laurentRing hx hζ.1)

/-- For every positive `d` there are infinitely many roots of unity that are not `d`-th roots of
unity, so one is outside a given finite set. -/
theorem exists_isOfFinOrder_pow_ne_one {S : Set ℂ} (hS : S.Finite) (d : ℕ) (hd : d ≠ 0) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ζ ^ d ≠ 1 ∧ ζ ∉ S := by
  have hfin : (S ∪ {ζ : ℂ | ζ ^ d = 1}).Finite := by
    refine hS.union ((Polynomial.X ^ d - Polynomial.C (1 : ℂ)).roots.toFinset.finite_toSet.subset
      fun ζ hζ => ?_)
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hd) 1)]
    simp [show ζ ^ d = 1 from hζ]
  let z : ℕ → ℂ := fun p => Complex.exp (2 * Real.pi * Complex.I / ((p + 1 : ℕ) : ℂ))
  have hz : ∀ p, IsPrimitiveRoot (z p) (p + 1) := fun p =>
    Complex.isPrimitiveRoot_exp _ p.succ_ne_zero
  have hinj : Function.Injective z := fun p q h => by
    have := (hz p).unique (h ▸ hz q)
    omega
  obtain ⟨p, hp⟩ := ((Set.infinite_range_of_injective hinj).sdiff hfin).nonempty
  obtain ⟨⟨p, rfl⟩, hp⟩ := hp
  exact ⟨z p, isOfFinOrder_iff_pow_eq_one.2 ⟨p + 1, p.succ_pos, (hz p).pow_eq_one⟩,
    fun h => hp (Or.inr h), fun h => hp (Or.inl h)⟩

/-- **The strong form is a further condition.**  Let a handle slide of the component `1` over
the component `0` change a link with two components only by an isotopy and the framing of the
component `1`.  Then at some root of unity `ζ` the trivial colour of `sl₂`, whose value is `1`
on every link, is not a strong Kirby colour: with `V_2` on the component `1` the invariants of
the two links differ at `ζ` by the twist. -/
theorem exists_not_isStrongKirbyColor_single_zero
    {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hslide : Kirby.IsHandleSlideAt (Equiv.refl (Fin 2)) 1 0 L L')
    (hcod : Kirby.Codirected (L'.toLink.component 1) (L.toLink.component 1))
    (hiso : L.toLink.IsotopicB L'.toLink) (hfr : L'.framing 1 ≠ L.framing 1) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ¬ IsStrongKirbyColor (typeA 1) ζ (Pi.single 0 1) := by
  classical
  obtain ⟨N, ρ, col, w₀, hρ, hw₀, hbox⟩ := exists_isColourModule (typeA 1) isSimple_typeA_one.1 1
  have hmem : ∀ μ : Fin 1 → ℤ, 0 ≤ μ 0 → μ 0 < 4 → μ ∈ Set.range col := fun μ h₁ h₂ =>
    hbox fun i => by
      have h : orderOf ((1 : ℂ) ^ (2 * (typeA 1).index)) = 1 := by simp
      rw [Subsingleton.elim i 0, h, index_typeA_one]
      exact ⟨h₁, by omega⟩
  have h0 : (0 : Fin 1 → ℤ) ∈ Set.range col := hmem 0 le_rfl (by norm_num)
  -- the colours: `V_0` on the component `0`, `V_2` on the component `1`
  let β : Fin 1 → ℤ := fun _ => 1
  have hβ : (typeA 1).toWeight β = fun _ => 2 := by
    funext i
    rw [Subsingleton.elim i 0, toWeight_typeA_one]
    rfl
  have h2 : (fun _ => 2 : Fin 1 → ℤ) ∈ Set.range col := hmem _ (by norm_num) (by norm_num)
  let wt : Fin 2 → Fin 1 → ℤ := ![0, fun _ => 2]
  have hwt : ∀ c, ∃ a, col a = wt c := Fin.forall_fin_two.2 ⟨h0, h2⟩
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  obtain ⟨n', w', e', hw'⟩ := L'.exists_isFramedClosure
  set x := braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w
    fun k μ => if ∃ c, e c = k ∧ wt c = μ then 1 else 0 with hx
  set x' := braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w'
    fun k μ => if ∃ c, e' c = k ∧ wt c = μ then 1 else 0 with hx'
  have hlv : ∀ {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
      {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin 2 → ReshetikhinTuraev.Component w},
      Braid.IsFramedClosure w L e →
        IsLinkValue (typeA 1) ratParam L wt
          (braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w
            fun k μ => if ∃ c, e c = k ∧ wt c = μ then 1 else 0) := fun {L n w e} h =>
    ⟨not_isOfFinOrder_ratFuncX, n, w, e, h, N, ρ, col, hρ, hwt, w₀, hw₀, rfl⟩
  set d : ℤ := L'.framing 1 - L.framing 1 with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hfr
  have htw : x' = ((ratParam ^ (8 * d) : (RatFunc ℂ)ˣ) : RatFunc ℂ) * x := by
    refine ((hlv hw).eq_mul_of_isotopic (hlv hw') hiso).trans ?_
    congr 2
    rw [Fin.prod_univ_two]
    have e0 : IsKnotValue.scaledCasimir (typeA 1) (wt 0) = 0 := by
      simpa [wt, Pi.zero_def] using scaledCasimir_typeA_one 0
    have e1 : IsKnotValue.scaledCasimir (typeA 1) (wt 1) = 8 := by
      simpa [wt] using scaledCasimir_typeA_one 2
    rw [e0, e1, zpow_zero, one_zpow, one_mul, ← zpow_mul]
  -- the value before the slide is a Laurent polynomial that is `3` at `1`
  have hω : ∀ (k : ReshetikhinTuraev.Component w) μ,
      (if ∃ c, e c = k ∧ wt c = μ then (1 : RatFunc ℂ) else 0) ∈ laurentRing ℂ := fun k μ => by
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  have hxmem : x ∈ laurentRing ℂ := braidValue_mem_laurentRing hρ hw₀ w _ hω
  have hxne : x ≠ 0 := by
    intro hz
    have h1 : RatFunc.eval (RingHom.id ℂ) 1 x = ∏ k : ReshetikhinTuraev.Component w, ∑ b,
        RatFunc.eval (RingHom.id ℂ) 1
          (if ∃ c, e c = k ∧ wt c = col b then (1 : RatFunc ℂ) else 0) :=
      eval_one_braidValue hρ hw₀ w _ hω
    rw [hz, RatFunc.eval_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨k, -, hk⟩ := h1
    obtain ⟨c, rfl⟩ := hw.bijective.2 k
    have hterm : ∀ b, RatFunc.eval (RingHom.id ℂ) 1
        (if ∃ c', e c' = e c ∧ wt c' = col b then (1 : RatFunc ℂ) else 0) =
          if col b = wt c then 1 else 0 := by
      intro b
      by_cases hb : col b = wt c
      · rw [if_pos ⟨c, rfl, hb.symm⟩, if_pos hb, RatFunc.eval_one]
      · rw [if_neg hb, if_neg, RatFunc.eval_zero]
        rintro ⟨c', hc', hwc⟩
        exact hb (hw.bijective.1 hc' ▸ hwc.symm)
    rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_boole, Nat.cast_eq_zero,
      Finset.card_eq_zero] at hk
    obtain ⟨a, ha⟩ := hwt c
    exact Finset.notMem_empty a (hk ▸ Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)
  -- a root of unity at which the twist and the value before the slide can be seen
  obtain ⟨ζ, hζfin, hζd, hζS⟩ := exists_isOfFinOrder_pow_ne_one
    (finite_setOf_eval_eq_zero hxmem hxne) (8 * d).natAbs (by simp [hd0])
  have hζ0 : ζ ≠ 0 := hζfin.isUnit.ne_zero
  have hval : RatFunc.eval (RingHom.id ℂ) ζ x ≠ 0 := fun h => hζS ⟨hζ0, h⟩
  refine ⟨ζ, hζfin, fun hstrong => ?_⟩
  have hcol : (fun a : Fin 2 => if a = 0 then (Pi.single 0 1 : (Fin 1 → ℤ) → RatFunc ℂ)
      else Pi.single ((typeA 1).toWeight β) 1) = fun a => Pi.single (wt a) 1 :=
    funext (Fin.forall_fin_two.2 ⟨by simp [wt], by simp [wt, hβ]⟩)
  have hs := ((hstrong.2.2.2 N ρ col w₀ hρ hw₀ fun μ hμ => by
      rw [Set.eq_of_mem_singleton (Pi.support_single_subset hμ)]; exact h0).2.2
    n n' 2 2 w w' L L' e e' hw hw').2.2 (Equiv.refl _) 1 0 (fun _ => β) hslide hcod
    fun _ _ => by rw [hβ]; exact h2
  have hcol' : (fun b : Fin 2 => if (Equiv.refl (Fin 2)).symm b = 0 then
      (Pi.single 0 1 : (Fin 1 → ℤ) → RatFunc ℂ) else Pi.single ((typeA 1).toWeight β) 1) =
      fun a => Pi.single (wt a) 1 := hcol
  rw [hcol, hcol', colouredValue_single ζ w hw.bijective wt, colouredValue_single ζ w' hw'.bijective wt,
    ← hx, ← hx', htw] at hs
  have htwmem : ((ratParam ^ (8 * d) : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈ laurentRing ℂ := by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_laurentRing _
  rw [← laurentEval_apply ζ hζ0 ⟨_, Subring.mul_mem _ htwmem hxmem⟩,
    show (⟨_, Subring.mul_mem _ htwmem hxmem⟩ : ↥(laurentRing ℂ)) = ⟨_, htwmem⟩ * ⟨x, hxmem⟩
      from rfl, map_mul, laurentEval_apply, laurentEval_apply] at hs
  have hone : RatFunc.eval (RingHom.id ℂ) ζ
      ((ratParam ^ (8 * d) : (RatFunc ℂ)ˣ) : RatFunc ℂ) = 1 :=
    mul_right_cancel₀ hval (by rw [one_mul]; exact hs.symm)
  have heval : ∀ (k : ℕ), RatFunc.eval (RingHom.id ℂ) ζ ((RatFunc.X : RatFunc ℂ) ^ k) = ζ ^ k :=
    fun k => by
      rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.eval_algebraMap]
      simp
  refine hζd ?_
  rcases Int.natAbs_eq (8 * d) with he | he
  · rw [he, Units.val_zpow_eq_zpow_val, zpow_natCast] at hone
    rw [← heval]
    exact hone
  · have hmul : ((ratParam ^ (8 * d) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
        (RatFunc.X : RatFunc ℂ) ^ (8 * d).natAbs = 1 := by
      rw [← zpow_natCast, Units.val_zpow_eq_zpow_val]
      change (RatFunc.X : RatFunc ℂ) ^ (8 * d) * _ = 1
      rw [← zpow_add₀ RatFunc.X_ne_zero, he]
      simp
    have hXmem : (RatFunc.X : RatFunc ℂ) ^ (8 * d).natAbs ∈ laurentRing ℂ :=
      Subring.pow_mem _ (by simpa using zpow_mem_laurentRing (F := ℂ) 1) _
    have h := congrArg (RatFunc.eval (RingHom.id ℂ) ζ) hmul
    rw [RatFunc.eval_mul _ _ (eval₂_denom_ne_zero_of_mem_laurentRing htwmem hζ0)
      (eval₂_denom_ne_zero_of_mem_laurentRing hXmem hζ0), hone, one_mul, heval,
      RatFunc.eval_one] at h
    exact h

end Lie

end WRT
