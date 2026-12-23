import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes
import Canon.Lemmas.StatementNotions.Supercohomology.FreeSpace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Index

/-!
# Supergroups with two cosets of fermion parity

Let `(G, ε)` be a finite supergroup with `ε ≠ 1` such that `{1, ε}` has index two in `G`.  The
layers of a normalised cocycle on `G` have one value each, on the tuples in which the two cosets
alternate.  The laws of a cocycle and the elementary changes leave a single class modulo the point.
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}

/-- A homomorphism to `ℤ/2` whose kernel consists of `1` and `ε`. -/
structure IsCosetMap (π : S.carrier → ZMod 2) : Prop where
  /-- Products go to sums. -/
  map_mul (a b : S.carrier) : π (a * b) = π a + π b
  /-- The kernel. -/
  eq_zero_iff (a : S.carrier) : π a = 0 ↔ a = 1 ∨ a = S.parity

/-- If `{1, ε}` has index two, the cosets give a homomorphism to `ℤ/2`. -/
theorem exists_isCosetMap (h : (Subgroup.zpowers S.parity).index = 2) :
    ∃ (π : S.carrier → ZMod 2) (g : S.carrier), IsCosetMap π ∧ π g = 1 := by
  classical
  have h1 (a : S.carrier) : a ∈ Subgroup.zpowers S.parity ↔ a = 1 ∨ a = S.parity := by
    have h2 : S.parity ^ 2 = 1 := (sq _).trans S.parity_mul_self
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
      · exact .inl (by simp [zpow_mul, h2])
      · exact .inr (by simp [zpow_add, zpow_mul, h2])
    · rintro (rfl | rfl)
      exacts [one_mem _, Subgroup.mem_zpowers _]
  obtain ⟨g, hg⟩ := not_forall.1 fun h' => absurd
    (h.symm.trans (Subgroup.index_eq_one.2 (Subgroup.eq_top_iff' _ |>.2 h'))) (by decide)
  refine ⟨fun a => if a ∈ Subgroup.zpowers S.parity then 0 else 1, g, ⟨fun a b => ?_, fun a => ?_⟩,
    if_neg hg⟩
  · simp only [Subgroup.mul_mem_iff_of_index_two h]
    by_cases ha : a ∈ Subgroup.zpowers S.parity <;> by_cases hb : b ∈ Subgroup.zpowers S.parity <;>
      simp [ha, hb, CharTwo.add_self_eq_zero]
  · rw [← h1]
    simp

namespace IsCosetMap

variable {π : S.carrier → ZMod 2} (h : IsCosetMap π)

include h

/-- Tuples with the same differences of cosets are translates of each other. -/
theorem exists_shift_eq {n : ℕ} {v w : Fin (n + 1) → S.carrier}
    (hv : ∀ i, π (v i) + π (w i) = π (v 0) + π (w 0)) : ∃ p g, shift S p g w = v := by
  have h0 : π 1 = 0 := (h.eq_zero_iff 1).2 (.inl rfl)
  have h1 (a : S.carrier) : π a⁻¹ = π a := by
    have := h.map_mul a a⁻¹
    rw [mul_inv_cancel, h0] at this
    exact (CharTwo.add_eq_zero.1 this.symm).symm
  have h2 (i) : ∃ p : ZMod 2, (if p = 0 then 1 else S.parity) =
      v i * ((w 0)⁻¹ * v 0)⁻¹ * (w i)⁻¹ := by
    have h3 : π (v i * ((w 0)⁻¹ * v 0)⁻¹ * (w i)⁻¹) = 0 := by
      simp only [h.map_mul, h1]
      linear_combination hv i + CharTwo.add_self_eq_zero (π (v 0)) +
        CharTwo.add_self_eq_zero (π (w 0))
    obtain h4 | h4 := (h.eq_zero_iff _).1 h3
    exacts [⟨0, h4.symm⟩, ⟨1, h4.symm⟩]
  choose p hp using h2
  refine ⟨p, (w 0)⁻¹ * v 0, funext fun i => ?_⟩
  rw [shift, hp]
  group

/-- An invariant function of tuples of cosets that vanishes where neighbours agree has one value. -/
theorem eq_of_isBasic {n : ℕ} {A : Type} {f : (Fin (n + 1) → S.carrier) → A} (hf : IsBasic f)
    {v w : Fin (n + 1) → S.carrier} (hv : ∀ i, π (v i) + π (w i) = π (v 0) + π (w 0)) :
    f v = f w := by
  obtain ⟨p, g, rfl⟩ := h.exists_shift_eq hv
  exact hf p g w

/-- An invariant function of tuples of cosets vanishes if it vanishes where two neighbours agree and
on one tuple in which the cosets alternate. -/
theorem eq_zero_of_isBasic {n : ℕ} {A : Type} [Zero A] {f : (Fin (n + 1) → S.carrier) → A}
    (hf : IsBasic f) (h0 : ∀ v, (∃ i : Fin n, v i.castSucc = v i.succ) → f v = 0)
    {w : Fin (n + 1) → S.carrier} (hw : ∀ i : Fin n, π (w i.castSucc) ≠ π (w i.succ))
    (hfw : f w = 0) (v : Fin (n + 1) → S.carrier) : f v = 0 := by
  have h2 : ∀ x y : ZMod 2, x ≠ y → y = x + 1 := by decide
  by_cases hv : ∀ i : Fin n, π (v i.castSucc) ≠ π (v i.succ)
  · refine (h.eq_of_isBasic hf fun i => ?_).trans hfw
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi =>
      rw [h2 _ _ (hv i), h2 _ _ (hw i), ← hi]
      linear_combination CharTwo.add_self_eq_zero (1 : ZMod 2)
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    have h3 : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
    refine (h.eq_of_isBasic hf (w := Function.update v i.succ (v i.castSucc)) fun j => ?_).trans
      (h0 _ ⟨i, by rw [Function.update_of_ne h3, Function.update_self]⟩)
    have h4 (j) : π (Function.update v i.succ (v i.castSucc) j) = π (v j) := by
      by_cases hj : j = i.succ
      · rw [hj, Function.update_self, hi]
      · rw [Function.update_of_ne hj]
    rw [h4, h4, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]

end IsCosetMap

namespace GroupCocycle

/-- The zero cocycle with a given trivialisation of the twist. -/
def zero (hγ : ∀ p q g a b, γ (move S p g a) (move S q g b) = γ a b + (p + q))
    (hγ' : ∀ a, γ a a = 0) : GroupCocycle S γ where
  val := zeroWith γ
  parity_eq := rfl
  pullback_shift v p g := Supersimplex.ext
    (funext fun a => funext fun b => hγ (p a) (p b) g (v a) (v b)) rfl rfl rfl
  isNormalised := ⟨hγ', fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

variable (x : GroupCocycle S γ)

theorem isBasic_majorana :
    IsBasic fun v : Fin 3 → S.carrier => x.val.majorana (v 0) (v 1) (v 2) :=
  fun p g v => congrArg (fun y => y.majorana 0 1 2) (x.pullback_shift v p g)

theorem isBasic_fermion :
    IsBasic fun v : Fin 4 → S.carrier => x.val.fermion (v 0) (v 1) (v 2) (v 3) :=
  fun p g v => congrArg (fun y => y.fermion 0 1 2 3) (x.pullback_shift v p g)

theorem isBasic_phase : IsBasic fun v : Fin 5 → S.carrier =>
    Additive.ofMul (x.val.phase (v 0) (v 1) (v 2) (v 3) (v 4)) :=
  fun p g v => congrArg (fun y => Additive.ofMul (y.phase 0 1 2 3 4)) (x.pullback_shift v p g)

variable {x} {π : S.carrier → ZMod 2} (h : IsCosetMap π) {g : S.carrier} (hg : π g = 1)

include h hg

theorem majorana_eq_zero (hx : x.val.majorana 1 g 1 = 0) : x.val.majorana = 0 := by
  have h0 : π 1 = 0 := (h.eq_zero_iff 1).2 (.inl rfl)
  funext a b c
  refine h.eq_zero_of_isBasic x.isBasic_majorana (fun v ⟨i, hi⟩ => ?_) (w := ![1, g, 1])
    (fun i => ?_) hx ![a, b, c]
  · fin_cases i
    · exact (congrArg (x.val.majorana · _ _) hi).trans (x.isNormalised.majorana _ _).1
    · exact (congrArg (x.val.majorana _ · _) hi).trans (x.isNormalised.majorana _ _).2
  · fin_cases i <;> simp [h0, hg]

theorem fermion_eq_zero (hx : x.val.fermion 1 g 1 g = 0) : x.val.fermion = 0 := by
  have h0 : π 1 = 0 := (h.eq_zero_iff 1).2 (.inl rfl)
  funext a b c d
  refine h.eq_zero_of_isBasic x.isBasic_fermion (fun v ⟨i, hi⟩ => ?_) (w := ![1, g, 1, g])
    (fun i => ?_) hx ![a, b, c, d]
  · fin_cases i
    · exact (congrArg (x.val.fermion · _ _ _) hi).trans (x.isNormalised.fermion _ _ _).1
    · exact (congrArg (x.val.fermion _ · _ _) hi).trans (x.isNormalised.fermion _ _ _).2.1
    · exact (congrArg (x.val.fermion _ _ · _) hi).trans (x.isNormalised.fermion _ _ _).2.2
  · fin_cases i <;> simp [h0, hg]

/-- The Majorana layer is trivial or the twist. -/
theorem majorana_eq_zero_or : x.val.majorana = 0 ∨ x.val.majorana = twist γ := by
  have h0 : π 1 = 0 := (h.eq_zero_iff 1).2 (.inl rfl)
  have h1 : x.val.fermion g 1 g 1 = x.val.fermion 1 g 1 g :=
    h.eq_of_isBasic x.isBasic_fermion (v := ![g, 1, g, 1]) (w := ![1, g, 1, g]) fun i => by
      fin_cases i <;> simp [h0, hg]
  have h2 := x.val.coboundary_fermion 1 g 1 g 1
  simp only [h1, x.isNormalised.fermion, add_zero, CharTwo.add_self_eq_zero,
    fermionCoboundary] at h2
  have h3 : ∀ u v : ZMod 2, 0 = (u + v) * v → v = 0 ∨ v + u = 0 := by decide
  refine (h3 _ _ h2).imp (majorana_eq_zero h hg) fun h4 => ?_
  have h5 := majorana_eq_zero (x := x.addTwist) h hg h4
  refine Eq.trans ?_ (congrArg twist x.parity_eq)
  funext a b c
  exact CharTwo.add_eq_zero.1 (congrFun (congrFun (congrFun h5 a) b) c)

/-- Without a Majorana layer the fermion layer is trivial or the twist is not. -/
theorem fermion_eq_zero_or (hx : x.val.majorana = 0) :
    x.val.fermion 1 g 1 g = 0 ∨ twist γ 1 g 1 = 1 := by
  have h0 : π 1 = 0 := (h.eq_zero_iff 1).2 (.inl rfl)
  have h1 : x.val.fermion g 1 g 1 = x.val.fermion 1 g 1 g :=
    h.eq_of_isBasic x.isBasic_fermion (v := ![g, 1, g, 1]) (w := ![1, g, 1, g]) fun i => by
      fin_cases i <;> simp [h0, hg]
  have h2 : x.val.phase g 1 g 1 g = x.val.phase 1 g 1 g 1 :=
    Additive.ofMul.injective (h.eq_of_isBasic x.isBasic_phase (v := ![g, 1, g, 1, g])
      (w := ![1, g, 1, g, 1]) fun i => by fin_cases i <;> simp [h0, hg])
  have h3 := x.val.coboundary_phase 1 g 1 g 1 g
  rw [x.parity_eq, hx] at h3
  simp only [h2, x.isNormalised.phase, phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary,
    Pi.zero_apply, mul_zero, add_zero, ZMod.val_zero, pow_zero, mul_one, div_one,
    div_self', h1] at h3
  generalize x.val.fermion 1 g 1 g = ν, twist γ 1 g 1 = τ at h3
  have h4 : ∀ ν τ : ZMod 2, ν = 0 ∨ τ = 1 ∨ (τ * ν + (ν * ν + ν * ν + ν * ν)).val = 1 := by decide
  rcases h4 ν τ with h5 | h5 | h5
  · exact .inl h5
  · exact .inr h5
  · rw [h5] at h3
    simp [Units.ext_iff] at h3
    norm_num at h3

/-- A cocycle without a Majorana layer is changed to one without a fermion layer. -/
theorem exists_fermion_eq_zero (hx : x.val.majorana = 0) :
    ∃ y : GroupCocycle S γ, y.cls = x.cls ∧ y.val.majorana = 0 ∧ y.val.fermion = 0 := by
  have h0 : π 1 = 0 := (h.eq_zero_iff 1).2 (.inl rfl)
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain hn | hn := h2 (x.val.fermion 1 g 1 g)
  · exact ⟨x, rfl, hx, fermion_eq_zero h hg hn⟩
  have ht := (fermion_eq_zero_or h hg hx).resolve_left (by rw [hn]; decide)
  let s (a b : S.carrier) : ZMod 2 := π a + π b
  have hs (p q : ZMod 2) (g a b : S.carrier) : s (move S p g a) (move S q g b) = s a b := by
    have h3 (p : ZMod 2) (a : S.carrier) : π (move S p g a) = π a + π g := by
      rw [move, h.map_mul, h.map_mul]
      split_ifs
      · rw [h0, zero_add]
      · rw [(h.eq_zero_iff _).2 (.inr rfl), zero_add]
    simp only [s, h3]
    linear_combination CharTwo.add_self_eq_zero (π g)
  have hs' (a : S.carrier) : s a a = 0 := CharTwo.add_self_eq_zero _
  have hs2 : twist s = 0 := by
    funext a b c
    change (π b + π c) + (π a + π c) + (π a + π b) = 0
    linear_combination CharTwo.add_self_eq_zero (π a) + CharTwo.add_self_eq_zero (π b) +
      CharTwo.add_self_eq_zero (π c)
  let hy := x.isInvariant.stack (.boundary x.isInvariant.parity hs) rfl
  let y : GroupCocycle S γ :=
    { val := stack x.val (boundary x.val.parity s) rfl
      parity_eq := x.parity_eq
      pullback_shift := hy.pullback_act
      isNormalised := x.isNormalised.stack (.boundary x.isNormalised.parity hs') rfl }
  have hm : y.val.majorana = 0 := by
    funext a b c
    change x.val.majorana a b c + twist s a b c = 0
    rw [hx, hs2]
    rfl
  refine ⟨y, x.isInvariant.cls_stack_boundary hs, hm, fermion_eq_zero h hg ?_⟩
  change x.val.fermion 1 g 1 g + (twist x.val.parity 1 g 1 + twist s 1 g 1) * s 1 g +
    cupOne (twist s) x.val.majorana 1 g 1 g = 0
  rw [hs2, hx, x.parity_eq, hn, ht]
  simp [cupOne, s, h0, hg, CharTwo.add_self_eq_zero]

/-- Cocycles without a Majorana layer have the class of the zero cocycle. -/
theorem cls_eq_zero (hx : x.val.majorana = 0) : x.cls = (zero x.parity_move x.parity_self).cls := by
  have h0 : π 1 = 0 := (h.eq_zero_iff 1).2 (.inl rfl)
  obtain ⟨y, hy, hm, hn⟩ := exists_fermion_eq_zero h hg hx
  obtain ⟨w, hw⟩ : ∃ w : ℂˣ, w ^ 2 = (y.val.phase 1 g 1 g 1)⁻¹ := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((y.val.phase 1 g 1 g 1)⁻¹ : ℂˣ).1 two_pos
    exact ⟨Units.mk0 w fun h => (y.val.phase 1 g 1 g 1)⁻¹.ne_zero (by
      rw [← hw, h, zero_pow two_ne_zero]), Units.ext hw⟩
  let F (a b c d : S.carrier) : ℂˣ := w ^ ((π a + π b) * (π b + π c) * (π c + π d)).val
  have h3 (p : ZMod 2) (g a : S.carrier) : π (move S p g a) = π a + π g := by
    rw [move, h.map_mul, h.map_mul]
    split_ifs
    · rw [h0, zero_add]
    · rw [(h.eq_zero_iff _).2 (.inr rfl), zero_add]
  have h4 (u v z : ZMod 2) : u + z + (v + z) = u + v := by
    linear_combination CharTwo.add_self_eq_zero z
  have hF (p q r s : ZMod 2) (g a b c d : S.carrier) :
      F (move S p g a) (move S q g b) (move S r g c) (move S s g d) = F a b c d := by
    simp only [F, h3, h4]
  have hz := y.isInvariant.rephase hF
  refine hy.symm.trans (cls_congr hz ?_ (y.isInvariant.cls_rephase hF)).symm
  refine Supersimplex.ext y.parity_eq.symm hm.symm hn.symm ?_
  funext a b c d e
  let f (v : Fin 5 → S.carrier) : Additive ℂˣ :=
    .ofMul ((rephase F y.val).phase (v 0) (v 1) (v 2) (v 3) (v 4))
  have hf : IsBasic f := fun p g v =>
    congrArg (fun y => Additive.ofMul (y.phase 0 1 2 3 4)) (hz.pullback_act v p g)
  refine (congrArg Additive.toMul (h.eq_zero_of_isBasic hf (fun v ⟨i, hi⟩ => ?_)
    (w := ![1, g, 1, g, 1]) (fun i => ?_) ?_ ![a, b, c, d, e])).symm
  · have h5 := y.isNormalised.phase
    fin_cases i <;> replace hi := hi.symm
    · change v 1 = v 0 at hi
      simp [f, rephase, F, hi, h5, CharTwo.add_self_eq_zero]
    · change v 2 = v 1 at hi
      simp [f, rephase, F, hi, h5, CharTwo.add_self_eq_zero]
    · change v 3 = v 2 at hi
      simp [f, rephase, F, hi, h5, CharTwo.add_self_eq_zero]
    · change v 4 = v 3 at hi
      simp [f, rephase, F, hi, h5, CharTwo.add_self_eq_zero]
  · fin_cases i <;> simp [h0, hg]
  · have h6 : Additive.ofMul w + Additive.ofMul w = -Additive.ofMul (y.val.phase 1 g 1 g 1) :=
      congrArg Additive.ofMul ((sq w).symm.trans hw)
    simp [f, rephase, F, h0, hg, CharTwo.add_self_eq_zero, ZMod.val_one, h6]

end GroupCocycle

/-- If `{1, ε}` has index two in `G`, every class comes from the point. -/
theorem subsingleton_modPoint (hS : S.IsFermionic) (hi : (Subgroup.zpowers S.parity).index = 2) :
    Subsingleton (SupercohomologyModPoint S) := by
  obtain ⟨π, g, h, hg⟩ := exists_isCosetMap hi
  obtain ⟨γ, ⟨x₀⟩⟩ := nonempty_groupCocycle hS
  have key (a : SupercohomologyModPoint S) :
      a = QuotientAddGroup.mk (GroupCocycle.zero x₀.parity_move x₀.parity_self).cls := by
    induction a using QuotientAddGroup.induction_on with | H a
    obtain ⟨x, rfl⟩ := GroupCocycle.exists_cls_eq hS x₀ a
    obtain hm | hm := GroupCocycle.majorana_eq_zero_or (x := x) h hg
    · exact congrArg _ (GroupCocycle.cls_eq_zero h hg hm)
    · refine (Move.mk_cls_eq (y := x.addTwist) (.point rfl)).trans (congrArg _
        (GroupCocycle.cls_eq_zero h hg (funext fun a => funext fun b => funext fun c => ?_)))
      change x.val.majorana a b c + twist x.val.parity a b c = 0
      rw [hm, x.parity_eq, CharTwo.add_self_eq_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- If moreover the twist is trivial, there is only one class. -/
theorem subsingleton_of_twist_eq_zero {π : S.carrier → ZMod 2} (h : IsCosetMap π) {g : S.carrier}
    (hg : π g = 1) (hS : S.IsFermionic) (x₀ : GroupCocycle S γ)
    (ht : twist γ = 0) : Subsingleton (supercohomologyFour.obj (op (classifyingSuperspace S))) := by
  have key (a : supercohomologyFour.obj (op (classifyingSuperspace S))) :
      a = (GroupCocycle.zero x₀.parity_move x₀.parity_self).cls := by
    obtain ⟨x, rfl⟩ := GroupCocycle.exists_cls_eq hS x₀ a
    refine GroupCocycle.cls_eq_zero h hg ?_
    obtain hm | hm := GroupCocycle.majorana_eq_zero_or (x := x) h hg
    exacts [hm, hm.trans ht]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

/-- All maps from `Bℤ/2` to the superspace of supercohomology are homotopic. -/
theorem subsingleton_homotopyClass_BZTwo :
    Subsingleton (HigherCat.HomotopyClass BZTwo.{0}.X supercohomologySpace.X) := by
  let S : FiniteSupergroup.{0} :=
    { carrier := ℤˣ × Parity.{0}
      parity := (-1, 1)
      parity_mem_center := Subgroup.mem_center_iff.2 fun g => mul_comm g _
      parity_mul_self := by decide }
  let σ (a : ℤˣ) : ZMod 2 := if a = 1 then 0 else 1
  have hσ : ∀ (p q : ZMod 2) (g a b : ℤˣ), σ ((if p = 0 then 1 else -1) * a * g) +
      σ ((if q = 0 then 1 else -1) * b * g) = σ a + σ b + (p + q) := by decide
  have hS (p : ZMod 2) (g a : S.carrier) :
      (move S p g a).1 = (if p = 0 then 1 else -1) * a.1 * g.1 := by
    unfold move
    split_ifs <;> rfl
  let x₀ : GroupCocycle S fun a b => σ a.1 + σ b.1 :=
    .zero (fun p q g a b => by rw [hS, hS, hσ]) fun a => CharTwo.add_self_eq_zero _
  have h : IsCosetMap (S := S) fun a => a.2.down.toAdd := ⟨fun _ _ => rfl, by decide⟩
  have h0 : Subsingleton (SSet.π₀ (Superspace.mapSpace (parityInvolution S).superspace
      supercohomologySpace)) :=
    subsingleton_of_twist_eq_zero h (g := (1, .up (.ofAdd 1))) rfl
      (fun h => absurd (congrArg Prod.fst h) (by decide)) x₀ (by
        funext a b c
        change (σ b.1 + σ c.1) + (σ a.1 + σ c.1) + (σ a.1 + σ b.1) = 0
        linear_combination CharTwo.add_self_eq_zero (σ a.1) + CharTwo.add_self_eq_zero (σ b.1) +
          CharTwo.add_self_eq_zero (σ c.1))
  exact (freeSpaceProd (parityInvolution S) rfl).classEquiv.injective.subsingleton

end FurtherProofs.EmergentFermions
