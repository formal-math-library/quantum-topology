import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Vectors with integral exponents

A vector has integral exponents for an endomorphism `θ` of a module if a product of operators
`θ - n` kills it, where the `n` are integers. Let `v` and `d` be endomorphisms with `d v = v d + 1`.
If all vectors have integral exponents for `v d - α`, and `α` is not an integer, then `v - 1` and
`d + 1` are injective, and the vectors with exponent zero are a complement of the range of each.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasExponents`: vectors with exponents in a set of integers.
* `SatakeTheory.MainEquivalence.HasExponents.mem_iSup`: they are sums of vectors with one exponent.
* `SatakeTheory.MainEquivalence.HasExponents.injective_and_isCompl`: the operators `v - 1`, `d + 1`.
-/

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Vectors killed by a product of operators `θ - n`, where the `n` are integers in a set. -/
inductive HasExponents (S : Set ℤ) (θ : Module.End R V) : V → Prop
  | zero : HasExponents S θ 0
  | step {n : ℤ} {x : V} (hn : n ∈ S) (h : HasExponents S θ (θ x - n • x)) : HasExponents S θ x

namespace HasExponents

variable {W : Type*} [AddCommGroup W] [Module R W] {S T : Set ℤ} {θ : Module.End R V}
  {η : Module.End R W}

/-- Equivariant maps keep exponents, up to translation. -/
theorem map {R' W : Type*} [Ring R'] [AddCommGroup W] [Module R' W] {η : Module.End R' W}
    {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W] {f : F} (m : ℤ)
    (hf : ∀ x, f (θ x) + m • f x = η (f x)) (hS : ∀ n ∈ S, n + m ∈ T) {x : V}
    (hx : HasExponents S θ x) : HasExponents T η (f x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | @step n x hn _ ih =>
    refine .step (hS n hn) ?_
    rwa [← hf, add_smul, add_sub_add_right_eq_sub, ← map_zsmul, ← map_sub]

/-- Sums of vectors with exponents in a set. -/
theorem add {x y : V} (hx : HasExponents S θ x) (hy : HasExponents S θ y) :
    HasExponents S θ (x + y) := by
  induction hx generalizing y with
  | zero => rwa [zero_add]
  | @step n x hn _ ih =>
    have h := ih (hy.map (f := θ - n • LinearMap.id) (η := θ) 0 (by simp) (by simp))
    refine .step hn ?_
    rwa [map_add, smul_add, add_sub_add_comm]

/-- The exponents of an extension. -/
theorem of_exact {U : Type*} [AddCommGroup U] [Module R U] {τ : Module.End R U} {f : U →ₗ[R] V}
    {g : V →ₗ[R] W} (m : ℤ) (hf : ∀ x, f (τ x) + m • f x = θ (f x)) (hg : ∀ x, g (θ x) = η (g x))
    (hfg : ∀ x, g x = 0 → ∃ y, f y = x) (hτ : ∀ x, HasExponents .univ τ x) {x : V}
    (hx : HasExponents .univ η (g x)) : HasExponents .univ θ x := by
  generalize hy : g x = y at hx
  induction hx generalizing x with
  | zero =>
    obtain ⟨z, rfl⟩ := hfg x hy
    exact (hτ z).map m hf fun _ _ => Set.mem_univ _
  | step hn _ ih => exact .step hn (ih (by rw [map_sub, hg, map_zsmul, hy]))

/-- Exponents can be seen after an injective map. -/
theorem of_map {f : V →ₗ[R] W} (m : ℤ) (hf : ∀ x, f (θ x) + m • f x = η (f x))
    (hS : ∀ n ∈ T, n - m ∈ S) (hf' : Function.Injective f) {x : V}
    (hx : HasExponents T η (f x)) : HasExponents S θ x := by
  generalize hy : f x = y at hx
  induction hx generalizing x with
  | zero => rw [hf' (hy.trans (map_zero f).symm)]; exact .zero
  | @step n y hn _ ih =>
    refine .step (hS n hn) (ih ?_)
    rw [← hy, ← hf, map_sub, map_zsmul, sub_smul]
    abel

/-- The vectors with exponents in a set are a submodule. -/
def submodule (θ : Module.End R V) (S : Set ℤ) : Submodule R V where
  carrier := {x | HasExponents S θ x}
  zero_mem' := .zero
  add_mem' := add
  smul_mem' c _ hx := hx.map (f := DistribSMul.toAddMonoidHom V c) 0 (by simp) (by simp)

section Units

variable {α : Module.End R V} (hα : Commute α θ) (h : ∀ n ∈ S, IsUnit (α + (n : Module.End R V)))
include hα h

/-- If no exponent is `-α`, then `θ + α` is injective. -/
theorem eq_zero {x : V} (hx : HasExponents S θ x) (hx' : (θ + α) x = 0) : x = 0 := by
  induction hx with
  | zero => rfl
  | @step n x hn _ ih =>
    have e := LinearMap.congr_fun ((Commute.refl θ).add_left hα).eq x
    have h₁ := ih (by
      rw [map_sub, map_zsmul, hx', smul_zero, sub_zero]
      exact e.trans ((congrArg θ hx').trans (map_zero θ)))
    refine ((Module.End.isUnit_iff _).1 (h n hn)).1 ?_
    rw [map_zero, LinearMap.add_apply, Module.End.intCast_apply, ← sub_eq_zero.1 h₁, add_comm]
    exact hx'

/-- If no exponent is `-α`, then `θ + α` is surjective. -/
theorem exists_add_apply_eq {x : V} (hx : HasExponents S θ x) :
    ∃ y, HasExponents S θ y ∧ (θ + α) y = x := by
  induction hx with
  | zero => exact ⟨0, .zero, map_zero _⟩
  | @step n x hn hx ih =>
    obtain ⟨y, hy', hy⟩ := ih
    have hn' := (Module.End.isUnit_iff _).1 (h n hn)
    obtain ⟨z, hz⟩ := hn'.2 (x - y)
    have hc : Commute (α + (n : Module.End R V)) θ := hα.add_left (Int.cast_commute n _)
    refine ⟨z, .of_map (f := α + (n : Module.End R V)) (η := θ) (T := S) 0 (fun x => ?_) (by simp)
      hn'.1 ?_, hn'.1 ?_⟩
    · rw [zero_smul, add_zero]
      exact LinearMap.congr_fun hc.eq x
    · rw [hz]
      exact (submodule θ S).sub_mem (HasExponents.step hn hx) hy'
    · have hc' := hc.add_right ((Commute.refl α).add_left (Int.cast_commute n _))
      refine (LinearMap.congr_fun hc'.eq z).trans ((congrArg (θ + α) hz).trans ?_)
      rw [map_sub, hy, LinearMap.add_apply, LinearMap.add_apply, Module.End.intCast_apply]
      abel

end Units

section Sum

variable (hV : ∀ n : ℤ, n ≠ 0 → IsUnit (n : Module.End R V))
include hV

theorem isUnit_neg_add {n m : ℤ} (h : n ≠ m) :
    IsUnit (-(n : Module.End R V) + (m : Module.End R V)) := by
  rw [neg_add_eq_sub, ← Int.cast_sub]
  exact hV _ (sub_ne_zero.2 h.symm)

/-- A vector with exponents in two disjoint sets is zero. -/
theorem eq_zero_of_disjoint (h : Disjoint S T) {x : V} (hx : HasExponents S θ x)
    (hx' : HasExponents T θ x) : x = 0 := by
  induction hx with
  | zero => rfl
  | @step n x hn _ ih =>
    have h' := ih (hx'.map (f := θ - n • LinearMap.id) 0 (by simp) (by simp))
    refine eq_zero (α := -(n : Module.End R V)) (Int.cast_commute n θ).neg_left
      (fun m hm => isUnit_neg_add hV (h.ne_of_mem hn hm)) hx' ?_
    rwa [LinearMap.add_apply, LinearMap.neg_apply, Module.End.intCast_apply, ← sub_eq_add_neg]

/-- Vectors with integral exponents are sums of vectors with one exponent. -/
theorem mem_iSup {x : V} (hx : HasExponents .univ θ x) : x ∈ ⨆ n : ℤ, submodule θ {n} := by
  induction hx with
  | zero => exact zero_mem _
  | @step n x _ _ ih =>
    suffices ∃ y ∈ ⨆ n : ℤ, submodule θ {n}, HasExponents {n} θ (θ x - n • x - (θ y - n • y)) by
      obtain ⟨y, hy, h⟩ := this
      rw [← sub_add_cancel x y]
      refine add_mem (Submodule.mem_iSup_of_mem n (HasExponents.step (Set.mem_singleton n) ?_)) hy
      convert h using 1
      rw [map_sub, smul_sub]
      abel
    refine Submodule.iSup_induction (motive := fun z => ∃ y ∈ ⨆ n : ℤ, submodule θ {n},
      HasExponents {n} θ (z - (θ y - n • y))) _ ih (fun m z hz => ?_) ?_ fun z z' h h' => ?_
    · obtain rfl | h := eq_or_ne n m
      · exact ⟨0, zero_mem _, by rwa [map_zero, smul_zero, sub_zero, sub_zero]⟩
      · obtain ⟨y, hy, h'⟩ := exists_add_apply_eq (α := -(n : Module.End R V))
          (Int.cast_commute n θ).neg_left (by rintro _ rfl; exact isUnit_neg_add hV h) hz
        refine ⟨y, Submodule.mem_iSup_of_mem m hy, ?_⟩
        rw [← h', LinearMap.add_apply, LinearMap.neg_apply, Module.End.intCast_apply,
          ← sub_eq_add_neg, sub_self]
        exact .zero
    · exact ⟨0, zero_mem _, by simpa using .zero⟩
    · obtain ⟨y, hy, h⟩ := h
      obtain ⟨y', hy', h'⟩ := h'
      refine ⟨y + y', add_mem hy hy', ?_⟩
      convert h.add h' using 1
      rw [map_add, smul_add]
      abel

end Sum

theorem mono (h : S ⊆ T) {x : V} (hx : HasExponents S θ x) : HasExponents T θ x :=
  hx.map (f := LinearMap.id (R := R)) 0 (by simp) fun n hn => by simpa using h hn

theorem neg {x : V} (hx : HasExponents S θ x) : HasExponents (-S) (-θ) x := by
  induction hx with
  | zero => exact .zero
  | @step n x hn _ ih =>
    refine .step (n := -n) (by simpa using hn) ?_
    have h := (submodule (-θ) (-S)).neg_mem ih
    rwa [neg_sub', ← neg_smul, ← LinearMap.neg_apply] at h

/-- The exponents of a vector are bounded. -/
theorem exists_nat {x : V} (hx : HasExponents .univ θ x) :
    ∃ n : ℕ, HasExponents (Set.Ico (-n) n) θ x := by
  induction hx with
  | zero => exact ⟨0, .zero⟩
  | @step m x _ _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + m.natAbs + 1, .step (n := m) ⟨by omega, by omega⟩
      (h.mono (Set.Ico_subset_Ico (by omega) (by omega)))⟩

section Shift

variable (hV : ∀ n : ℤ, n ≠ 0 → IsUnit (n : Module.End R V)) (hθ : ∀ x, HasExponents .univ θ x)
  {v : Module.End R V} (hv : Function.Bijective v) (h : θ * v = v * (θ + 1))
include hV hθ hv h

omit hV hθ in
/-- The operator `v` raises exponents by one. -/
theorem apply_iff {x : V} (hST : ∀ n, n + 1 ∈ T ↔ n ∈ S) :
    HasExponents T θ (v x) ↔ HasExponents S θ x := by
  have h' (x : V) : v (θ x) + (1 : ℤ) • v x = θ (v x) := by
    rw [one_smul]
    exact (map_add v _ _).symm.trans (LinearMap.congr_fun h x).symm
  exact ⟨of_map 1 h' (fun n hn => (hST _).1 (by rwa [sub_add_cancel])) hv.1,
    map 1 h' fun n => (hST n).2⟩

/-- A vector `x` is zero if `v x - x` has exponent zero. -/
theorem eq_zero_of_sub_mem {x : V} (hx : HasExponents {0} θ (v x - x)) : x = 0 := by
  have h₁ (n : ℕ) (hn : HasExponents (Set.Iio (n : ℤ)) θ x) : HasExponents (Set.Iio 0) θ x := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      refine ih ((apply_iff hv h (T := Set.Iio (n + 1 : ℤ)) fun m => by simp).1 ?_)
      rw [← sub_add_cancel (v x) x]
      exact (hx.mono (by simp)).add (by simpa using hn)
  have h₂ (n : ℕ) (hn : HasExponents (Set.Ici (-n : ℤ)) θ x) : HasExponents (Set.Ici 0) θ x := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      refine ih ?_
      have h₃ := (apply_iff hv h (T := Set.Ici (-n : ℤ)) fun m => by simp; omega).2 hn
      have h₄ := (submodule θ (Set.Ici (-n : ℤ))).sub_mem h₃ (hx.mono (by simp))
      rwa [sub_sub_cancel] at h₄
  obtain ⟨n, hn⟩ := (hθ x).exists_nat
  have h₀ : Disjoint (Set.Iio (0 : ℤ)) (Set.Ici 0) :=
    Set.disjoint_left.2 fun n hn hn' => not_le_of_gt (Set.mem_Iio.1 hn) (Set.mem_Ici.1 hn')
  exact eq_zero_of_disjoint hV h₀
    (h₁ n (hn.mono Set.Ico_subset_Iio_self)) (h₂ n (hn.mono Set.Ico_subset_Ici_self))

/-- **Vectors modulo the range of `v - 1`** are the vectors with exponent zero. -/
theorem isCompl_range_sub_one : IsCompl (LinearMap.range (v - 1)) (submodule θ {0}) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    rw [eq_zero_of_sub_mem hV hθ hv h hx, map_zero]
  · have hn (n : ℤ) : submodule θ {n} ≤ LinearMap.range (v - 1) ⊔ submodule θ {0} := by
      induction n using Int.induction_on with
      | zero => exact le_sup_right
      | succ n ih =>
        intro x hx
        obtain ⟨y, rfl⟩ := hv.2 x
        rw [← sub_add_cancel (v y) y]
        exact add_mem (Submodule.mem_sup_left ⟨y, rfl⟩) (ih ((apply_iff hv h (by simp)).1 hx))
      | pred n ih =>
        intro x hx
        rw [← sub_sub_cancel (v x) x]
        exact sub_mem (ih ((apply_iff hv h (by simp; omega)).2 hx))
          (Submodule.mem_sup_left ⟨x, rfl⟩)
    exact fun x _ => iSup_le hn (mem_iSup hV (hθ x))

end Shift

section Weyl

variable (hV : ∀ n : ℤ, n ≠ 0 → IsUnit (n : Module.End R V)) {v d α : Module.End R V}
  (h : d * v = v * d + 1) (hv : Commute α v) (hd : Commute α d)
  (hα : ∀ n : ℤ, IsUnit (α + (n : Module.End R V)))
  (hθ : ∀ x, HasExponents .univ (v * d - α) x)
include h hv hd hα hθ

/-- A variable and its derivative are bijective if no exponent is an integer. -/
theorem bijective_mul : Function.Bijective (v * d) ∧ Function.Bijective (d * v) := by
  have hc : Commute α (v * d - α) := (hv.mul_right hd).sub_right (Commute.refl α)
  have h₁ (n : ℤ) : Function.Bijective (v * d - α + (α + (n : Module.End R V))) := by
    have hn : ∀ m ∈ Set.univ (α := ℤ),
        IsUnit (α + (n : Module.End R V) + (m : Module.End R V)) := fun m _ => by
      rw [add_assoc, ← Int.cast_add]
      exact hα _
    have hc' := hc.add_left (Int.cast_commute n _)
    refine ⟨(injective_iff_map_eq_zero _).2 fun x => (hθ x).eq_zero hc' hn, fun x => ?_⟩
    obtain ⟨y, -, hy⟩ := (hθ x).exists_add_apply_eq hc' hn
    exact ⟨y, hy⟩
  refine ⟨by simpa using h₁ 0, ?_⟩
  have h₂ := h₁ 1
  rwa [Int.cast_one, ← add_assoc, sub_add_cancel, ← h] at h₂

include hV in
/-- **The vectors with exponent zero** are a complement of the range of `v - 1` and of that of
`d + 1`, and these operators are injective. -/
theorem injective_and_isCompl :
    (Function.Injective (v - (1 : Module.End R V)) ∧
      IsCompl (LinearMap.range (v - 1)) (submodule (v * d - α) {0})) ∧
        Function.Injective (d + (1 : Module.End R V)) ∧
          IsCompl (LinearMap.range (d + 1)) (submodule (v * d - α) {0}) := by
  obtain ⟨h₁, h₂⟩ := bijective_mul h hv hd hα hθ
  rw [Module.End.coe_mul] at h₁ h₂
  have hv' : Function.Bijective v := ⟨h₂.1.of_comp, h₁.2.of_comp⟩
  have hd' : Function.Bijective (-d) :=
    (LinearEquiv.neg R (M := V)).bijective.comp ⟨h₁.1.of_comp, h₂.2.of_comp⟩
  have e₁ : (v * d - α) * v = v * (v * d - α + 1) := by
    rw [sub_mul, mul_assoc, h, hv.eq, ← mul_sub, add_sub_right_comm]
  have e₂ : -(v * d - α) * -d = -d * (-(v * d - α) + 1) := by
    rw [neg_mul_neg, neg_mul, ← mul_neg, neg_add, neg_neg, mul_add, mul_sub, ← mul_assoc, h,
      add_mul, ← hd.eq, sub_mul]
    simp
    abel
  have hθ' (x : V) : HasExponents .univ (-(v * d - α)) x := (hθ x).neg.mono (Set.subset_univ _)
  have i₂ := isCompl_range_sub_one hV hθ' hd' e₂
  have e₃ : LinearMap.range (-d - 1) = LinearMap.range (d + 1) := by
    rw [← neg_add', LinearMap.range_neg]
  have e₄ : submodule (-(v * d - α)) {0} = submodule (v * d - α) {0} :=
    le_antisymm (fun x (hx : HasExponents _ _ x) => show HasExponents _ _ x by simpa using hx.neg)
      fun x (hx : HasExponents _ _ x) => show HasExponents _ _ x by simpa using hx.neg
  rw [e₃, e₄] at i₂
  refine ⟨⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, isCompl_range_sub_one hV hθ hv' e₁⟩,
    (injective_iff_map_eq_zero _).2 fun x hx => ?_, i₂⟩
  · exact eq_zero_of_sub_mem hV hθ hv' e₁ (by rw [show v x - x = 0 from hx]; exact .zero)
  · refine eq_zero_of_sub_mem hV hθ' hd' e₂ ?_
    rw [show (-d) x - x = -((d + 1) x) by simp; abel, hx, neg_zero]
    exact .zero

end Weyl

end HasExponents

end SatakeTheory.MainEquivalence
