/-
Complexes with classes that are carried to parts of other ones, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ClassComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.SignedExtensions

/-!
# Carried complexes

The generators of a diagram are carried to those of another one, and the signs of the discs change
by signs of the generators.  So the one complex becomes a part of the other one that splits off.
The signs of the generators matter only up to signs that are constant on the classes.

## Main definitions

* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy`: the complex `C` is carried to a part of
  `C'` by a map of the generators, with signs.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.isMap_partChains`: quotients.
* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.isMap`: it is a map of class complexes.
* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.mono_hom`,
  `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.isIso_hom`: monomorphisms, isomorphisms.
* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.hom_comp_hom`: composites.
* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.hom_comp_eq`: commutative squares.
-/

open CategoryTheory Finsupp Function

noncomputable section

namespace RefinedNotions.SignedNaturality.ClassComplex

variable {C C' C'' : ClassComplex}

/-- The complex `C` is *carried* to a part of the complex `C'`: the generator `x` becomes `ι x`,
with the sign `ε x`.  The part is a union of classes. -/
structure IsCarriedBy (C C' : ClassComplex) (ι : C.basis → C'.basis) (ε : C.basis → ℤˣ) : Prop where
  injective : Injective ι
  classes_iff {x y : C.basis} : C'.classes (ι x) (ι y) ↔ C.classes x y
  exists_eq {x : C.basis} {v : C'.basis} : C'.classes (ι x) v → ∃ y, ι y = v
  entry (x y : C.basis) : C'.differential (single (ι x) 1) (ι y) =
    ε x * ε y * C.differential (single x 1) y

/-- Linear maps whose matrices correspond up to signs. -/
theorem apply_signedChains {V V' W W' : Type*} {f : (V →₀ ℤ) →ₗ[ℤ] (W →₀ ℤ)}
    {f' : (V' →₀ ℤ) →ₗ[ℤ] (W' →₀ ℤ)} {ι : V → V'} {κ : W → W'} (hκ : Injective κ) {ε μ : V → ℤˣ}
    {η : W → ℤˣ} (h : ∀ x y, f' (single (ι x) 1) (κ y) = μ x * (ε x * η y) * f (single x 1) y)
    (h' : ∀ x v, f' (single (ι x) 1) v ≠ 0 → ∃ y, κ y = v) (s : V →₀ ℤ) :
    f' (signedChains ι ε s) = signedChains κ η (f (signChange μ s)) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | single x r =>
    refine Finsupp.ext fun v => ?_
    rw [signedChains_single, signChange, linearCombination_single, smul_single, smul_eq_mul,
      ← smul_single_one (ι x), ← smul_single_one x, map_smul, map_smul, map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases hv : ∃ y, κ y = v
    · obtain ⟨y, rfl⟩ := hv
      rw [signedChains_apply hκ, h, smul_eq_mul, smul_eq_mul]
      linear_combination r * μ x * η y * f (single x 1) y * Int.units_coe_mul_self (ε x)
    · rw [signedChains_apply_of_notMem (fun y hy => hv ⟨y, hy⟩),
        not_imp_comm.1 (h' x v) hv, smul_zero, smul_zero]

/-- Composites. -/
theorem signedChains_signedChains {V V' V'' : Type*} (ι : V → V') (ι' : V' → V'') (ε : V → ℤˣ)
    (ε' : V' → ℤˣ) (s : V →₀ ℤ) : signedChains ι' ε' (signedChains ι ε s) =
      signedChains (ι' ∘ ι) (fun x => ε x * ε' (ι x)) s := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | single x r =>
    rw [signedChains_single, signedChains_single, signedChains_single, Units.val_mul, mul_assoc]
    rfl

/-- The values on basis vectors. -/
theorem signedChains_single_one_ne_zero {V V' : Type*} {ι : V → V'} {ε : V → ℤˣ} {x : V} {v : V'} :
    signedChains ι ε (single x 1) v ≠ 0 ↔ ι x = v := by
  classical
  rw [signedChains_single, one_mul, single_apply]
  simp

/-- The coordinates in a part of the basis, with signs. -/
def partChains {V V' : Type*} {ι : V → V'} (hι : Injective ι) (ε : V → ℤˣ) :
    (V' →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ) :=
  signChange ε ∘ₗ lcomapDomain ι hι

/-- The coordinates. -/
theorem partChains_apply {V V' : Type*} {ι : V → V'} (hι : Injective ι) (ε : V → ℤˣ) (t : V' →₀ ℤ)
    (x : V) : partChains hι ε t x = ε x * t (ι x) :=
  signChange_apply _ _

/-- The coordinates in a part of the basis to which no other basis vectors lead. -/
theorem partChains_map {V V' : Type*} {ι : V → V'} (hι : Injective ι) {ε : V → ℤˣ}
    {f : (V →₀ ℤ) →ₗ[ℤ] (V →₀ ℤ)} {f' : (V' →₀ ℤ) →ₗ[ℤ] (V' →₀ ℤ)}
    (h : ∀ x y, f' (single (ι x) 1) (ι y) = ε x * ε y * f (single x 1) y)
    (h' : ∀ v y, f' (single v 1) (ι y) ≠ 0 → ∃ x, ι x = v) (t : V' →₀ ℤ) :
    partChains hι ε (f' t) = f (partChains hι ε t) := by
  classical
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | single v r =>
    refine Finsupp.ext fun y => ?_
    rw [partChains_apply, ← smul_single_one v, map_smul, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hv : ∃ x, ι x = v
    · obtain ⟨x, rfl⟩ := hv
      have e : partChains hι ε (single (ι x) 1) = (ε x : ℤ) • single x 1 :=
        Finsupp.ext fun y => by
          rw [partChains_apply, single_apply, hι.eq_iff, smul_single_one, single_apply]
          split_ifs with hxy
          · rw [hxy, mul_one]
          · rw [mul_zero]
      rw [e, map_smul, Finsupp.smul_apply, h, smul_eq_mul]
      linear_combination r * ε x * f (single x 1) y * Int.units_coe_mul_self (ε y)
    · have e : partChains hι ε (single v 1) = 0 := Finsupp.ext fun y => by
        rw [partChains_apply, single_eq_of_ne (fun hy => hv ⟨y, hy⟩), mul_zero, Finsupp.zero_apply]
      rw [e, not_imp_comm.1 (h' v y) hv, map_zero, Finsupp.zero_apply, mul_zero, mul_zero]

/-- **Quotients**: the coordinates in a part of the basis to which no other generators lead are a
map of class complexes. -/
theorem isMap_partChains {ι : C.basis → C'.basis} (hι : Injective ι) {ε : C.basis → ℤˣ}
    (hcl : ∀ x y, C'.classes (ι x) (ι y) → C.classes x y)
    (h : ∀ x y, C'.differential (single (ι x) 1) (ι y) = ε x * ε y * C.differential (single x 1) y)
    (h' : ∀ v y, C'.differential (single v 1) (ι y) ≠ 0 → ∃ x, ι x = v) :
    C'.IsMap C (partChains hι ε) where
  mem _ _ := trivial
  map_eq_zero _ hs := by rw [← partChains_map hι h h', hs, map_zero]
  mem_range := by
    rintro _ - - ⟨t, rfl⟩
    exact ⟨_, (partChains_map hι h h' t).symm⟩
  classes {x x' v v'} hx hv hv' := by
    classical
    rw [partChains_apply, single_apply] at hv hv'
    obtain rfl := (ite_ne_right_iff.1 (right_ne_zero_of_mul hv)).1
    obtain rfl := (ite_ne_right_iff.1 (right_ne_zero_of_mul hv')).1
    exact hcl _ _ hx

namespace IsCarriedBy

variable {ι : C.basis → C'.basis} {ε ε' : C.basis → ℤˣ} (h : C.IsCarriedBy C' ι ε)

include h

/-- The differentials. -/
theorem differential_signedChains (s : C.basis →₀ ℤ) :
    C'.differential (signedChains ι ε s) = signedChains ι ε (C.differential s) := by
  have := apply_signedChains (f := C.differential) (f' := C'.differential) (μ := 1) h.injective
    (ε := ε) (η := ε) (fun x y => by rw [h.entry, Pi.one_apply, Units.val_one, one_mul])
    (fun x v hv => h.exists_eq (C'.rel_of_ne hv)) s
  rwa [show signChange (1 : C.basis → ℤˣ) s = s from
    Finsupp.ext fun x => by simp [signChange_apply]] at this

/-- **Carried complexes**: the generators with their signs are a map of class complexes. -/
theorem isMap : C.IsMap C' (signedChains ι ε) where
  mem _ _ := trivial
  map_eq_zero _ hs := by rw [h.differential_signedChains, hs, map_zero]
  mem_range := by
    rintro _ - - ⟨t, rfl⟩
    exact ⟨_, h.differential_signedChains t⟩
  classes hx hv hv' := by
    rw [signedChains_single_one_ne_zero] at hv hv'
    subst hv hv'
    exact h.classes_iff.2 hx

/-- The coordinates in the part, with their signs, are a map of complexes. -/
theorem partChains_differential (t : C'.basis →₀ ℤ) :
    partChains h.injective ε (C'.differential t) = C.differential (partChains h.injective ε t) :=
  partChains_map h.injective h.entry
    (fun _ _ hv => h.exists_eq (C'.classes.symm (C'.rel_of_ne hv))) t

/-- The part splits off: its cycles are boundaries in it if they are so in the whole complex. -/
theorem mem_range {s : C.basis →₀ ℤ} (hs : signedChains ι ε s ∈ LinearMap.range C'.differential) :
    s ∈ LinearMap.range C.differential := by
  obtain ⟨t, ht⟩ := hs
  refine ⟨partChains h.injective ε t, ?_⟩
  rw [← h.partChains_differential, ht]
  refine Finsupp.ext fun x => ?_
  rw [partChains_apply, signedChains_apply h.injective]
  linear_combination s x * Int.units_coe_mul_self (ε x)

/-- **Carried complexes are parts**: a monomorphism. -/
theorem mono_hom : Mono (hom _ h.isMap) :=
  ClassComplex.mono_hom _ fun _ _ => h.mem_range

/-- **An isomorphism**, when all generators are reached. -/
theorem isIso_hom (hs : Surjective ι) : IsIso (hom _ h.isMap) := by
  refine ClassComplex.isIso_hom _ (fun _ _ => h.mem_range) (fun t ht =>
    ⟨partChains h.injective ε t, by rw [← h.partChains_differential, ht, map_zero], ?_⟩)
    fun hv hx hx' => ?_
  · refine ⟨0, (map_zero _).trans (Finsupp.ext fun v => ?_)⟩
    obtain ⟨x, rfl⟩ := hs v
    rw [Finsupp.zero_apply, Finsupp.sub_apply, signedChains_apply h.injective, partChains_apply]
    linear_combination t (ι x) * Int.units_coe_mul_self (ε x)
  · rw [signedChains_single_one_ne_zero] at hx hx'
    subst hx hx'
    exact h.classes_iff.1 hv

/-- The way back, when all generators are reached. -/
theorem symm {κ : C'.basis → C.basis} (h₁ : LeftInverse κ ι) (h₂ : LeftInverse ι κ) :
    C'.IsCarriedBy C κ (ε ∘ κ) where
  injective := h₂.injective
  classes_iff {v v'} := by rw [← h.classes_iff, h₂, h₂]
  exists_eq {_ x} _ := ⟨ι x, h₁ x⟩
  entry v v' := by
    have := h.entry (κ v) (κ v')
    rw [h₂, h₂] at this
    rw [this, comp_apply, comp_apply]
    linear_combination -C.differential (single (κ v) 1) (κ v') *
      (Int.units_coe_mul_self (ε (κ v)) * ε (κ v') * ε (κ v') + Int.units_coe_mul_self (ε (κ v')))

/-- **The signs of the generators** matter up to signs that are constant on the classes. -/
theorem hom_eq (h' : C.IsCarriedBy C' ι ε') (hε : C.IsClassSign (ε * ε')) :
    hom _ h.isMap = hom _ h'.isMap := by
  refine hom_eq_of_signChange hε fun s _ => ⟨0, (map_zero _).trans (Finsupp.ext fun v => ?_)⟩
  rw [Finsupp.zero_apply, Finsupp.sub_apply]
  by_cases hv : ∃ x, ι x = v
  · obtain ⟨x, rfl⟩ := hv
    rw [signedChains_apply h.injective, signedChains_apply h.injective, signChange_apply,
      Pi.mul_apply, Units.val_mul]
    linear_combination s x * ε' x * Int.units_coe_mul_self (ε x)
  · rw [signedChains_apply_of_notMem fun y hy => hv ⟨y, hy⟩,
      signedChains_apply_of_notMem fun y hy => hv ⟨y, hy⟩, sub_zero]

/-- Complexes that are carried one after the other. -/
theorem trans {κ : C'.basis → C''.basis} {η : C'.basis → ℤˣ} (h' : C'.IsCarriedBy C'' κ η) :
    C.IsCarriedBy C'' (κ ∘ ι) fun x => ε x * η (ι x) where
  injective := h'.injective.comp h.injective
  classes_iff := h'.classes_iff.trans h.classes_iff
  exists_eq {x v} hv := by
    obtain ⟨y, rfl⟩ := h'.exists_eq hv
    obtain ⟨z, rfl⟩ := h.exists_eq (h'.classes_iff.1 hv)
    exact ⟨z, rfl⟩
  entry x y := by
    rw [comp_apply, comp_apply, h'.entry, h.entry, Units.val_mul, Units.val_mul]
    ring

/-- **Composites.** -/
theorem hom_comp_hom {κ : C'.basis → C''.basis} {η : C'.basis → ℤˣ}
    (h' : C'.IsCarriedBy C'' κ η) :
    hom _ h.isMap ≫ hom _ h'.isMap = hom _ (h.trans h').isMap := by
  have e : signedChains κ η ∘ₗ signedChains ι ε = signedChains (κ ∘ ι) fun x => ε x * η (ι x) :=
    LinearMap.ext fun s => signedChains_signedChains ι κ ε η s
  rw [hom_comp]
  congr 1

end IsCarriedBy

/-- **Commutative squares**: the maps agree on cycles up to boundaries and signs that are constant
on the classes. -/
theorem IsCarriedBy.hom_comp_eq {A A' B B' : ClassComplex} {ι : A.basis → A'.basis}
    {κ : B.basis → B'.basis} {ε : A.basis → ℤˣ} {η : B.basis → ℤˣ} (h : A.IsCarriedBy A' ι ε)
    (h' : B.IsCarriedBy B' κ η) {f : (A.basis →₀ ℤ) →ₗ[ℤ] (B.basis →₀ ℤ)}
    {f' : (A'.basis →₀ ℤ) →ₗ[ℤ] (B'.basis →₀ ℤ)} (hf : A.IsMap B f) (hf' : A'.IsMap B' f')
    {μ : A.basis → ℤˣ} (hμ : A.IsClassSign μ) (e : ∀ s, A.differential s = 0 →
      f' (signedChains ι ε s) - signedChains κ η (f (signChange μ s)) ∈
        LinearMap.range B'.differential) :
    hom f hf ≫ hom _ h'.isMap = hom _ h.isMap ≫ hom f' hf' := by
  rw [hom_comp, hom_comp]
  exact hom_eq_of_signChange hμ e

end RefinedNotions.SignedNaturality.ClassComplex
