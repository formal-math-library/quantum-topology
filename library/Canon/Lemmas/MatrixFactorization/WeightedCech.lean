/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.IntertwinerProjection
import Canon.Lemmas.MatrixFactorization.LocalizedCech
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Čech complexes of modules with weights

A finite family of commuting operators on a complex vector space, one for each index `i` of a
cover, makes it a module over the polynomials in the indices.  When a commutative monoid acts,
each operator changing the weights by a character and a differential by another one, the Čech
complex of the localizations has a part of each weight: the elements `m / (∏ X j) ^ k` with `m` a
weight vector.  Its homology only depends on the weight spaces, so a linear map that is bijective
on the weight spaces in question is bijective on homology, whatever the monoid of the target.

## Main definitions

* `LocalizedCech.WeightedModule`: a module with such an action and such a differential.
* `LocalizedCech.WeightedModule.Homology`: the homology of a weight on a part of the cover.

## Main results

* `LocalizedCech.WeightedModule.homologyEquiv`: maps bijective on the weight spaces.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech

variable {ι : Type} [LinearOrder ι] {Γ Γ' : Type*} [CommMonoid Γ] [CommMonoid Γ']

/-- A module over the polynomials in the indices of a cover with an action of a monoid that
changes the index `i` by the character `χ i`, and a differential that changes weights by `δ`. -/
structure WeightedModule (χ : ι → Γ →* ℂˣ) (δ : Γ →* ℂˣ) where
  /-- The underlying space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [complexModule : Module ℂ carrier]
  [module : Module (MvPolynomial ι ℂ) carrier]
  [scalarTower : IsScalarTower ℂ (MvPolynomial ι ℂ) carrier]
  /-- The action. -/
  action : Γ →* Module.End ℂ carrier
  action_smul : ∀ (s : Γ) (i : ι) (m : carrier),
    action s ((X i : MvPolynomial ι ℂ) • m) =
      (χ i s : ℂ) • (X i : MvPolynomial ι ℂ) • action s m
  /-- The differential. -/
  differential : Module.End (MvPolynomial ι ℂ) carrier
  differential_action : ∀ (s : Γ) (m : carrier),
    differential (action s m) = (δ s : ℂ) • action s (differential m)
  iSup_weightVectors : ⨆ c, weightVectors action c = ⊤

namespace WeightedModule

variable {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}

instance instAddCommGroup (M : WeightedModule χ δ) : AddCommGroup M.carrier :=
  M.addCommGroup

instance instComplexModule (M : WeightedModule χ δ) : Module ℂ M.carrier :=
  M.complexModule

instance instModule (M : WeightedModule χ δ) : Module (MvPolynomial ι ℂ) M.carrier :=
  M.module

instance instScalarTower (M : WeightedModule χ δ) :
    IsScalarTower ℂ (MvPolynomial ι ℂ) M.carrier :=
  M.scalarTower

variable (M : WeightedModule χ δ)

/-- The vectors of a weight. -/
abbrev weightSpace (c : Γ →* ℂˣ) : Submodule ℂ M.carrier :=
  weightVectors M.action (toCharacter c)

omit [LinearOrder ι] in
theorem mem_weightSpace {c : Γ →* ℂˣ} {m : M.carrier} :
    m ∈ M.weightSpace c ↔ ∀ s, M.action s m = (c s : ℂ) • m :=
  Iff.rfl

omit [LinearOrder ι] in
theorem weightSpace_congr {c c' : Γ →* ℂˣ} (h : ∀ s, c s = c' s) {m : M.carrier}
    (hm : m ∈ M.weightSpace c) : m ∈ M.weightSpace c' := by
  rwa [← show c = c' from MonoidHom.ext h]

/-- The product of the indices of a set. -/
abbrev indexProd (J : Finset ι) : MvPolynomial ι ℂ :=
  ∏ i ∈ J, X i

variable (χ) in
/-- The character of the product of the indices of a set. -/
abbrev weightProd (J : Finset ι) : Γ →* ℂˣ :=
  ∏ i ∈ J, χ i

omit [LinearOrder ι] in
theorem smul_index_mem_weightSpace (i : ι) {c : Γ →* ℂˣ} {m : M.carrier}
    (hm : m ∈ M.weightSpace c) :
    (X i : MvPolynomial ι ℂ) • m ∈ M.weightSpace (c * χ i) := fun s => by
  rw [M.action_smul, M.mem_weightSpace.1 hm s, smul_comm _ (c s : ℂ) m, smul_smul, mul_comm]
  rfl

theorem smul_indexProd_mem_weightSpace (J : Finset ι) {c : Γ →* ℂˣ} {m : M.carrier}
    (hm : m ∈ M.weightSpace c) : indexProd J • m ∈ M.weightSpace (c * weightProd χ J) := by
  induction J using Finset.induction_on generalizing c m with
  | empty => simpa [indexProd, weightProd] using hm
  | insert i J hi ih =>
    rw [indexProd, weightProd, Finset.prod_insert hi, Finset.prod_insert hi, mul_smul,
      mul_comm (χ i), ← mul_assoc]
    exact M.smul_index_mem_weightSpace i (ih hm)

theorem smul_pow_mem_weightSpace (J : Finset ι) (k : ℕ) {c : Γ →* ℂˣ} {m : M.carrier}
    (hm : m ∈ M.weightSpace c) :
    indexProd J ^ k • m ∈ M.weightSpace (c * weightProd χ J ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul]
    exact M.weightSpace_congr (fun s => by simp) hm
  | succ k ih =>
    rw [pow_succ', mul_smul]
    exact M.weightSpace_congr (fun s => by simp [pow_succ, mul_assoc])
      (M.smul_indexProd_mem_weightSpace J ih)

omit [LinearOrder ι] in
theorem differential_mem_weightSpace {c : Γ →* ℂˣ} {m : M.carrier}
    (hm : m ∈ M.weightSpace (c * δ)) : M.differential m ∈ M.weightSpace c := fun s => by
  have h := M.differential_action s m
  rw [M.mem_weightSpace.1 hm s, LinearMap.map_smul_of_tower] at h
  have hne : (δ s : ℂ) ≠ 0 := (δ s).ne_zero
  refine smul_right_injective _ hne ?_
  show (δ s : ℂ) • M.action s (M.differential m) = (δ s : ℂ) • (c s : ℂ) • M.differential m
  rw [← h, smul_smul, mul_comm]
  rfl

/-! ### The complex -/

/-- The sections over the intersection of a set of members of the cover. -/
abbrev Local (J : Finset ι) : Type :=
  LocalizedModule (Submonoid.powers (indexProd J)) M.carrier

/-- The restriction to an intersection. -/
abbrev toLocal (J : Finset ι) : M.carrier →ₗ[MvPolynomial ι ℂ] M.Local J :=
  LocalizedModule.mkLinearMap _ _

/-- The cochains over all sets of indices. -/
abbrev Cochain : Type :=
  ∀ J : Finset ι, M.Local J

omit [LinearOrder ι] in
/-- A power of the product acts injectively on the sections. -/
theorem smul_pow_injective (J : Finset ι) (k : ℕ) :
    Function.Injective fun x : M.Local J => indexProd J ^ k • x :=
  ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (M.toLocal J)
    (⟨_, k, rfl⟩ : Submonoid.powers (indexProd J)))).1

omit [LinearOrder ι] in
/-- A section with given numerator and denominator. -/
theorem exists_smul_pow_eq (J : Finset ι) (k : ℕ) (m : M.carrier) :
    ∃ x : M.Local J, indexProd J ^ k • x = M.toLocal J m :=
  ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (M.toLocal J)
    (⟨_, k, rfl⟩ : Submonoid.powers (indexProd J)))).2 _

/-- The sections of a weight: the quotients of a weight vector by a power of the product. -/
def localWeight (J : Finset ι) (c : Γ →* ℂˣ) : Submodule ℂ (M.Local J) where
  carrier := {x | ∃ (k : ℕ) (m : M.carrier), m ∈ M.weightSpace (c * weightProd χ J ^ k) ∧
    indexProd J ^ k • x = M.toLocal J m}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro x y ⟨k, m, hm, hx⟩ ⟨l, m', hm', hy⟩
    refine ⟨k + l, indexProd J ^ l • m + indexProd J ^ k • m', add_mem ?_ ?_, ?_⟩
    · exact M.weightSpace_congr (fun s => by simp [pow_add, mul_assoc])
        (M.smul_pow_mem_weightSpace J l hm)
    · exact M.weightSpace_congr (fun s => by simp [pow_add, mul_comm, mul_left_comm])
        (M.smul_pow_mem_weightSpace J k hm')
    · rw [smul_add, map_add, map_smul, map_smul, ← hx, ← hy, smul_smul, smul_smul, pow_add,
        mul_comm]
  smul_mem' := by
    rintro a x ⟨k, m, hm, hx⟩
    exact ⟨k, a • m, Submodule.smul_mem _ a hm, by
      rw [smul_comm, hx, LinearMap.map_smul_of_tower]⟩

/-- The differential of the Čech complex. -/
abbrev cochainDifferential : Module.End (MvPolynomial ι ℂ) M.Cochain :=
  LocalizedCech.differential (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal M.differential

/-- The cochains of a weight on the nonempty subsets of `I`: a set of `j` indices shifts the
weight by the `j`-th power of that of the differential. -/
def graded (I : Finset ι) (c : Γ →* ℂˣ) : Submodule ℂ M.Cochain where
  carrier := {x | (∀ J ∉ cover I, x J = 0) ∧ ∀ J, x J ∈ M.localWeight J (c * δ ^ J.card)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => Submodule.zero_mem _⟩
  add_mem' hx hy := ⟨fun J hJ => by simp [hx.1 J hJ, hy.1 J hJ],
    fun J => add_mem (hx.2 J) (hy.2 J)⟩
  smul_mem' a _ hx := ⟨fun J hJ => by simp [hx.1 J hJ], fun J => Submodule.smul_mem _ a (hx.2 J)⟩

variable {M} in
theorem mem_graded {I : Finset ι} {c : Γ →* ℂˣ} {x : M.Cochain} :
    x ∈ M.graded I c ↔
      (∀ J ∉ cover I, x J = 0) ∧ ∀ J, x J ∈ M.localWeight J (c * δ ^ J.card) :=
  Iff.rfl

/-- The differential of the cochains on the nonempty subsets of `I`. -/
def coverDifferential (I : Finset ι) : Module.End ℂ M.Cochain :=
  (LocalizedCech.proj (R := MvPolynomial ι ℂ) (cover I) * M.cochainDifferential).restrictScalars ℂ

theorem coverDifferential_apply (I : Finset ι) (x : M.Cochain) :
    M.coverDifferential I x =
      LocalizedCech.proj (R := MvPolynomial ι ℂ) (cover I) (M.cochainDifferential x) :=
  rfl

/-- The differential lowers the weight by `δ`. -/
theorem coverDifferential_mem_graded (I : Finset ι) {c : Γ →* ℂˣ} {x : M.Cochain}
    (hx : x ∈ M.graded I (c * δ)) : M.coverDifferential I x ∈ M.graded I c := by
  refine ⟨fun J hJ => proj_apply_of_notMem hJ, fun J => ?_⟩
  by_cases hJ : J ∈ cover I
  swap
  · rw [coverDifferential_apply, proj_apply_of_notMem hJ]
    exact Submodule.zero_mem _
  rw [coverDifferential_apply, proj_apply_of_mem hJ, LocalizedCech.differential_apply]
  refine add_mem ?_ (Submodule.sum_mem _ fun i hi => ?_)
  · obtain ⟨k, m, hm, hk⟩ := hx.2 J
    have : localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J M.differential (x J) ∈
        M.localWeight J (c * δ ^ J.card) := by
      refine ⟨k, M.differential m, M.differential_mem_weightSpace ?_, ?_⟩
      · exact M.weightSpace_congr (fun s => by simp [mul_assoc, mul_comm]) hm
      · rw [← map_smul, hk, localEnd_apply]
    rcases neg_one_pow_eq_or (MvPolynomial ι ℂ) J.card with h | h <;> rw [h]
    · rwa [one_smul]
    · rw [neg_one_smul]; exact neg_mem this
  · obtain ⟨k, m, hm, hk⟩ := hx.2 (J.erase i)
    have : restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase i) J (x (J.erase i)) ∈
        M.localWeight J (c * δ ^ J.card) := by
      refine ⟨k, (X i : MvPolynomial ι ℂ) ^ k • m, ?_, ?_⟩
      · have h := M.smul_pow_mem_weightSpace {i} k hm
        simp only [indexProd, weightProd, Finset.prod_singleton] at h
        refine M.weightSpace_congr (fun s => ?_) h
        simp [weightProd, ← Finset.mul_prod_erase J (fun a => χ a s) hi,
          ← Finset.card_erase_add_one hi, pow_succ, mul_pow, mul_assoc,
          mul_comm, mul_left_comm]
      · refine (congrArg (fun a => a • restrict _ M.toLocal (J.erase i) J (x (J.erase i)))
          (show indexProd J ^ k = (X i : MvPolynomial ι ℂ) ^ k * indexProd (J.erase i) ^ k by
            rw [← mul_pow, indexProd, indexProd, Finset.mul_prod_erase J _ hi])).trans ?_
        rw [mul_smul, ← map_smul (restrict _ _ _ _), hk, restrict_apply _ _ (J.erase_subset i),
          map_smul]
    rcases neg_one_pow_eq_or (MvPolynomial ι ℂ) ((J.filter (· < i)).card) with h | h <;>
      rw [LocalizedCech.sign, h]
    · rwa [one_smul]
    · rw [neg_one_smul]; exact neg_mem this

/-- The cycles of a weight. -/
def cycles (I : Finset ι) (c : Γ →* ℂˣ) : Submodule ℂ M.Cochain :=
  M.graded I c ⊓ LinearMap.ker (M.coverDifferential I)

/-- The boundaries of a weight. -/
def boundaries (I : Finset ι) (c : Γ →* ℂˣ) : Submodule ℂ M.Cochain :=
  (M.graded I (c * δ)).map (M.coverDifferential I)

/-- The homology of a weight of the Čech complex of the members in `I`. -/
abbrev Homology (I : Finset ι) (c : Γ →* ℂˣ) : Type :=
  M.cycles I c ⧸ (M.boundaries I c).submoduleOf (M.cycles I c)

/-- The class of a cycle. -/
abbrev homologyClass {I : Finset ι} {c : Γ →* ℂˣ} (x : M.cycles I c) : M.Homology I c :=
  Submodule.Quotient.mk x

theorem homologyClass_eq_iff {I : Finset ι} {c : Γ →* ℂˣ} {x y : M.cycles I c} :
    M.homologyClass x = M.homologyClass y ↔
      ∃ z ∈ M.graded I (c * δ), M.coverDifferential I z = (x : M.Cochain) - y := by
  rw [Submodule.Quotient.eq]
  exact Submodule.mem_map

/-! ### Maps -/

variable {χ' : ι → Γ' →* ℂˣ} {δ' : Γ' →* ℂˣ} {M} {M' : WeightedModule χ' δ'}

/-- A map is bijective on the weight spaces that the sections of the weight `c` on `I` use. -/
def BijOnWeights (f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier) (I : Finset ι) (c : Γ →* ℂˣ)
    (c' : Γ' →* ℂˣ) : Prop :=
  ∀ J ∈ cover I, ∀ k : ℕ, Set.BijOn f (M.weightSpace (c * δ ^ J.card * weightProd χ J ^ k))
    (M'.weightSpace (c' * δ' ^ J.card * weightProd χ' J ^ k))

variable (f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier)

/-- The map of cochains. -/
def cochainMap : M.Cochain →ₗ[MvPolynomial ι ℂ] M'.Cochain :=
  LinearMap.pi fun J =>
    IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f ∘ₗ
      LinearMap.proj J

omit [LinearOrder ι] in
theorem cochainMap_apply (x : M.Cochain) (J : Finset ι) :
    cochainMap f x J =
      IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f (x J) :=
  rfl

omit [LinearOrder ι] in
theorem localMap_toLocal (J : Finset ι) (m : M.carrier) :
    IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f
      (M.toLocal J m) = M'.toLocal J (f m) :=
  IsLocalizedModule.map_apply _ _ _ _ _

variable {f}

/-- The map of cochains commutes with the differentials. -/
theorem cochainMap_differential (hf : ∀ m, f (M.differential m) = M'.differential (f m))
    (x : M.Cochain) :
    cochainMap f (M.cochainDifferential x) = M'.cochainDifferential (cochainMap f x) := by
  funext J
  simp only [cochainMap_apply, LocalizedCech.differential_apply, map_add, map_smul, map_sum]
  congr 1
  · congr 1
    exact LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (indexProd J)) (M.toLocal J)
      (j := IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f ∘ₗ
        localEnd (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal J M.differential)
      (k := localEnd (fun i => (X i : MvPolynomial ι ℂ)) M'.toLocal J M'.differential ∘ₗ
        IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f)
      (fun y => IsLocalizedModule.map_units (M'.toLocal J) y)
      (LinearMap.ext fun m => by
        simp only [LinearMap.comp_apply, localEnd_apply, localMap_toLocal, hf])) (x J)
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (indexProd (J.erase i)))
      (M.toLocal (J.erase i))
      (j := IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f ∘ₗ
        restrict (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal (J.erase i) J)
      (k := restrict (fun i => (X i : MvPolynomial ι ℂ)) M'.toLocal (J.erase i) J ∘ₗ
        IsLocalizedModule.map (Submonoid.powers (indexProd (J.erase i))) (M.toLocal (J.erase i))
          (M'.toLocal (J.erase i)) f)
      (fun y => isUnit_prod_of_subset (fun i => (X i : MvPolynomial ι ℂ)) M'.toLocal
        (J.erase_subset i) y)
      (LinearMap.ext fun m => by
        simp only [LinearMap.comp_apply, restrict_apply _ _ (J.erase_subset i), localMap_toLocal]))
      (x (J.erase i))

theorem cochainMap_coverDifferential (hf : ∀ m, f (M.differential m) = M'.differential (f m))
    (I : Finset ι) (x : M.Cochain) :
    cochainMap f (M.coverDifferential I x) = M'.coverDifferential I (cochainMap f x) := by
  funext J
  rw [coverDifferential_apply, coverDifferential_apply, ← cochainMap_differential hf]
  by_cases hJ : J ∈ cover I
  · simp only [cochainMap_apply, proj_apply_of_mem hJ]
  · simp [cochainMap_apply, proj_apply_of_notMem hJ]

variable {I : Finset ι} {c : Γ →* ℂˣ} {c' : Γ' →* ℂˣ}

theorem cochainMap_mem_graded (hb : BijOnWeights f I c c') {x : M.Cochain}
    (hx : x ∈ M.graded I c) : cochainMap f x ∈ M'.graded I c' := by
  refine ⟨fun J hJ => by rw [cochainMap_apply, hx.1 J hJ, map_zero], fun J => ?_⟩
  by_cases hJ : J ∈ cover I
  · obtain ⟨k, m, hm, hk⟩ := hx.2 J
    exact ⟨k, f m, (hb J hJ k).mapsTo hm, by rw [cochainMap_apply, ← map_smul, hk, localMap_toLocal]⟩
  · rw [cochainMap_apply, hx.1 J hJ, map_zero]
    exact Submodule.zero_mem _

theorem eq_zero_of_cochainMap_eq_zero (hb : BijOnWeights f I c c') {x : M.Cochain}
    (hx : x ∈ M.graded I c) (h0 : cochainMap f x = 0) : x = 0 := by
  funext J
  by_cases hJ : J ∈ cover I
  swap
  · exact hx.1 J hJ
  obtain ⟨k, m, hm, hk⟩ := hx.2 J
  refine M.smul_pow_injective J k ?_
  show indexProd J ^ k • x J = indexProd J ^ k • (0 : M.Local J)
  rw [smul_zero, hk]
  have hfm : M'.toLocal J (f m) = 0 := by
    rw [← localMap_toLocal f J m, ← hk, map_smul, ← cochainMap_apply, h0, Pi.zero_apply, smul_zero]
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J))
    (M'.toLocal J)).1 hfm
  have hw : indexProd J ^ l • m ∈ M.weightSpace (c * δ ^ J.card * weightProd χ J ^ (k + l)) :=
    M.weightSpace_congr (fun s => by simp [pow_add, mul_assoc]) (M.smul_pow_mem_weightSpace J l hm)
  have hz : indexProd J ^ l • m = 0 := (hb J hJ (k + l)).injOn hw (Submodule.zero_mem _) (by
    rw [map_smul, map_zero]
    exact hl)
  exact (IsLocalizedModule.eq_zero_iff (Submonoid.powers (indexProd J)) (M.toLocal J)).2
    ⟨⟨_, l, rfl⟩, hz⟩

theorem exists_cochainMap_eq (hb : BijOnWeights f I c c') {y : M'.Cochain}
    (hy : y ∈ M'.graded I c') : ∃ x ∈ M.graded I c, cochainMap f x = y := by
  have h : ∀ J, ∃ z : M.Local J, z ∈ M.localWeight J (c * δ ^ J.card) ∧
      (J ∉ cover I → z = 0) ∧
      IsLocalizedModule.map (Submonoid.powers (indexProd J)) (M.toLocal J) (M'.toLocal J) f z =
        y J := by
    intro J
    by_cases hJ : J ∈ cover I
    swap
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, by rw [map_zero, hy.1 J hJ]⟩
    obtain ⟨k, m', hm', hk⟩ := hy.2 J
    obtain ⟨m, hm, rfl⟩ := (hb J hJ k).surjOn hm'
    obtain ⟨z, hz⟩ := M.exists_smul_pow_eq J k m
    exact ⟨z, ⟨k, m, hm, hz⟩, fun h => absurd hJ h,
      M'.smul_pow_injective J k (by simp only; rw [← map_smul, hz, localMap_toLocal, hk])⟩
  choose z hz hz0 hzy using h
  exact ⟨z, ⟨hz0, hz⟩, funext hzy⟩

variable (hf : ∀ m, f (M.differential m) = M'.differential (f m))
  (h : ∀ j : ℤ, BijOnWeights f I (c * δ ^ j) (c' * δ' ^ j))

omit [LinearOrder ι] in
include h in
theorem bijOnWeights_self : BijOnWeights f I c c' := by
  have h0 := h 0
  rwa [show c * δ ^ (0 : ℤ) = c from MonoidHom.ext fun s => by simp,
    show c' * δ' ^ (0 : ℤ) = c' from MonoidHom.ext fun s => by simp] at h0

omit [LinearOrder ι] in
include h in
theorem bijOnWeights_succ : BijOnWeights f I (c * δ) (c' * δ') := by
  have h1 := h 1
  rwa [show c * δ ^ (1 : ℤ) = c * δ from MonoidHom.ext fun s => by simp,
    show c' * δ' ^ (1 : ℤ) = c' * δ' from MonoidHom.ext fun s => by simp] at h1

/-- The map of homology of a map bijective on the weight spaces. -/
def homologyMap : M.Homology I c →ₗ[ℂ] M'.Homology I c' :=
  Submodule.mapQ _ _
    (((cochainMap f).restrictScalars ℂ).restrict fun x hx =>
      ⟨cochainMap_mem_graded (bijOnWeights_self h) hx.1, by
        show M'.coverDifferential I (cochainMap f x) = 0
        rw [← cochainMap_coverDifferential hf, show M.coverDifferential I x = 0 from hx.2,
          map_zero]⟩)
    fun x hx => by
      obtain ⟨z, hz, e⟩ := Submodule.mem_map.1 hx
      refine Submodule.mem_map.2 ⟨cochainMap f z, cochainMap_mem_graded (bijOnWeights_succ h) hz, ?_⟩
      show M'.coverDifferential I (cochainMap f z) = cochainMap f (x : M.Cochain)
      rw [← cochainMap_coverDifferential hf, e]
      rfl

theorem homologyMap_mk (x : M.cycles I c) :
    ∃ hx : cochainMap f (x : M.Cochain) ∈ M'.cycles I c',
      homologyMap hf h (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨_, hx⟩ :=
  ⟨_, rfl⟩

theorem homologyMap_injective : Function.Injective (homologyMap hf h) := by
  refine (injective_iff_map_eq_zero (homologyMap hf h)).2 fun a h0 => ?_
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨hx, e⟩ := homologyMap_mk hf h x
    rw [e] at h0
    have hb : cochainMap f (x : M.Cochain) ∈ M'.boundaries I c' := by
      have := (Submodule.Quotient.mk_eq_zero _).1 h0
      simpa only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] using this
    simp only [boundaries, Submodule.mem_map] at hb
    obtain ⟨z', hz', e'⟩ := hb
    obtain ⟨z, hz, rfl⟩ := exists_cochainMap_eq (bijOnWeights_succ h) hz'
    rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, boundaries, Submodule.mem_map]
    refine ⟨z, hz, sub_eq_zero.1 ?_⟩
    refine eq_zero_of_cochainMap_eq_zero (bijOnWeights_self h)
      (sub_mem (M.coverDifferential_mem_graded I hz) x.2.1) ?_
    rw [map_sub, cochainMap_coverDifferential hf, sub_eq_zero]
    exact e'

theorem homologyMap_surjective : Function.Surjective (homologyMap hf h) := fun a => by
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨z, hz, hzx⟩ := exists_cochainMap_eq (bijOnWeights_self h) x.2.1
    have hcyc : M.coverDifferential I z = 0 := by
      refine eq_zero_of_cochainMap_eq_zero (h (-1)) (M.coverDifferential_mem_graded I ?_) ?_
      · rwa [show c * δ ^ (-1 : ℤ) * δ = c from MonoidHom.ext fun s => by simp]
      · rw [cochainMap_coverDifferential hf, hzx]
        exact x.2.2
    obtain ⟨hx, e⟩ := homologyMap_mk hf h ⟨z, hz, hcyc⟩
    exact ⟨_, e.trans (congrArg Submodule.Quotient.mk (Subtype.ext hzx))⟩

/-- **Homology only depends on the weight spaces.** -/
theorem homologyMap_bijective : Function.Bijective (homologyMap hf h) :=
  ⟨homologyMap_injective hf h, homologyMap_surjective hf h⟩

/-- The homologies of two modules with bijective weight spaces. -/
def homologyEquiv : M.Homology I c ≃ₗ[ℂ] M'.Homology I c' :=
  LinearEquiv.ofBijective _ (homologyMap_bijective hf h)

end WeightedModule

end LocalizedCech
