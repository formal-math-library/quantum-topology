import Canon.Lemmas.OblomkovRozansky.HyperDifferential
import Canon.OblomkovRozansky.FreeHilbertHomotopy

/-!
# The Čech resolution of a periodic complex

The Čech complex of a periodic complex on the charts of the stable locus is again a periodic
complex.  The complex maps to it, and the map is a quasi-isomorphism on the stable locus.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.cechResolution P`: the Čech complex.
* `OblomkovRozansky.PeriodicComplex.toCech P`: the map from the complex.

## Main results

* `OblomkovRozansky.PeriodicComplex.stableQuasiIsos_toCech`: it is a quasi-isomorphism.
-/

noncomputable section

open MatrixFactorization CategoryTheory

/-- A map of modules that is bijective up to the denominators is bijective on the localized
modules. -/
theorem LocalizedModule.bijective_map {R M M' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {S : Submonoid R} {f : M →ₗ[R] M'}
    (hinj : ∀ a, f a = 0 → ∃ s ∈ S, s • a = 0) (hsurj : ∀ b, ∃ s ∈ S, ∃ a, f a = s • b) :
    Function.Bijective (LocalizedModule.map S f) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · induction x using LocalizedModule.induction_on with
    | h a s =>
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hx
      obtain ⟨u, hu⟩ := hx
      rw [one_smul, smul_zero, smul_zero, Submonoid.smul_def, ← map_smul] at hu
      obtain ⟨t, ht, h0⟩ := hinj _ hu
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
      refine ⟨⟨t, ht⟩ * u, ?_⟩
      rw [one_smul, smul_zero, smul_zero, mul_smul]
      exact h0
  · induction y using LocalizedModule.induction_on with
    | h b s =>
      obtain ⟨t, ht, a, ha⟩ := hsurj b
      refine ⟨LocalizedModule.mk a (⟨t, ht⟩ * s), ?_⟩
      rw [LocalizedModule.map_mk, ha, ← LocalizedModule.mk_cancel_common_left ⟨t, ht⟩ s b]
      rfl

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} (P : PeriodicComplex n)

/-- A sign as a function and as a number. -/
theorem neg_one_pow_smul (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module R M] (k : ℕ) (x : M) : (-1 : R) ^ k • x = (-1 : ℂ) ^ k • x := by
  rcases k.even_or_odd with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul]

/-- The cochains of the augmented Čech complex: the component at the empty set is the complex. -/
abbrev Augmented : Type :=
  ∀ J : Finset (ChartIndex n), P.Local J

instance instModuleLocal (J : Finset (ChartIndex n)) : Module (functions n) (P.Local J) :=
  inferInstance

instance instAddCommGroupAugmented : AddCommGroup P.Augmented :=
  Pi.addCommGroup

instance instModuleAugmented : Module (functions n) P.Augmented :=
  Pi.module _ _ _

instance instComplexModuleAugmented : Module ℂ P.Augmented :=
  Pi.module _ _ _

instance instSMulLocal (J : Finset (ChartIndex n)) : SMul (functions n) (P.Local J) :=
  (P.instModuleLocal J).toSMul

instance instSMulAugmented : SMul (functions n) P.Augmented :=
  P.instModuleAugmented.toSMul

/-- The total differential of the augmented Čech complex. -/
abbrev augmentedDifferential : P.Augmented →ₗ[functions n] P.Augmented :=
  LocalizedCech.differential (fun w : ChartIndex n => chartFunction w) P.toLocal P.differential

/-- The parity of augmented cochains. -/
def augmentedSign : P.Augmented →ₗ[functions n] P.Augmented :=
  LinearMap.pi fun J => P.localMap J (if Even (J.card + 1) then P.sign else -P.sign) ∘ₗ
    LinearMap.proj J

/-- The action on augmented cochains: the component at `J` is shifted by the weight of `t` to the
power `1 - |J|`. -/
def augmentedRep : Representation ℂ (EquivGroup Unit n 1) P.Augmented where
  toFun h := LinearMap.pi fun J =>
    ((h.2.2.2 : ℂ) ^ (1 - (J.card : ℤ))) • (P.localRep J h ∘ₗ LinearMap.proj J)
  map_one' := LinearMap.ext fun x => funext fun J => by simp
  map_mul' g h := LinearMap.ext fun x => funext fun J => by
    simp [mul_zpow, smul_smul]

theorem augmentedSign_apply (x : P.Augmented) (J : Finset (ChartIndex n)) :
    P.augmentedSign x J = (-1 : ℂ) ^ (J.card + 1) • P.localMap J P.sign (x J) := by
  change P.localMap J (if Even (J.card + 1) then P.sign else -P.sign) (x J) = _
  split_ifs with h
  · rw [h.neg_one_pow, one_smul]
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, neg_one_smul]
    exact LinearMap.congr_fun (map_neg (LocalizedCech.localEnd
      (fun w : ChartIndex n => chartFunction w) P.toLocal J) P.sign) (x J)

theorem augmentedRep_apply (h : EquivGroup Unit n 1) (x : P.Augmented)
    (J : Finset (ChartIndex n)) :
    P.augmentedRep h x J = ((h.2.2.2 : ℂ) ^ (1 - (J.card : ℤ))) • P.localRep J h (x J) :=
  rfl

theorem augmentedDifferential_apply (x : P.Augmented) (J : Finset (ChartIndex n)) :
    P.augmentedDifferential x J = (-1 : ℂ) ^ J.card • P.localMap J P.differential (x J) +
      ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
        P.restriction (J.erase i) J (x (J.erase i)) := by
  rw [augmentedDifferential, LocalizedCech.differential_apply, neg_one_pow_smul (functions n)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  convert neg_one_pow_smul (functions n) (J.filter (· < i)).card
    (P.restriction (J.erase i) J (x (J.erase i)))
  · rw [LocalizedCech.sign]
  · have h : ∀ K L : Finset (ChartIndex n), K = L →
        LocalizedCech.restrict (fun w => chartFunction w) P.toLocal K J (x K) =
          P.restriction L J (x L) := by
      rintro K _ rfl
      rfl
    refine h _ _ ?_
    congr!

theorem augmentedDifferential_augmentedDifferential (x : P.Augmented) :
    P.augmentedDifferential (P.augmentedDifferential x) = 0 :=
  LocalizedCech.differential_differential _ _ (LinearMap.ext P.differential_differential) x

theorem augmentedSign_augmentedSign (x : P.Augmented) :
    P.augmentedSign (P.augmentedSign x) = x := by
  funext J
  rw [augmentedSign_apply, augmentedSign_apply, LinearMap.map_smul_of_tower, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul, ← Module.End.mul_apply, ← LocalizedCech.localEnd_mul,
    show P.sign * P.sign = 1 from LinearMap.ext P.sign_sign, LocalizedCech.localEnd_one]
  rfl

theorem augmentedSign_augmentedRep (h : EquivGroup Unit n 1) (x : P.Augmented) :
    P.augmentedSign (P.augmentedRep h x) = P.augmentedRep h (P.augmentedSign x) := by
  funext J
  rw [augmentedSign_apply, augmentedRep_apply, augmentedRep_apply, augmentedSign_apply,
    LinearMap.map_smul_of_tower, map_smul, smul_comm]
  refine congrArg _ (congrArg _ ((localHom_localRep P.sign (c := 1) (fun m => ?_) (x J)).trans
    (one_smul _ _)))
  rw [one_smul, P.sign_rep]

theorem augmentedSign_augmentedDifferential (x : P.Augmented) :
    P.augmentedSign (P.augmentedDifferential x) = -P.augmentedDifferential (P.augmentedSign x) := by
  funext J
  have h1 : ∀ y : P.Local J, P.localMap J P.sign (P.localMap J P.differential y) =
      -P.localMap J P.differential (P.localMap J P.sign y) := fun y => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← LocalizedCech.localEnd_mul,
      ← LocalizedCech.localEnd_mul, show P.sign * P.differential = -(P.differential * P.sign) from
        LinearMap.ext P.sign_differential, map_neg]
    rfl
  rw [Pi.neg_apply, augmentedSign_apply, augmentedDifferential_apply, augmentedDifferential_apply,
    augmentedSign_apply, map_add, LinearMap.map_smul_of_tower, h1, map_sum,
    LinearMap.map_smul_of_tower, neg_add, smul_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi => ?_)
  · rw [smul_neg, smul_neg, smul_comm]
  · rw [augmentedSign_apply, LinearMap.map_smul_of_tower, map_smul, smul_comm,
      ← Finset.card_erase_add_one hi, pow_succ ((-1 : ℂ)) ((J.erase i).card + 1), mul_neg_one,
      neg_smul, smul_neg]
    refine congrArg _ (congrArg _ (congrArg _ ?_))
    exact localHom_restriction (J.erase_subset i) P.sign _

theorem augmentedDifferential_augmentedRep (h : EquivGroup Unit n 1) (x : P.Augmented) :
    P.augmentedDifferential (P.augmentedRep h x) =
      (h.2.2.2 : ℂ) • P.augmentedRep h (P.augmentedDifferential x) := by
  funext J
  have hμ : (h.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
  rw [Pi.smul_apply, augmentedRep_apply, augmentedDifferential_apply, augmentedDifferential_apply,
    augmentedRep_apply, map_add, map_sum, LinearMap.map_smul_of_tower,
    map_smul (P.localRep J h), show P.localMap J P.differential (P.localRep J h (x J)) =
      (h.2.2.2 : ℂ) • P.localRep J h (P.localMap J P.differential (x J)) from
      localHom_localRep P.differential (P.differential_rep h) (x J), smul_add, smul_add,
    Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi => ?_)
  · simp only [smul_smul]
    congr 1
    ring
  · rw [augmentedRep_apply, map_smul, map_smul, restriction_localRep (J.erase_subset i)]
    simp only [smul_smul]
    congr 1
    rw [← Finset.card_erase_add_one hi, Nat.cast_add, Nat.cast_one,
      show (1 : ℤ) - (J.erase i).card = 1 - ((J.erase i).card + 1) + 1 by ring, zpow_add_one₀ hμ]
    ring

variable (n) in
theorem exists_mem_equivGroupRing_mu (k : ℤ) :
    (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ) ^ k) ∈ equivGroupRing unitFunctions n 1 := by
  have h' : (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)⁻¹) ∈ equivGroupRing unitFunctions n 1 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  cases k with
  | ofNat k =>
    convert Subalgebra.pow_mem _ muScalar_mem k using 1
    funext h
    simp
  | negSucc k =>
    convert Subalgebra.pow_mem _ h' (k + 1) using 1
    funext h
    simp

theorem isRationalRep_augmentedRep : IsRationalRep unitFunctions P.augmentedRep := fun x => by
  classical
  have h : (fun h => P.augmentedRep h x) = ∑ J, fun h => LinearMap.single ℂ P.Local J
      (((h.2.2.2 : ℂ) ^ (1 - (J.card : ℤ))) • P.localRep J h (x J)) := funext fun h => by
    rw [Finset.sum_apply]
    exact (Finset.univ_sum_single (P.augmentedRep h x)).symm
  rw [h]
  exact sum_mem fun J _ => linearMap_comp_mem_regularMaps _ (smul_mem_regularMaps
    (exists_mem_equivGroupRing_mu n _) (P.isRationalRep_localRep J (x J)))

theorem augmentedRep_smul (h : EquivGroup Unit n 1) (f : functions n) (x : P.Augmented) :
    P.augmentedRep h (f • x : P.Augmented) =
      (functionRep n h f • P.augmentedRep h x : P.Augmented) :=
  funext fun J => by
    rw [augmentedRep_apply, Pi.smul_apply, Pi.smul_apply, augmentedRep_apply, localRep_smul,
      smul_comm]

/-- The cochains of the Čech complex: the augmented cochains without the component at the empty
set. -/
abbrev CechCochain : Type :=
  LinearMap.ker (LinearMap.proj (R := functions n) (φ := P.Local) ∅)

/-- The augmented cochains without their component at the empty set. -/
def coverPart : P.Augmented →ₗ[functions n] P.CechCochain :=
  (LinearMap.pi fun J => if J = ∅ then 0 else LinearMap.proj J).codRestrict _ fun x => by
    change (if (∅ : Finset (ChartIndex n)) = ∅ then (0 : P.Augmented →ₗ[functions n] P.Local ∅) else
      LinearMap.proj ∅) x = 0
    rw [if_pos rfl, LinearMap.zero_apply]

theorem coverPart_of_mem (x : P.CechCochain) : P.coverPart x = x :=
  Subtype.ext <| funext fun J => by
    have hx : x.1 ∅ = 0 := x.2
    change (if J = ∅ then (0 : P.Augmented →ₗ[functions n] P.Local J) else LinearMap.proj J) x.1 =
      x.1 J
    by_cases hJ : J = ∅
    · subst hJ
      rw [if_pos rfl, LinearMap.zero_apply, hx]
    · rw [if_neg hJ, LinearMap.proj_apply]

/-- **The Čech complex** of a periodic complex on the charts of the stable locus. -/
def cechResolution : PeriodicComplex n where
  carrier := P.CechCochain
  rep :=
    { toFun := fun h =>
        { toFun := fun x => ⟨P.augmentedRep h x.1, by
            have hx : x.1 ∅ = 0 := x.2
            change P.augmentedRep h x.1 ∅ = 0
            rw [augmentedRep_apply, hx, map_zero, smul_zero]⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by simp) }
  rational x := by
    convert linearMap_comp_mem_regularMaps (V' := P.CechCochain) (P.coverPart.restrictScalars ℂ)
      (P.isRationalRep_augmentedRep x.1) using 1
    exact funext fun h => (P.coverPart_of_mem _).symm
  rep_smul h f x := Subtype.ext (P.augmentedRep_smul h f x.1)
  sign := P.augmentedSign.restrict fun x hx => by
    have hx : x ∅ = 0 := hx
    change P.augmentedSign x ∅ = 0
    rw [augmentedSign_apply, hx, map_zero, smul_zero]
  sign_sign x := Subtype.ext (P.augmentedSign_augmentedSign x.1)
  sign_rep h x := Subtype.ext (P.augmentedSign_augmentedRep h x.1)
  differential := P.augmentedDifferential.restrict fun x hx => by
    have hx : x ∅ = 0 := hx
    change P.augmentedDifferential x ∅ = 0
    rw [augmentedDifferential_apply, hx, map_zero, smul_zero, Finset.sum_empty, add_zero]
  differential_differential x := Subtype.ext (P.augmentedDifferential_augmentedDifferential x.1)
  sign_differential x := Subtype.ext (P.augmentedSign_augmentedDifferential x.1)
  differential_rep h x := Subtype.ext (P.augmentedDifferential_augmentedRep h x.1)

/-- The complex as the component of the augmented cochains at the empty set. -/
def augmentation : P.carrier →ₗ[functions n] P.Augmented :=
  LinearMap.single (functions n) P.Local ∅ ∘ₗ P.toLocal ∅

theorem augmentation_empty (m : P.carrier) : P.augmentation m ∅ = P.toLocal ∅ m :=
  Pi.single_eq_same (M := P.Local) ∅ (P.toLocal ∅ m)

theorem augmentation_of_ne {J : Finset (ChartIndex n)} (hJ : J ≠ ∅) (m : P.carrier) :
    P.augmentation m J = 0 :=
  Pi.single_eq_of_ne hJ _

theorem augmentedRep_augmentation (h : EquivGroup Unit n 1) (m : P.carrier) :
    P.augmentedRep h (P.augmentation m) = (h.2.2.2 : ℂ) • P.augmentation (P.rep h m) := by
  funext J
  rw [augmentedRep_apply, Pi.smul_apply]
  by_cases hJ : J = ∅
  · subst hJ
    rw [augmentation_empty, augmentation_empty, localRep_toLocal]
    simp
  · rw [augmentation_of_ne P hJ, augmentation_of_ne P hJ, map_zero, smul_zero, smul_zero]

theorem augmentedSign_augmentation (m : P.carrier) :
    P.augmentedSign (P.augmentation m) = -P.augmentation (P.sign m) := by
  funext J
  rw [augmentedSign_apply, Pi.neg_apply]
  by_cases hJ : J = ∅
  · subst hJ
    rw [augmentation_empty, augmentation_empty, LocalizedCech.localEnd_apply, Finset.card_empty,
      zero_add, pow_one, neg_one_smul]
  · rw [augmentation_of_ne P hJ, augmentation_of_ne P hJ, map_zero, smul_zero, neg_zero]

/-- The difference of the two differentials of the complex inside the augmented cochains. -/
def restrictToCharts : P.carrier →ₗ[functions n] P.Augmented :=
  P.augmentedDifferential ∘ₗ P.augmentation - P.augmentation ∘ₗ P.differential

theorem restrictToCharts_apply (m : P.carrier) : P.restrictToCharts m =
    P.augmentedDifferential (P.augmentation m) - P.augmentation (P.differential m) :=
  rfl

theorem restrictToCharts_empty (m : P.carrier) : P.restrictToCharts m ∅ = 0 := by
  rw [restrictToCharts_apply, Pi.sub_apply, augmentedDifferential_apply, augmentation_empty,
    augmentation_empty, LocalizedCech.localEnd_apply, Finset.card_empty, pow_zero, one_smul,
    Finset.sum_empty, add_zero, sub_self]

/-- **The map to the Čech complex**: an element is restricted to every chart. -/
def toCech : P ⟶ P.cechResolution where
  linear := (P.restrictToCharts ∘ₗ P.sign).codRestrict _ fun m => P.restrictToCharts_empty _
  map_rep h m := Subtype.ext <| by
    change P.restrictToCharts (P.sign (P.rep h m)) =
      P.augmentedRep h (P.restrictToCharts (P.sign m))
    have hμ : (h.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
    rw [P.sign_rep, restrictToCharts_apply, restrictToCharts_apply, map_sub,
      augmentedRep_augmentation, P.differential_rep, LinearMap.map_smul_of_tower]
    refine congrArg (· - _) (smul_right_injective _ hμ ?_)
    change (h.2.2.2 : ℂ) • _ = (h.2.2.2 : ℂ) • _
    rw [← augmentedDifferential_augmentedRep, augmentedRep_augmentation,
      LinearMap.map_smul_of_tower]
  map_sign m := Subtype.ext <| by
    change P.restrictToCharts (P.sign (P.sign m)) = P.augmentedSign (P.restrictToCharts (P.sign m))
    rw [restrictToCharts_apply, restrictToCharts_apply, map_sub, augmentedSign_augmentation,
      augmentedSign_augmentedDifferential, augmentedSign_augmentation, P.sign_differential,
      map_neg, map_neg, neg_neg, neg_neg]
  map_differential m := Subtype.ext <| by
    change P.restrictToCharts (P.sign (P.differential m)) =
      P.augmentedDifferential (P.restrictToCharts (P.sign m))
    rw [restrictToCharts_apply, restrictToCharts_apply, map_sub,
      augmentedDifferential_augmentedDifferential, P.sign_differential, map_neg, map_neg, map_neg,
      P.differential_differential, neg_zero, map_zero, sub_zero, zero_sub]

/-- The empty intersection of charts is the whole space. -/
theorem bijective_toLocal_empty : Function.Bijective (P.toLocal ∅) := by
  have h1 : ∀ s : Submonoid.powers (coverFunction (∅ : Finset (ChartIndex n))), s = 1 := by
    rintro ⟨_, k, rfl⟩
    exact Subtype.ext (by simp)
  refine ⟨(injective_iff_map_eq_zero _).2 fun m hm => ?_, fun x => ?_⟩
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (coverFunction (∅ : Finset (ChartIndex n)))) (P.toLocal ∅)).1 hm
    rwa [h1 s, one_smul] at hs
  · induction x using LocalizedModule.induction_on with
    | h m s => exact ⟨m, by rw [h1 s]; rfl⟩

/-- A cycle of the augmented complex is a boundary up to a power of any chart function. -/
theorem exists_augmentedDifferential_eq_pow_smul (w : ChartIndex n) {x : P.Augmented}
    (hx : P.augmentedDifferential x = 0) :
    ∃ k u, P.augmentedDifferential u = (chartFunction w ^ k • x : P.Augmented) := by
  obtain ⟨k, hk⟩ := LocalizedCech.exists_pow_mem_boundaryIdeal
    (fun w : ChartIndex n => chartFunction w) P.toLocal
    (LinearMap.ext P.differential_differential) (U := Set.univ) Set.ordConnected_univ (i := w)
    (x := x) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ h => absurd trivial h)
    fun J _ => congrFun hx J
  obtain ⟨u, -, hu⟩ := (LocalizedCech.mem_boundaryIdeal_iff _ P.toLocal
    fun _ h => absurd trivial h).1 hk
  exact ⟨k, u, funext fun J => hu J trivial⟩

theorem augmentedDifferential_empty {u : P.Augmented} {v : P.carrier} (hv : P.toLocal ∅ v = u ∅) :
    P.augmentedDifferential u ∅ = P.toLocal ∅ (P.differential v) := by
  rw [augmentedDifferential_apply, ← hv, LocalizedCech.localEnd_apply, Finset.card_empty, pow_zero,
    one_smul, Finset.sum_empty, add_zero]

/-- **The Čech complex resolves the complex**: on the stable locus the map to it is a
quasi-isomorphism. -/
theorem stableQuasiIsos_toCech : stableQuasiIsos n P.toCech := fun p hp => by
  obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 hp
  have hc : ∀ k, chartFunction w ^ k ∈ nonvanishing p := fun k =>
    pow_mem (show IsUnit (evalAt p (chartFunction w)) from isUnit_iff_ne_zero.2 hw) k
  refine LocalizedModule.bijective_map (fun a ha => ?_) fun b => ?_
  · induction a using Submodule.Quotient.induction_on with
    | H a =>
      obtain ⟨m, hm⟩ := a
      have hm0 : P.differential m = 0 := hm
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
      have hy : P.augmentedDifferential y.1 = P.restrictToCharts (P.sign m) :=
        congrArg Subtype.val hy
      have hy0 : y.1 ∅ = 0 := y.2
      rw [restrictToCharts_apply, ← neg_eq_iff_eq_neg.2 (P.sign_differential m), hm0, map_zero,
        neg_zero, map_zero, sub_zero] at hy
      obtain ⟨k, u, hu⟩ := P.exists_augmentedDifferential_eq_pow_smul w
        (x := P.augmentation (P.sign m) - y.1) (by rw [map_sub, hy, sub_self])
      obtain ⟨v, hv⟩ := P.bijective_toLocal_empty.2 (u ∅)
      refine ⟨_, hc k, (Submodule.Quotient.mk_eq_zero _).2 ⟨-P.sign v, ?_⟩⟩
      have h := congrFun hu ∅
      rw [P.augmentedDifferential_empty hv, Pi.smul_apply, Pi.sub_apply, augmentation_empty, hy0,
        sub_zero, ← map_smul] at h
      have h := congrArg P.sign (P.bijective_toLocal_empty.1 h)
      rw [P.sign_differential, map_smul, P.sign_sign] at h
      exact (map_neg _ _).trans h
  · induction b using Submodule.Quotient.induction_on with
    | H b =>
      obtain ⟨x, hx⟩ := b
      have hx : P.augmentedDifferential x.1 = 0 := congrArg Subtype.val hx
      have hx0 : x.1 ∅ = 0 := x.2
      obtain ⟨k, u, hu⟩ := P.exists_augmentedDifferential_eq_pow_smul w hx
      obtain ⟨v, hv⟩ := P.bijective_toLocal_empty.2 (u ∅)
      have h := congrFun hu ∅
      rw [P.augmentedDifferential_empty hv, Pi.smul_apply, hx0, smul_zero] at h
      have hd : P.differential v = 0 := P.bijective_toLocal_empty.1 (h.trans (map_zero _).symm)
      refine ⟨_, hc k, Submodule.Quotient.mk ⟨P.sign v, ?_⟩, ?_⟩
      · change P.differential (P.sign v) = 0
        rw [← neg_eq_iff_eq_neg.2 (P.sign_differential v), hd, map_zero, neg_zero]
      · refine (Submodule.Quotient.eq _).2 ⟨⟨P.augmentation v - u, ?_⟩, Subtype.ext ?_⟩
        · change (P.augmentation v - u) ∅ = 0
          rw [Pi.sub_apply, augmentation_empty, hv, sub_self]
        · change P.augmentedDifferential (P.augmentation v - u) =
            P.restrictToCharts (P.sign (P.sign v)) - (chartFunction w ^ k • x.1 : P.Augmented)
          rw [map_sub, hu, P.sign_sign, restrictToCharts_apply, hd, map_zero, sub_zero]

end OblomkovRozansky.PeriodicComplex
