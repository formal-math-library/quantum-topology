import Canon.Lemmas.OblomkovRozansky.RationalInvariants
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.ChartSections
import Canon.OblomkovRozansky.FreeHilbertCohomology

/-!
# The invariant sections of a twist of the functions

For a complex whose module is free on one vector `e`, the sections over an intersection of charts
embed in the fraction field of the functions (`fraction`).  If `B` acts on `e` by a character, the
sections killed by the differential of forms on which the diagonal matrices act by a character go
exactly onto the semi-invariant rational functions of the quotient of the two characters
(`fraction_mem_chartSections`, `exists_invariant_section`).
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-! ### Forms of degree zero -/

section Forms

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)

/-- The differential of a form of degree zero on a single root. -/
theorem ceMap_single_apply_singleton (v : W) (a : Root n 1) :
    ceMap hρ (Pi.single ∅ v) {a} =
      Forms.shuffle {a} (∅ : Finset (Root n 1)) • rootLie hρ a v := by
  classical
  rw [ceMap_eq, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single a]
  · rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero, sub_zero]
    · show (if a ∈ ({a} : Finset (Root n 1)) then
        Forms.shuffle {a} (Finset.erase {a} a) •
          rootLie hρ a ((Pi.single ∅ v : Finset (Root n 1) → W) (Finset.erase {a} a)) else 0) = _
      rw [if_pos (Finset.mem_singleton_self a), Finset.erase_singleton, Pi.single_eq_same]
    · intro j _
      show (if _ ∈ _ then _ • (if _ ∈ _ then _ • (if a ∈ _ then 0 else _ •
        (Pi.single ∅ v : Finset (Root n 1) → W) (insert a _)) else (0 : W)) else 0) = 0
      split_ifs <;> simp
  · intro b _ hb
    rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero, sub_zero]
    · show (if b ∈ ({a} : Finset (Root n 1)) then _ else (0 : W)) = 0
      rw [if_neg (by simpa using hb)]
    · intro j _
      show (if _ ∈ _ then _ • (if _ ∈ _ then _ • (if b ∈ _ then 0 else _ •
        (Pi.single ∅ v : Finset (Root n 1) → W) (insert b _)) else (0 : W)) else 0) = 0
      split_ifs <;> simp
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The differential of a form of degree zero vanishes if and only if the infinitesimal action
kills its value. -/
theorem ceMap_single_eq_zero_iff (v : W) :
    ceMap hρ (Pi.single ∅ v) = 0 ↔ ∀ a, rootLie hρ a v = 0 := by
  refine ⟨fun h a => ?_, fun h => funext fun T => ?_⟩
  · have h1 := congrFun h {a}
    rw [ceMap_single_apply_singleton, Pi.zero_apply] at h1
    rwa [Forms.shuffle_empty_right, one_smul] at h1
  · by_cases hT : T.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hT
      rw [ceMap_single_apply_singleton, h a, smul_zero]
      rfl
    · refine ceMap_eq_zero_of_card hρ fun U hU => Pi.single_eq_of_ne ?_ _
      rintro rfl
      exact hT (by simpa using hU.symm)

/-- A vector on which `B` acts by a character trivial on the transvections is killed by the
infinitesimal action. -/
theorem rootLie_eq_zero_of_borel_semifixed {η : borelSubgroup n →* ℂˣ}
    (hη : ∀ i j h t, η (borelTransvection i j h t) = 1) {v : W}
    (h : ∀ b, ρ (borelElement b) v = (η b : ℂ) • v) (a : Root n 1) : rootLie hρ a v = 0 := by
  rw [rootLie_eq]
  have hconst : (fun t => ρ (rootSubgroup a t) v) = fun _ => v := funext fun t => by
    refine Eq.trans ?_ ((h (borelTransvection a.row a.col a.row_lt_col t)).trans
      (by rw [hη, Units.val_one, one_smul]))
    congr 2
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    simp [rootSubgroup, borelElement, Subsingleton.elim a.copy 0]
  rw [hconst, curveDeriv_const]

include hρ in
/-- A vector killed by the infinitesimal action on which the diagonal matrices act by a character
trivial on the transvections has that character for `B`. -/
theorem borel_semifixed_of_rootLie_eq_zero {η : borelSubgroup n →* ℂˣ}
    (hη : ∀ i j h t, η (borelTransvection i j h t) = 1) {v : W} (hlie : ∀ a, rootLie hρ a v = 0)
    (hdiag : ∀ c, ρ (borelElement (borelDiag c)) v = (η (borelDiag c) : ℂ) • v)
    (b : borelSubgroup n) : ρ (borelElement b) v = (η b : ℂ) • v := by
  let H : Subgroup (borelSubgroup n) :=
    { carrier := {b | ρ (borelElement b) v = (η b : ℂ) • v}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by
        show ρ (borelElement (a * b)) v = (η (a * b) : ℂ) • v
        rw [map_mul, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, map_mul,
          Units.val_mul, mul_comm]
      inv_mem' := fun {a} (ha : _ = _) => by
        show ρ (borelElement a⁻¹) v = (η a⁻¹ : ℂ) • v
        refine smul_right_injective W (η a).ne_zero ?_
        simp only
        rw [← map_smul, ← ha, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one,
          map_one, Module.End.one_apply, smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel,
          map_one, Units.val_one, one_smul] }
  refine borel_mem_of_root_mem (H := H) hdiag (fun i j h t => ?_) b
  show ρ (borelElement (borelTransvection i j h t)) v = _
  rw [hη, Units.val_one, one_smul,
    show borelElement (borelTransvection i j h t) =
      rootSubgroup (⟨0, i, j, h⟩ : Root n 1) t from
    Prod.ext rfl (Prod.ext (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [borelElement, rootSubgroup]) rfl)]
  exact rootSubgroup_apply_eq_self hρ (hlie _) t

end Forms

/-! ### The sections in the fraction field -/

namespace PeriodicComplex

open FreeTriple

set_option synthInstance.maxHeartbeats 200000

variable {P : PeriodicComplex n} {e : P.carrier}
  (he : Function.Bijective fun f : functions n => f • e)

/-- The coefficient of a vector on the generator. -/
def coefficient : P.carrier ≃ₗ[functions n] functions n :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (functions n) P.carrier e) he).symm

theorem coefficient_smul (g : functions n) : coefficient he (g • e) = g :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (functions n) P.carrier e) he).symm_apply_apply
    g

variable (K : Type) [Field K] [Algebra (functions n) K] [IsFractionRing (functions n) K]

open Classical in
/-- A section over an intersection of charts as a rational function, zero if the intersection is
empty. -/
def fraction (J : Finset (ChartIndex n)) : P.Local J →ₗ[functions n] K :=
  if h : coverFunction J ≠ 0 then
    LocalizedModule.lift (Submonoid.powers (coverFunction J))
      (Algebra.linearMap (functions n) K ∘ₗ (coefficient he).toLinearMap) fun x => by
        obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 x.2
        refine (Module.End.isUnit_iff _).2 ?_
        have hx : (algebraMap (functions n) K) (x : functions n) ≠ 0 :=
          map_ne_zero_of_ne_zero (hk ▸ pow_ne_zero _ h)
        show Function.Bijective fun y : K => (x : functions n) • y
        simp only [Algebra.smul_def]
        exact mulLeft_bijective₀ _ hx
  else 0

/-- The fraction of a section. -/
theorem algebraMap_mul_fraction (J : Finset (ChartIndex n)) (g : functions n)
    (s : Submonoid.powers (coverFunction J)) :
    (algebraMap (functions n) K) (s : functions n) *
        fraction he K J (LocalizedModule.mk (g • e) s) =
      supportUnit K J * (algebraMap (functions n) K) g := by
  by_cases h : coverFunction J ≠ 0
  · rw [supportUnit_of_ne_zero h, one_mul, ← Algebra.smul_def, ← map_smul,
      LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel, fraction,
      dif_pos h]
    rw [LocalizedModule.lift_mk_one]
    exact congrArg (algebraMap (functions n) K) (coefficient_smul he g)
  · rw [fraction, dif_neg h, supportUnit_of_eq_zero (not_not.1 h), LinearMap.zero_apply, mul_zero,
      zero_mul]

/-- A power of the function of the intersection cancels itself as a denominator. -/
theorem pow_smul_mk (J : Finset (ChartIndex n)) (m : P.carrier) (k : ℕ) :
    coverFunction J ^ k • (LocalizedModule.mk m ⟨_, k, rfl⟩ : P.Local J) = P.toLocal J m := by
  rw [LocalizedModule.smul'_mk]
  exact LocalizedModule.mk_cancel
    (⟨coverFunction J ^ k, k, rfl⟩ : Submonoid.powers (coverFunction J)) m

/-- The fraction of an element of the module. -/
theorem fraction_toLocal {J : Finset (ChartIndex n)} (h : coverFunction J ≠ 0) (g : functions n) :
    fraction he K J (P.toLocal J (g • e)) = (algebraMap (functions n) K) g := by
  have h1 := algebraMap_mul_fraction he K J g 1
  rwa [OneMemClass.coe_one, map_one, one_mul, supportUnit_of_ne_zero h, one_mul] at h1

/-- The fraction with a power of the function of the intersection below. -/
theorem fraction_mk_pow {J : Finset (ChartIndex n)} (h : coverFunction J ≠ 0) (g : functions n)
    (k : ℕ) : fraction he K J (LocalizedModule.mk (g • e) ⟨_, k, rfl⟩) =
      (algebraMap (functions n) K) g / (algebraMap (functions n) K) (coverFunction J) ^ k := by
  rw [eq_div_iff (pow_ne_zero _ (map_ne_zero_of_ne_zero h)), mul_comm, ← map_pow,
    ← Algebra.smul_def, ← map_smul, pow_smul_mk, fraction_toLocal he K h]

/-- The sections over an empty intersection vanish. -/
theorem eq_zero_of_coverFunction_eq_zero {J : Finset (ChartIndex n)} (h : coverFunction J = 0)
    (x : P.Local J) : x = 0 := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    rw [← LocalizedModule.zero_mk s]
    exact LocalizedModule.mk_eq.2 ⟨⟨0, 1, by simp [h]⟩, by simp [Submonoid.smul_def]⟩

/-- The sections embed in the rational functions. -/
theorem fraction_injective (J : Finset (ChartIndex n)) : Function.Injective (fraction he K J) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_cases h : coverFunction J = 0
  · exact eq_zero_of_coverFunction_eq_zero h x
  induction x using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨g, rfl⟩ := he.2 m
    have hg := algebraMap_mul_fraction he K J g s
    rw [hx, mul_zero, supportUnit_of_ne_zero h, one_mul] at hg
    rw [(IsFractionRing.injective (functions n) K)
      (hg.symm.trans (map_zero (algebraMap (functions n) K)).symm)]
    show LocalizedModule.mk ((0 : functions n) • e) s = 0
    rw [zero_smul, LocalizedModule.zero_mk]

/-- The restriction of a section. -/
theorem fraction_restriction {I J : Finset (ChartIndex n)} (hIJ : I ⊆ J) (x : P.Local I) :
    fraction he K J (P.restriction I J x) = supportUnit K J * fraction he K I x := by
  by_cases h : coverFunction J = 0
  · rw [eq_zero_of_coverFunction_eq_zero h (P.restriction I J x), map_zero,
      supportUnit_of_eq_zero h, zero_mul]
  have hI := coverFunction_ne_zero_of_subset hIJ h
  rw [supportUnit_of_ne_zero h, one_mul]
  induction x using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨g, rfl⟩ := he.2 m
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    have hs : (algebraMap (functions n) K) (s : functions n) ≠ 0 :=
      map_ne_zero_of_ne_zero (hk ▸ pow_ne_zero _ hI)
    refine mul_left_cancel₀ hs ?_
    rw [algebraMap_mul_fraction, supportUnit_of_ne_zero hI, one_mul, ← Algebra.smul_def,
      ← map_smul]
    show fraction he K J ((s : functions n) • LocalizedCech.restrict
      (fun w : ChartIndex n => chartFunction w) P.toLocal I J (LocalizedModule.mk (g • e) s)) =
        (algebraMap (functions n) K) g
    rw [← map_smul, LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel]
    show fraction he K J (LocalizedCech.restrict _ P.toLocal I J (P.toLocal I (g • e))) =
        (algebraMap (functions n) K) g
    rw [LocalizedCech.restrict_apply _ _ hIJ]
    exact fraction_toLocal he K h g

/-! ### Invariant sections -/

variable {χ : EquivGroup Unit n 1 → ℂ} (hχ : ∀ h, P.rep h e = χ h • e)
  {η : borelSubgroup n →* ℂˣ} (hη : ∀ i j h t, η (borelTransvection i j h t) = 1)

include hχ in
/-- The action of `B` on a fraction with a power of the function of the intersection below. -/
theorem coverFunction_pow_smul_localRep (J : Finset (ChartIndex n)) (b : borelSubgroup n)
    (g : functions n) (m : ℕ) :
    minorCharacter b⁻¹ ^ (J.card * m) • coverFunction J ^ m •
        P.localRep J (borelElement b) (LocalizedModule.mk (g • e) ⟨_, m, rfl⟩) =
      P.toLocal J ((χ (borelElement b) • functionRep n (borelElement b) g) • e) := by
  have h := P.smul_localAct_mk J (borelElement b) (g • e) ⟨_, m, rfl⟩
  rw [P.rep_smul, hχ, smul_comm, ← smul_assoc, functionRep_coverFunction, ← map_inv] at h
  simp only [coverWeight, chartWeight_borelElement, Finset.prod_const, ← pow_mul, smul_assoc] at h
  rw [smul_assoc (χ (borelElement b))]
  exact h

include hχ hη in
/-- **An invariant section is a semi-invariant rational function.** -/
theorem fraction_mem_chartSections {J : Finset (ChartIndex n)} {x : P.Local J}
    (hx : ceMap (P.isRationalRep_localRep J) (Pi.single ∅ x) = 0)
    (hdiag : ∀ c, P.localRep J (borelElement (borelDiag c)) x = (η (borelDiag c) : ℂ) • x) :
    fraction he K J x ∈ chartSections (fun b => χ (borelElement b) / η b) K J := by
  by_cases hJ : coverFunction J = 0
  · rw [eq_zero_of_coverFunction_eq_zero hJ x, map_zero]
    exact zero_mem _
  have hfix : ∀ b, P.localRep J (borelElement b) x = (η b : ℂ) • x :=
    borel_semifixed_of_rootLie_eq_zero (P.isRationalRep_localRep J) hη
      ((ceMap_single_eq_zero_iff _ x).1 hx) hdiag
  induction x using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨g, rfl⟩ := he.2 m
    obtain ⟨_, k, rfl⟩ := s
    dsimp only at hx hdiag hfix ⊢
    have hmk : LocalizedModule.mk (g • e)
          (⟨coverFunction J ^ k, k, rfl⟩ : Submonoid.powers (coverFunction J)) =
        (LocalizedModule.mk ((g * coverFunction J) • e)
          ⟨coverFunction J ^ (k + 1), k + 1, rfl⟩ : P.Local J) :=
      LocalizedModule.mk_eq.2 ⟨1, by
        simp only [one_smul, Submonoid.smul_def, smul_smul, pow_succ]
        congr 1
        ring⟩
    refine ⟨k, g * coverFunction J, fun b => ?_, ?_⟩
    · have h := coverFunction_pow_smul_localRep hχ J b (g * coverFunction J) (k + 1)
      rw [← hmk, hfix b, hmk, smul_comm (coverFunction J ^ (k + 1)), pow_smul_mk,
        smul_comm (minorCharacter b⁻¹ ^ (J.card * (k + 1)))] at h
      have hc : minorCharacter b⁻¹ ^ (J.card * (k + 1)) • P.toLocal J ((g * coverFunction J) • e) =
          P.toLocal J ((minorCharacter b⁻¹ ^ (J.card * (k + 1)) • (g * coverFunction J)) • e) := by
        rw [smul_assoc]
        exact ((P.toLocal J).map_smul_of_tower _ _).symm
      rw [hc, ← LinearMap.map_smul_of_tower, ← smul_assoc] at h
      have h' := congrArg (fraction he K J) h
      rw [fraction_toLocal he K hJ, fraction_toLocal he K hJ] at h'
      dsimp only
      rw [div_eq_inv_mul, mul_smul, ← IsFractionRing.injective (functions n) K h',
        smul_smul, inv_mul_cancel₀ (η b).ne_zero, one_smul]
    · rw [hmk, fraction_mk_pow he K hJ]

include hχ hη in
/-- **A semi-invariant rational function is an invariant section.** -/
theorem exists_invariant_section {J : Finset (ChartIndex n)} {r : K}
    (hr : r ∈ chartSections (fun b => χ (borelElement b) / η b) K J) :
    ∃ x : P.Local J, fraction he K J x = r ∧
      ceMap (P.isRationalRep_localRep J) (Pi.single ∅ x) = 0 := by
  by_cases hJ : coverFunction J = 0
  · exact ⟨0, by rw [map_zero, eq_zero_of_mem_chartSections hJ hr], by simp⟩
  obtain ⟨k, g, hg, rfl⟩ := hr
  refine ⟨LocalizedModule.mk (g • e) ⟨_, k + 1, rfl⟩, ?_, ?_⟩
  · rw [fraction_mk_pow he K hJ]
  · refine (ceMap_single_eq_zero_iff _ _).2 (rootLie_eq_zero_of_borel_semifixed _ hη fun b => ?_)
    refine P.smul_translate_cancel J (borelElement b) ⟨_, k + 1, rfl⟩ ?_
    rw [functionRep_coverFunction, ← map_inv]
    simp only [coverWeight, chartWeight_borelElement, Finset.prod_const, ← pow_mul, smul_assoc]
    have hgb : χ (borelElement b) • functionRep n (borelElement b) g =
        (η b : ℂ) • minorCharacter b⁻¹ ^ (J.card * (k + 1)) • g := by
      rw [← hg b, smul_smul, mul_div_cancel₀ _ (η b).ne_zero]
    rw [coverFunction_pow_smul_localRep hχ J b g (k + 1), hgb, smul_assoc, smul_assoc,
      smul_comm (coverFunction J ^ (k + 1)), pow_smul_mk, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower, smul_comm (η b : ℂ)]

end PeriodicComplex

end OblomkovRozansky
