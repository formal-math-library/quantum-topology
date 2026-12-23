import Canon.MatrixFactorization.Equivariant.Weight
import Canon.OblomkovRozansky.FreeHilbertCohomology

/-!
# The total differential of the chart cover squares to zero

The Chevalley–Eilenberg map on forms with values in a representation commutes with equivariant
maps, anticommutes with them after the sign of the degree, and has the weight of `t` for the torus.
Maps of complexes and restrictions commute with the localised actions.  So the three parts of the
total differential anticommute (`hyperDifferential_hyperDifferential`), it raises the degree by
`t` and changes the parity (`coverProjection_hyperDifferential_mem_gradedCochains`), and boundaries
are cycles (`hyperBoundaries_le_hyperCycles`).
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

section CeMap

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup Unit n 1) W} {ρ' : Representation ℂ (EquivGroup Unit n 1) W'}
  (hρ : IsRationalRep unitFunctions ρ) (hρ' : IsRationalRep unitFunctions ρ')

/-- The differential of forms as that of cochains on the point. -/
theorem const_ceMap (x : Finset (Root n 1) → W) :
    (fun U (_ : (trivialSpace n).Point) => ceMap hρ x U) =
      (trivialSpace n).ce ρ fun U _ => x U :=
  funext fun _ => funext fun _ => rfl

/-- The differential of forms squares to zero. -/
theorem ceMap_ceMap (x : Finset (Root n 1) → W) : ceMap hρ (ceMap hρ x) = 0 := by
  funext T
  show (trivialSpace n).ce ρ (fun U _ => ceMap hρ x U) T () = 0
  rw [const_ceMap]
  exact congrFun (congrFun (BorelSpace.ceOn_ceOn hρ (mem_cochains_trivialSpace _)) T) ()

/-- A map that commutes with the root subgroups anticommutes with the differential of forms after
the sign of the degree. -/
theorem ceMap_signed (L : W →ₗ[ℂ] W') (hL : ∀ (a : Root n 1) t w,
      L (ρ (rootSubgroup a t) w) = ρ' (rootSubgroup a t) (L w)) (x : Finset (Root n 1) → W)
    (T : Finset (Root n 1)) :
    ceMap hρ' (fun U => (-1 : ℂ) ^ U.card • L (x U)) T =
      -((-1 : ℂ) ^ T.card • L (ceMap hρ x T)) :=
  congrFun (congrFun (BorelSpace.ceOn_signedMap (S := trivialSpace n) hρ hρ' (L := fun _ => L)
    (fun w => const_mem_regularMaps (L w)) (fun a t _ w => hL a t w) Finset.univ
    (mem_cochains_trivialSpace fun U _ => x U)) T) ()

/-- A map that commutes with the root subgroups commutes with the differential of forms. -/
theorem ceMap_map (L : W →ₗ[ℂ] W') (hL : ∀ (a : Root n 1) t w,
      L (ρ (rootSubgroup a t) w) = ρ' (rootSubgroup a t) (L w)) (x : Finset (Root n 1) → W)
    (T : Finset (Root n 1)) :
    ceMap hρ' (fun U => L (x U)) T = L (ceMap hρ x T) := by
  have hsq : ∀ k : ℕ, (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := fun k => by rw [← mul_pow]; simp
  have h1 : ceMap hρ (fun U => (-1 : ℂ) ^ U.card • x U) T =
      -((-1 : ℂ) ^ T.card • ceMap hρ x T) :=
    ceMap_signed hρ hρ LinearMap.id (fun _ _ _ => rfl) x T
  have h2 := ceMap_signed hρ hρ' L hL (fun U => (-1 : ℂ) ^ U.card • x U) T
  simp only [map_smul, smul_smul, hsq, one_smul, h1, map_neg, smul_neg, neg_neg] at h2
  exact h2

/-- The differential of forms has the weight of `t` for the torus. -/
theorem ceMap_torus (s : StrongGroup Unit n 1) (x : Finset (Root n 1) → W)
    (T : Finset (Root n 1)) :
    ceMap hρ (fun U => (monomialWeight Unit U s : ℂ) • ρ (strongIncl Unit n 1 s) (x U)) T =
      (s.2.2.2 : ℂ) • (monomialWeight Unit T s : ℂ) • ρ (strongIncl Unit n 1 s) (ceMap hρ x T) :=
  congrFun (congrFun (BorelSpace.ceOn_formRep (S := trivialSpace n) s hρ Finset.univ
    (mem_cochains_trivialSpace fun U _ => x U)) T) ()

end CeMap

/-- A root subgroup does not scale `t`. -/
theorem rootSubgroup_scale (a : Root n 1) (t : ℂ) :
    ((rootSubgroup (G := Unit) a t).2.2.2 : ℂ) = 1 := by
  simp [rootSubgroup]

namespace PeriodicComplex

variable {P Q : PeriodicComplex n} {I J : Finset (ChartIndex n)}

/-- A linear map of modules on the intersection of charts. -/
abbrev localHom (J : Finset (ChartIndex n)) (f : P.carrier →ₗ[functions n] Q.carrier) :
    P.Local J →ₗ[functions n] Q.Local J :=
  IsLocalizedModule.map (Submonoid.powers (coverFunction J)) (P.toLocal J) (Q.toLocal J) f

/-- A denominator of fewer charts acts injectively on the sections over more. -/
theorem smul_translate_cancel_of_subset (hIJ : I ⊆ J) (h : EquivGroup Unit n 1)
    (s : Submonoid.powers (coverFunction I)) {x y : P.Local J}
    (e : functionRep n h (s : functions n) • x = functionRep n h (s : functions n) • y) :
    x = y := by
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  have hu := ((Module.End.isUnit_iff _).1 (LocalizedCech.isUnit_prod_of_subset
    (fun w : ChartIndex n => chartFunction w) P.toLocal hIJ
    (⟨_, k, rfl⟩ : Submonoid.powers (coverFunction I)))).1
  have hc : coverWeight I h⁻¹ ^ k ≠ 0 := fun h0 => by
    have := congrArg (· ^ k) (coverWeight_mul_inv I h)
    simp [mul_pow, h0] at this
  have hu' : IsUnit (algebraMap ℂ (functions n) (coverWeight I h⁻¹ ^ k)) :=
    (isUnit_iff_ne_zero.2 hc).map _
  rw [← hk, functionRep_coverFunction, Algebra.smul_def, mul_smul, mul_smul] at e
  exact hu (hu'.smul_left_cancel.1 e)

/-- The action on an element of the module. -/
theorem localRep_toLocal (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1) (m : P.carrier) :
    P.localRep J h (P.toLocal J m) = P.toLocal J (P.rep h m) := by
  have e := P.smul_localAct_mk J h m 1
  rw [OneMemClass.coe_one, show functionRep n h (1 : functions n) = 1 from rfl, one_smul] at e
  exact e

/-- The localised action is semilinear. -/
theorem localRep_smul (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1) (f : functions n)
    (x : P.Local J) : P.localRep J h (f • x) = functionRep n h f • P.localRep J h x :=
  P.localAct_smul J h f x

/-- A denominator times a fraction. -/
theorem smul_mk (J : Finset (ChartIndex n)) (m : P.carrier)
    (s : Submonoid.powers (coverFunction J)) :
    (s : functions n) • (LocalizedModule.mk m s : P.Local J) = P.toLocal J m := by
  rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel]
  rfl

/-- Localised maps intertwine the localised actions as the maps do. -/
theorem localHom_localRep (f : P.carrier →ₗ[functions n] Q.carrier) {h : EquivGroup Unit n 1}
    {c : ℂ} (hf : ∀ m, f (P.rep h m) = c • Q.rep h (f m)) (x : P.Local J) :
    localHom J f (P.localRep J h x) = c • Q.localRep J h (localHom J f x) := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    apply Q.smul_translate_cancel J h s
    calc functionRep n h (s : functions n) • localHom J f (P.localRep J h (LocalizedModule.mk m s))
        = localHom J f (functionRep n h (s : functions n) •
            P.localRep J h (LocalizedModule.mk m s)) := (LinearMap.map_smul _ _ _).symm
      _ = Q.toLocal J (c • Q.rep h (f m)) := by
          rw [← hf, ← IsLocalizedModule.map_apply (Submonoid.powers (coverFunction J)) (P.toLocal J)
            (Q.toLocal J) f]
          exact congrArg _ (P.smul_localAct_mk J h m s)
      _ = c • Q.localRep J h ((s : functions n) • localHom J f (LocalizedModule.mk m s)) := by
          rw [← LinearMap.map_smul (localHom J f), smul_mk, IsLocalizedModule.map_apply,
            localRep_toLocal, LinearMap.map_smul_of_tower]
      _ = _ := by rw [localRep_smul, smul_comm]

/-- Restrictions commute with the localised actions. -/
theorem restriction_localRep (hIJ : I ⊆ J) (h : EquivGroup Unit n 1) (x : P.Local I) :
    P.restriction I J (P.localRep I h x) = P.localRep J h (P.restriction I J x) := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    refine smul_translate_cancel_of_subset hIJ h s ?_
    let r := LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal I J
    calc functionRep n h (s : functions n) • r (P.localRep I h (LocalizedModule.mk m s))
        = r (functionRep n h (s : functions n) • P.localRep I h (LocalizedModule.mk m s)) :=
          (LinearMap.map_smul r _ _).symm
      _ = r (P.toLocal I (P.rep h m)) := congrArg r (P.smul_localAct_mk I h m s)
      _ = P.localRep J h ((s : functions n) • r (LocalizedModule.mk m s)) := by
          rw [← LinearMap.map_smul r, smul_mk]
          simp only [r, LocalizedCech.restrict_apply _ _ hIJ, localRep_toLocal]
      _ = _ := localRep_smul _ _ _ _

/-- Restrictions commute with localised maps. -/
theorem localHom_restriction (hIJ : I ⊆ J) (f : P.carrier →ₗ[functions n] Q.carrier)
    (x : P.Local I) :
    localHom J f (P.restriction I J x) = Q.restriction I J (localHom I f x) := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    refine smul_translate_cancel_of_subset hIJ 1 s ?_
    simp only [map_one, Module.End.one_apply, LinearMap.coe_restrictScalars]
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← LinearMap.map_smul, ← LinearMap.map_smul,
      smul_mk, LocalizedCech.restrict_apply _ _ hIJ, IsLocalizedModule.map_apply,
      IsLocalizedModule.map_apply, LocalizedCech.restrict_apply _ _ hIJ]

variable (P) in
/-- The differential of the complex commutes with the root subgroups. -/
theorem localMap_differential_rootSubgroup (J : Finset (ChartIndex n)) (a : Root n 1) (t : ℂ)
    (x : P.Local J) :
    P.localMap J P.differential (P.localRep J (rootSubgroup a t) x) =
      P.localRep J (rootSubgroup a t) (P.localMap J P.differential x) := by
  refine (localHom_localRep P.differential (P.differential_rep _) x).trans ?_
  rw [rootSubgroup_scale, one_smul]
  rfl

variable (P) in
/-- The values of the total differential on one intersection of charts. -/
theorem hyperDifferential_eq (x : P.Cochain) (J : Finset (ChartIndex n)) :
    P.hyperDifferential x J =
      (-1 : ℂ) ^ J.card •
          (fun T => (-1 : ℂ) ^ T.card • P.localMap J P.differential (x J T)) +
        ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
          (fun T => P.restriction (J.erase i) J (x (J.erase i) T)) +
        (-1 : ℂ) ^ J.card • ceMap (P.isRationalRep_localRep J) (x J) := by
  funext T
  simp [hyperDifferential_apply, Finset.sum_apply, pow_add, mul_smul]

/-- The alternating double restrictions cancel. -/
theorem sum_restriction_restriction (J : Finset (ChartIndex n)) (y : ∀ K, P.Local K) :
    ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card • P.restriction (J.erase i) J
      (∑ j ∈ J.erase i, (-1 : ℂ) ^ ((J.erase i).filter (· < j)).card •
        P.restriction ((J.erase i).erase j) (J.erase i) (y ((J.erase i).erase j))) = 0 := by
  have hrr : ∀ {I K : Finset (ChartIndex n)}, I ⊆ K → K ⊆ J → ∀ z,
      P.restriction K J (P.restriction I K z) = P.restriction I J z :=
    fun h₁ h₂ z => LocalizedCech.restrict_restrict _ P.toLocal h₁ h₂ z
  simp only [map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hji, hj⟩ : i ∈ J ∧ j ≠ i ∧ j ∈ J := by simpa using hp
    rw [hrr ((J.erase i).erase_subset j) (J.erase_subset i),
      hrr ((J.erase j).erase_subset i) (J.erase_subset j), smul_smul, smul_smul,
      show (J.erase j).erase i = (J.erase i).erase j from Finset.erase_right_comm .., ← add_smul]
    convert zero_smul ℂ _
    have h := LocalizedCech.sign_mul_sign_add (R := ℂ) hi hj hji.symm
    simp only [LocalizedCech.sign] at h
    convert h
  · rintro ⟨i, j⟩ hp -
    have hji : j ≠ i := (by simpa using hp : i ∈ J ∧ j ≠ i ∧ j ∈ J).2.1
    simp [hji]
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hji, hj⟩ : i ∈ J ∧ j ≠ i ∧ j ∈ J := by simpa using hp
    simp [hi, hj, hji.symm]

variable (P) in
/-- **The total differential squares to zero.** -/
theorem hyperDifferential_hyperDifferential (x : P.Cochain) :
    P.hyperDifferential (P.hyperDifferential x) = 0 := by
  funext J T
  have hres : ∀ i ∈ J, ∀ (a : Root n 1) t y,
      P.restriction (J.erase i) J (P.localRep (J.erase i) (rootSubgroup a t) y) =
        P.localRep J (rootSubgroup a t) (P.restriction (J.erase i) J y) :=
    fun i _ a t y => restriction_localRep (J.erase_subset i) _ y
  have hceA : ceMap (P.isRationalRep_localRep J)
      (fun U => (-1 : ℂ) ^ U.card • P.localMap J P.differential (x J U)) T =
      -((-1 : ℂ) ^ T.card • P.localMap J P.differential
        (ceMap (P.isRationalRep_localRep J) (x J) T)) :=
    ceMap_signed (P.isRationalRep_localRep J) (P.isRationalRep_localRep J)
      ((P.localMap J P.differential).restrictScalars ℂ)
      (P.localMap_differential_rootSubgroup J) (x J) T
  have hceR : ∀ i ∈ J, ceMap (P.isRationalRep_localRep J)
      (fun U => P.restriction (J.erase i) J (x (J.erase i) U)) T =
      P.restriction (J.erase i) J
        (ceMap (P.isRationalRep_localRep (J.erase i)) (x (J.erase i)) T) := fun i hi =>
    ceMap_map (P.isRationalRep_localRep (J.erase i)) (P.isRationalRep_localRep J) _ (hres i hi) _ T
  have hdd : ∀ y, P.localMap J P.differential (P.localMap J P.differential y) = 0 := fun y => by
    rw [← Module.End.mul_apply, ← LocalizedCech.localEnd_mul,
      show P.differential * P.differential = 0 from LinearMap.ext P.differential_differential,
      map_zero, LinearMap.zero_apply]
  have hdR : ∀ i ∈ J, ∀ y, P.localMap J P.differential (P.restriction (J.erase i) J y) =
      P.restriction (J.erase i) J (P.localMap (J.erase i) P.differential y) := fun i _ y =>
    localHom_restriction (J.erase_subset i) P.differential y
  have hcard : ∀ i ∈ J, (-1 : ℂ) ^ J.card = -(-1 : ℂ) ^ (J.erase i).card := fun i hi => by
    rw [← Finset.card_erase_add_one hi, pow_succ, mul_neg_one]
  have e1 : P.localMap J P.differential (P.hyperDifferential x J T) =
      ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
          P.restriction (J.erase i) J (P.localMap (J.erase i) P.differential (x (J.erase i) T)) +
        (-1 : ℂ) ^ J.card •
          P.localMap J P.differential (ceMap (P.isRationalRep_localRep J) (x J) T) := by
    rw [hyperDifferential_apply, map_add, map_add, LinearMap.map_smul_of_tower, hdd, smul_zero,
      zero_add, map_sum, LinearMap.map_smul_of_tower]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [LinearMap.map_smul_of_tower, hdR i hi]
  have e2 : ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
        P.restriction (J.erase i) J (P.hyperDifferential x (J.erase i) T) =
      -((-1 : ℂ) ^ (J.card + T.card) • ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
          P.restriction (J.erase i) J (P.localMap (J.erase i) P.differential (x (J.erase i) T))) +
        -((-1 : ℂ) ^ J.card • ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
          P.restriction (J.erase i) J
            (ceMap (P.isRationalRep_localRep (J.erase i)) (x (J.erase i)) T)) := by
    simp only [hyperDifferential_apply, map_add, map_smul, smul_add, Finset.sum_add_distrib]
    rw [sum_restriction_restriction J fun K => x K T, add_zero, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
      (Finset.sum_congr rfl fun i hi => ?_)
    · rw [pow_add _ J.card, hcard i hi, pow_add, neg_mul, neg_smul, neg_neg, smul_comm]
    · rw [hcard i hi, neg_smul, neg_neg, smul_comm]
  have e3 : ceMap (P.isRationalRep_localRep J) (P.hyperDifferential x J) T =
      -((-1 : ℂ) ^ J.card • (-1 : ℂ) ^ T.card •
          P.localMap J P.differential (ceMap (P.isRationalRep_localRep J) (x J) T)) +
        ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card •
          P.restriction (J.erase i) J
            (ceMap (P.isRationalRep_localRep (J.erase i)) (x (J.erase i)) T) := by
    rw [hyperDifferential_eq P x J, map_add, map_add, map_smul, map_smul, ceMap_ceMap, smul_zero,
      add_zero, map_sum, Pi.add_apply, Pi.smul_apply, hceA, smul_neg, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [map_smul, Pi.smul_apply, hceR i hi]
  rw [hyperDifferential_apply P (P.hyperDifferential x), e1, e2, e3, Pi.zero_apply, Pi.zero_apply,
    pow_add]
  simp only [smul_add, smul_neg, smul_smul]
  rw [show (-1 : ℂ) ^ J.card * ((-1 : ℂ) ^ J.card * (-1 : ℂ) ^ T.card) =
    (-1 : ℂ) ^ J.card * (-1 : ℂ) ^ T.card * (-1 : ℂ) ^ J.card by ring]
  abel

variable (P) in
/-- On the empty set of charts the total differential sees only that component. -/
theorem hyperDifferential_empty {x : P.Cochain} (hx : ∀ T, x ∅ T = 0) (T : Finset (Root n 1)) :
    P.hyperDifferential x ∅ T = 0 := by
  rw [hyperDifferential_apply, show x ∅ = 0 from funext hx, Pi.zero_apply, map_zero, map_zero,
    Pi.zero_apply, smul_zero, smul_zero, Finset.sum_empty, add_zero, add_zero]

/-- The sign of the parity after one step. -/
theorem neg_one_pow_val_add_one (ε : ZMod 2) : (-1 : ℂ) ^ (ε + 1).val = -(-1 : ℂ) ^ ε.val := by
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by revert ε; decide
  · simp [ZMod.val_one]
  · simp [show ((1 : ZMod 2) + 1) = 0 from rfl, ZMod.val_one]

variable (P) in
/-- The action of `T × T_sc` on cochains, each step of the Čech degree counting as `t`. -/
def cochainTorus : StrongGroup Unit n 1 →* Module.End ℂ P.Cochain where
  toFun s := LinearMap.pi fun J => LinearMap.pi fun T =>
    ((s.2.2.2⁻¹ ^ J.card * monomialWeight Unit T s : ℂˣ) : ℂ) •
      (P.localRep J (strongIncl Unit n 1 s) ∘ₗ LinearMap.proj T ∘ₗ LinearMap.proj J)
  map_one' := by
    refine LinearMap.ext fun x => funext fun J => funext fun T => ?_
    simp
  map_mul' s s' := by
    refine LinearMap.ext fun x => funext fun J => funext fun T => ?_
    simp only [Module.End.mul_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, map_smul, map_mul, smul_smul, Prod.snd_mul, mul_inv, mul_pow,
      Units.val_mul]
    congr 1
    ring

/-- A component of the action of the torus. -/
theorem cochainTorus_apply (s : StrongGroup Unit n 1) (x : P.Cochain) (J : Finset (ChartIndex n))
    (T : Finset (Root n 1)) :
    P.cochainTorus s x J T = ((s.2.2.2⁻¹ ^ J.card : ℂˣ) : ℂ) • (monomialWeight Unit T s : ℂ) •
      P.localRep J (strongIncl Unit n 1 s) (x J T) := by
  simp [cochainTorus, mul_smul]

variable (P) in
/-- The parity of cochains, with the parities of the Čech degree and of the forms. -/
def cochainParity : Module.End ℂ P.Cochain :=
  LinearMap.pi fun J => LinearMap.pi fun T => (-1 : ℂ) ^ (J.card + T.card) •
    ((P.localMap J P.sign).restrictScalars ℂ ∘ₗ LinearMap.proj T ∘ₗ LinearMap.proj J)

/-- A component of the parity. -/
theorem cochainParity_apply (x : P.Cochain) (J : Finset (ChartIndex n)) (T : Finset (Root n 1)) :
    P.cochainParity x J T = (-1 : ℂ) ^ (J.card + T.card) • P.localMap J P.sign (x J T) := by
  simp [cochainParity]

variable (P) in
/-- **The total differential has the weight of `t`.** -/
theorem hyperDifferential_cochainTorus (s : StrongGroup Unit n 1) (x : P.Cochain) :
    P.hyperDifferential (P.cochainTorus s x) =
      (s.2.2.2 : ℂ) • P.cochainTorus s (P.hyperDifferential x) := by
  set μ : ℂ := (s.2.2.2 : ℂ) with hμdef
  funext J T
  have hμ : μ ≠ 0 := Units.ne_zero _
  have hd : ∀ y, P.localMap J P.differential (P.localRep J (strongIncl Unit n 1 s) y) =
      μ • P.localRep J (strongIncl Unit n 1 s) (P.localMap J P.differential y) :=
    localHom_localRep P.differential (P.differential_rep _)
  have hfun : P.cochainTorus s x J = ((s.2.2.2⁻¹ ^ J.card : ℂˣ) : ℂ) •
      fun U => (monomialWeight Unit U s : ℂ) • P.localRep J (strongIncl Unit n 1 s) (x J U) :=
    funext fun U => cochainTorus_apply s x J U
  have h1 : P.localMap J P.differential (P.cochainTorus s x J T) =
      μ • ((s.2.2.2⁻¹ ^ J.card : ℂˣ) : ℂ) • (monomialWeight Unit T s : ℂ) •
        P.localRep J (strongIncl Unit n 1 s) (P.localMap J P.differential (x J T)) := by
    rw [cochainTorus_apply, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hd,
      smul_comm _ μ, smul_comm _ μ]
  have h2 : ∀ i ∈ J, P.restriction (J.erase i) J (P.cochainTorus s x (J.erase i) T) =
      μ • ((s.2.2.2⁻¹ ^ J.card : ℂˣ) : ℂ) • (monomialWeight Unit T s : ℂ) •
        P.localRep J (strongIncl Unit n 1 s)
          (P.restriction (J.erase i) J (x (J.erase i) T)) := fun i hi => by
    rw [cochainTorus_apply, map_smul, map_smul, restriction_localRep (J.erase_subset i),
      smul_smul μ, ← Finset.card_erase_add_one hi]
    congr 1
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, pow_succ,
      ← hμdef]
    field_simp
  have h3 : ceMap (P.isRationalRep_localRep J) (P.cochainTorus s x J) T =
      μ • ((s.2.2.2⁻¹ ^ J.card : ℂˣ) : ℂ) • (monomialWeight Unit T s : ℂ) •
        P.localRep J (strongIncl Unit n 1 s) (ceMap (P.isRationalRep_localRep J) (x J) T) := by
    rw [hfun, map_smul, Pi.smul_apply, ceMap_torus, smul_comm _ μ]
  rw [Pi.smul_apply, Pi.smul_apply, cochainTorus_apply, hyperDifferential_apply,
    hyperDifferential_apply, h1, h3, Finset.sum_congr rfl fun i hi => by rw [h2 i hi]]
  simp only [map_add, map_sum, map_smul, smul_add, Finset.smul_sum, smul_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)) ?_ <;>
    congr 1 <;> ring

variable (P) in
/-- **The total differential is odd.** -/
theorem hyperDifferential_cochainParity (x : P.Cochain) :
    P.hyperDifferential (P.cochainParity x) = -P.cochainParity (P.hyperDifferential x) := by
  funext J T
  have hsd : ∀ y, P.localMap J P.differential (P.localMap J P.sign y) =
      -P.localMap J P.sign (P.localMap J P.differential y) := fun y => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← LocalizedCech.localEnd_mul,
      ← LocalizedCech.localEnd_mul,
      show P.sign * P.differential = -(P.differential * P.sign) from
        LinearMap.ext P.sign_differential, map_neg, LinearMap.neg_apply, neg_neg]
  have hfun : P.cochainParity x J = (-1 : ℂ) ^ J.card •
      fun U => (-1 : ℂ) ^ U.card • (P.localMap J P.sign).restrictScalars ℂ (x J U) :=
    funext fun U => by
      rw [cochainParity_apply, Pi.smul_apply, smul_smul, pow_add, LinearMap.coe_restrictScalars]
  have h1 : P.localMap J P.differential (P.cochainParity x J T) =
      -((-1 : ℂ) ^ (J.card + T.card) • P.localMap J P.sign
        (P.localMap J P.differential (x J T))) := by
    rw [cochainParity_apply, LinearMap.map_smul_of_tower, hsd, smul_neg]
  have h2 : ∀ i ∈ J, P.restriction (J.erase i) J (P.cochainParity x (J.erase i) T) =
      -((-1 : ℂ) ^ (J.card + T.card) • P.localMap J P.sign
        (P.restriction (J.erase i) J (x (J.erase i) T))) := fun i hi => by
    rw [cochainParity_apply, map_smul, ← Finset.card_erase_add_one hi, ← neg_smul]
    refine (congrArg _ (localHom_restriction (J.erase_subset i) P.sign _).symm).trans ?_
    congr 1
    ring
  have h3 : ceMap (P.isRationalRep_localRep J) (P.cochainParity x J) T =
      -((-1 : ℂ) ^ (J.card + T.card) • P.localMap J P.sign
        (ceMap (P.isRationalRep_localRep J) (x J) T)) := by
    rw [hfun, map_smul, Pi.smul_apply, ceMap_signed (P.isRationalRep_localRep J)
      (P.isRationalRep_localRep J) _ (fun a r y => (localHom_localRep P.sign (c := 1)
        (fun m => by rw [one_smul, P.sign_rep]) y).trans (one_smul _ _)), smul_neg, smul_smul,
      pow_add, LinearMap.coe_restrictScalars]
  rw [Pi.neg_apply, Pi.neg_apply, cochainParity_apply, hyperDifferential_apply,
    hyperDifferential_apply, h1, h3, Finset.sum_congr rfl fun i hi => by rw [h2 i hi]]
  simp only [map_add, map_sum, LinearMap.map_smul_of_tower, smul_add, Finset.smul_sum, smul_neg,
    Finset.sum_neg_distrib, neg_add, smul_smul, mul_comm]

/-- The homogeneous cochains are eigenvectors of the torus and of the parity. -/
theorem mem_gradedCochains_iff {q t : ℤ} {ε : ZMod 2} {x : P.Cochain} :
    x ∈ P.gradedCochains q t ε ↔ P.coverProjection x = x ∧
      P.cochainParity x = (-1 : ℂ) ^ (ε.val + 1) • x ∧
      ∀ s, P.cochainTorus s x =
        ((s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ (-1 - t)) • x := by
  have hsq : ∀ k : ℕ, (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := fun k => by rw [← mul_pow]; simp
  have hzpow : ∀ (s : StrongGroup Unit n 1) (k : ℕ),
      ((s.2.2.2⁻¹ ^ k : ℂˣ) : ℂ) * (s.2.2.2 : ℂ) ^ ((k : ℤ) - 1 - t) =
        (s.2.2.2 : ℂ) ^ (-1 - t) := fun s k => by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow, ← zpow_natCast, ← zpow_neg,
      ← zpow_add₀ (Units.ne_zero _)]
    congr 1
    ring
  constructor
  · refine fun hx => ⟨?_, ?_, fun s => ?_⟩ <;> funext J T
    · by_cases hJ : J = ∅
      · subst hJ
        simp [coverProjection, (hx ∅ T).1 rfl]
      · simp [coverProjection, hJ]
    · rw [cochainParity_apply, (hx J T).2.1, smul_smul, Pi.smul_apply, Pi.smul_apply]
      congr 1
      calc (-1 : ℂ) ^ (J.card + T.card) * (-1 : ℂ) ^ (ε.val + J.card + 1 + T.card)
          = (-1 : ℂ) ^ (ε.val + 1) *
              ((-1 : ℂ) ^ (J.card + T.card) * (-1 : ℂ) ^ (J.card + T.card)) := by ring
        _ = _ := by rw [hsq, mul_one]
    · rw [cochainTorus_apply, (hx J T).2.2 s, smul_smul, Pi.smul_apply, Pi.smul_apply,
        mul_left_comm, hzpow]
  · rintro ⟨h0, h1, h2⟩ J T
    refine ⟨fun hJ => ?_, ?_, fun s => ?_⟩
    · rw [← congrFun (congrFun h0 J) T]
      simp [coverProjection, hJ]
    · have h := congrArg ((-1 : ℂ) ^ (J.card + T.card) • ·) (congrFun (congrFun h1 J) T)
      simp only [cochainParity_apply, Pi.smul_apply, smul_smul, hsq, one_smul] at h
      rw [h]
      congr 1
      ring
    · have h := congrFun (congrFun (h2 s) J) T
      rw [cochainTorus_apply, ← hzpow s J.card, mul_left_comm, Pi.smul_apply, Pi.smul_apply,
        mul_smul] at h
      exact (Units.isUnit _).smul_left_cancel.1 h

variable (P) in
/-- The total differential raises the degree by `t` and changes the parity. -/
theorem coverProjection_hyperDifferential_mem_gradedCochains {q t : ℤ} {ε : ZMod 2}
    {x : P.Cochain} (hx : x ∈ P.gradedCochains q t ε) :
    (P.coverProjection * P.hyperDifferential) x ∈ P.gradedCochains q (t + 1) (ε + 1) := by
  obtain ⟨-, h1, h2⟩ := mem_gradedCochains_iff.1 hx
  refine mem_gradedCochains_iff.2 ⟨?_, ?_, fun s => ?_⟩
  · funext J T
    by_cases hJ : J = ∅ <;> simp [coverProjection, hJ]
  · have h : P.cochainParity (P.hyperDifferential x) =
        (-1 : ℂ) ^ ((ε + 1).val + 1) • P.hyperDifferential x := by
      rw [← neg_neg (P.cochainParity _), ← hyperDifferential_cochainParity, h1, map_smul,
        ← neg_smul, pow_succ, pow_succ, neg_one_pow_val_add_one]
      ring_nf
    funext J T
    by_cases hJ : J = ∅
    · simp [coverProjection, cochainParity_apply, hJ]
    · have := congrFun (congrFun h J) T
      rw [cochainParity_apply] at this ⊢
      simpa [coverProjection, hJ] using this
  · have hμ : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
    have h : P.cochainTorus s (P.hyperDifferential x) =
        ((s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ (-1 - (t + 1))) • P.hyperDifferential x := by
      refine (Units.isUnit s.2.2.2).smul_left_cancel.1 ?_
      rw [← hyperDifferential_cochainTorus, h2 s, map_smul, smul_smul,
        show (-1 : ℤ) - t = -1 - (t + 1) + 1 by ring, zpow_add₀ hμ, zpow_one]
      congr 1
      ring
    funext J T
    by_cases hJ : J = ∅
    · simp [coverProjection, cochainTorus_apply, hJ]
    · have := congrFun (congrFun h J) T
      rw [cochainTorus_apply] at this ⊢
      simpa [coverProjection, hJ] using this

variable (P) in
/-- **Boundaries are cycles.** -/
theorem hyperBoundaries_le_hyperCycles (q t : ℤ) (ε : ZMod 2) :
    P.hyperBoundaries q t ε ≤ P.hyperCycles q t ε := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · have h := P.coverProjection_hyperDifferential_mem_gradedCochains hx
    rwa [sub_add_cancel, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero] at h
  · show (P.coverProjection * P.hyperDifferential)
      ((P.coverProjection * P.hyperDifferential) x) = 0
    have hfix : P.coverProjection (P.hyperDifferential x) = P.hyperDifferential x := by
      funext J T
      by_cases hJ : J = ∅
      · subst hJ
        simp [coverProjection, P.hyperDifferential_empty (fun T => (hx ∅ T).1 rfl) T]
      · simp [coverProjection, hJ]
    rw [Module.End.mul_apply, Module.End.mul_apply, hfix, hyperDifferential_hyperDifferential,
      map_zero]

end PeriodicComplex

end OblomkovRozansky
