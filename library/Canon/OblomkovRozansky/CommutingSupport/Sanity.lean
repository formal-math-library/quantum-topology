import Canon.Lemmas.OblomkovRozansky.CommutatorKoszul
import Canon.OblomkovRozansky.CommutingSupport
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Tests of the support condition on the commuting locus

For two strands the Koszul complex of the commutator, that is the structure sheaf of the commuting
locus, satisfies it and has homology there, and the structure sheaf of all triples fails it; the
structure sheaf for one strand, acyclic complexes and modules living only off the stable locus
satisfy it.  The commutator need not kill the homology, and the odd part of the homology counts.
For any number of strands the condition says that near each stable triple every class of the
homology, which need not be finitely generated, is killed by powers of the commutator.
-/

noncomputable section

namespace OblomkovRozansky.CommutingSupportSanity

open Matrix MatrixFactorization FreeTriple CommutatorKoszul

variable {n : ℕ}

/-- The structure sheaf, in even parity. -/
def structureSheaf (n : ℕ) : PeriodicComplex n where
  carrier := functions n
  rep := functionRep n
  rational := isRationalRep_functionRep
  rep_smul h f m := functionRep_mul h f m
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

/-- Killing each cycle by powers of the entries of the commutator gives the condition. -/
theorem supported_of_powers (C : PeriodicComplex n)
    (h : ∀ (i j : Fin n) (f : functions n),
      (∀ p, (f : FreeTriple n → ℂ) p = (p.X * p.Y - p.Y * p.X) i j) →
        ∀ m, C.differential m = 0 →
          ∃ (N : ℕ) (y : C.carrier), C.differential y = f ^ N • m) :
    C.IsSupportedOnCommutingLocus := by
  intro p _ hp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (sub_ne_zero.2 hp)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  refine stalk_eq_zero C p fun m hm => ?_
  obtain ⟨N, y, hy⟩ := h i j (commutator i j) (fun _ => rfl) m hm
  exact ⟨_, by rw [map_pow]; exact pow_ne_zero _ hj, y, hy⟩

/-- A function that vanishes wherever an ideal does lies in its radical. -/
theorem mem_radical_of_forall (I : Ideal (functions n)) (f : functions n)
    (h : ∀ p, (∀ a ∈ I, evalAt p a = 0) → evalAt p f = 0) : f ∈ I.radical := by
  obtain ⟨hfg, -, hsurj⟩ := isCoordinateRing_functions (n := n)
  have : Algebra.FiniteType ℂ (functions n) := (Subalgebra.fg_iff_finiteType _).1 hfg
  have : IsJacobsonRing (functions n) := isJacobsonRing_of_finiteType (A := ℂ)
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.2 fun {M} hM => ?_
  have := hM.2
  let _ := Ideal.Quotient.field M
  have : Module.Finite ℂ (functions n ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (functions n ⧸ M))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  obtain ⟨p, hp⟩ := hsurj (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M))
  have key (a : functions n) : evalAt p a = 0 ↔ a ∈ M := by
    rw [show evalAt p a = e.symm (Ideal.Quotient.mk M a) from DFunLike.congr_fun hp a,
      map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  exact (key f).1 (h p fun a ha => (key a).2 (hM.1 ha))

/-- **The support, by powers of the commutator.** A complex satisfies the condition exactly if near
every stable triple some power of each entry of `[X, Y]` makes a boundary of each cycle. -/
theorem supported_iff_powers (C : PeriodicComplex n) : C.IsSupportedOnCommutingLocus ↔
    ∀ p ∈ stableLocus n, ∀ (i j : Fin n) (f : functions n),
      (∀ q, (f : FreeTriple n → ℂ) q = (q.X * q.Y - q.Y * q.X) i j) →
        ∀ m, C.differential m = 0 → ∃ (N : ℕ) (u : functions n) (y : C.carrier),
          (u : FreeTriple n → ℂ) p ≠ 0 ∧ C.differential y = (u * f ^ N) • m := by
  constructor
  · intro h p hp i j f hf m hm
    obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 hp
    let I : Ideal (functions n) :=
      { carrier := {a | ∃ y, C.differential y = a • m}
        add_mem' := fun ⟨y, hy⟩ ⟨z, hz⟩ => ⟨y + z, by rw [map_add, hy, hz, add_smul]⟩
        zero_mem' := ⟨0, by rw [map_zero, zero_smul]⟩
        smul_mem' := fun c a ⟨y, hy⟩ => ⟨c • y, by rw [map_smul, hy, smul_smul]; rfl⟩ }
    obtain ⟨N, y, hy⟩ := mem_radical_of_forall I (chartFunction w * f) fun q hq => by
      rw [map_mul]
      by_contra hne
      have hne' := mul_ne_zero_iff.1 hne
      have hx := h q ((mem_stableLocus_iff_exists_chart q).2 ⟨w, hne'.1⟩)
        (fun e => hne'.2 ((hf q).trans (by rw [e, sub_self]; rfl)))
        (LocalizedModule.mk (Submodule.Quotient.mk ⟨m, hm⟩) 1)
      rw [← LocalizedModule.zero_mk (1 : nonvanishing q), LocalizedModule.mk_eq] at hx
      obtain ⟨u, hu⟩ := hx
      rw [one_smul, smul_zero, smul_zero, Submonoid.smul_def, ← Submodule.Quotient.mk_smul] at hu
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hu
      exact IsUnit.ne_zero u.2 (hq _ ⟨y, hy⟩)
    exact ⟨N, chartFunction w ^ N, y, by
      show evalAt p (chartFunction w ^ N) ≠ 0
      rw [map_pow]; exact pow_ne_zero _ hw, by rw [hy, mul_pow]⟩
  · intro h p hp hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (sub_ne_zero.2 hne)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
    refine stalk_eq_zero C p fun m hm => ?_
    obtain ⟨N, u, y, hu, hy⟩ := h p hp i j (commutator i j) (fun _ => rfl) m hm
    exact ⟨_, by rw [map_mul, map_pow]; exact mul_ne_zero hu (pow_ne_zero _ hj), y, hy⟩

theorem structureSheaf_one_supported : (structureSheaf 1).IsSupportedOnCommutingLocus :=
  fun p _ hp => absurd (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, mul_comm]) hp

theorem structureSheaf_two_not_supported : ¬(structureSheaf 2).IsSupportedOnCommutingLocus := by
  intro h
  obtain ⟨x, hx⟩ := stalk_ne_zero (structureSheaf 2) noncommuting (1 : functions 2) rfl
    fun u hu y hy => hu (by
      have e : (0 : functions 2) = u * 1 := hy
      rw [← mul_one u, ← e, map_zero])
  exact hx (h noncommuting noncommuting_stable noncommuting_ne x)

/-! ### A module off the stable locus -/

/-- The triple with the same matrices and the zero vector. -/
def dropVector (p : FreeTriple n) : FreeTriple n :=
  ⟨p.X, p.Y, 0, fun _ _ h => p.upper h, fun _ _ h => p.strictlyUpper h⟩

theorem dropVector_smul (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    dropVector (h • p) = h • dropVector p := by
  refine FreeTriple.ext rfl rfl ?_
  rw [v_smul]
  simp [dropVector]

theorem comp_dropVector_mem {f : FreeTriple n → ℂ} (hf : f ∈ functions n) :
    (fun p => f (dropVector p)) ∈ functions n := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨a, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    · exact (entry a i j).2
    · exact Subalgebra.algebraMap_mem _ (0 : ℂ)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- Restriction to the triples with zero vector. -/
def restrictZero (n : ℕ) : functions n →ₐ[ℂ] functions n where
  toFun f := ⟨fun p => (f : FreeTriple n → ℂ) (dropVector p), comp_dropVector_mem f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The functions, multiplied by their values at zero vector. -/
structure OnZeroVector (n : ℕ) where
  /-- The underlying function. -/
  val : functions n

/-- The underlying function, as a bijection. -/
def OnZeroVector.equiv (n : ℕ) : OnZeroVector n ≃ functions n where
  toFun a := a.val
  invFun a := ⟨a⟩

instance : AddCommGroup (OnZeroVector n) :=
  (OnZeroVector.equiv n).addCommGroup

instance : Module ℂ (OnZeroVector n) :=
  (OnZeroVector.equiv n).module ℂ

instance : Module (functions n) (OnZeroVector n) where
  smul f a := ⟨restrictZero n f * a.val⟩
  one_smul a := (OnZeroVector.equiv n).injective (by
    show restrictZero n 1 * a.val = a.val
    rw [map_one, one_mul])
  mul_smul f g a := (OnZeroVector.equiv n).injective (by
    show restrictZero n (f * g) * a.val = restrictZero n f * (restrictZero n g * a.val)
    rw [map_mul, mul_assoc])
  smul_zero f := (OnZeroVector.equiv n).injective (mul_zero (restrictZero n f))
  smul_add f a b := (OnZeroVector.equiv n).injective (mul_add (restrictZero n f) a.val b.val)
  add_smul f g a := (OnZeroVector.equiv n).injective (by
    show restrictZero n (f + g) * a.val = restrictZero n f * a.val + restrictZero n g * a.val
    rw [map_add, add_mul])
  zero_smul a := (OnZeroVector.equiv n).injective (by
    show restrictZero n 0 * a.val = 0
    rw [map_zero, zero_mul])

instance : IsScalarTower ℂ (functions n) (OnZeroVector n) :=
  ⟨fun c f a => (OnZeroVector.equiv n).injective (by
    show restrictZero n (c • f) * a.val = c • (restrictZero n f * a.val)
    rw [map_smul, smul_mul_assoc])⟩

/-- The structure sheaf of the triples with zero vector, extended by the functions of `v`. -/
def zeroVectorSheaf (n : ℕ) : PeriodicComplex n where
  carrier := OnZeroVector n
  rep :=
    { toFun := fun h =>
        { toFun := fun a => ⟨functionRep n h a.val⟩
          map_add' := fun a b => (OnZeroVector.equiv n).injective
            ((functionRep n h).map_add a.val b.val)
          map_smul' := fun c a => (OnZeroVector.equiv n).injective
            ((functionRep n h).map_smul c a.val) }
      map_one' := LinearMap.ext fun a => (OnZeroVector.equiv n).injective
        (LinearMap.congr_fun (map_one (functionRep n)) a.val)
      map_mul' := fun g h => LinearMap.ext fun a => (OnZeroVector.equiv n).injective
        (LinearMap.congr_fun (map_mul (functionRep n) g h) a.val) }
  rational a := linearMap_comp_mem_regularMaps
    ({ toFun := fun x => ⟨x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      functions n →ₗ[ℂ] OnZeroVector n) (isRationalRep_functionRep a.val)
  rep_smul h f a := (OnZeroVector.equiv n).injective (by
    show functionRep n h (restrictZero n f * a.val) =
      restrictZero n (functionRep n h f) * functionRep n h a.val
    rw [functionRep_mul]
    congr 1
    refine Subtype.ext (funext fun p => ?_)
    show (f : FreeTriple n → ℂ) (dropVector (h⁻¹ • p)) =
      (f : FreeTriple n → ℂ) (h⁻¹ • dropVector p)
    rw [dropVector_smul])
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]

theorem zeroVectorSheaf_supported : (zeroVectorSheaf 2).IsSupportedOnCommutingLocus := by
  intro p hp _
  obtain ⟨i, hi⟩ : ∃ i, p.v i ≠ 0 := Function.ne_iff.1 fun h0 => by
    obtain ⟨g, -, hg⟩ := (mem_stableLocus_iff_adjoin p).1 hp 1
    rw [h0, show (fun _ : Fin 2 => (0 : ℂ)) = 0 from rfl, mulVec_zero] at hg
    exact one_ne_zero (congrFun hg 0).symm
  refine stalk_eq_zero _ p fun (m : OnZeroVector 2) _ => ⟨vecEntry i, hi, 0, ?_⟩
  exact (OnZeroVector.equiv 2).injective
    (show (0 : functions 2) = restrictZero 2 (vecEntry i) * m.val by
      rw [show restrictZero 2 (vecEntry i) = 0 from rfl, zero_mul])

/-- It does not vanish at the unstable triple with the same noncommuting matrices. -/
theorem zeroVectorSheaf_stalk_ne_zero :
    ∃ x : LocalizedModule (nonvanishing (dropVector noncommuting)) (zeroVectorSheaf 2).Homology,
      x ≠ 0 :=
  stalk_ne_zero _ _ (⟨1⟩ : OnZeroVector 2) rfl fun u hu y hy => hu (by
    have e : (0 : functions 2) = restrictZero 2 u * 1 := congrArg OnZeroVector.val hy
    rw [mul_one] at e
    exact congrArg (evalAt noncommuting) e.symm)

/-! ### Complexes of two copies of the functions -/

/-- The character `μ⁻¹`. -/
def inverseMu (n : ℕ) : EquivGroup Unit n 1 →* ℂ where
  toFun h := (h.2.2.2 : ℂ)⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_comm]

/-- The identity of the structure sheaf as a complex, the odd copy in degree `t`. -/
def acyclicSheaf (n : ℕ) : PeriodicComplex n :=
  koszul 1 (inverseMu n) (Algebra.subset_adjoin (Or.inr (by simp [inverseMu]))) fun h => by
    rw [show functionRep n h (1 : functions n) = 1 from rfl,
      show (h.2.2.2 : ℂ) * inverseMu n h = 1 from mul_inv_cancel₀ (Units.ne_zero _), one_smul]

theorem acyclicSheaf_supported : (acyclicSheaf 2).IsSupportedOnCommutingLocus := fun p _ _ =>
  stalk_eq_zero _ p fun (m : Cone 2) hm => by
    refine ⟨1, by simp, (⟨m.odd, 0⟩ : Cone 2), ?_⟩
    refine Eq.trans ?_ (one_smul _ m).symm
    show (⟨0, 1 * m.odd⟩ : Cone 2) = m
    exact (Cone.equiv 2).injective (Prod.ext
      (show (0 : functions 2) = m.even from
        (congrArg Cone.odd hm).symm.trans (one_mul m.even)) (one_mul m.odd))

/-- The Koszul complex of the commutator: a resolution of the structure sheaf of the commuting
locus. -/
def commutingSheaf : PeriodicComplex 2 :=
  koszul (commutator 0 1) commutatorWeight commutatorWeight_mem fun h => by
    refine Subtype.ext (funext fun p => ?_)
    show ((h.2.2.2 : ℂ) * commutatorWeight h) * evalAt (h⁻¹ • p) (commutator 0 1) = _
    have e := commutator_smul h (h⁻¹ • p)
    rw [smul_inv_smul] at e
    show _ = evalAt p (commutator 0 1)
    rw [e]
    show _ * ((h.2.2.2 : ℂ) * _ * _) * _ = _
    ring

theorem commutingSheaf_supported : commutingSheaf.IsSupportedOnCommutingLocus := fun p _ hp =>
  stalk_eq_zero _ p fun (m : Cone 2) hm => by
    refine ⟨commutator 0 1, commutator_ne_zero hp, (⟨m.odd, 0⟩ : Cone 2), ?_⟩
    exact (Cone.equiv 2).injective (Prod.ext
      (show (0 : functions 2) = commutator 0 1 * m.even from (congrArg Cone.odd hm).symm) rfl)

/-- Its homology is not zero at a stable triple with commuting matrices. -/
theorem commutingSheaf_stalk_ne_zero : ∃ p ∈ stableLocus 2, p.X * p.Y = p.Y * p.X ∧
    ∃ x : LocalizedModule (nonvanishing p) commutingSheaf.Homology, x ≠ 0 := by
  refine ⟨origin, origin_stable, by simp [origin], stalk_ne_zero commutingSheaf origin
    (⟨0, 1⟩ : Cone 2) ((Cone.equiv 2).injective (Prod.ext rfl (mul_zero _))) fun u hu y hy => hu ?_⟩
  have e : commutator 0 1 * (y : Cone 2).even = u * 1 := congrArg Cone.odd hy
  rw [← mul_one u, ← e, map_mul, show evalAt origin (commutator 0 1) = 0 from
    show (origin.X * origin.Y - origin.Y * origin.X) 0 1 = 0 by simp [origin], zero_mul]

/-- **The support is meant as a set**: the homology need not be killed by the entries of the
commutator. -/
theorem exists_supported_smul_ne_zero : ∃ C : PeriodicComplex 2, C.IsSupportedOnCommutingLocus ∧
    ∃ p ∈ stableLocus 2, ∃ (f : functions 2) (m : C.Homology),
      (∀ q : FreeTriple 2, (f : FreeTriple 2 → ℂ) q = (q.X * q.Y - q.Y * q.X) 0 1) ∧
        LocalizedModule.mk (f • m) (1 : nonvanishing p) ≠ 0 :=
  exists_thick

/-- **Both parities count**: a complex in odd parity can fail the condition. -/
theorem exists_odd_not_supported : ∃ C : PeriodicComplex 2, (∀ m, C.sign m = -m) ∧
    ¬ C.IsSupportedOnCommutingLocus := by
  obtain ⟨C, h, p, hp, hne, x, hx⟩ := exists_odd
  exact ⟨C, h, fun h' => hx (h' p hp hne x)⟩

/-- The condition depends only on the class of the complex in the derived category. -/
theorem supported_iff_of_quasiIso {C D : PeriodicComplex n} (f : C ⟶ D)
    (hf : stableQuasiIsos n f) :
    C.IsSupportedOnCommutingLocus ↔ D.IsSupportedOnCommutingLocus := by
  constructor <;> intro h p hp hne x
  · obtain ⟨y, rfl⟩ := (hf p hp).2 x
    rw [h p hp hne y, map_zero]
  · exact (hf p hp).1 ((h p hp hne _).trans (map_zero _).symm)

end OblomkovRozansky.CommutingSupportSanity

end
