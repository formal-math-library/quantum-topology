import Canon.OblomkovRozansky.FreeHilbertComplex
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests of the periodic derived category of the free flag Hilbert scheme
-/

namespace OblomkovRozansky.FreeHilbertComplexSanity

open CategoryTheory MatrixFactorization FreeTriple

variable {n : ℕ}

/-- The triple of zero matrices and the zero vector, fixed by the group. -/
def origin (n : ℕ) : FreeTriple n :=
  ⟨0, 0, 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem smul_origin (h : EquivGroup Unit n 1) : h • origin n = origin n := by
  refine FreeTriple.ext ?_ ?_ ?_
  · show pairFactor h 0 • conj (matrixPart h) (origin n).pair 0 = _
    simp [origin, conj, pair]
  · show pairFactor h 1 • conj (matrixPart h) (origin n).pair 1 = _
    simp [origin, conj, pair]
  · show (h.2.2.1 : ℂ) • _ = _
    simp [origin]

/-- A one-dimensional space, on which the functions act by their values at the origin. -/
@[ext]
structure Point₀ (n : ℕ) where
  /-- The even component. -/
  even : ℂ
  /-- The odd component. -/
  odd : ℂ

/-- The components. -/
def Point₀.equiv (n : ℕ) : Point₀ n ≃ ℂ × ℂ where
  toFun a := (a.even, a.odd)
  invFun a := ⟨a.1, a.2⟩

noncomputable instance : AddCommGroup (Point₀ n) :=
  (Point₀.equiv n).addCommGroup

noncomputable instance : Module ℂ (Point₀ n) :=
  (Point₀.equiv n).module ℂ

noncomputable instance : Module (functions n) (Point₀ n) :=
  Module.compHom (Point₀ n) (evalAt (origin n) : functions n →+* ℂ)

theorem smul_def (f : functions n) (a : Point₀ n) : f • a = evalAt (origin n) f • a :=
  rfl

instance : IsScalarTower ℂ (functions n) (Point₀ n) :=
  ⟨fun c f a => by rw [smul_def, smul_def, map_smul, smul_assoc]⟩

@[simp] theorem even_smul (c : ℂ) (a : Point₀ n) : (c • a).even = c * a.even := rfl
@[simp] theorem odd_smul (c : ℂ) (a : Point₀ n) : (c • a).odd = c * a.odd := rfl
@[simp] theorem even_add (a b : Point₀ n) : (a + b).even = a.even + b.even := rfl
@[simp] theorem odd_add (a b : Point₀ n) : (a + b).odd = a.odd + b.odd := rfl
@[simp] theorem even_neg (a : Point₀ n) : (-a).even = -a.even := rfl
@[simp] theorem odd_neg (a : Point₀ n) : (-a).odd = -a.odd := rfl
@[simp] theorem even_zero : (0 : Point₀ n).even = 0 := rfl
@[simp] theorem odd_zero : (0 : Point₀ n).odd = 0 := rfl

/-- The action on the skyscraper: the odd part has degree `t`. -/
noncomputable def skyscraperRep (n : ℕ) :
    Representation ℂ (EquivGroup Unit n 1) (Point₀ n) where
  toFun h :=
    { toFun := fun a => ⟨a.even, (h.2.2.2 : ℂ)⁻¹ * a.odd⟩
      map_add' := fun a b => by ext <;> simp [mul_add]
      map_smul' := fun r a => by ext <;> simp [mul_left_comm] }
  map_one' := LinearMap.ext fun a => by ext <;> simp
  map_mul' g h := LinearMap.ext fun a => by ext <;> simp [mul_comm, mul_left_comm]

/-- The parity of the skyscraper. -/
noncomputable def skyscraperSign (n : ℕ) : Point₀ n →ₗ[functions n] Point₀ n where
  toFun a := ⟨a.even, -a.odd⟩
  map_add' a b := by ext <;> simp [add_comm]
  map_smul' f a := by rw [RingHom.id_apply, smul_def, smul_def]; ext <;> simp

/-- `c` times the map from the even part of the skyscraper to the odd part. -/
noncomputable def skyscraperMap (n : ℕ) (c : ℂ) : Point₀ n →ₗ[functions n] Point₀ n where
  toFun a := ⟨0, c * a.even⟩
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' f a := by rw [RingHom.id_apply, smul_def, smul_def]; ext <;> simp [mul_left_comm]

theorem skyscraperRep_rational (n : ℕ) : IsRationalRep unitFunctions (skyscraperRep n) := by
  intro a
  have hm : (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)⁻¹) ∈
      equivGroupRing unitFunctions n 1 := Algebra.subset_adjoin (Or.inr (by simp))
  convert add_mem
    (const_mem_regularMaps (R := equivGroupRing unitFunctions n 1) (⟨a.even, 0⟩ : Point₀ n))
    (smul_vec_mem_regularMaps hm (⟨0, a.odd⟩ : Point₀ n)) using 1
  funext h
  ext <;> simp [skyscraperRep]

/-- The skyscraper at the origin in both parities, the odd part of degree `t`, with differential
`c` times the map from the even part to the odd part. -/
noncomputable def skyscraper (n : ℕ) (c : ℂ) : PeriodicComplex n where
  carrier := Point₀ n
  rep := skyscraperRep n
  rational := skyscraperRep_rational n
  rep_smul h f a := by
    rw [smul_def f a, smul_def (functionRep n h f), evalAt_functionRep, smul_origin]
    exact (skyscraperRep n h).map_smul _ a
  sign := skyscraperSign n
  sign_sign a := by ext <;> simp [skyscraperSign]
  sign_rep h a := by ext <;> simp [skyscraperSign, skyscraperRep]
  differential := skyscraperMap n c
  differential_differential a := by ext <;> simp [skyscraperMap]
  sign_differential a := by ext <;> simp [skyscraperSign, skyscraperMap]
  differential_rep h a := by ext <;> simp [skyscraperRep, skyscraperMap]

/-- The structure sheaf, in even parity. -/
noncomputable def structureSheaf (n : ℕ) : PeriodicComplex n where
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

/-- The zero complex. -/
noncomputable def zero (n : ℕ) : PeriodicComplex n where
  carrier := PUnit
  rep := 1
  rational _ := by convert Submodule.zero_mem _
  rep_smul _ _ _ := rfl
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := rfl
  differential_rep _ _ := rfl

/-- The map to the zero complex. -/
noncomputable def toZero (P : PeriodicComplex n) : P ⟶ zero n where
  linear := 0
  map_rep _ _ := rfl
  map_sign _ := rfl
  map_differential _ := rfl

theorem nonzero_differential_exists : ∃ P : PeriodicComplex n, P.differential ≠ 0 :=
  ⟨skyscraper n 1, fun h => by
    have := congrArg Point₀.odd (LinearMap.congr_fun h (⟨1, 0⟩ : Point₀ n))
    exact one_ne_zero ((mul_one (1 : ℂ)).symm.trans this)⟩

/-- The weight `λ² μ` of the odd generator of a Koszul complex. -/
noncomputable def generatorWeight (n : ℕ) : EquivGroup Unit n 1 →* ℂ where
  toFun h := (h.2.2.1 : ℂ) ^ 2 * h.2.2.2
  map_one' := by simp
  map_mul' g h := by simp [mul_pow, mul_mul_mul_comm]

theorem generatorWeight_mem (n : ℕ) :
    (generatorWeight n : EquivGroup Unit n 1 → ℂ) ∈ equivGroupRing unitFunctions n 1 :=
  mul_mem (pow_mem (x := fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ))
    (Algebra.subset_adjoin (Or.inr (by simp))) 2) (Algebra.subset_adjoin (Or.inr (by simp)))

theorem functionRep_diagonal (h : EquivGroup Unit n 1) (i j : Fin n) :
    functionRep n h (entry 0 i i - entry 0 j j) =
      (h.2.2.1 : ℂ) ^ 2 • (entry 0 i i - entry 0 j j) := by
  have e (p : FreeTriple n) (i : Fin n) : (h⁻¹ • p).X i i = (h.2.2.1 : ℂ) ^ 2 * p.X i i := by
    show (pairFactor h⁻¹ 0 • conj (matrixPart h⁻¹) p.pair 0 : Matrix (Fin n) (Fin n) ℂ) i i = _
    rw [Matrix.smul_apply, conj_apply_self (blockTriangular_matrixPart _) p.blockTriangular_pair]
    simp [pairFactor, pair]
  refine Subtype.ext (funext fun p => ?_)
  show (h⁻¹ • p).X i i - (h⁻¹ • p).X j j = (h.2.2.1 : ℂ) ^ 2 * (p.X i i - p.X j j)
  rw [e, e, mul_sub]

/-- The Koszul complex of the difference of two eigenvalues of `X`. -/
noncomputable def koszul (i j : Fin n) : PeriodicComplex n where
  carrier := functions n × functions n
  rep :=
    { toFun := fun h => (functionRep n h).prodMap (generatorWeight n h • functionRep n h)
      map_one' := by ext <;> simp
      map_mul' := fun g h => by ext <;> simp [smul_smul, mul_comm] }
  rational a := by
    convert add_mem (linearMap_comp_mem_regularMaps (LinearMap.inl ℂ _ (functions n))
      (isRationalRep_functionRep a.1)) (linearMap_comp_mem_regularMaps
        (LinearMap.inr ℂ (functions n) _)
          (smul_mem_regularMaps (generatorWeight_mem n) (isRationalRep_functionRep a.2))) using 1
    funext h
    simp
  rep_smul h f a := Prod.ext (functionRep_mul h f a.1) (by
    show generatorWeight n h • functionRep n h (f * a.2) =
      functionRep n h f * (generatorWeight n h • functionRep n h a.2)
    rw [functionRep_mul, mul_smul_comm])
  sign := LinearMap.id.prodMap (-LinearMap.id)
  sign_sign a := by simp
  sign_rep h a := by simp
  differential := LinearMap.inl _ _ _ ∘ₗ
    LinearMap.mulLeft (functions n) (entry 0 i i - entry 0 j j) ∘ₗ LinearMap.snd _ _ _
  differential_differential a := by simp
  sign_differential a := Prod.ext
    ((neg_neg _).symm.trans (congrArg (- ·) (mul_neg (entry 0 i i - entry 0 j j) a.2).symm))
    (by simp)
  differential_rep h a := by
    refine Prod.ext ?_ (by simp)
    show (entry 0 i i - entry 0 j j) * generatorWeight n h • functionRep n h a.2 =
      (h.2.2.2 : ℂ) • functionRep n h ((entry 0 i i - entry 0 j j) * a.2)
    rw [functionRep_mul, functionRep_diagonal, smul_mul_assoc, smul_smul, mul_smul_comm]
    exact congrArg (· • _) (mul_comm _ _)

/-- The Koszul complex of the locus where two eigenvalues of `X` coincide, for two strands the
complex of a crossing. -/
theorem exists_koszul (i j : Fin n) :
    ∃ (P : PeriodicComplex n) (e : P.carrier ≃ₗ[functions n] functions n × functions n),
      (∀ f g, e (P.sign (e.symm (f, g))) = (f, -g)) ∧
        ∀ f g, e (P.differential (e.symm (f, g))) = ((entry 0 i i - entry 0 j j) * g, 0) :=
  ⟨koszul i j, LinearEquiv.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem differential_degree (P : PeriodicComplex n) (m : P.carrier) (hm : ∀ h, P.rep h m = m)
    (h : EquivGroup Unit n 1) :
    P.rep h (P.differential m) = (h.2.2.2 : ℂ)⁻¹ • P.differential m := by
  have := P.differential_rep h m
  rw [hm] at this
  conv_rhs => rw [this, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]

theorem differential_odd (P : PeriodicComplex n) (m : P.carrier) (hm : P.sign m = m) :
    P.sign (P.differential m) = -P.differential m := by
  rw [P.sign_differential, hm]

theorem subsingleton_of_injective (P : PeriodicComplex n)
    (h : Function.Injective P.differential) : Subsingleton P.carrier :=
  ⟨fun a b => h (h ((P.differential_differential a).trans (P.differential_differential b).symm))⟩

/-- Every element of a complex is the sum of an even and an odd one, and the group preserves the
two parities. -/
theorem exists_parts (P : PeriodicComplex n) (m : P.carrier) :
    ∃ a b, m = a + b ∧ (∀ h, P.sign (P.rep h a) = P.rep h a) ∧
      ∀ h, P.sign (P.rep h b) = -P.rep h b := by
  have hc : ∀ (c : ℂ) (x : P.carrier), P.sign (c • x) = c • P.sign x := fun c x =>
    LinearMap.map_smul_of_tower P.sign c x
  refine ⟨(2⁻¹ : ℂ) • (m + P.sign m), (2⁻¹ : ℂ) • (m - P.sign m), ?_, fun h => ?_, fun h => ?_⟩
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ m, inv_smul_smul₀ two_ne_zero]
  · rw [P.sign_rep, hc, map_add, P.sign_sign, add_comm]
  · rw [P.sign_rep, hc, map_sub, P.sign_sign, ← map_neg, ← smul_neg, neg_sub]

theorem coordinate_weights (m : ℂˣ) (p : FreeTriple 2) :
    evalAt p ((structureSheaf 2).rep (((), fun _ => 1, 1, m) : EquivGroup Unit 2 1)
      (entry 1 0 1)) = ((m : ℂ) ^ 2)⁻¹ * evalAt p (entry 1 0 1) := by
  show ((((), fun _ => (1 : borelSubgroup 2), (1 : ℂˣ), m) : EquivGroup Unit 2 1)⁻¹ • p).Y 0 1 = _
  show (pairFactor _ 1 • conj _ p.pair 1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = _
  simp [pairFactor, conj, matrixPart, pair, entry, evalAt, inv_pow]

theorem even_to_odd_zero {P Q : PeriodicComplex n} (f : P ⟶ Q) (hP : ∀ m, P.sign m = m)
    (hQ : ∀ m, Q.sign m = -m) (m : P.carrier) : f.linear m = 0 := by
  have h := f.map_sign m
  rw [hP, hQ] at h
  have h2 : (2 : ℂ) • f.linear m = 0 := by
    rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

theorem vector_coordinate_no_endomorphism :
    ¬∃ f : structureSheaf 1 ⟶ structureSheaf 1, f.linear (1 : functions 1) = vecEntry (0 : Fin 1) := by
  rintro ⟨f, hf⟩
  let h : EquivGroup Unit 1 1 := ((), fun _ => 1, Units.mk0 2 two_ne_zero, 1)
  let p : FreeTriple 1 := ⟨0, 0, fun _ => 1, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have e := congrArg (evalAt p) (f.map_rep h (1 : functions 1))
  rw [show (structureSheaf 1).rep h (1 : functions 1) = (1 : functions 1) from rfl, hf] at e
  change (p.v 0 : ℂ) = (h⁻¹ • p).v 0 at e
  rw [show (h⁻¹ • p).v = ((h⁻¹).2.2.1 : ℂ) •
    Matrix.mulVec (matrixPart h⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) p.v from rfl] at e
  norm_num [p, h, matrixPart, Matrix.mulVec, dotProduct] at e

theorem homology_structureSheaf :
    Nonempty ((structureSheaf n).Homology ≃ₗ[functions n] functions n) := by
  have hk : LinearMap.ker (structureSheaf n).differential = ⊤ := LinearMap.ker_zero
  refine ⟨(Submodule.quotEquivOfEqBot _ ?_).trans
    ((LinearEquiv.ofEq _ _ hk).trans Submodule.topEquiv)⟩
  rw [eq_bot_iff]
  rintro x ⟨y, hy⟩
  exact Subtype.ext hy.symm

/-- A complex has no homology exactly when it is exact, the cycles being the boundaries. -/
theorem subsingleton_homology_iff (P : PeriodicComplex n) :
    Subsingleton P.Homology ↔ LinearMap.ker P.differential = LinearMap.range P.differential := by
  have h : LinearMap.range P.differential ≤ LinearMap.ker P.differential := by
    rintro _ ⟨m, rfl⟩
    exact P.differential_differential m
  exact Submodule.Quotient.subsingleton_iff.trans
    (Submodule.comap_subtype_eq_top.trans ⟨fun h' => le_antisymm h' h, fun h' => h'.le⟩)

/-- Torsion supported off the stable locus is invisible. -/
theorem quasiIso_of_homology_killed (P Q : PeriodicComplex 1) (f : P ⟶ Q)
    (hP : ∀ m, P.differential m = 0 → ∃ x, P.differential x = vecEntry (0 : Fin 1) • m)
    (hQ : ∀ m, Q.differential m = 0 → ∃ x, Q.differential x = vecEntry (0 : Fin 1) • m) :
    stableQuasiIsos 1 f := by
  intro p hp
  have hv : vecEntry (0 : Fin 1) ∈ nonvanishing p := by
    show IsUnit (p.v 0)
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨g, -, hg⟩ := (mem_stableLocus_iff_adjoin p).1 hp ![1]
    have : p.v = 0 := funext fun i => by rw [Subsingleton.elim i 0]; exact h0
    simpa [this] using congrFun hg 0
  have key : ∀ (R : PeriodicComplex 1),
      (∀ m, R.differential m = 0 → ∃ x, R.differential x = vecEntry (0 : Fin 1) • m) →
      ∀ z : LocalizedModule (nonvanishing p) R.Homology, z = 0 := by
    intro R hR z
    induction z using LocalizedModule.induction_on with
    | h a s =>
      obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨x, hx⟩ := hR m hm
      refine (IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap _ _)
        (⟨_, hv⟩ : nonvanishing p)) ?_
      show (vecEntry (0 : Fin 1) : functions 1) • _ = (vecEntry (0 : Fin 1) : functions 1) • (0 : LocalizedModule (nonvanishing p) R.Homology)
      rw [smul_zero, LocalizedModule.smul'_mk, ← Submodule.Quotient.mk_smul]
      refine (congrArg (LocalizedModule.mk · s) ?_).trans (LocalizedModule.zero_mk s)
      exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range.2 ⟨x, hx⟩)
  exact ⟨fun a b _ => (key P hP a).trans (key P hP b).symm, fun b => ⟨0, by rw [map_zero, key Q hQ b]⟩⟩

theorem skyscraper_stably_zero : stableQuasiIsos 1 (toZero (skyscraper 1 0)) := by
  refine quasiIso_of_homology_killed _ _ _ (fun (m : Point₀ 1) _ => ⟨0, ?_⟩)
    (fun _ _ => ⟨0, rfl⟩)
  rw [map_zero]
  show (0 : Point₀ 1) = evalAt (origin 1) (vecEntry (0 : Fin 1)) • m
  rw [show evalAt (origin 1) (vecEntry (0 : Fin 1)) = 0 from rfl, zero_smul]

theorem skyscraper_not_globally_zero :
    ¬Function.Bijective (PeriodicComplex.homologyMap (toZero (skyscraper n 0))) := by
  intro h
  let a : LinearMap.ker (skyscraper n 0).differential :=
    ⟨(⟨1, 0⟩ : Point₀ n), show (⟨0, 0 * 1⟩ : Point₀ n) = 0 by ext <;> simp⟩
  have hz : PeriodicComplex.homologyMap (toZero (skyscraper n 0)) (Submodule.Quotient.mk a) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨0, rfl⟩
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (h.1 (hz.trans (map_zero _).symm))
  have := congrArg Point₀.even hy
  exact zero_ne_one this

theorem structureSheaf_not_stably_zero : ¬stableQuasiIsos 1 (toZero (structureSheaf 1)) := by
  intro h
  let p : FreeTriple 1 := ⟨0, 0, fun _ => 1, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hp : p ∈ stableLocus 1 := by
    intro W hv _
    refine eq_top_iff.2 fun w _ => ?_
    rw [show w = w 0 • p.v from funext fun i => by
      rw [Subsingleton.elim i 0]; simp [p]]
    exact W.smul_mem _ hv
  let one : (structureSheaf 1).Homology := Submodule.Quotient.mk ⟨(1 : functions 1), rfl⟩
  have e : LocalizedModule.mk one (1 : nonvanishing p) = 0 := (h p hp).1 (by
    rw [map_zero, LocalizedModule.map_mk,
      show PeriodicComplex.homologyMap (toZero (structureSheaf 1)) one = 0 from
        (Submodule.Quotient.mk_eq_zero _).2 ⟨0, rfl⟩, LocalizedModule.zero_mk])
  rw [← LocalizedModule.zero_mk (1 : nonvanishing p), LocalizedModule.mk_eq] at e
  obtain ⟨u, hu⟩ := e
  simp only [one_smul, smul_zero] at hu
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk
    ((u : functions 1) • (⟨(1 : functions 1), rfl⟩ : LinearMap.ker (structureSheaf 1).differential))
      = 0 from hu)
  have hu0 : (u : functions 1) = 0 :=
    ((mul_one (u : functions 1)).symm.trans hy.symm)
  have hunit : IsUnit (evalAt p (u : functions 1)) := u.2
  rw [hu0, map_zero] at hunit
  exact not_isUnit_zero hunit

section Laws

variable {A : Type} [CommRing A] (S : Submonoid A) {M M' M'' : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M'] [AddCommGroup M''] [Module A M'']

theorem map_localised_id (g : M →ₗ[A] M) (hg : ∀ m, g m = m) (z : LocalizedModule S M) :
    LocalizedModule.map S g z = z := by
  induction z using LocalizedModule.induction_on with
  | h a s => rw [LocalizedModule.map_mk, hg]

theorem map_localised_comp (g : M →ₗ[A] M') (g' : M' →ₗ[A] M'') (g'' : M →ₗ[A] M'')
    (hg : ∀ m, g'' m = g' (g m)) (z : LocalizedModule S M) :
    LocalizedModule.map S g'' z = LocalizedModule.map S g' (LocalizedModule.map S g z) := by
  induction z using LocalizedModule.induction_on with
  | h a s => rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk, hg]

end Laws

theorem homologyMap_id (P : PeriodicComplex n) (a : P.Homology) :
    PeriodicComplex.homologyMap (𝟙 P) a = a := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

theorem homologyMap_comp {P Q R : PeriodicComplex n} (f : P ⟶ Q) (g : Q ⟶ R) (a : P.Homology) :
    PeriodicComplex.homologyMap (f ≫ g) a =
      PeriodicComplex.homologyMap g (PeriodicComplex.homologyMap f a) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

/-- The localised homology at a triple, as a functor to sets. -/
noncomputable def stalkHomology (p : FreeTriple n) : PeriodicComplex n ⥤ Type where
  obj P := LocalizedModule (nonvanishing p) P.Homology
  map f := ↾(fun z => LocalizedModule.map (nonvanishing p) (PeriodicComplex.homologyMap f) z)
  map_id P := by
    ext z
    exact map_localised_id _ _ (homologyMap_id P) z
  map_comp f g := by
    ext z
    exact map_localised_comp _ _ _ _ (homologyMap_comp f g) z

/-- Isomorphic objects of the derived category have the same homology at stable triples. -/
theorem derived_iso_stalks {P Q : PeriodicComplex n}
    (e : ((stableQuasiIsos n).Q.obj P : DerivedCategory n) ≅ (stableQuasiIsos n).Q.obj Q)
    {p : FreeTriple n} (hp : p ∈ stableLocus n) :
    Nonempty ((stalkHomology p).obj P ≅ (stalkHomology p).obj Q) := by
  have hinv : (stableQuasiIsos n).IsInvertedBy (stalkHomology p) := fun _ _ f hf =>
    (isIso_iff_bijective _).2 (hf p hp)
  exact ⟨((CategoryTheory.Localization.fac (stalkHomology p) hinv
      (stableQuasiIsos n).Q).app P).symm ≪≫
    (CategoryTheory.Localization.lift (stalkHomology p) hinv (stableQuasiIsos n).Q).mapIso e ≪≫
      (CategoryTheory.Localization.fac (stalkHomology p) hinv (stableQuasiIsos n).Q).app Q⟩

theorem skyscraper_iso_zero :
    Nonempty (((stableQuasiIsos 1).Q.obj (skyscraper 1 0) : DerivedCategory 1) ≅
      (stableQuasiIsos 1).Q.obj (zero 1)) := by
  have := CategoryTheory.Localization.inverts (stableQuasiIsos 1).Q (stableQuasiIsos 1) _ skyscraper_stably_zero
  exact ⟨asIso ((stableQuasiIsos 1).Q.map (toZero (skyscraper 1 0)))⟩

theorem structureSheaf_not_iso_zero :
    ¬Nonempty (((stableQuasiIsos 1).Q.obj (structureSheaf 1) : DerivedCategory 1) ≅
      (stableQuasiIsos 1).Q.obj (zero 1)) := by
  rintro ⟨e⟩
  let p : FreeTriple 1 := ⟨0, 0, fun _ => 1, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hp : p ∈ stableLocus 1 := by
    intro W hv _
    refine eq_top_iff.2 fun w _ => ?_
    rw [show w = w 0 • p.v from funext fun i => by
      rw [Subsingleton.elim i 0]; simp [p]]
    exact W.smul_mem _ hv
  obtain ⟨g⟩ := derived_iso_stalks e hp
  have hsub : ∀ x y : LocalizedModule (nonvanishing p) (zero 1).Homology, x = y := fun x y => by
    induction x, y using LocalizedModule.induction_on₂ with
    | h a b s t =>
      obtain ⟨ma, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨mb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [show ma = 0 from Subtype.ext rfl, show mb = 0 from Subtype.ext rfl,
        Submodule.Quotient.mk_zero, LocalizedModule.zero_mk, LocalizedModule.zero_mk]
  refine structureSheaf_not_stably_zero fun q hq => ?_
  exfalso
  let one : (structureSheaf 1).Homology := Submodule.Quotient.mk ⟨(1 : functions 1), rfl⟩
  have e0 : LocalizedModule.mk one (1 : nonvanishing p) = 0 :=
    g.toEquiv.injective (hsub _ _)
  rw [← LocalizedModule.zero_mk (1 : nonvanishing p), LocalizedModule.mk_eq] at e0
  obtain ⟨u, hu⟩ := e0
  simp only [one_smul, smul_zero] at hu
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk
    ((u : functions 1) • (⟨(1 : functions 1), rfl⟩ : LinearMap.ker (structureSheaf 1).differential))
      = 0 from hu)
  have hu0 : (u : functions 1) = 0 := ((mul_one (u : functions 1)).symm.trans hy.symm)
  have hunit : IsUnit (evalAt p (u : functions 1)) := u.2
  rw [hu0, map_zero] at hunit
  exact not_isUnit_zero hunit

theorem locally_finite (P : PeriodicComplex n) (m : P.carrier) :
    ∃ U : Submodule ℂ P.carrier, U.FG ∧ ∀ h, P.rep h m ∈ U := by
  refine regularMaps_induction
    (P := fun f => ∃ U : Submodule ℂ P.carrier, U.FG ∧ ∀ h, f h ∈ U) (P.rational m)
    (fun a _ v => ⟨Submodule.span ℂ {v}, Submodule.fg_span_singleton v,
      fun h => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩)
    fun f g ⟨U, hU, hf⟩ ⟨U', hU', hg⟩ => ⟨U ⊔ U', hU.sup hU', fun h =>
      add_mem (Submodule.mem_sup_left (hf h)) (Submodule.mem_sup_right (hg h))⟩

theorem vector_coordinate_degree (l : ℂˣ) (P : PeriodicComplex 1) (m : P.carrier) :
    P.rep (((), fun _ => 1, l, 1) : EquivGroup Unit 1 1) (vecEntry (0 : Fin 1) • m) =
      (l : ℂ)⁻¹ • (vecEntry (0 : Fin 1) •
        P.rep (((), fun _ => 1, l, 1) : EquivGroup Unit 1 1) m) := by
  rw [P.rep_smul, ← smul_assoc]
  congr 1
  refine Subtype.ext (funext fun p => ?_)
  show ((((), fun _ => (1 : borelSubgroup 1), l, (1 : ℂˣ)) : EquivGroup Unit 1 1)⁻¹ • p).v 0 =
    (l : ℂ)⁻¹ * p.v 0
  show ((l⁻¹ : ℂˣ) : ℂ) *
    Matrix.mulVec (matrixPart (((), fun _ => (1 : borelSubgroup 1), l, (1 : ℂˣ)) :
      EquivGroup Unit 1 1)⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) p.v 0 = _
  simp [matrixPart]

theorem matrix_coordinate_degrees (l m : ℂˣ) (P : PeriodicComplex n) (i j : Fin n)
    (x : P.carrier) :
    P.rep (((), fun _ => 1, l, m) : EquivGroup Unit n 1) (entry 0 i j • x) =
        ((l : ℂ) ^ 2) •
          (entry 0 i j • P.rep (((), fun _ => 1, l, m) : EquivGroup Unit n 1) x) ∧
      P.rep (((), fun _ => 1, l, m) : EquivGroup Unit n 1) (entry 1 i j • x) =
        (((l : ℂ) ^ 2)⁻¹ * ((m : ℂ) ^ 2)⁻¹) •
          (entry 1 i j • P.rep (((), fun _ => 1, l, m) : EquivGroup Unit n 1) x) := by
  constructor
  · rw [P.rep_smul, ← smul_assoc]
    congr 1
    refine Subtype.ext (funext fun p => ?_)
    show ((((), fun _ => (1 : borelSubgroup n), l, m) : EquivGroup Unit n 1)⁻¹ • p).X i j =
      (l : ℂ) ^ 2 * p.X i j
    show (pairFactor _ 0 • conj _ p.pair 0 : Matrix (Fin n) (Fin n) ℂ) i j = _
    simp [pairFactor, conj, matrixPart, pair, inv_pow]
  · rw [P.rep_smul, ← smul_assoc]
    congr 1
    refine Subtype.ext (funext fun p => ?_)
    show ((((), fun _ => (1 : borelSubgroup n), l, m) : EquivGroup Unit n 1)⁻¹ • p).Y i j =
      ((l : ℂ) ^ 2)⁻¹ * ((m : ℂ) ^ 2)⁻¹ * p.Y i j
    show (pairFactor _ 1 • conj _ p.pair 1 : Matrix (Fin n) (Fin n) ℂ) i j = _
    simp [pairFactor, conj, matrixPart, pair, inv_pow]

theorem derived_objects_distinct : ∃ P Q : PeriodicComplex 1, ¬ P.IsDerivedIso Q :=
  ⟨_, _, structureSheaf_not_iso_zero⟩

/-- A complex is zero in the derived category when the coordinate of the vector, which vanishes
nowhere on the stable locus, kills its homology. -/
theorem derivedIso_of_homology_killed (P Q : PeriodicComplex 1)
    (hP : ∀ m, P.differential m = 0 → ∃ x, P.differential x = vecEntry (0 : Fin 1) • m)
    (hQ : ∀ m, Q.differential m = 0 → ∃ x, Q.differential x = vecEntry (0 : Fin 1) • m) :
    P.IsDerivedIso Q := by
  have key : ∀ R : PeriodicComplex 1,
      (∀ m, R.differential m = 0 → ∃ x, R.differential x = vecEntry (0 : Fin 1) • m) →
        IsIso ((stableQuasiIsos 1).Q.map (toZero R)) := fun R hR =>
    (stableQuasiIsos 1).Q_inverts _ (quasiIso_of_homology_killed _ _ _ hR fun _ _ => ⟨0, rfl⟩)
  have := key P hP
  have := key Q hQ
  exact ⟨asIso ((stableQuasiIsos 1).Q.map (toZero P)) ≪≫
    (asIso ((stableQuasiIsos 1).Q.map (toZero Q))).symm⟩

theorem derived_objects_are_complexes (A : DerivedCategory n) :
    ∃ P : PeriodicComplex n, (stableQuasiIsos n).Q.obj P = A :=
  ⟨(Localization.Construction.objEquiv (stableQuasiIsos n)).symm A,
    (Localization.Construction.objEquiv (stableQuasiIsos n)).apply_symm_apply A⟩

end OblomkovRozansky.FreeHilbertComplexSanity
