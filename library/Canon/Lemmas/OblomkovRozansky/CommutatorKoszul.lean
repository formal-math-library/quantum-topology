/-
A complex on the free flag Hilbert scheme with homology on a thickened commuting locus.
-/
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.ChartSections
import Canon.OblomkovRozansky.Closure
import Canon.OblomkovRozansky.FreeHilbertComplex

/-!
# The thickened commuting locus

For two strands the commutator of the matrices of a triple has one entry that is not zero.  The
Koszul complex of its square has homology on the commuting locus, but the commutator does not kill
this homology.  The structure sheaf in odd parity has homology at all triples and none in even
parity.

## Main results

* `OblomkovRozansky.CommutatorKoszul.exists_thick`: the first complex.
* `OblomkovRozansky.CommutatorKoszul.exists_odd`: the second one.
-/

noncomputable section

namespace OblomkovRozansky.CommutatorKoszul

open Matrix MatrixFactorization FreeTriple

variable {n : ℕ}

theorem stalk_eq_zero (C : PeriodicComplex n) (p : FreeTriple n)
    (h : ∀ m, C.differential m = 0 → ∃ u : functions n, evalAt p u ≠ 0 ∧
      ∃ y, C.differential y = u • m) (x : LocalizedModule (nonvanishing p) C.Homology) :
    x = 0 := by
  induction x using LocalizedModule.induction_on with
  | h a s =>
    obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨u, hu, y, hy⟩ := h m hm
    rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    refine ⟨⟨u, isUnit_iff_ne_zero.2 hu⟩, ?_⟩
    rw [smul_zero, smul_zero, Submonoid.smul_def, Submonoid.smul_def, smul_smul,
      ← Submodule.Quotient.mk_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨(s : functions n) • y, ?_⟩
    show C.differential ((s : functions n) • y) = (u * (s : functions n)) • m
    rw [map_smul, hy, smul_smul, mul_comm]

theorem stalk_ne_zero (C : PeriodicComplex n) (p : FreeTriple n) (m : C.carrier)
    (hm : C.differential m = 0)
    (h : ∀ (u : functions n), evalAt p u ≠ 0 → ∀ y, C.differential y ≠ u • m) :
    ∃ x : LocalizedModule (nonvanishing p) C.Homology, x ≠ 0 := by
  refine ⟨LocalizedModule.mk (Submodule.Quotient.mk ⟨m, hm⟩) 1, fun e => ?_⟩
  rw [← LocalizedModule.zero_mk (1 : nonvanishing p), LocalizedModule.mk_eq] at e
  obtain ⟨u, hu⟩ := e
  rw [one_smul, smul_zero, smul_zero, Submonoid.smul_def, ← Submodule.Quotient.mk_smul] at hu
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hu
  exact h _ (IsUnit.ne_zero u.2) y hy

/-- The commutator of the matrices, entry by entry, as regular functions. -/
def commutator (i j : Fin n) : functions n :=
  ⟨fun p => (p.X * p.Y - p.Y * p.X) i j, by
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have h : ∀ l, (fun p : FreeTriple n => p.X i l * p.Y l j - p.Y i l * p.X l j) ∈
        functions n :=
      fun l => sub_mem (mul_mem (entry 0 i l).2 (entry 1 l j).2)
        (mul_mem (entry 1 i l).2 (entry 0 l j).2)
    convert Subalgebra.sum_mem (functions n) (t := Finset.univ) (fun l _ => h l) using 1
    funext p
    simp [Finset.sum_sub_distrib]⟩

/-- The pair of an even and an odd copy of the functions. -/
structure Cone (n : ℕ) where
  /-- The even part. -/
  even : functions n
  /-- The odd part. -/
  odd : functions n

/-- The two parts, as a bijection. -/
def Cone.equiv (n : ℕ) : Cone n ≃ functions n × functions n where
  toFun a := (a.even, a.odd)
  invFun a := ⟨a.1, a.2⟩

instance : AddCommGroup (Cone n) :=
  (Cone.equiv n).addCommGroup

instance : Module ℂ (Cone n) :=
  (Cone.equiv n).module ℂ

instance : Module (functions n) (Cone n) :=
  (Cone.equiv n).module (functions n)

instance : IsScalarTower ℂ (functions n) (Cone n) :=
  ⟨fun c f a => (Cone.equiv n).injective (smul_assoc c f (a.even, a.odd))⟩

/-- The Koszul complex of a semi-invariant function `g`, the odd copy twisted by the character `w`
that makes the differential of degree `t`. -/
def koszul (g : functions n) (w : EquivGroup Unit n 1 →* ℂ)
    (hw : (w : EquivGroup Unit n 1 → ℂ) ∈ equivGroupRing unitFunctions n 1)
    (hg : ∀ h, ((h.2.2.2 : ℂ) * w h) • functionRep n h g = g) : PeriodicComplex n where
  carrier := Cone n
  rep :=
    { toFun := fun h =>
        { toFun := fun a => ⟨functionRep n h a.even, w h • functionRep n h a.odd⟩
          map_add' := fun a b => (Cone.equiv n).injective (Prod.ext
            ((functionRep n h).map_add a.even b.even)
            (by
              show w h • functionRep n h (a.odd + b.odd) = _ + _
              rw [map_add, smul_add]
              rfl))
          map_smul' := fun c a => (Cone.equiv n).injective (Prod.ext
            ((functionRep n h).map_smul c a.even)
            (by
              show w h • functionRep n h (c • a.odd) = c • _
              rw [map_smul, smul_comm]
              rfl)) }
      map_one' := LinearMap.ext fun a => (Cone.equiv n).injective (Prod.ext
        (LinearMap.congr_fun (map_one (functionRep n)) a.even) (by simp [Cone.equiv]))
      map_mul' := fun g h => LinearMap.ext fun a => (Cone.equiv n).injective (Prod.ext
        (LinearMap.congr_fun (map_mul (functionRep n) g h) a.even)
        (by simp [Cone.equiv, smul_smul])) }
  rational a := by
    refine (congrArg (· ∈ regularMaps (equivGroupRing unitFunctions n 1) (Cone n))
      (funext fun h => (Cone.equiv n).injective ?_)).mp
      (add_mem (linearMap_comp_mem_regularMaps
        ({ toFun := fun x => ⟨x, 0⟩
           map_add' := fun x y => (Cone.equiv n).injective (Prod.ext rfl (zero_add 0).symm)
           map_smul' := fun c x => (Cone.equiv n).injective (Prod.ext rfl (smul_zero c).symm) } :
          functions n →ₗ[ℂ] Cone n) (isRationalRep_functionRep a.even))
      (smul_mem_regularMaps hw (linearMap_comp_mem_regularMaps
        ({ toFun := fun x => ⟨0, x⟩
           map_add' := fun x y => (Cone.equiv n).injective (Prod.ext (zero_add 0).symm rfl)
           map_smul' := fun c x => (Cone.equiv n).injective (Prod.ext (smul_zero c).symm rfl) } :
          functions n →ₗ[ℂ] Cone n) (isRationalRep_functionRep a.odd))))
    exact Prod.ext
      (show functionRep n h a.even + w h • (0 : functions n) = functionRep n h a.even
        by rw [smul_zero, add_zero])
      (show (0 : functions n) + w h • functionRep n h a.odd = w h • functionRep n h a.odd
        by rw [zero_add])
  rep_smul h f a := (Cone.equiv n).injective (Prod.ext (functionRep_mul h f a.even) (by
    show w h • functionRep n h (f * a.odd) = functionRep n h f * (w h • functionRep n h a.odd)
    rw [functionRep_mul, mul_smul_comm]))
  sign :=
    { toFun := fun a => ⟨a.even, -a.odd⟩
      map_add' := fun a b => (Cone.equiv n).injective (Prod.ext rfl (neg_add a.odd b.odd))
      map_smul' := fun f a => (Cone.equiv n).injective (Prod.ext rfl (mul_neg f a.odd).symm) }
  sign_sign a := (Cone.equiv n).injective (Prod.ext rfl (neg_neg a.odd))
  sign_rep h a := (Cone.equiv n).injective (Prod.ext rfl (by
    show -(w h • functionRep n h a.odd) = w h • functionRep n h (-a.odd)
    rw [map_neg, smul_neg]))
  differential :=
    { toFun := fun a => ⟨0, g * a.even⟩
      map_add' := fun a b => (Cone.equiv n).injective
        (Prod.ext (zero_add 0).symm (mul_add g a.even b.even))
      map_smul' := fun f a => (Cone.equiv n).injective
        (Prod.ext (mul_zero f).symm (mul_left_comm g f a.even)) }
  differential_differential _ := (Cone.equiv n).injective (Prod.ext rfl (mul_zero g))
  sign_differential a := (Cone.equiv n).injective (Prod.ext neg_zero.symm rfl)
  differential_rep h a := (Cone.equiv n).injective (Prod.ext
    (show (0 : functions n) = (h.2.2.2 : ℂ) • functionRep n h 0 by simp)
    (show g * functionRep n h a.even =
      (h.2.2.2 : ℂ) • w h • functionRep n h (g * a.even) by
        rw [functionRep_mul, smul_smul, ← smul_mul_assoc, hg]))

/-- The weight `μ b₀₀ / b₁₁`. -/
def commutatorWeight : EquivGroup Unit 2 1 →* ℂ where
  toFun h := (h.2.2.2 : ℂ) * (borelEntry 0 (h.2.1 0) : ℂ) * (borelEntry 1 (h.2.1 0) : ℂ)⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, Units.val_mul, _root_.mul_inv_rev]
    ring

theorem commutatorWeight_mem :
    (commutatorWeight : EquivGroup Unit 2 1 → ℂ) ∈ equivGroupRing unitFunctions 2 1 :=
  mul_mem (mul_mem (Algebra.subset_adjoin (Or.inr (by simp)))
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩)))))
    (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, 1), rfl⟩)))

theorem commutator_smul (h : EquivGroup Unit 2 1) (p : FreeTriple 2) :
    evalAt (h • p) (commutator 0 1) =
      (h.2.2.2 : ℂ) ^ 2 * (borelEntry 0 (h.2.1 0) : ℂ) * (borelEntry 1 (h.2.1 0) : ℂ)⁻¹ *
        evalAt p (commutator 0 1) := by
  set b := (matrixPart h : Matrix (Fin 2) (Fin 2) ℂ) with hb
  have hbu : b 1 0 = 0 := blockTriangular_matrixPart h (by decide : id (0 : Fin 2) < id 1)
  set C := p.X * p.Y - p.Y * p.X with hC
  have hC0 : ∀ i j, (i, j) ≠ ((0 : Fin 2), (1 : Fin 2)) → C i j = 0 := fun i j hij => by
    have hY : ∀ i j : Fin 2, (i, j) ≠ (0, 1) → p.Y i j = 0 := fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact p.strictlyUpper (by decide)
    have hX : p.X 1 0 = 0 := p.upper (by decide : id (0 : Fin 2) < id 1)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | simp [hC, Matrix.mul_apply, hX, hY 0 0 (by decide), hY 1 0 (by decide),
          hY 1 1 (by decide)]
  have hmoved : (h • p).X * (h • p).Y - (h • p).Y * (h • p).X =
      (pairFactor h 0 * pairFactor h 1) • (b * C * ((matrixPart h)⁻¹).val) := by
    rw [show (h • p).X = pairFactor h 0 • conj (matrixPart h) p.pair 0 from rfl,
      show (h • p).Y = pairFactor h 1 • conj (matrixPart h) p.pair 1 from rfl]
    simp [hC, hb, conj, pair, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_smul,
      smul_sub, mul_comm]
  show ((h • p).X * (h • p).Y - (h • p).Y * (h • p).X) 0 1 = _ * C 0 1
  rw [hmoved]
  have hinv : ((matrixPart h)⁻¹).val 1 1 * b 1 1 = 1 := by
    have e := congrFun₂ (matrixPart h).inv_val 1 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e
    have hinv10 : ((matrixPart h)⁻¹).val 1 0 = 0 := by
      have := blockTriangular_matrixPart h⁻¹ (by decide : id (0 : Fin 2) < id 1)
      rwa [matrixPart, Prod.snd_inv, Prod.fst_inv, Pi.inv_apply, Subgroup.coe_inv] at this
    simpa [hinv10] using e
  have hi : ((matrixPart h)⁻¹).val 1 1 = (b 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hinv
  simp [Matrix.mul_apply, hC0 0 0 (by decide), hC0 1 0 (by decide), hC0 1 1 (by decide),
    pairFactor, hi, -Matrix.coe_units_inv]
  simp [borelEntry, hb, matrixPart]
  field_simp

/-- The character `μ`. -/
def mu (n : ℕ) : EquivGroup Unit n 1 →* ℂ where
  toFun h := h.2.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The Koszul complex of the square of the commutator: a resolution of the structure sheaf of a
thickened commuting locus. -/
def thickSheaf : PeriodicComplex 2 :=
  koszul (commutator 0 1 * commutator 0 1) (mu 2 * (commutatorWeight * commutatorWeight))
    (mul_mem (Algebra.subset_adjoin (Or.inr (by simp [mu])))
      (mul_mem commutatorWeight_mem commutatorWeight_mem)) fun h => by
    have e : ((h.2.2.2 : ℂ) * commutatorWeight h) • functionRep 2 h (commutator 0 1) =
        commutator 0 1 := by
      refine Subtype.ext (funext fun p => ?_)
      show ((h.2.2.2 : ℂ) * commutatorWeight h) * evalAt (h⁻¹ • p) (commutator 0 1) = _
      have e := commutator_smul h (h⁻¹ • p)
      rw [smul_inv_smul] at e
      show _ = evalAt p (commutator 0 1)
      rw [e]
      show _ * ((h.2.2.2 : ℂ) * _ * _) * _ = _
      ring
    conv_rhs => rw [← e]
    rw [functionRep_mul, smul_mul_smul_comm]
    congr 1
    show (h.2.2.2 : ℂ) * (h.2.2.2 * (commutatorWeight h * commutatorWeight h)) = _
    ring

/-- The other entries of the commutator vanish. -/
theorem commutator_ne_zero {p : FreeTriple 2} (hp : p.X * p.Y ≠ p.Y * p.X) :
    evalAt p (commutator 0 1) ≠ 0 := fun h0 => by
  change (p.X * p.Y - p.Y * p.X) 0 1 = 0 at h0
  refine hp (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
  have hY : ∀ i j : Fin 2, j ≤ i → p.Y i j = 0 := fun i j h => p.strictlyUpper h
  have hX : p.X 1 0 = 0 := p.upper (by decide : id (0 : Fin 2) < id 1)
  fin_cases i <;> fin_cases j <;>
    first
    | exact h0
    | simp [Matrix.mul_apply, hX, hY 0 0 le_rfl, hY 1 0 (by decide), hY 1 1 le_rfl]

/-- A stable triple on two strands with matrices that do not commute. -/
def noncommuting : FreeTriple 2 where
  X := !![1, 0; 0, 0]
  Y := !![0, 1; 0, 0]
  v := ![0, 1]
  upper := fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢
  strictlyUpper := fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢

theorem noncommuting_stable : noncommuting ∈ stableLocus 2 := by
  rw [mem_stableLocus_iff_adjoin]
  intro w
  refine ⟨w 0 • !![0, 1; 0, 0] + w 1 • 1, add_mem
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp [noncommuting])) _)
    (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _), ?_⟩
  ext i
  fin_cases i <;> simp [noncommuting, mulVec, dotProduct]

theorem noncommuting_ne : noncommuting.X * noncommuting.Y ≠ noncommuting.Y * noncommuting.X :=
  fun h => by simpa [noncommuting] using congrFun₂ h 0 1

/-- A stable triple with commuting matrices. -/
def origin : FreeTriple 2 where
  X := 0
  Y := !![0, 1; 0, 0]
  v := ![0, 1]
  upper := blockTriangular_zero
  strictlyUpper := fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢

theorem origin_stable : origin ∈ stableLocus 2 := by
  rw [mem_stableLocus_iff_adjoin]
  intro w
  refine ⟨w 0 • !![0, 1; 0, 0] + w 1 • 1, add_mem
    (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp [origin])) _)
    (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _), ?_⟩
  ext i
  fin_cases i <;> simp [origin, mulVec, dotProduct]

/-- **The support as a set**: there is a complex whose homology vanishes where the matrices do not
commute, and is not killed by the entries of the commutator. -/
theorem exists_thick : ∃ C : PeriodicComplex 2,
    (∀ p ∈ stableLocus 2, p.X * p.Y ≠ p.Y * p.X →
      ∀ x : LocalizedModule (nonvanishing p) C.Homology, x = 0) ∧
    ∃ p ∈ stableLocus 2, ∃ (f : functions 2) (m : C.Homology),
      (∀ q : FreeTriple 2, (f : FreeTriple 2 → ℂ) q = (q.X * q.Y - q.Y * q.X) 0 1) ∧
        LocalizedModule.mk (f • m) (1 : nonvanishing p) ≠ 0 := by
  refine ⟨thickSheaf, fun p _ hp => stalk_eq_zero _ p fun (m : Cone 2) hm => ?_, origin,
    origin_stable, commutator 0 1, Submodule.Quotient.mk ⟨(⟨0, 1⟩ : Cone 2),
      (Cone.equiv 2).injective (Prod.ext rfl (mul_zero _))⟩, fun _ => rfl, fun e => ?_⟩
  · refine ⟨commutator 0 1 * commutator 0 1, ?_, (⟨m.odd, 0⟩ : Cone 2), ?_⟩
    · rw [map_mul]
      exact mul_ne_zero (commutator_ne_zero hp) (commutator_ne_zero hp)
    · exact (Cone.equiv 2).injective (Prod.ext
        (show (0 : functions 2) = commutator 0 1 * commutator 0 1 * m.even from
          (congrArg Cone.odd hm).symm) rfl)
  · rw [← LocalizedModule.zero_mk (1 : nonvanishing origin), LocalizedModule.mk_eq] at e
    obtain ⟨u, hu⟩ := e
    rw [one_smul, smul_zero, smul_zero, Submonoid.smul_def, ← Submodule.Quotient.mk_smul,
      ← Submodule.Quotient.mk_smul] at hu
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hu
    have h1 : commutator 0 1 * commutator 0 1 * (y : Cone 2).even =
        (u : functions 2) * (commutator 0 1 * 1) := congrArg Cone.odd hy
    have h2 : (commutator 0 1 : functions 2) ≠ 0 := fun h0 =>
      commutator_ne_zero noncommuting_ne (by rw [h0, map_zero])
    have h3 : commutator 0 1 * (y : Cone 2).even = (u : functions 2) := by
      refine mul_left_cancel₀ h2 ?_
      rw [← mul_assoc, h1]
      ring
    refine (IsUnit.ne_zero u.2 : evalAt origin (u : functions 2) ≠ 0) ?_
    rw [← h3, map_mul, show evalAt origin (commutator 0 1) = 0 from
      show (origin.X * origin.Y - origin.Y * origin.X) 0 1 = 0 by simp [origin], zero_mul]

/-- **Both parities count**: there is a complex without homology in even parity and with homology
at a stable triple whose matrices do not commute. -/
theorem exists_odd : ∃ C : PeriodicComplex 2, (∀ m, C.sign m = -m) ∧
    ∃ p ∈ stableLocus 2, p.X * p.Y ≠ p.Y * p.X ∧
      ∃ x : LocalizedModule (nonvanishing p) C.Homology, x ≠ 0 :=
  ⟨{  carrier := functions 2
      rep := functionRep 2
      rational := isRationalRep_functionRep
      rep_smul := fun h f m => functionRep_mul h f m
      sign := -LinearMap.id
      sign_sign := fun m => neg_neg m
      sign_rep := fun h m => (map_neg (functionRep 2 h) m).symm
      differential := 0
      differential_differential := fun _ => rfl
      sign_differential := fun _ => by simp
      differential_rep := fun _ _ => by simp }, fun _ => rfl, noncommuting, noncommuting_stable,
    noncommuting_ne, stalk_ne_zero _ noncommuting (1 : functions 2) rfl fun u hu y hy => hu (by
      have e : (0 : functions 2) = u * 1 := hy
      rw [← mul_one u, ← e, map_zero])⟩

end OblomkovRozansky.CommutatorKoszul
