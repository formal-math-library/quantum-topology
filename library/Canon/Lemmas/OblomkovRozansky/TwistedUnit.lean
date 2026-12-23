import Canon.OblomkovRozansky.FreeHilbertComplex

/-!
# The structure sheaf of the free flag Hilbert scheme with a shifted degree

The structure sheaf, with the function `1` in degree `q^q t^t` and of parity `ε`, corepresents the
cycles of this degree and parity that `B` fixes: a map to a complex is given by the image of `1`.

## Main definitions

* `OblomkovRozansky.twistedUnit n q t ε`: the structure sheaf with the shifted degree.
* `OblomkovRozansky.PeriodicComplex.homogeneous P q t ε`: the elements of `P` that `B` fixes, of
  degree `q^q t^t` and parity `ε`.
* `OblomkovRozansky.PeriodicComplex.unitHomEquiv`: maps from the structure sheaf as cycles.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- The character by which `B × T_sc` acts on the vectors of degree `q^q t^t` that `B` fixes. -/
def gradeCharacter (n : ℕ) (q t : ℤ) : EquivGroup Unit n 1 →* ℂˣ where
  toFun h := h.2.2.1 ^ (-q) * h.2.2.2 ^ (-t)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, mul_zpow]
    exact mul_mul_mul_comm _ _ _ _

theorem coe_gradeCharacter (q t : ℤ) (h : EquivGroup Unit n 1) :
    (gradeCharacter n q t h : ℂ) = (h.2.2.1 : ℂ) ^ (-q) * (h.2.2.2 : ℂ) ^ (-t) := by
  simp [gradeCharacter]

theorem zpow_mem_of_inv_mem {G : Type*} {R : Subalgebra ℂ (G → ℂ)} {χ : G → ℂˣ}
    (h : (fun g => (χ g : ℂ)) ∈ R) (h' : (fun g => (χ g : ℂ)⁻¹) ∈ R) (k : ℤ) :
    (fun g => (χ g : ℂ) ^ k) ∈ R := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa [Pi.pow_def] using R.pow_mem h m
  · simpa [Pi.pow_def] using R.pow_mem h' m

theorem gradeCharacter_mem (q t : ℤ) :
    (fun h => (gradeCharacter n q t h : ℂ)) ∈ equivGroupRing unitFunctions n 1 := by
  simp only [coe_gradeCharacter]
  exact (equivGroupRing unitFunctions n 1).mul_mem
    (zpow_mem_of_inv_mem (χ := fun h : EquivGroup Unit n 1 => h.2.2.1)
      (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))) _)
    (zpow_mem_of_inv_mem (χ := fun h : EquivGroup Unit n 1 => h.2.2.2)
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _)

/-- The structure sheaf with the function `1` in degree `q^q t^t` and of parity `ε`. -/
def twistedUnit (n : ℕ) (q t : ℤ) (ε : ZMod 2) : PeriodicComplex n where
  carrier := functions n
  rep :=
    { toFun := fun h => (gradeCharacter n q t h : ℂ) • functionRep n h
      map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
      map_mul' := fun g h => by
        rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm] }
  rational f := smul_mem_regularMaps (gradeCharacter_mem q t) (isRationalRep_functionRep f)
  rep_smul h f m := by
    change (gradeCharacter n q t h : ℂ) • functionRep n h (f * m) =
      functionRep n h f * (gradeCharacter n q t h : ℂ) • functionRep n h m
    rw [functionRep_mul, mul_smul_comm]
  sign := (-1 : ℂ) ^ ε.val • LinearMap.id
  sign_sign m := by
    change (-1 : ℂ) ^ ε.val • (-1 : ℂ) ^ ε.val • m = m
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  sign_rep h m := (((gradeCharacter n q t h : ℂ) • functionRep n h).map_smul _ m).symm
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

/-- The function `1`, a generator of the structure sheaf. -/
def unitElement (n : ℕ) (q t : ℤ) (ε : ZMod 2) : (twistedUnit n q t ε).carrier :=
  (1 : functions n)

theorem twistedUnit_rep_unitElement (q t : ℤ) (ε : ZMod 2) (h : EquivGroup Unit n 1) :
    (twistedUnit n q t ε).rep h (unitElement n q t ε) =
      (gradeCharacter n q t h : ℂ) • unitElement n q t ε :=
  rfl

theorem twistedUnit_sign_unitElement (q t : ℤ) (ε : ZMod 2) :
    (twistedUnit n q t ε).sign (unitElement n q t ε) = (-1 : ℂ) ^ ε.val • unitElement n q t ε :=
  rfl

namespace PeriodicComplex

variable (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2)

/-- The elements that `B` fixes, of degree `q^q t^t` and parity `ε`. -/
def homogeneous : Submodule ℂ P.carrier where
  carrier := {m | P.sign m = (-1 : ℂ) ^ ε.val • m ∧
    ∀ h, P.rep h m = (gradeCharacter n q t h : ℂ) • m}
  add_mem' {m m'} hm hm' := ⟨by rw [map_add, hm.1, hm'.1, smul_add],
    fun h => by rw [map_add, hm.2, hm'.2, smul_add]⟩
  zero_mem' := ⟨by simp, fun h => by simp⟩
  smul_mem' c m hm := ⟨by rw [LinearMap.map_smul_of_tower, hm.1, smul_comm],
    fun h => by rw [map_smul, hm.2, smul_comm]⟩

variable {P q t ε}

/-- The map from the structure sheaf with the shifted degree that takes `1` to a cycle. -/
def ofCycle (m : P.carrier) (hm : m ∈ P.homogeneous q t ε) (hd : P.differential m = 0) :
    twistedUnit n q t ε ⟶ P where
  linear := LinearMap.toSpanSingleton (functions n) P.carrier m
  map_rep := fun h (f : functions n) => by
    change ((gradeCharacter n q t h : ℂ) • functionRep n h f) • m = P.rep h (f • m)
    rw [P.rep_smul, hm.2, smul_assoc, smul_comm]
  map_sign := fun f : functions n => by
    change ((-1 : ℂ) ^ ε.val • f) • m = P.sign (f • m)
    rw [map_smul, hm.1, smul_assoc, smul_comm]
  map_differential := fun f : functions n => by
    change (0 : functions n) • m = P.differential (f • m)
    rw [map_smul, hd, smul_zero, zero_smul]

variable (P q t ε)

/-- **The structure sheaf corepresents the fixed cycles**: a map to a complex is given by the image
of `1`, a cycle of degree `q^q t^t` and parity `ε` that `B` fixes. -/
def unitHomEquiv : (twistedUnit n q t ε ⟶ P) ≃
    {m : P.homogeneous q t ε // P.differential m = 0} where
  toFun f := ⟨⟨f.linear (unitElement n q t ε), by
      rw [← f.map_sign, twistedUnit_sign_unitElement, LinearMap.map_smul_of_tower], fun h => by
      rw [← f.map_rep, twistedUnit_rep_unitElement, LinearMap.map_smul_of_tower]⟩,
    (f.map_differential _).symm.trans (map_zero f.linear)⟩
  invFun m := ofCycle m.1.1 m.1.2 m.2
  left_inv f := Hom.ext (LinearMap.ext fun a : functions n => by
    change a • f.linear (unitElement n q t ε) = f.linear a
    rw [← map_smul]
    exact congrArg f.linear (mul_one a))
  right_inv m := Subtype.ext (Subtype.ext (one_smul (functions n) m.1.1))

variable {P q t ε}

/-- The correspondence is natural in the complex. -/
theorem coe_unitHomEquiv_comp {Q : PeriodicComplex n} (f : twistedUnit n q t ε ⟶ P) (g : P ⟶ Q) :
    (unitHomEquiv Q q t ε (f ≫ g) : Q.carrier) = g.linear (unitHomEquiv P q t ε f : P.carrier) :=
  rfl

end PeriodicComplex

end OblomkovRozansky
