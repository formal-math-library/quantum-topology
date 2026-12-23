import Canon.Lemmas.OblomkovRozansky.CechResolution
import Canon.Lemmas.OblomkovRozansky.QuotientCech
import Canon.Lemmas.OblomkovRozansky.TwistedUnit

/-!
# Maps from the structure sheaf to the Čech complex

The maps from the structure sheaf with a shifted degree to the Čech complex of a periodic complex
are the cycles of the complex on the quotient by `B`; two that differ by a boundary are equal in
the derived category.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.cechClass`: the class of such a map in the hypercohomology on
  the quotient.

## Main results

* `OblomkovRozansky.PeriodicComplex.surjective_cechClass`
* `OblomkovRozansky.PeriodicComplex.Q_map_eq_of_cechClass_eq`
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

theorem coe_gradeCharacter_sub_one (q t : ℤ) (h : EquivGroup Unit n 1) :
    (gradeCharacter n q (t - 1) h : ℂ) = (h.2.2.2 : ℂ) * gradeCharacter n q t h := by
  rw [coe_gradeCharacter, coe_gradeCharacter, neg_sub', sub_neg_eq_add,
    zpow_add₀ h.2.2.2.ne_zero, zpow_one]
  ring

namespace PeriodicComplex

variable {P : PeriodicComplex n} {q t : ℤ} {ε : ZMod 2}

/-- Maps from the structure sheaf that differ by a boundary are equal in the derived category. -/
theorem Q_map_eq_of_sub_eq_differential {f g : twistedUnit n q t ε ⟶ P} {y : P.carrier}
    (hy : y ∈ P.homogeneous q (t - 1) (ε + 1))
    (h : f.linear (unitElement n q t ε) - g.linear (unitElement n q t ε) = P.differential y) :
    (stableQuasiIsos n).Q.map f = (stableQuasiIsos n).Q.map g := by
  refine Q_map_eq_of_homotopy f g (LinearMap.toSpanSingleton (functions n) P.carrier y)
    (fun h (a : functions n) => ?_) (fun (a : functions n) => ?_) (fun (a : functions n) => ?_)
  · change (h.2.2.2 : ℂ) • ((gradeCharacter n q t h : ℂ) • functionRep n h a) • y =
      P.rep h (a • y)
    rw [P.rep_smul, hy.2, coe_gradeCharacter_sub_one, smul_assoc, smul_smul,
      smul_comm (functionRep n h a)]
  · change P.sign (a • y) = -(((-1 : ℂ) ^ ε.val • a) • y)
    rw [map_smul, hy.1, neg_one_pow_val_add_one, smul_assoc, neg_smul, smul_neg, smul_comm]
  · change f.linear a - g.linear a = P.differential (a • y) + (0 : functions n) • y
    rw [zero_smul, add_zero, map_smul, ← h, smul_sub, ← map_smul, ← map_smul]
    congr 2 <;> exact (mul_one a).symm

/-- The differential of the Čech complex is that of the complex on the quotient. -/
theorem coe_differential_cechResolution (x : P.cechResolution.carrier) :
    (P.cechResolution.differential x).1 = P.quotientDifferential x.1 :=
  funext fun J => (P.augmentedDifferential_apply x.1 J).trans (by simp [quotientDifferential])

/-- The fixed elements of the Čech complex are the cochains of the complex on the quotient. -/
theorem mem_homogeneous_cechResolution_iff {x : P.cechResolution.carrier} :
    x ∈ P.cechResolution.homogeneous q t ε ↔ x.1 ∈ P.quotientCochains q t ε := by
  have hsign : ∀ J, P.augmentedSign x.1 J = (-1 : ℂ) ^ ε.val • x.1 J ↔
      P.localMap J P.sign (x.1 J) = (-1 : ℂ) ^ (ε.val + J.card + 1) • x.1 J := fun J => by
    have h1 : (-1 : ℂ) ^ (J.card + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    rw [augmentedSign_apply, ← (smul_right_injective _ h1).eq_iff, smul_smul, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul, ← pow_add, add_comm, add_assoc]
  have hrep : ∀ J h, P.augmentedRep h x.1 J = (gradeCharacter n q t h : ℂ) • x.1 J ↔
      P.localRep J h (x.1 J) =
        ((h.2.2.1 : ℂ) ^ (-q) * (h.2.2.2 : ℂ) ^ ((J.card : ℤ) - 1 - t)) • x.1 J := fun J h => by
    have h1 : (h.2.2.2 : ℂ) ^ (1 - (J.card : ℤ)) ≠ 0 := zpow_ne_zero _ h.2.2.2.ne_zero
    rw [augmentedRep_apply, ← (smul_right_injective _ h1).eq_iff (b := (_ * _ : ℂ) • _), smul_smul,
      mul_left_comm, ← zpow_add₀ h.2.2.2.ne_zero, coe_gradeCharacter]
    ring_nf
  constructor
  · rintro ⟨hs, hr⟩
    refine ⟨x.2, fun J => ⟨fun b => ?_, (hsign J).1 (congrFun (congrArg Subtype.val hs) J),
      fun s => (hrep J _).1 (congrFun (congrArg Subtype.val (hr _)) J)⟩⟩
    refine ((hrep J _).1 (congrFun (congrArg Subtype.val (hr _)) J)).trans ?_
    simp [borelElement]
  · rintro ⟨-, hx⟩
    refine ⟨Subtype.ext (funext fun J => (hsign J).2 (hx J).2.1), fun h => Subtype.ext
      (funext fun J => (hrep J h).2 ?_)⟩
    have e : h = ((), 1, h.2.2) * borelElement (h.2.1 0) :=
      Prod.ext rfl (Prod.ext (funext fun k => by
        obtain rfl : k = 0 := Subsingleton.elim _ _
        simp [borelElement]) (by simp [borelElement]))
    conv_lhs => rw [e, map_mul, Module.End.mul_apply, (hx J).1, (hx J).2.2]

/-- The class on the quotient of a map from the structure sheaf to the Čech complex: that of the
image of `1`. -/
def cechClass (f : twistedUnit n q t ε ⟶ P.cechResolution) : P.QuotientHypercohomology q t ε :=
  Submodule.Quotient.mk ⟨(f.linear (unitElement n q t ε)).1,
    mem_homogeneous_cechResolution_iff.1 (unitHomEquiv _ q t ε f).1.2,
    (coe_differential_cechResolution _).symm.trans
      (congrArg Subtype.val (unitHomEquiv _ q t ε f).2)⟩

theorem surjective_cechClass :
    Function.Surjective (cechClass (P := P) (q := q) (t := t) (ε := ε)) := fun c => by
  obtain ⟨⟨x, hx, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  let y : P.cechResolution.carrier := ⟨x, hx.1⟩
  have hy : P.cechResolution.differential y = 0 :=
    Subtype.ext ((coe_differential_cechResolution y).trans hd)
  refine ⟨(unitHomEquiv _ q t ε).symm ⟨⟨y, mem_homogeneous_cechResolution_iff.2 hx⟩, hy⟩,
    congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  exact congrArg (fun z => (z.1.1 : P.cechResolution.carrier).1)
    ((unitHomEquiv P.cechResolution q t ε).apply_symm_apply _)

/-- Two maps have the same class when they differ by a boundary. -/
theorem cechClass_eq_iff {f g : twistedUnit n q t ε ⟶ P.cechResolution} :
    cechClass f = cechClass g ↔ ∃ y ∈ P.cechResolution.homogeneous q (t - 1) (ε + 1),
      f.linear (unitElement n q t ε) - g.linear (unitElement n q t ε) =
        P.cechResolution.differential y := by
  refine (Submodule.Quotient.eq _).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy, h⟩
    let y' : P.cechResolution.carrier := ⟨y, hy.1⟩
    exact ⟨y', mem_homogeneous_cechResolution_iff.2 hy,
      Subtype.ext (h.symm.trans (coe_differential_cechResolution y').symm)⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨y.1, mem_homogeneous_cechResolution_iff.1 hy, ?_⟩
    exact (coe_differential_cechResolution y).symm.trans (congrArg Subtype.val h).symm

/-- Maps with the same class are equal in the derived category. -/
theorem Q_map_eq_of_cechClass_eq {f g : twistedUnit n q t ε ⟶ P.cechResolution}
    (h : cechClass f = cechClass g) : (stableQuasiIsos n).Q.map f = (stableQuasiIsos n).Q.map g :=
  let ⟨_, hy, h⟩ := cechClass_eq_iff.1 h
  Q_map_eq_of_sub_eq_differential hy h

end PeriodicComplex

end OblomkovRozansky
