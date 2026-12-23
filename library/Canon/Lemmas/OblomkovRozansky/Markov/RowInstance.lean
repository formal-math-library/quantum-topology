/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.ProjectionHomology
import Canon.Lemmas.OblomkovRozansky.Markov.RowSplit

/-!
# The modules of the projection in coordinates

In a basis of the carrier the joint module of a pulled back factorisation is a model, and the maps
from rank `n + 1` with the constant and with the class of the fibres are classes in these
coordinates.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.jointSplit P`, `OblomkovRozansky.Markov.baseSplit P k`: the coordinates.

## Main results

* `OblomkovRozansky.Markov.isRowModel_rowLevels`: the model.
* `OblomkovRozansky.Markov.isRowClass_constant`, `OblomkovRozansky.Markov.isRowClass_fibreClass`:
  the classes.
-/

noncomputable section

open Finset MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial
open LocalizedCech LocalizedCech.WeightedModule

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor)

variable {n : ℕ} (P : MixedFactorization (restrictedSpace (n + 1)) fun _ => 0)

/-! ### The model -/

/-- The members of the basis. -/
abbrev fibreBasis : Module.Basis (Module.Free.ChooseBasisIndex ℂ P.carrier) ℂ P.carrier :=
  Module.Free.chooseBasis ℂ P.carrier

/-- The labels of the coordinates: a set of roots of rank `n + 1` and a member of the basis. -/
abbrev JointLabel : Type :=
  RowLabel n (Module.Free.ChooseBasisIndex ℂ P.carrier)

/-- **The coordinates on both covers.** -/
def jointSplit : (jointModule P).carrier ≃+
    (JointLabel P →₀
      (Finset (Fin (n + 1)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1)))) :=
  rowSplit (P := rowPullback P) (jointCover n) (fibreBasis P)

theorem jointCover_fn (i : JointIndex n) : ((jointCover n).fn i).1 = (jointFn n i).1 := by
  rcases i with i | i <;> rfl

theorem rowPullback_rep_rowRoot (i : Fin (n + 1)) (t : ℂ) :
    (rowPullback P).rep (rootSubgroup (rowRoot i) t) = 1 := by
  show P.rep (dropHom Unit (n + 1) 1 ((forgetRow n).groupHom (rootSubgroup (rowRoot i) t))) = 1
  rw [show (forgetRow n).groupHom (rootSubgroup (rowRoot i) t) = rootSubgroup (rowRoot i) t from
    rfl, dropHom_rootSubgroup_zero rfl, map_one]

theorem rowPullback_rep_entryTorus (t : ℂˣ) :
    (rowPullback P).rep (torusIncl Unit (n + 2) 1 (entryTorus n t)) = 1 := by
  show P.rep (dropHom Unit (n + 1) 1 (torusIncl Unit (n + 2) 1 (entryTorus n t))) = 1
  rw [dropHom_torusIncl, dropScaled_entryTorus, map_one, map_one]

theorem fibre_weight_entryTorus (W : ChartIndex (n + 2)) (t : ℂˣ) :
    (closureCover (n + 2)).weight W (entryTorus n t) = t⁻¹ := by
  refine Units.ext ?_
  rw [coe_closureCover_weight, coverWeight, prod_singleton]
  refine (congrArg (·⁻¹) ?_).trans (Units.val_inv_eq_inv_val t).symm
  rw [chartWeight]
  have hp : pairFactor (torusIncl Unit (n + 2) 1 (entryTorus n t)) = fun _ => 1 :=
    funext fun a => by
      fin_cases a <;> simp [pairFactor, torusIncl, strongIncl, entryTorus]
  rw [hp]
  simp [torusIncl, strongIncl, entryTorus, matrixPart, borelDiag, Finset.prod_ite_eq',
    apply_ite (Units.val : ℂˣ → ℂ)]

/-- **The model of the joint module.** -/
theorem isRowModel_rowLevels : IsRowModel (rowLevels P) (jointSplit P) where
  split_smul := rowSplit_smul (P := rowPullback P) (jointCover n) (fibreBasis P) jointCover_fn
  split_d₀ := rowSplit_d₀ (P := rowPullback P) (jointCover n) (fibreBasis P)
    (fun _ hU => rowPullback_diff_eq_zero P hU) (rowPullback_rep_rowRoot P)
  split_π := rowSplit_π (P := rowPullback P) (jointCover n) (fibreBasis P)
    fun _ hU => rowPullback_diff_eq_zero P hU
  degree := fun e m hm c d hd t =>
    rowSplit_degree (P := rowPullback P) (jointCover n) (fibreBasis P)
      (rowPullback_rep_entryTorus P) e hm c d hd t
  differential_entry t := Units.ext (by simp [degreeCharacter, entryTorus])
  base_entry w t := by
    show (closureCover (n + 1)).weight w (dropScaled n (entryTorus n t)) = 1
    rw [dropScaled_entryTorus, map_one]
  fibre_entry W t := fibre_weight_entryTorus W t

/-- The values of the coordinates. -/
theorem rowPolynomial_jointSplit (m : (jointModule P).carrier)
    (c : JointLabel P) (R : Finset (Fin (n + 1)))
    (z : RowPoint n) :
    (rowPolynomial n (jointSplit P m c R)).1 z =
      (-1 : ℂ) ^ R.card * (fibreBasis P).coord c.2 (jointValue P m (joinRoots c.1 R) z) := by
  rw [jointSplit, rowSplit_apply, map_mul, Subalgebra.coe_mul, Pi.mul_apply,
    rowPolynomial_regularPolynomials]
  simp
  rfl

/-- Polynomials with equal values are equal. -/
theorem rowPolynomial_ext {p q : MvPolynomial (RowIndex n) (restrictedRing (n + 1))}
    (h : ∀ z, (rowPolynomial n p).1 z = (rowPolynomial n q).1 z) : p = q :=
  rowPolynomial_injective (Subtype.ext (funext h))

/-! ### The classes -/

theorem formRep_unit_base (g : Unit)
    (m : Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → P.carrier) :
    (restrictedSpace (n + 1)).formRep P.rep (g, 1, 1) m = m := by
  rw [show ((g, 1, 1) : StrongGroup Unit (n + 1) 1) = 1 from rfl]
  exact formRep_one _

open scoped Classical in
/-- The coordinates of regular maps of rank `n + 1`. -/
def baseCoordinates : regularMaps (restrictedRing (n + 1)) P.carrier ≃+
    (Module.Free.ChooseBasisIndex ℂ P.carrier →₀ restrictedRing (n + 1)) :=
  ((regularMapsEquiv (restrictedRing (n + 1)) P.carrier).symm.toAddEquiv).trans
    (TensorProduct.equivFinsuppOfBasisRight (fibreBasis P)).toAddEquiv

theorem baseCoordinates_apply (f : regularMaps (restrictedRing (n + 1)) P.carrier)
    (i : Module.Free.ChooseBasisIndex ℂ P.carrier) (z : RestrictedPoint (n + 1)) :
    (baseCoordinates P f i).1 z = (fibreBasis P).coord i (f.1 z) := by
  classical
  obtain ⟨x, rfl⟩ := (regularMapsEquiv (restrictedRing (n + 1)) P.carrier).surjective f
  rw [coe_regularMapsEquiv, ← coord_tensorToMaps (fibreBasis P) x i z]
  simp [baseCoordinates]

/-- A cochain of rank `n + 1` as its coefficients. -/
def baseCoefficients : (baseModule P).carrier ≃+
    (Finset (Root (n + 1) 1) → regularMaps (restrictedRing (n + 1)) P.carrier) where
  toFun m A := ⟨baseValue P m A, baseValue_mem P m A⟩
  invFun f := (⟨fun A => (f A : RestrictedPoint (n + 1) → P.carrier),
    ⟨fun _ => SetLike.coe_mem _, fun g => formRep_unit_base P g _⟩⟩ :
    (restrictedSpace (n + 1)).fixedCochains P.rep)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The action of the parity as an equivalence. -/
def parityEquiv (k : ℕ) : (baseModule P).carrier ≃+ (baseModule P).carrier where
  toFun := (baseModule P).action (1, (-1) ^ k)
  invFun := (baseModule P).action (1, (-1) ^ k)
  left_inv m := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul, ← mul_pow]
    simp [← Prod.one_eq_mk]
  right_inv m := by
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, one_mul, ← mul_pow]
    simp [← Prod.one_eq_mk]
  map_add' := map_add _

/-- **The coordinates in rank `n + 1`**, after the sign of degree `k`. -/
def baseSplit (k : ℕ) :
    (baseModule P).carrier ≃+ (JointLabel P →₀ restrictedRing (n + 1)) :=
  (parityEquiv P k).trans <| (baseCoefficients P).trans <| (AddEquiv.piCongrRight fun _ =>
    baseCoordinates P).trans <|
      (Finsupp.linearEquivFunOnFinite ℕ _ _).symm.toAddEquiv.trans Finsupp.curryAddEquiv.symm

theorem baseSplit_apply (k : ℕ) (a : (baseModule P).carrier) (c : JointLabel P)
    (b : RestrictedPoint (n + 1)) :
    (baseSplit P k a c).1 b = (fibreBasis P).coord c.2
      (baseValue P ((baseModule P).action (1, (-1) ^ k) a) c.1 b) :=
  baseCoordinates_apply P (baseCoefficients P (parityEquiv P k a) c.1) c.2 b

theorem pullForms_joinRoots (f : Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → P.carrier)
    (A : Finset (Root (n + 1) 1)) (R : Finset (Fin (n + 1))) (z : RowPoint n) :
    pullForms f (joinRoots A R) z = if R = ∅ then f A z.drop else 0 := by
  have e : pullForms (W := P.carrier) f (joinRoots A R) z =
      Forms.reindex Root.succ id f (joinRoots A R) z.drop := by
    show (forgetRow n).pull (inflateForms (S := restrictedSpace (n + 1)) f) (joinRoots A R) z = _
    have h : (forgetRow n).rootMap = id := funext fun a => rfl
    rw [CopyMap.pull, h]
    conv_rhs => rw [← Forms.reindex_id (inflateForms (S := restrictedSpace (n + 1)) f)]
    rw [Forms.reindex_apply, Forms.reindex_apply]
    rfl
  rw [e]
  split_ifs with hR
  · subst hR
    rw [joinRoots, map_empty, Finset.union_empty, Forms.reindex_succ_apply_map]
  · refine Forms.reindex_succ_apply_of_forall_ne _ (fun A' h => ?_) _
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hR
    obtain ⟨a, -, ha⟩ := mem_map.1 (h ▸ rowRoot_mem_joinRoots.2 hi)
    exact succ_ne_rowRoot a i ha

theorem baseSplit_smul (k : ℕ) (q : MvPolynomial (ChartIndex (n + 1)) ℂ)
    (a : (baseModule P).carrier) (c : JointLabel P) :
    C (σ := RowIndex n) (baseSplit P k (q • a) c) =
      jointPolynomial n (rename (baseEmbedding n) q) * C (baseSplit P k a c) := by
  refine rowPolynomial_ext fun z => ?_
  rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply,
    rowPolynomial_jointPolynomial (jointCover n) jointCover_fn, rowPolynomial_C,
    rowPolynomial_C]
  show (baseSplit P k (q • a) c).1 z.drop = _ * (baseSplit P k a c).1 z.drop
  rw [baseSplit_apply, baseSplit_apply, action_sign_smul,
    show baseValue P (q • (baseModule P).action (1, (-1) ^ k) a) c.1 z.drop =
      ((closureCover (n + 1)).eval q : RestrictedPoint (n + 1) → ℂ) z.drop •
        baseValue P ((baseModule P).action (1, (-1) ^ k) a) c.1 z.drop from rfl,
    map_smul, smul_eq_mul]
  congr 1
  induction q using MvPolynomial.induction_on with
  | C x => simp [CoverFamily.eval]
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Subalgebra.coe_mul, Pi.mul_apply, hp, rename_X]
    congr 1
    simp only [CoverFamily.eval, aeval_X]
    rfl

theorem jointSplit_pullModule (k : ℕ) (a : (baseModule P).carrier) (c : JointLabel P)
    (R : Finset (Fin (n + 1))) :
    jointSplit P (pullModule P k a) c R = if R = ∅ then C (baseSplit P k a c) else 0 := by
  refine rowPolynomial_ext fun z => ?_
  rw [rowPolynomial_jointSplit, show jointValue P (pullModule P k a : (jointModule P).carrier) =
    pullForms (baseValue P ((baseModule P).action (1, (-1) ^ k) a)) from rfl, pullForms_joinRoots]
  split_ifs with hR
  · rw [hR, card_empty, pow_zero, one_mul, rowPolynomial_C, ← baseSplit_apply]
    rfl
  · simp

variable (n) in
/-- The numerators of the constant: the member of a singleton. -/
def constantNumerator (K : Finset (ChartIndex (n + 2))) :
    MvPolynomial (RowIndex n) (restrictedRing (n + 1)) :=
  jointPolynomial n (if K.card = 1 then indexProd (K.map (fibreEmbedding n).toEmbedding) else 0)

theorem constantNumerator_singleton (b : ChartIndex (n + 2)) :
    constantNumerator n {b} = jointPolynomial n (X (fibreEmbedding n b)) := by
  simp [constantNumerator, indexProd]

/-- **The constant in coordinates.** -/
theorem isRowClass_constant :
    IsRowClass (jointSplit P) (baseSplit P 1) (pullModule P 1) (constantClass P)
      (constantNumerator n) where
  splitBase_smul := baseSplit_smul P 1
  split_map := jointSplit_pullModule P 1
  split_class K m c R := by
    rw [constantClass, constantNumerator, Finset.card_map]
    split_ifs
    · exact (isRowModel_rowLevels P).split_smul _ m c R
    · simp

variable (n) in
/-- The numerators of the class of the fibres. -/
def fibreNumerator (K : Finset (ChartIndex (n + 2))) :
    MvPolynomial (RowIndex n) (restrictedRing (n + 1)) :=
  if hK : K.card = n + 2 then C (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1) else 0

theorem fibreNumerator_of_card {K : Finset (ChartIndex (n + 2))} (hK : K.card = n + 2) :
    fibreNumerator n K = C (classNumerator fun i => ofLex (K.orderEmbOfFin hK i).1) :=
  dif_pos hK

theorem rowPolynomial_fibreNumerator (K : Finset (ChartIndex (n + 2))) :
    (rowPolynomial n (fibreNumerator n K)).1 = (classFn K : RowPoint n → ℂ) := by
  funext z
  show _ = classFunction K z
  rw [fibreNumerator, classFunction]
  split_ifs
  · rw [rowPolynomial_C]
    rfl
  · simp

/-- **The class of the fibres in coordinates.** -/
theorem isRowClass_fibreClass :
    IsRowClass (jointSplit P) (baseSplit P (n + 2)) (pullModule P (n + 2)) (fibreClass P)
      (fibreNumerator n) where
  splitBase_smul := baseSplit_smul P (n + 2)
  split_map := jointSplit_pullModule P (n + 2)
  split_class K m c R := by
    refine rowPolynomial_ext fun z => ?_
    rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, rowPolynomial_fibreNumerator,
      rowPolynomial_jointSplit,
      rowPolynomial_jointSplit]
    have hK : fibrePart (K.map (fibreEmbedding n).toEmbedding) = K := by
      ext b
      simp [fibrePart]
    rw [fibreClass, Finset.card_map]
    split_ifs with h
    · rw [hK, show jointValue P (invariantScalars P (classFn K) m) (joinRoots c.1 R) z =
        (classFn K : RowPoint n → ℂ) z • jointValue P m (joinRoots c.1 R) z from rfl,
        map_smul, smul_eq_mul]
      ring
    · rw [classFn_eq_zero h]
      simp

end OblomkovRozansky.Markov
