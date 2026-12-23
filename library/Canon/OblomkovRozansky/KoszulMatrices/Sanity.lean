import Canon.FurtherTheory.OblomkovRozansky.KnorrerFunctor.Sanity
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Twist
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.ColumnSwap
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FixedPointFibre
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KeepingEigenvectors
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.OddEigenvalues
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PrintedColumns
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.UnitTwist
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.Lemmas.FurtherNotions.KnorrerMatrix.AnyValue
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrandValue
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ChangeExamples
import Canon.Lemmas.StatementNotions.OblomkovRozansky.FactorizationRelations
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixChanges
import Canon.Models.FurtherTheory.OblomkovRozansky.TwoStrands
import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.Generators.Sanity
import Canon.OblomkovRozansky.KoszulMatrices
import Canon.OblomkovRozansky.KoszulMatrices.Presentation.Sanity
import Canon.OblomkovRozansky.ReducedSpace.Sanity

/-!
# Tests of the Koszul matrices of the unit and of the crossings

On two strands the unit has the matrix of p.77 and the negative crossing the one that p.78 prints
for `C_+`, with the degrees given there, and the corrections are the printed derivations.  On three
strands a crossing changes one row only, and on the parabolic of its two strands its rows are those
of two strands.  In rank one the trivial factorization is the unit.

Every choice that the matrices leave open gives the same objects up to homotopy, and with
convolution these satisfy the relations of the braid group.

On two strands the value of the Knörrer functor on the matrix of the unit on p.67 is the unit.  With
the entry of `g` in the second column the value is not the unit, and neither is it in another
degree.  On the matrix of the crossing on p.67 the value is the positive crossing, up to a degree.
It is the negative one after a twist by characters of the tori, and in no degree without this twist.

Read on `𝒳_2`, the matrices printed on p.65 and p.67 have the entries of `u` in the first column.
They belong to the same factorizations with shifted parities and weights, and on two strands none of
their twists is the unit.

For matrices on dual generators with linear changes along the unipotent radicals, a correction may
raise the exterior degree and may not lower it, and the changes express the derivatives of the
equations by the equations.
-/

noncomputable section

open Matrix MatrixFactorization CategoryTheory FurtherTheory

namespace OblomkovRozansky.KoszulMatricesSanity

open FurtherTheory.TwoStrands GeneratorsSanity KoszulPresentationSanity ReducedSpaceSanity
open FurtherNotions.KnorrerMatrix

section Predicate

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The factorization of a matrix with `m` rows has rank `2 ^ m`. -/
theorem finrank_matrix {a b : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ} {X : MixedFactorization S F}
    (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) :
    Module.finrank ℂ X.carrier = 2 ^ Fintype.card ι :=
  finrank_of_isKoszulStabilisation h.isKoszulStabilisation

/-- The projection to the bottom has the weight of the bottom and kills all corrections. -/
theorem exists_projection {a b : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ} {X : MixedFactorization S F}
    (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) :
    ∃ π : X.carrier →ₗ[ℂ] ℂ, π ≠ 0 ∧
      (∀ s v, π (X.rep (strongIncl G n ℓ s) v) = (χ₀ s : ℂ) * π v) ∧
      ∀ T, T ≠ ∅ → ∀ z v, π (X.diff T z v) = 0 := by
  classical
  obtain ⟨e, he, -, -, hT⟩ := h.correction_eq_zero
  refine ⟨e.coord ∅, fun h0 => ?_, fun s => ?_, fun T hT' z => ?_⟩
  · simpa using LinearMap.congr_fun h0 (e ∅)
  · refine fun v => LinearMap.congr_fun (f := e.coord ∅ ∘ₗ X.rep (strongIncl G n ℓ s))
      (g := (χ₀ s : ℂ) • e.coord ∅) (e.ext fun A => ?_) v
    rcases eq_or_ne A ∅ with rfl | hA
    · simp [he, strongProj_strongIncl]
    · simp [he, hA]
  · refine fun v => LinearMap.congr_fun (f := e.coord ∅ ∘ₗ X.diff T z) (g := 0)
      (e.ext fun A => ?_) v
    simpa using hT T hT' z A ∅ (Or.inr rfl)

/-- At a common zero of the equations where some second entry is not zero, the differential moves
the bottom, which is an eigenvector of its weight. -/
theorem exists_bottom_moved {a b : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ} {X : MixedFactorization S F}
    (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) :
    ∃ w : X.carrier, (∀ s, X.rep (strongIncl G n ℓ s) w = (χ₀ s : ℂ) • w) ∧
      ∀ z, (∀ k, a k z = 0) → (∃ k, b k z ≠ 0) → X.diff ∅ z w ≠ 0 := by
  obtain ⟨e, he, -, hd, -⟩ := h.correction_eq_zero
  refine ⟨e ∅, fun s => by simpa [strongProj_strongIncl] using he (strongIncl G n ℓ s) ∅,
    fun z ha ⟨k, hk⟩ h0 => hk ?_⟩
  have h := hd z ∅ {k}
  rw [h0, map_zero] at h
  simpa [koszulCoeff, Forms.shuffle] using h.symm

omit [Fintype ι] in
/-- Both contraction and multiplication between the bottom and a generator, without sign. -/
theorem coefficient_bottom (a b : ι → S.Point → ℂ) (z : S.Point) (k : ι) :
    koszulCoeff a z ∅ {k} + koszulCoeff b z {k} ∅ = b k z ∧
      koszulCoeff a z {k} ∅ + koszulCoeff b z ∅ {k} = a k z := by
  simp [koszulCoeff, Forms.shuffle]

/-- Elements with trivial diagonals and `T_sc` part fix the whole carrier. -/
theorem unipotent_fixes {a b : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ} {X : MixedFactorization S F}
    (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) {g : EquivGroup G n ℓ}
    (hg : strongProj G n ℓ g = 1) (v : X.carrier) : X.rep g v = v := by
  rw [h.rep_eq_id hg, LinearMap.id_apply]

/-- The changes of the generators express the derivatives of the equations by the equations. -/
theorem changes_relation {a b : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ} {X : MixedFactorization S F}
    (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) :
    ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
      (∀ z k, e.repr (X.diff ∅ z (e {k})) ∅ = a k z) ∧
      ∀ r k z, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (a k) z =
        ∑ j, e.repr (X.diff {r} z (e {k})) {j} * a j z := by
  obtain ⟨e, -, hbot, c, hc, hrel⟩ := h.exists_changes
  exact ⟨e, hbot, fun r k z => by simp only [hrel, hc]⟩

/-- If the product of all generators is even and invariant, it is the source's `K`, which is free on
the generators dual to these. -/
theorem source_presentation {a b : ι → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
    {X : MixedFactorization S F}
    (h : IsKoszulMatrixFactorization a b χ (fun s => ∏ k, (χ k s)⁻¹) (Fintype.card ι) X) :
    ∃ P : KoszulPresentation a b (weightAction χ) X, P.IsNormalised Finset.univ := by
  have hP := h.exists_koszulPresentation (R := Finset.univ)
    (fun s => by rw [← Finset.prod_mul_distrib]; simp) (by simp)
  rwa [show (fun k => if k ∈ Finset.univ then a k else b k) = a by simp,
    show (fun k => if k ∈ Finset.univ then b k else a k) = b by simp,
    show (fun k => if k ∈ Finset.univ then χ k else (χ k)⁻¹) = χ by simp] at hP

/-- On one generator a change is its matrix; on two it passes the other generator with a sign,
`θ₀θ₁ ↦ c₀₂ θ₂θ₁ = -c₀₂ θ₁θ₂`. -/
theorem derivation_values (c : Fin 3 → Fin 3 → S.Point → ℂ) (z : S.Point) :
    FurtherTheory.derivationCoeff c z {0} {2} = c 0 2 z ∧
      FurtherTheory.derivationCoeff c z {0, 1} {1, 2} = -c 0 2 z ∧
      FurtherTheory.derivationCoeff c z {0, 1} {0, 1} = c 0 0 z + c 1 1 z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp +decide [FurtherTheory.derivationCoeff, Fin.sum_univ_three, Forms.shuffle]

end Predicate

section Plane

/-- The factorization `(x, y)` of `x y` is that of the Koszul matrix with these columns. -/
theorem plane_matrix :
    IsKoszulMatrixFactorization (fun (_ : Fin 1) => first) (fun _ => second)
      (fun _ s => s.2.2.2) (fun _ => 1) 0 planeKoszul := by
  let b : Fin 2 ≃ Finset (Fin 1) :=
    { toFun := ![{0}, ∅]
      invFun := fun A => if A = ∅ then 1 else 0
      left_inv := by decide
      right_inv := by decide }
  let e : Module.Basis (Finset (Fin 1)) ℂ (ℂ × ℂ) := (Module.Basis.finTwoProd ℂ).reindex b
  have hA : ∀ A : Finset (Fin 1), A = ∅ ∨ A = {0} := by decide
  have e0 : e ∅ = (0, 1) := by simp [e, b]
  have e1 : e {0} = (1, 0) := by simp [e, b]
  have r : ∀ v : ℂ × ℂ, e.repr v {0} = v.1 ∧ e.repr v ∅ = v.2 := fun v => by
    simp only [e, Module.Basis.repr_reindex_apply]
    exact ⟨rfl, rfl⟩
  have key : ∀ h A, lineRep h (e A) =
      (((1 : ℂˣ) * ∏ _a ∈ A, (strongProj Unit 0 0 h).2.2.2 : ℂˣ) : ℂ) • e A := fun h A => by
    rcases hA A with rfl | rfl <;> simp [e0, e1, lineRep, strongProj_apply]
  have key' : ∀ A, (LinearMap.prodMap (-LinearMap.id) LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) (e A) =
      (-1 : ℂ) ^ (0 + A.card) • e A := fun A => by
    rcases hA A with rfl | rfl <;> simp [e0, e1]
  refine ⟨fun z => by simp, e, fun h A => key h A, fun A => key' A, fun z A A' => ?_,
    fun r => isEmptyElim r, fun r => isEmptyElim r, fun T hT => absurd hT ?_⟩
  swap
  · simp [Finset.eq_empty_of_isEmpty T]
  change e.repr (Forms.single ∅ (fun w => LinearMap.prod (second w • LinearMap.snd ℂ ℂ ℂ)
    (first w • LinearMap.fst ℂ ℂ ℂ)) (∅ : Finset (Root 0 0)) z (e A)) A' = _
  rw [Forms.single_apply_self]
  rcases hA A with rfl | rfl <;> rcases hA A' with rfl | rfl <;>
    simp [r, e0, e1, koszulCoeff, Forms.shuffle]

/-- With the columns exchanged and the same characters it is not the one of `(y, x)`. -/
theorem plane_exchanged_not :
    ¬ IsKoszulMatrixFactorization (fun (_ : Fin 1) => second) (fun _ => first)
      (fun _ s => s.2.2.2) (fun _ => 1) 0 planeKoszul := by
  intro hX
  obtain ⟨e, he, -, hd, -⟩ := hX.correction_eq_zero
  let s : StrongGroup Unit 0 0 := (1, 1, 1, Units.mk0 2 two_ne_zero)
  let z : plane.Point := ((1, 0) : ℂ × ℂ)
  have key : ∀ v : ℂ × ℂ, lineRep (strongIncl Unit 0 0 s) v = v →
      LinearMap.prod (second z • LinearMap.snd ℂ ℂ ℂ) (first z • LinearMap.fst ℂ ℂ ℂ) v = 0 :=
    fun v hv => by
      have h2 : (2 : ℂ) * v.1 = v.1 := congrArg Prod.fst hv
      have h1 : v.1 = 0 := by linear_combination h2
      ext <;> simp [h1, z, first, second]
  have h2 : planeKoszul.diff ∅ z (e ∅) = 0 := by
    show (Forms.single ∅ (fun w => LinearMap.prod (second w • LinearMap.snd ℂ ℂ ℂ)
      (first w • LinearMap.fst ℂ ℂ ℂ)) (∅ : Finset (Root 0 0)) z (e ∅) : ℂ × ℂ) = 0
    rw [Forms.single_apply_self]
    exact key _ ((he (strongIncl Unit 0 0 s) ∅).trans (by simp))
  have h := hd z ∅ {0}
  rw [h2, map_zero, (coefficient_bottom (fun _ : Fin 1 => second) (fun _ => first) z 0).1] at h
  exact zero_ne_one (α := ℂ) h

/-- On dual generators the columns stand the other way round. -/
theorem plane_dual :
    Nonempty (KoszulPresentation (fun (_ : Fin 1) => second) (fun _ => first)
      (weightAction fun _ s => s.2.2.2⁻¹) planeKoszul) :=
  let ⟨P, _⟩ := plane_matrix.exists_koszulPresentation (R := ∅) (by simp) (by simp)
  ⟨P⟩

end Plane

section Corrections

/-- A matrix of zeros admits a correction that raises the exterior degree, with no change of the
generators. -/
theorem raising_matrix :
    IsKoszulMatrixFactorization (fun (_ : Fin 2) (_ : rootPoint.Point) => (0 : ℂ)) (fun _ _ => 0)
      (fun a s => raisingChar a s) (fun _ => 1) 0 raisingObject := by
  have hle : ∀ T z (A A' : Finset (Fin 2)), A'.card ≤ A.card →
      raisingField T z (Pi.single A (1 : ℂ)) A' = 0 := fun T z A A' hA => by
    rcases rootForms_cases T with rfl | rfl
    · simp [raisingField_empty]
    · rw [raisingField_root]
      by_cases h : A = ∅
      · subst h
        obtain rfl : A' = ∅ := Finset.card_eq_zero.1 (by simpa using hA)
        exact Pi.single_eq_of_ne Finset.univ_nonempty.ne_empty.symm _
      · simp [Pi.single_apply, Ne.symm h]
  refine ⟨fun z => by simp, Pi.basisFun ℂ (Finset (Fin 2)), fun h A => ?_, fun A => ?_,
    fun z A A' => ?_, 0, fun r z A A' hA => ?_, fun T _ z A A' hA => ?_⟩
  · show raisingRep h (Pi.basisFun ℂ (Finset (Fin 2)) A) = ((1 * ∏ a ∈ A,
      raisingChar a (strongProj Unit 2 1 h) : ℂˣ) : ℂ) • Pi.basisFun ℂ (Finset (Fin 2)) A
    rw [Pi.basisFun_apply, raisingRep, diagRep_single]
    simp [MonoidHom.finsetProd_apply]
  · show diagSign Finset.card (Pi.basisFun ℂ (Finset (Fin 2)) A) =
      (-1 : ℂ) ^ (0 + A.card) • Pi.basisFun ℂ (Finset (Fin 2)) A
    rw [Pi.basisFun_apply, zero_add]
    exact diagSign_single A
  · show (Pi.basisFun ℂ (Finset (Fin 2))).repr
      (raisingField ∅ z (Pi.basisFun ℂ (Finset (Fin 2)) A)) A' = _
    rw [raisingField_empty]
    simp [koszulCoeff]
  · rw [show FurtherTheory.derivationCoeff (S := rootPoint) ((0 : Root 2 1 → Fin 2 → Fin 2 →
      rootPoint.Point → ℂ) r) z A A' = 0 by simp [FurtherTheory.derivationCoeff]]
    show (Pi.basisFun ℂ (Finset (Fin 2))).repr
      (raisingField {r} z (Pi.basisFun ℂ (Finset (Fin 2)) A)) A' = 0
    rw [Pi.basisFun_apply, Pi.basisFun_repr, hle _ z A A' hA]
  · show (Pi.basisFun ℂ (Finset (Fin 2))).repr
      (raisingField T z (Pi.basisFun ℂ (Finset (Fin 2)) A)) A' = 0
    rw [Pi.basisFun_apply, Pi.basisFun_repr, hle _ z A A' hA]

/-- This matrix presents it, although its correction is not zero. -/
theorem correction_presented :
    Nonempty (KoszulPresentation (fun (_ : Fin 2) (_ : rootPoint.Point) => (0 : ℂ)) (fun _ _ => 0)
        (weightAction fun a s => (raisingChar a s)⁻¹) raisingObject) ∧
      raisingObject.diff {onlyRoot} ≠ 0 := by
  obtain ⟨P, -⟩ := raising_matrix.exists_koszulPresentation (R := ∅) (by simp) (by simp)
  refine ⟨⟨P⟩, fun h => ?_⟩
  have h1 := congrFun (LinearMap.congr_fun (congrFun h ()) (Pi.single ∅ 1 : Finset (Fin 2) → ℂ))
    Finset.univ
  change raisingField {onlyRoot} () (Pi.single ∅ 1) Finset.univ = 0 at h1
  have h2 := (congrFun (raisingField_root () (Pi.single ∅ 1)) Finset.univ).symm.trans h1
  simp at h2

/-- The same object is not that of the matrix with second column one: there is no differential
without forms. -/
theorem raising_column_not :
    ¬ IsKoszulMatrixFactorization (fun (_ : Fin 2) (_ : rootPoint.Point) => (0 : ℂ))
      (fun _ _ => 1) (fun a s => raisingChar a s) (fun _ => 1) 0 raisingObject := by
  intro hX
  obtain ⟨e, -, -, hd, -⟩ := hX.correction_eq_zero
  let z : rootPoint.Point := ()
  have h := hd z ∅ {0}
  rw [show raisingObject.diff ∅ z (e ∅) = 0 from
    (congrFun (LinearMap.congr_fun (congrFun raisingField_empty z) (e ∅)) ·) |> funext, map_zero,
    (coefficient_bottom (fun (_ : Fin 2) (_ : rootPoint.Point) => (0 : ℂ)) (fun _ _ => 1) z 0).1]
    at h
  exact zero_ne_one (α := ℂ) h

/-- An element on which the product of the two characters of `T × T_sc` and each of them are
different from one. -/
def separating : StrongGroup Unit 2 1 :=
  (1, fun _ j => if j = 0 then Units.mk0 3 three_ne_zero else 1, Units.mk0 2 two_ne_zero, 1)

theorem raisingRep_separating (v : Finset (Fin 2) → ℂ) (B : Finset (Fin 2)) :
    raisingRep (strongIncl Unit 2 1 separating) v B =
      (if B = ∅ then 1 else if B = {0} then 2 else if B = {1} then 3 / 2 else 3) * v B := by
  have hB : B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {0, 1} := by revert B; decide
  have h01 : ({0, 1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  rcases hB with rfl | rfl | rfl | rfl <;>
    simp [raisingRep, strongProj_strongIncl, raisingChar, separating, h01,
      div_eq_inv_mul]

/-- Read from the top, with inverse characters, the same correction lowers the exterior degree
and ends at the bottom: this is no factorization of the matrix of zeros. -/
theorem lowering_correction_not :
    ¬ IsKoszulMatrixFactorization (fun (_ : Fin 2) (_ : rootPoint.Point) => (0 : ℂ))
      (fun _ _ => 0) (fun a s => (raisingChar a s)⁻¹)
      (fun s => ∏ a : Fin 2, raisingChar a s) 0 raisingObject := by
  intro hX
  obtain ⟨e, he, -, -, hT⟩ := hX.correction_eq_zero
  let z : rootPoint.Point := ()
  let f : Finset (Fin 2) → Finset (Fin 2) → ℂ := fun A => e A
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hch : ∀ A, raisingRep (strongIncl Unit 2 1 separating) (f A) =
      (((∏ a : Fin 2, raisingChar a separating) * ∏ a ∈ A, (raisingChar a separating)⁻¹ :
        ℂˣ) : ℂ) • f A := fun A => by
    have h := he (strongIncl Unit 2 1 separating) A
    rw [strongProj_strongIncl] at h
    exact h
  have c : (∏ a : Fin 2, (raisingChar a separating : ℂ)) = 3 := by
    simp [Fin.prod_univ_two, raisingChar, separating]
  have hB : ∀ B : Finset (Fin 2), B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {0, 1} := by decide
  have h01 : ({0, 1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have htop : ∀ B, B ≠ ∅ → f Finset.univ B = 0 := fun B hB0 => by
    have h := congrFun (hch Finset.univ) B
    rw [raisingRep_separating, Finset.prod_inv_distrib, mul_inv_cancel, Units.val_one, one_smul]
      at h
    rcases hB B with rfl | rfl | rfl | rfl
    · exact absurd rfl hB0
    · simp at h; linear_combination h
    · simp at h; linear_combination (2 : ℂ) * h
    · simp [h01] at h; linear_combination (1 / 2 : ℂ) * h
  have hbot : ∀ B, B ≠ Finset.univ → f ∅ B = 0 := fun B hB1 => by
    have h := congrFun (hch ∅) B
    rw [raisingRep_separating, Finset.prod_empty, mul_one, Units.coe_prod, c, Pi.smul_apply,
      smul_eq_mul] at h
    rcases hB B with rfl | rfl | rfl | rfl
    · simp at h; linear_combination (-1 / 2 : ℂ) * h
    · simp at h; exact h
    · simp at h; norm_num at h; exact h
    · exact absurd hu.symm hB1
  have h1 : f Finset.univ ∅ ≠ 0 := fun h =>
    e.ne_zero Finset.univ (funext fun B => if hB : B = ∅ then hB ▸ h else htop B hB)
  have h2 : f ∅ Finset.univ ≠ 0 := fun h =>
    e.ne_zero ∅ (funext fun B => if hB : B = Finset.univ then hB ▸ h else hbot B hB)
  have hd : raisingObject.diff {onlyRoot} z (e Finset.univ) =
      (f Finset.univ ∅ / f ∅ Finset.univ) • e ∅ := by
    show raisingField {onlyRoot} z (f Finset.univ) = (f Finset.univ ∅ / f ∅ Finset.univ) • f ∅
    rw [raisingField_root]
    funext B
    by_cases hB : B = Finset.univ
    · subst hB; simp [h2]
    · simp [hB, hbot B hB]
  have h := hT {onlyRoot} (Finset.singleton_ne_empty _) z Finset.univ ∅ (Or.inr rfl)
  rw [hd, map_smul, e.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one] at h
  exact div_ne_zero h1 h2 h

open ChangeExamples

/-- The correction `θ₀θ₂ ↦ θ₁θ₂`, `θ₀ ↦ θ₁` with one form is the derivation of a change of the
generators and is allowed. -/
theorem changes_allowed :
    IsKoszulMatrixFactorization (fun (_ : Fin 3) (_ : (pointSpace 2).Point) => (0 : ℂ))
      (fun _ _ => 0) (fun k s => keepingChar 2 k s) (fun _ => 1) 0
      (keepingObject 2 odd_two 1) := by
  have hu : (Finset.univ : Finset (Root 2 1)) = {onlyRoot} := by decide
  have hA : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
      A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by decide
  refine ⟨fun z => by simp, Pi.basisFun ℂ (Finset (Fin 3)), fun h A => ?_, fun A => ?_,
    fun z A A' => ?_, fun _ k j _ => if k = 0 ∧ j = 1 then 1 else 0,
    fun r z A A' hle => ?_, fun T hT => absurd hT (not_lt.2 ?_)⟩
  · show keepingRep 2 h (Pi.basisFun ℂ (Finset (Fin 3)) A) = ((1 * ∏ k ∈ A,
      keepingChar 2 k (strongProj Unit 2 1 h) : ℂˣ) : ℂ) • Pi.basisFun ℂ (Finset (Fin 3)) A
    rw [Pi.basisFun_apply, keepingRep, diagRep_single]
    simp [MonoidHom.finsetProd_apply]
  · show diagSign Finset.card (Pi.basisFun ℂ (Finset (Fin 3)) A) =
      (-1 : ℂ) ^ (0 + A.card) • Pi.basisFun ℂ (Finset (Fin 3)) A
    rw [Pi.basisFun_apply, zero_add]
    exact diagSign_single A
  · show (Pi.basisFun ℂ (Finset (Fin 3))).repr
      (keepingField 2 1 ∅ z (Pi.basisFun ℂ (Finset (Fin 3)) A)) A' = _
    rw [keepingField, Forms.single_apply_ne (by simp [hu])]
    simp [koszulCoeff]
  · show (Pi.basisFun ℂ (Finset (Fin 3))).repr
      (keepingField 2 1 {r} z (Pi.basisFun ℂ (Finset (Fin 3)) A)) A' = _
    rw [keepingField, hu, eq_onlyRoot r, Forms.single_apply_self, Pi.basisFun_apply,
      Pi.basisFun_repr, keepingMap_apply]
    rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hA A' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp +decide [FurtherTheory.derivationCoeff, Fin.sum_univ_three, Forms.shuffle]
  · exact T.card_le_univ.trans (by decide)

/-- With one form, `θ₀θ₂ ↦ θ₁θ₂` alone keeps the exterior degree and is no derivation. -/
theorem changes_not_derivation :
    ¬ IsKoszulMatrixFactorization (fun (_ : Fin 3) (_ : (pointSpace 2).Point) => (0 : ℂ))
      (fun _ _ => 0) (fun k s => keepingChar 2 k s) (fun _ => 1) 0
      (keepingObject 2 odd_two 0) := by
  rintro ⟨-, e, he, -, -, c, hone, -⟩
  have hu : (Finset.univ : Finset (Root 2 1)) = {onlyRoot} := by decide
  have he' := exists_scalar_single keeping_two_injective e fun A B => keeping_eigen
    (by have h := he (strongIncl Unit 2 1 (keepingPoint 2)) A
        simp only [strongProj_strongIncl] at h
        exact h) B
  have hd : ∀ v : Finset (Fin 3) → ℂ,
      (keepingObject 2 odd_two 0).diff {onlyRoot} () v = keepingMap 0 v := fun v => by
    show keepingField 2 0 {onlyRoot} () v = _
    rw [keepingField, hu, Forms.single_apply_self]
  let f : Module.Basis (Finset (Fin 3)) ℂ (Finset (Fin 3) → ℂ) := e
  have h1 : f.repr (keepingMap 0 (f {0})) {1} =
      FurtherTheory.derivationCoeff (c onlyRoot) () {0} {1} := by
    rw [← hd]
    exact hone onlyRoot () {0} {1} (by decide)
  have h2 : f.repr (keepingMap 0 (f {0, 2})) {1, 2} =
      FurtherTheory.derivationCoeff (c onlyRoot) () {0, 2} {1, 2} := by
    rw [← hd]
    exact hone onlyRoot () {0, 2} {1, 2} (by decide)
  have r1 := ((he' {1}).2.2 (keepingMap 0 (f {0}))).symm.trans h1
  have r2 := ((he' {1, 2}).2.2 (keepingMap 0 (f {0, 2}))).symm.trans h2
  rw [keepingMap_apply] at r1 r2
  simp +decide [FurtherTheory.derivationCoeff, Fin.sum_univ_three, Forms.shuffle] at r1 r2
  have r3 := r2.trans r1.symm
  exact div_ne_zero (he' {0, 2}).2.1 (he' {1, 2}).2.1 r3

/-- With three forms, a correction that keeps the exterior degree is not allowed. -/
theorem higher_keeping_not :
    ¬ IsKoszulMatrixFactorization (fun (_ : Fin 3) (_ : (pointSpace 3).Point) => (0 : ℂ))
      (fun _ _ => 0) (fun k s => keepingChar 3 k s) (fun _ => 1) 0
      (keepingObject 3 odd_three 1) := by
  rintro ⟨-, e, he, -, -, c, -, hmore⟩
  have he' := exists_scalar_single keeping_three_injective e fun A B => keeping_eigen
    (by have h := he (strongIncl Unit 3 1 (keepingPoint 3)) A
        simp only [strongProj_strongIncl] at h
        exact h) B
  have hd : ∀ v : Finset (Fin 3) → ℂ,
      (keepingObject 3 odd_three 1).diff Finset.univ () v = keepingMap 1 v := fun v => by
    show keepingField 3 1 Finset.univ () v = _
    rw [keepingField, Forms.single_apply_self]
  let f : Module.Basis (Finset (Fin 3)) ℂ (Finset (Fin 3) → ℂ) := e
  have h : f.repr (keepingMap 1 (f {0, 2})) {1, 2} = 0 := by
    rw [← hd]
    exact hmore Finset.univ (by decide) () {0, 2} {1, 2} (by decide)
  have r := ((he' {1, 2}).2.2 (keepingMap 1 (f {0, 2}))).symm.trans h
  rw [keepingMap_apply, if_pos rfl] at r
  exact div_ne_zero (he' {0, 2}).2.1 (he' {1, 2}).2.1 r

/-- Reading the monomials with `θ₀` as the bottom, the same correction raises the exterior degree by
two.  This is allowed for corrections with any number of forms. -/
theorem raising_allowed {n : ℕ} (hn : Odd (Fintype.card (Root n 1))) :
    IsKoszulMatrixFactorization (fun (_ : Fin 3) (_ : (pointSpace n).Point) => (0 : ℂ))
      (fun _ _ => 0) (fun k s => if k = 0 then (keepingChar n 0 s)⁻¹ else keepingChar n k s)
      (fun s => keepingChar n 0 s) 1 (keepingObject n hn 1) := by
  have hA : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
      A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by decide
  obtain ⟨σ, h0, h1, h2, h3, h4, h5, h6, h7⟩ : ∃ σ : Equiv.Perm (Finset (Fin 3)),
      σ ∅ = {0} ∧ σ {0} = ∅ ∧ σ {1} = {0, 1} ∧ σ {2} = {0, 2} ∧ σ {0, 1} = {1} ∧
        σ {0, 2} = {2} ∧ σ {1, 2} = {0, 1, 2} ∧ σ {0, 1, 2} = {1, 2} :=
    ⟨Function.Involutive.toPerm (symmDiff · {0}) fun A => symmDiff_symmDiff_cancel_right {0} A,
      by decide⟩
  let e : Module.Basis (Finset (Fin 3)) ℂ (Finset (Fin 3) → ℂ) := (Pi.basisFun ℂ _).reindex σ.symm
  have he A : e A = Pi.single (σ A) 1 := by simp [e]
  have hr (v : Finset (Fin 3) → ℂ) A : e.repr v A = v (σ A) := by simp [e]
  have hT T z (A A' : Finset (Fin 3)) (hle : A'.card ≤ A.card) :
      e.repr (keepingField n 1 T z (e A)) A' = 0 := by
    by_cases hu : T = Finset.univ
    · subst hu
      rw [hr, keepingField, Forms.single_apply_self, he, keepingMap_apply]
      rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hA A' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hle (by decide) | simp +decide [*]
    · rw [keepingField, Forms.single_apply_ne hu]
      simp
  refine ⟨fun z => by simp, e, fun h A => ?_, fun A => ?_, fun z A A' => ?_, 0,
    fun r z A A' hle => (hT _ z A A' hle).trans (by simp [FurtherTheory.derivationCoeff]),
    fun T _ => hT T⟩
  · show keepingRep n h (e A) = (_ : ℂ) • e A
    rw [he, keepingRep, diagRep_single]
    congr 1
    rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [*]
  · show diagSign Finset.card (e A) = (_ : ℂ) • e A
    rw [he, diagSign_single]
    rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [*]
  · show e.repr (keepingField n 1 ∅ z (e A)) A' = _
    have hu : (∅ : Finset (Root n 1)) ≠ Finset.univ := fun h =>
      hn.pos.ne (by rw [← Finset.card_univ, ← h, Finset.card_empty])
    rw [keepingField, Forms.single_apply_ne hu]
    simp [koszulCoeff]

/-- A representation in which the transvections move the generators is not that of a Koszul
matrix: they act on the generators through the corrections only. -/
theorem shearing_not :
    ¬ IsKoszulMatrixFactorization (fun (_ : Fin 2) (_ : (pointSpace 2).Point) => (0 : ℂ))
      (fun _ _ => 0) (fun k s => shearingChar k s) (fun _ => 1) 0 shearingObject := fun h => by
  have h1 := congrFun (unipotent_fixes h (strongProj_rootSubgroup onlyRoot 1)
    (Pi.single {0} 1 : Finset (Fin 2) → ℂ)) {1}
  change shearingRep (rootSubgroup onlyRoot 1) (Pi.single {0} 1) {1} = _ at h1
  simp [shearingRep, shearingEntry, rootSubgroup, onlyRoot, transvection] at h1

end Corrections

section Generators

variable {n : ℕ}

/-- In rank one the trivial factorization is that of the empty matrix of the unit. -/
theorem hasUnitMatrix_trivial : HasUnitMatrix trivialFactorization := by
  obtain ⟨e, he, hs, -, -⟩ := isUnitFactorization_trivial
  refine hasUnitMatrix_of_basis (b := 0) (fun h A => ?_) hs (fun z A A' => ?_)
    (fun T hT => absurd (Finset.eq_empty_of_isEmpty T) hT) fun k => isEmptyElim k
  · rw [← he (strongProj _ 1 2 h) A]
    rfl
  · rw [show trivialFactorization.diff ∅ z (e A) = 0 from rfl, map_zero,
      Finset.eq_empty_of_isEmpty A, Finset.eq_empty_of_isEmpty A']
    simp [koszulCoeff]

/-- The matrix of the unit is of this kind, with all its `n (n - 1)` equations contracted. -/
theorem unit_matrix (n : ℕ) :
    ∃ b, ∃ X : MixedFactorization (configurationSpace n 2) (potential n), HasUnitMatrix X ∧
      IsKoszulMatrixFactorization unitRow b unitRowWeight unitBottom (lowerCount n) X := by
  obtain ⟨b, hF, hx, X, e, he, hs, hd, c, hone, hmore⟩ := exists_unit_koszulMatrix n
  refine ⟨b, X, hasUnitMatrix_of_basis he hs hd (correction_eq_zero_of_changes hone hmore) hx,
    hF, e, he, hs, hd, c, fun r z A A' hA => ?_, hmore⟩
  rw [hone r z A A' hA, FurtherTheory.derivationCoeff_eq_extInt]

/-- On the slice `g₁ = 1` the equations of the unit are the entries of `X` and of `g = g₂`, and the
second column at `X` is `Y₁ - g Y₂ g⁻¹`. -/
theorem on_slice (z : (configurationSpace n 2).Point) (hz : z.g 0 = 1) :
    (∀ k : Root n 2, unitRow k z =
        if k.copy = 0 then z.X k.col k.row else (z.g 1).val k.col k.row) ∧
      ∀ p q, framedColumn p q z = (z.Y 0 - (z.g 1).val * z.Y 1 * ((z.g 1)⁻¹).val) p q := by
  refine ⟨fun k => ?_, fun p q => ?_⟩
  · simp [unitRow, framedX, transition, hz]
  · simp [framedColumn, transition, inverseTransition, hz]

/-- Away from the slice they are those at its translate to the slice. -/
theorem translate_invariant (g : GL (Fin n) ℂ) (k : Root n 2) (p q : Fin n)
    (z : (configurationSpace n 2).Point) :
    unitRow k (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = unitRow k z ∧
      framedColumn p q (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = framedColumn p q z :=
  ⟨(BorelSpace.mem_leftInvariants.1 (unitRow_mem k)).2 g z,
    (BorelSpace.mem_leftInvariants.1 (framedColumn_mem p q)).2 g z⟩

/-- The rows of the unit pair to `W₁ = tr (X̃₋₋ (Y₁ - u Y₂ u⁻¹))` and to `W₂ = W - W₁`, minus the
pairing of the rest of `X̃` with `u Y₂ u⁻¹`. -/
theorem unit_blocks (n : ℕ) :
    ∃ β : Root n 2 → (configurationSpace n 2).Point → ℂ,
      Nonempty (KoszulPresentation
        (fun k => if k.copy = 0 then fun z => framedX z k.col k.row else β k)
        (fun k => if k.copy = 0 then framedColumn k.row k.col
          else fun z => transition z k.col k.row)
        (weightAction unitWeight) (unitMatrixFactorization n)) ∧
      ∀ z, ∑ k : Root n 2 with k.copy = 1, β k z * transition z k.col k.row =
        -∑ p, ∑ q, (if q ≤ p then framedX z q p else 0) *
          (transition z * z.Y 1 * inverseTransition z) p q := by
  obtain ⟨β, P, -⟩ := hasUnitMatrix_unitMatrixFactorization n
  refine ⟨β, ⟨P⟩, fun z => ?_⟩
  have h := (P.sum_mul z).trans (potential_eq z)
  rw [sum_root_two, upperPart_apply] at h
  refine (Finset.sum_congr rfl fun k hk => ?_).trans (add_left_cancel ((congrArg (· + _)
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)).trans h))
  · have hk : k.copy = 1 := (Finset.mem_filter.1 hk).2
    simp [hk]
  · by_cases hpq : p < q <;> simp [hpq]

/-- The zero factorization is not the unit. -/
theorem not_hasUnitMatrix_zero : ¬ HasUnitMatrix zeroFactorization := fun h =>
  not_isUnitFactorization_zero h.isUnitFactorization

/-- The unit and the crossings of two strands have rank four. -/
theorem finrank_two :
    Module.finrank ℂ (unitMatrixFactorization 2).carrier = 4 ∧
      Module.finrank ℂ (negativeCrossingFactorization (n := 2) ⟨0, by decide⟩).carrier = 4 ∧
      Module.finrank ℂ (positiveCrossingFactorization (n := 2) ⟨0, by decide⟩).carrier = 4 := by
  have hc : Fintype.card (Root 2 2) = 2 := by decide
  exact ⟨(unit_two (isUnitFactorization_unitMatrixFactorization 2)).1,
    (finrank_of_isKoszulStabilisation
      (isNegativeCrossing_negativeCrossingFactorization _)).trans (by rw [hc]; rfl),
    (finrank_of_isKoszulStabilisation
      (isPositiveCrossing_positiveCrossingFactorization _)).trans (by rw [hc]; rfl)⟩

/-- The unit is a stabilisation of the structure sheaf of its equations, with an even vector of
trivial weight, to which the Knörrer functor reduces it. -/
theorem unit_is_stabilisation (n : ℕ) :
    IsUnitFactorization (unitMatrixFactorization n) ∧
      ∃ v : (unitMatrixFactorization n).carrier, v ≠ 0 ∧ (unitMatrixFactorization n).sign v = v ∧
        ∀ s, (unitMatrixFactorization n).rep (strongIncl _ n 2 s) v = v :=
  ⟨isUnitFactorization_unitMatrixFactorization n,
    unit_reduced_vector (isUnitFactorization_unitMatrixFactorization n)⟩

/-- The negative crossing is a stabilisation of its equations, with an odd reduced vector of
weight `λ⁻¹` for equal tori. -/
theorem negative_is_stabilisation (i : Fin (n - 1)) :
    IsNegativeCrossing i (negativeCrossingFactorization i) ∧
      ∃ v : (negativeCrossingFactorization i).carrier, v ≠ 0 ∧
        (negativeCrossingFactorization i).sign v = -v ∧
        ∀ s : StrongGroup (GL (Fin n) ℂ) n 2, s.2.1 0 = s.2.1 1 →
          (negativeCrossingFactorization i).rep (strongIncl _ n 2 s) v =
            (s.2.2.1 : ℂ)⁻¹ • v :=
  ⟨isNegativeCrossing_negativeCrossingFactorization i,
    (crossing_reduced_vector i).1 (isNegativeCrossing_negativeCrossingFactorization i)⟩

/-- The positive crossing is a stabilisation of the same equations with the twisted weights, with an
odd reduced vector of weight `λ⁻¹ a_i a_(i+1)⁻¹` for equal tori. -/
theorem positive_is_stabilisation (i : Fin (n - 1)) :
    IsPositiveCrossing i (positiveCrossingFactorization i) ∧
      ∃ v : (positiveCrossingFactorization i).carrier, v ≠ 0 ∧
        (positiveCrossingFactorization i).sign v = -v ∧
        ∀ s : StrongGroup (GL (Fin n) ℂ) n 2, s.2.1 0 = s.2.1 1 →
          (positiveCrossingFactorization i).rep (strongIncl _ n 2 s) v = ((s.2.2.1 : ℂ)⁻¹ *
            ((s.2.1 0 (leftStrand i) : ℂ) / s.2.1 0 (rightStrand i))) • v :=
  ⟨isPositiveCrossing_positiveCrossingFactorization i,
    (crossing_reduced_vector i).2 (isPositiveCrossing_positiveCrossingFactorization i)⟩

/-- On two strands neither crossing is a unit, and the negative one is not positive. -/
theorem two_distinct :
    ¬ IsUnitFactorization (negativeCrossingFactorization (n := 2) ⟨0, by decide⟩) ∧
      ¬ IsUnitFactorization (positiveCrossingFactorization (n := 2) ⟨0, by decide⟩) ∧
      ¬ IsPositiveCrossing (n := 2) ⟨0, by decide⟩
        (negativeCrossingFactorization (n := 2) ⟨0, by decide⟩) :=
  ⟨crossing_ne_unit _ (Or.inl (isNegativeCrossing_negativeCrossingFactorization _)),
    crossing_ne_unit _ (Or.inr (isPositiveCrossing_positiveCrossingFactorization _)),
    fun h => not_negative_and_positive _
      ⟨isNegativeCrossing_negativeCrossingFactorization _, h⟩⟩

/-- Any choice of `β` and of the corrections gives the unit, up to homotopy. -/
theorem unit_any_choice {X : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : HasUnitMatrix X) :
    Nonempty (((Quotient.functor EquivariantFactorization.homotopic).obj X :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (Quotient.functor EquivariantFactorization.homotopic).obj (unitMatrixFactorization n)) :=
  unit_unique h.isUnitFactorization (isUnitFactorization_unitMatrixFactorization n)

/-- The proposition of p.65: the unit is a unit of convolution on both sides. -/
theorem unit_law (X : ConvolutionCategory n) :
    Nonempty ((convolution n).obj ((homotopyClass n).obj (unitMatrixFactorization n), X) ≅ X) ∧
      Nonempty ((convolution n).obj (X, (homotopyClass n).obj (unitMatrixFactorization n)) ≅ X) :=
  have h := isUnitFactorization_unitMatrixFactorization n
  ⟨h.nonempty_leftUnitor.map fun e => e.app X, h.nonempty_rightUnitor.map fun e => e.app X⟩

/-- The first homotopy equivalence of p.78, at every strand: the twist of the unit by `⟨χ_i, -χ_i⟩`
is the unit. -/
theorem unit_twist (i : Fin n) :
    ∃ χ hχ, (∀ h, χ h = copyEntry (GL (Fin n) ℂ) 0 i h / copyEntry (GL (Fin n) ℂ) 1 i h) ∧
      Nonempty ((homotopyClass n).obj ((characterTwist χ hχ).obj (unitMatrixFactorization n)) ≅
        (homotopyClass n).obj (unitMatrixFactorization n)) :=
  ⟨_, (diagonalCharacter_mem i).2.1,
    fun h => by simp [diagonalCharacter, strongProj_apply, copyEntry, div_eq_mul_inv],
    nonempty_iso_twist_unit (isUnitFactorization_unitMatrixFactorization n) i⟩

/-- So in rank one the unit is the trivial factorization. -/
theorem unit_one :
    Nonempty (((Quotient.functor EquivariantFactorization.homotopic).obj trivialFactorization :
        LargeHomotopyCategory (configurationSpace 1 2) (potential 1) (split := false)) ≅
      (Quotient.functor EquivariantFactorization.homotopic).obj (unitMatrixFactorization 1)) :=
  unit_any_choice hasUnitMatrix_trivial

/-- The shift by `(qt)⁻¹` multiplies the action by `λ μ`. -/
def IsShift (X Y : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ χ hχ, (∀ h, χ h = h.2.2.1 * h.2.2.2) ∧ Y = (characterTwist χ hχ).obj X

theorem exists_isShift_negative (i : Fin (n - 1)) :
    ∃ X, HasCrossingMatrix i X ∧ IsShift X (negativeCrossingFactorization i) :=
  let ⟨X, hX, e⟩ := exists_shift_eq_negativeCrossingFactorization i
  ⟨X, hX, _, _, fun _ => rfl, e.symm⟩

/-- The negative crossing has the columns `a` and `b`, before its shift. -/
def HasColumns (i : Fin (n - 1)) (a b : Root n 2 → (configurationSpace n 2).Point → ℂ) : Prop :=
  ∃ X, IsShift X (negativeCrossingFactorization i) ∧
    Nonempty (KoszulPresentation a b (weightAction (crossingWeight i)) X)

theorem exists_isShift (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    ∃ Y, IsShift X Y :=
  ⟨_, (scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2),
    (mul_mem scaleCharacter_mem muCharacter_mem).2.1, fun _ => rfl, rfl⟩

/-- Any choice gives the negative crossing, up to homotopy. -/
theorem negative_any_choice (i : Fin (n - 1))
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : HasCrossingMatrix i X) (hY : IsShift X Y) :
    Nonempty (((Quotient.functor EquivariantFactorization.homotopic).obj Y :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (Quotient.functor EquivariantFactorization.homotopic).obj
        (negativeCrossingFactorization i)) := by
  obtain ⟨χ, hχ, e, rfl⟩ := hY
  obtain rfl := MonoidHom.ext (f := χ)
    (g := (scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2)) e
  exact negative_unique i h.isNegativeCrossing (isNegativeCrossing_negativeCrossingFactorization i)

/-- Any choice gives the positive crossing, up to homotopy. -/
theorem positive_any_choice (i : Fin (n - 1))
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : HasCrossingMatrix i X) (hY : IsShift X Y)
    {χ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    {hχ : (fun h => (χ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2}
    (e : ∀ h, χ h = copyEntry _ 0 (leftStrand i) h / copyEntry _ 1 (rightStrand i) h) :
    Nonempty (((Quotient.functor EquivariantFactorization.homotopic).obj
          ((characterTwist χ hχ).obj Y) :
        LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)) ≅
      (Quotient.functor EquivariantFactorization.homotopic).obj
        (positiveCrossingFactorization i)) := by
  obtain ⟨ψ, hψ, e', rfl⟩ := hY
  obtain rfl := MonoidHom.ext (f := ψ)
    (g := (scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2)) e'
  obtain rfl := MonoidHom.ext (f := χ)
    (g := copyEntry _ 0 (leftStrand i) * (copyEntry _ 1 (rightStrand i))⁻¹) fun h => by
      rw [e h, div_eq_mul_inv]; rfl
  exact positive_unique i h.isNegativeCrossing.twist_positiveCharacter
    (isPositiveCrossing_positiveCrossingFactorization i)

/-- The relations of the braid group: the crossings are inverse to each other, those of distant
strands commute and those of neighbours satisfy the cubic relation. -/
theorem braid_relations (i : Fin (n - 1)) :
    let cl := (homotopyClass n).obj
    let conv := fun X Y => (convolution n).obj (X, Y)
    let P := fun i : Fin (n - 1) => cl (positiveCrossingFactorization i)
    (Nonempty (conv (P i) (cl (negativeCrossingFactorization i)) ≅ cl (unitMatrixFactorization n)) ∧
      Nonempty (conv (cl (negativeCrossingFactorization i)) (P i) ≅
        cl (unitMatrixFactorization n))) ∧
    (∀ j : Fin (n - 1), i.val + 2 ≤ j.val → Nonempty (conv (P i) (P j) ≅ conv (P j) (P i))) ∧
    ∀ j : Fin (n - 1), i.val + 1 = j.val →
      Nonempty (conv (conv (P i) (P j)) (P i) ≅ conv (conv (P j) (P i)) (P j)) :=
  let h := braidFactorization_relations (isUnitFactorization_unitMatrixFactorization n)
    isPositiveCrossing_positiveCrossingFactorization
    isNegativeCrossing_negativeCrossingFactorization
  ⟨h.2.1 i, h.2.2.1 i, h.2.2.2.1 i⟩

/-- The degrees of p.77: `(2, 1)` for the generator of the row of `X̃` and `(0, -1)` for that of the
row of `u`; on a crossing both have the degree `(2, 1)`. -/
theorem degrees_two (q t : ℂˣ) :
    unitWeight matrixRoot (1, 1, q, t) = q ^ 2 * t ∧ unitWeight ownRoot (1, 1, q, t) = t⁻¹ ∧
      crossingWeight (n := 2) ⟨0, by decide⟩ matrixRoot (1, 1, q, t) = q ^ 2 * t ∧
      crossingWeight (n := 2) ⟨0, by decide⟩ ownRoot (1, 1, q, t) = q ^ 2 * t := by
  have h : matrixRoot ≠ crossingRoot (n := 2) ⟨0, by decide⟩ := by decide
  have h' : ownRoot = crossingRoot (n := 2) ⟨0, by decide⟩ := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [unitWeight]
  · simp [unitWeight]
  · rw [crossingWeight, if_neg h]
    simp [unitWeight]
  · rw [crossingWeight, if_pos h']
    simp

/-- The matrix of the unit of two strands on p.77: its rows are `[x̃₂₁ | y₁ - y₂ u₁₁² / Δ]` and
`[y₂ x̃₀ / Δ | u₂₁]`, with `x̃₀ = u₁₁ (x̃₁₁ - x̃₂₂) + u₂₁ x̃₁₂`. -/
theorem unit_two_strands :
    ∃ β : (configurationSpace 2 2).Point → ℂ,
      (∀ z, transition z 1 0 ≠ 0 → β z = z.Y 1 0 1 * tildeX z / (transition z).det) ∧
      Nonempty (KoszulPresentation (column (fun z => framedX z 1 0) β)
        (column yEntry fun z => transition z 1 0) (weightAction unitWeight)
        (unitMatrixFactorization 2)) := by
  obtain ⟨β, P, -⟩ := hasUnitMatrix_unitMatrixFactorization 2
  rw [(unit_columns β).1, (unit_columns β).2] at P
  refine ⟨β ownRoot, fun z hu => mul_right_cancel₀ hu ?_, ⟨P⟩⟩
  have h := P.sum_mul z
  rw [show (Finset.univ : Finset (Root 2 2)) = {matrixRoot, ownRoot} by decide,
    Finset.sum_pair (by decide), column_matrixRoot, column_matrixRoot, column_ownRoot,
    column_ownRoot, potential_eq_two] at h
  linear_combination h

/-- The matrix of the negative crossing of two strands, before its shift, is the one that p.78
prints for `C_+`: its rows are `[x̃₂₁ | y₁ - y₂ u₁₁² / Δ]` and `[x̃₀ | u₂₁ y₂ / Δ]`. -/
theorem negative_two_strands :
    HasColumns ⟨0, by decide⟩ (column (fun z => framedX z 1 0) tildeX)
      (column yEntry fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det) := by
  obtain ⟨X, ⟨β, P, -⟩, hX⟩ := exists_isShift_negative (n := 2) ⟨0, by decide⟩
  rw [(crossing_columns β).1, (crossing_columns β).2] at P
  exact ⟨X, hX, ⟨P⟩⟩

/-- So are both rows of the negative crossing of two strands, before its shift. -/
theorem crossing_matrix_two :
    ∃ X, HasCrossingMatrix (n := 2) ⟨0, by decide⟩ X ∧
      IsKoszulMatrixFactorization (column (fun z => framedX z 1 0) tildeX)
        (column yEntry fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det)
        (crossingWeight ⟨0, by decide⟩) (fun s => ∏ k, (crossingWeight ⟨0, by decide⟩ k s)⁻¹) 2
        X := by
  let i : Fin (2 - 1) := ⟨0, by decide⟩
  obtain ⟨b, hF, hx, hown, X, e, he, hs, hd, c, hone, hmore⟩ := exists_crossing_koszulMatrix i
    (∏ k, (crossingRowCharacter i k)⁻¹) (prod_mem fun k _ => inv_mem (crossingRowCharacter_mem i k))
  have hr : crossingRoots i = Finset.univ := by decide
  have hw : crossingWeight i = crossingRowWeight i := funext fun k => by
    rw [crossingWeight_eq, hr, if_pos (Finset.mem_univ k)]
  have ha : column (fun z => framedX z 1 0) tildeX = crossingRow i := funext fun k => by
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
    · rfl
    · exact crossingRow_two.symm
  have hb : column yEntry (fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det) = b :=
    funext fun k => by
      rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
      · exact (funext fun z => (framedColumn_two z).symm).trans (hx matrixRoot rfl).symm
      · exact (funext fun z => (crossingColumn_two z).symm).trans hown.symm
  have h : IsKoszulMatrixFactorization (crossingRow i) b (crossingWeight i)
      (fun s => ∏ k, (crossingWeight i k s)⁻¹) 2 X := by
    refine ⟨hF, e, fun g A => ?_, hs, hd, c, fun r z A A' hA => ?_, hmore⟩
    · rw [he, hw, MonoidHom.finsetProd_apply]
      simp only [MonoidHom.inv_apply, ← coe_crossingRowCharacter]
    · rw [hone r z A A' hA, FurtherTheory.derivationCoeff_eq_extInt]
  refine ⟨X, ⟨fun _ _ => 0, ?_⟩, ha ▸ hb ▸ h⟩
  rw [(crossing_columns _).1, (crossing_columns fun _ _ => 0).2, ha, hb,
    show crossingRoots _ = _ from hr]
  exact source_presentation h

/-- The entry `g₂₁` can be cancelled in the regular functions. -/
theorem eq_of_entry_mul {f h : ReducedPoint 2 → ℂ} (hf : f ∈ reducedRing 2) (hh : h ∈ reducedRing 2)
    (e : ∀ z, z.g.val 1 0 * f z = z.g.val 1 0 * h z) : f = h := by
  funext z
  by_cases hz : z.g.val 1 0 = 0
  · let u (t : ℂ) : GL (Fin 2) ℂ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; t, 1] (by simp)
    let p (t : ℂ) : ReducedPoint 2 := ReducedPoint.mk z.X (z.g * u t) z.Y z.upper z.strictlyUpper
    have hc {a} (ha : a ∈ reducedRing 2) : Continuous fun t => a (p t) := by
      have hg : Continuous fun t => (z.g * u t).val :=
        continuous_const.matrix_mul (continuous_matrix fun i j => by
          fin_cases i <;> fin_cases j <;> simp [u, GeneralLinearGroup.mkOfDetNeZero] <;> fun_prop)
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        rcases ha with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | rfl) | ⟨q, rfl⟩
        · exact continuous_const
        · exact hg.matrix_elem q.1 q.2
        · exact hg.matrix_det.inv₀ fun t => (isUnits_det_units _).ne_zero
        · exact continuous_const
      | algebraMap c => exact continuous_const
      | add a b _ _ ha hb => exact ha.add hb
      | mul a b _ _ ha hb => exact ha.mul hb
    have hp : p 0 = z := ReducedPoint.ext rfl (Units.ext (by
      rw [show (p 0).g = z.g * u 0 from rfl, Units.val_mul,
        show (u 0).val = 1 from Matrix.one_fin_two.symm, mul_one])) rfl
    have hd : z.g.val 1 1 ≠ 0 := fun h => (Matrix.isUnits_det_units z.g).ne_zero (by
      rw [Matrix.det_fin_two, hz, h]; ring)
    rw [← hp]
    refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (hc hf) (hc hh)
      fun t ht => mul_left_cancel₀ (a := (p t).g.val 1 0) ?_ (e (p t))) 0
    rw [show (p t).g = z.g * u t from rfl, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hz,
      zero_mul, zero_add]
    exact mul_ne_zero hd ht
  · exact mul_left_cancel₀ hz (e z)

/-- The formulas of p.65 and p.67: on two strands the unit is the value of the Knörrer functor on
the factorization with the row `[g₂₁ | y₁₂ (g₁₁ (x₁₁ - x₂₂) + g₂₁ x₁₂) / Δ]`, in the degree `q²`. -/
theorem unit_value_two :
    IsShiftedValue 2 0 (fun _ z => z.g.val 1 0) (fun _ z => z.Y 0 1 *
      (z.g.val 0 0 * (z.X 0 0 - z.X 1 1) + z.g.val 1 0 * z.X 0 1) / z.g.val.det)
      (unitMatrixFactorization 2) := by
  let c : Root 2 1 := ⟨0, 0, 1, by decide⟩
  have hc (k : Root 2 1) : k = c := by revert k; decide
  obtain ⟨β, K, w, ⟨P⟩, i⟩ := (Exists.choose_spec (exists_hasUnitMatrix 2)).1
  obtain ⟨e, -, -, -, hd, -⟩ := P.exists_basis ∅
  have hβ : β c = fun z => z.Y 0 1 *
      (z.g.val 0 0 * (z.X 0 0 - z.X 1 1) + z.g.val 1 0 * z.X 0 1) / z.g.val.det := by
    refine eq_of_entry_mul ?_ ?_ fun z => ?_
    · have h : β c = fun z => e.coord ∅ (K.diff ∅ z (e {c})) := funext fun z => by
        simp [hd, koszulCoeff, Forms.shuffle]
      exact h ▸ regularMaps_complex.1 (linearMap_comp_mem_regularMaps (e.coord ∅)
        (K.homogeneous.regular ∅ (e {c})))
    · simp only [div_eq_mul_inv]
      exact mul_mem (mul_mem (Y_mem_reducedRing 0 1) (add_mem (mul_mem (g_mem_reducedRing 0 0)
        (sub_mem (X_mem_reducedRing 0 0) (X_mem_reducedRing 1 1)))
        (mul_mem (g_mem_reducedRing 1 0) (X_mem_reducedRing 0 1)))) detInv_mem_reducedRing
    · have h := (P.sum_mul z).trans (congrArg Neg.neg (reducedPotential_two z))
      rw [Fintype.sum_eq_single c fun k hk => absurd (hc k) hk] at h
      refine h.trans ?_
      ring
  refine ⟨K, w, ⟨?_⟩, i⟩
  convert P using 3 with k z k z
  · rw [hc k]
  · rw [hc k, hβ]

/-- The first column of the crossing on p.67, for two strands. -/
def printedLeft (z : ReducedPoint 2) : ℂ :=
  z.g.val 1 0 * z.Y 0 1 / z.g.val.det

/-- The second column of the crossing on p.67, for two strands. -/
def printedRight (z : ReducedPoint 2) : ℂ :=
  z.g.val 0 0 * (z.X 0 0 - z.X 1 1) + z.g.val 1 0 * z.X 0 1

theorem printedLeft_eq (z : ReducedPoint 2) : printedLeft z = z.g.val 1 0 * z.Y 0 1 *
    ((z.g⁻¹).val 0 0 * (z.g⁻¹).val 1 1 - (z.g⁻¹).val 0 1 * (z.g⁻¹).val 1 0) := by
  rw [printedLeft, div_eq_mul_inv, ← Matrix.det_fin_two]
  simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv]

/-- Up to homotopy `X` is the value of the Knörrer functor on the image under `Φ` of a factorization
with the columns `a` and `b`, for two strands. -/
private def IsTwistedValue
    (Φ : MixedFactorization (reducedSpace 2) (fun z => -reducedPotential 2 z) ⥤
      MixedFactorization (reducedSpace 2) (fun z => -reducedPotential 2 z))
    (a b : Root 2 1 → ReducedPoint 2 → ℂ)
    (X : MixedFactorization (configurationSpace 2 2) (potential 2)) : Prop :=
  ∃ (K : MixedFactorization (reducedSpace 2) (fun z => -reducedPotential 2 z))
    (w : Root 2 1 → StrongGroup Unit 2 2 → ℂˣ),
    Nonempty (KoszulPresentation (S := reducedSpace 2) a b (weightAction w) K) ∧
      Nonempty ((knorrerFunctor 2).obj ((Quotient.functor _).obj (Φ.obj K)) ≅
        (homotopyClass 2).obj X)

/-- Before its shift the positive crossing of two strands is the value of the Knörrer functor on the
factorization with the row `[g₂₁ y₁₂ / Δ | g₁₁ (x₁₁ - x₂₂) + g₂₁ x₁₂]` of p.67, in the degree
`q⁴t²`. -/
theorem positive_value_two :
    ∃ X, IsShift X (positiveCrossingFactorization (n := 2) ⟨0, by decide⟩) ∧
      IsShiftedValue 4 2 (fun _ => printedLeft) (fun _ => printedRight) X := by
  obtain ⟨β, K, w, ⟨P⟩, e⟩ :=
    (Exists.choose_spec (exists_hasCrossingMatrix (n := 2) ⟨0, by decide⟩)).1
  have hi (k : Root 2 1) : k.row = leftStrand (n := 2) ⟨0, by decide⟩ ∧
      k.col = rightStrand (n := 2) ⟨0, by decide⟩ := by revert k; decide
  exact ⟨_, ⟨_, _, fun _ => rfl, rfl⟩, K, w, ⟨cast (congrArg₂ (fun a b =>
    KoszulPresentation a b (weightAction w) K)
      (funext fun k => funext fun z => (if_pos (hi k)).trans (printedLeft_eq z).symm)
      (funext fun k => funext fun z => if_pos (hi k))) P⟩, e⟩

/-- So for every factorization with this row the value is the positive crossing, in the degree
`q³t`. -/
theorem printed_value {K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z}
    {w : Root 2 1 → StrongGroup Unit 2 2 → ℂˣ}
    (P : KoszulPresentation (fun _ => printedLeft) (fun _ => printedRight) (weightAction w) K) :
    Nonempty ((knorrerFunctor 2).obj ((Quotient.functor _).obj K) ≅ (homotopyClass 2).obj
      ((characterTwist ((scaleCharacter _ 2 2 ^ 3 * muCharacter _ 2 2).comp (strongProj _ 2 2))
        (mul_mem (pow_mem scaleCharacter_mem 3) muCharacter_mem).2.1).obj
          (positiveCrossingFactorization ⟨0, by decide⟩))) := by
  have hi (k : Root 2 1) : k.row = leftStrand (n := 2) ⟨0, by decide⟩ ∧
      k.col = rightStrand (n := 2) ⟨0, by decide⟩ := by revert k; decide
  exact nonempty_crossing_value_iso _ (β := fun _ => printedRight) (cast (congrArg₂ (fun a b =>
    KoszulPresentation a b (weightAction w) K)
      (funext fun k => funext fun z => (printedLeft_eq z).trans (if_pos (hi k)).symm)
      (funext fun k => funext fun z => (if_pos (hi k)).symm)) P)

/-- The Knörrer reduction takes the unit back to the factorization with the rows `[g_ji | β]`, and
this is the unit of the convolution on the reduced space (p.66). -/
theorem unit_reduction (n : ℕ) : ∃ K β w,
    Nonempty (KoszulPresentation (S := reducedSpace n) (F := fun z => -reducedPotential n z)
      (fun (k : Root n 1) (z : ReducedPoint n) => z.g.val k.col k.row) β (weightAction w) K) ∧
    let U : KnorrerFunctorSanity.ReducedCategory n :=
      (Quotient.functor _).obj ((degreeShift (n * (n - 1)) 0).obj K)
    Nonempty ((knorrerReductionHomotopy n).obj ((homotopyClass n).obj (unitMatrixFactorization n)) ≅
      U) ∧ ∀ E, Nonempty ((KnorrerFunctorSanity.reducedConvolution n).obj (U, E) ≅ E) ∧
        Nonempty ((KnorrerFunctorSanity.reducedConvolution n).obj (E, U) ≅ E) := by
  obtain ⟨β, K, w, P, ⟨i⟩⟩ := (Exists.choose_spec (exists_hasUnitMatrix n)).1
  obtain ⟨-, -, ⟨e⟩⟩ := KnorrerFunctorSanity.embedding (n := n)
  refine ⟨K, β, w, P, ⟨(knorrerReductionHomotopy n).mapIso i.symm ≪≫ e.app _⟩, fun E => ?_⟩
  obtain ⟨⟨l⟩, ⟨r⟩⟩ := unit_law ((knorrerFunctor n).obj E)
  exact ⟨⟨(knorrerReductionHomotopy n).mapIso ((convolution n).mapIso (i.prod (Iso.refl _)) ≪≫ l) ≪≫
      e.app E⟩,
    ⟨(knorrerReductionHomotopy n).mapIso ((convolution n).mapIso ((Iso.refl _).prod i) ≪≫ r) ≪≫
      e.app E⟩⟩

/-- The point `(0, g, 0)`. -/
abbrev groupPoint (g : GL (Fin n) ℂ) : (reducedSpace n).Point :=
  ReducedPoint.mk 0 g 0 (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- The group `T_sc` fixes these points. -/
theorem scaling_smul_groupPoint (q t : ℂˣ) (g : GL (Fin n) ℂ) :
    strongIncl Unit n 2 ((), 1, q, t) • groupPoint g = groupPoint g :=
  ReducedPoint.ext ((ReducedPoint.smul_X _ _).trans (by simp [show (groupPoint g).X = 0 from rfl]))
    ((ReducedPoint.smul_g _ _).trans (by simp [strongIncl]))
    ((ReducedPoint.smul_Y _ _).trans (by simp [show (groupPoint g).Y = 0 from rfl]))

section Degree

variable {K : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {β : Root n 1 → (reducedSpace n).Point → ℂ} {w : Root n 1 → StrongGroup Unit n 2 → ℂˣ}
  (P : KoszulPresentation (fun k (z : (reducedSpace n).Point) => z.g.val k.col k.row) β
    (weightAction w) K)

include P in
/-- The generators of `K(I₋₋)` have the degree `t`. -/
theorem scaling_weight (q t : ℂˣ) (k : Root n 1) : w k ((), 1, q, t) = t := by
  let u : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.transvection k.col k.row 1)
    (by simp [Matrix.det_transvection_of_ne _ _ k.row_lt_col.ne'])
  have hu : (ReducedPoint.g (groupPoint u)).val k.col k.row = 1 := by
    show Matrix.transvection k.col k.row (1 : ℂ) k.col k.row = 1
    simp [Matrix.transvection, Matrix.one_apply_ne k.row_lt_col.ne']
  have h := (P.column_smul ((), 1, q, t) k (groupPoint u)).1
  rw [scaling_smul_groupPoint, hu, mul_one] at h
  exact Units.ext (eq_mul_inv_iff_mul_eq₀ (w k _).ne_zero |>.1 h |>.symm.trans (one_mul _)).symm

include P in
/-- At the unit matrix the differential of `K(I₋₋)` vanishes. -/
theorem diff_groupPoint : K.diff ∅ (groupPoint 1) = 0 := by
  refine P.diff_eq_zero (fun k => Matrix.one_apply_ne k.row_lt_col.ne') fun k =>
    (P.column_eq_zero (scaling_smul_groupPoint 1 (Units.mk0 3 three_ne_zero) 1) k).2 fun h => ?_
  rw [scaling_weight P] at h
  have h' := congrArg Units.val h
  norm_num at h'

/-- The degree in which `K(I₋₋)` is taken is determined: in no other degree is the value of the
Knörrer functor the unit. -/
theorem unit_degree {i j : ℤ}
    (h : IsShiftedValue i j (fun k z => z.g.val k.col k.row) β (unitMatrixFactorization n)) :
    i = n * (n - 1) ∧ j = 0 := by
  obtain ⟨K, w, ⟨P⟩, ⟨f⟩⟩ := h
  obtain ⟨β', K', w', ⟨P'⟩, ⟨f'⟩⟩ := (Exists.choose_spec (exists_hasUnitMatrix n)).1
  obtain ⟨_, _, -⟩ := KnorrerFunctorSanity.embedding (n := n)
  have hK := diff_groupPoint P
  have hK' := diff_groupPoint P'
  have hdeg (i j : ℤ) (q t : ℂˣ) :
      ((scaleCharacter Unit n 2 ^ i * muCharacter Unit n 2 ^ j)⁻¹.comp (strongProj Unit n 2))
        (strongIncl Unit n 2 ((), 1, q, t)) = (q ^ i * t ^ j)⁻¹ := by
    simp [strongProj_strongIncl]
  let t : ℂˣ := Units.mk0 2 two_ne_zero
  obtain ⟨φ, hφ⟩ : ∃ φ : K.carrier ≃ₗ[ℂ] K'.carrier, ∀ q v,
      φ ((q ^ i * t ^ j)⁻¹ • K.rep (strongIncl Unit n 2 ((), 1, q, t)) v) =
        (q ^ ((n : ℤ) * (n - 1)) * t ^ (0 : ℤ))⁻¹ •
          K'.rep (strongIncl Unit n 2 ((), 1, q, t)) (φ v) := by
    obtain ⟨φ, -, hφ⟩ := exists_equiv_of_iso ((knorrerFunctor n).preimageIso (f ≪≫ f'.symm))
      (z := groupPoint 1) hK hK'
    refine ⟨φ, fun q v => ?_⟩
    rw [← hdeg, ← hdeg]
    exact hφ _ (scaling_smul_groupPoint q t 1) v
  obtain ⟨e, -, he, -⟩ := P.exists_basis ∅
  have key (q : ℂˣ) : q ^ i * t ^ j = q ^ ((n : ℤ) * (n - 1)) := by
    have hA (A : Finset (Root n 1)) : ∃ B : Finset (Root n 1), ((q : ℂ) ^ ((n : ℤ) * (n - 1)))⁻¹ *
        2⁻¹ ^ B.card = ((q ^ i * t ^ j : ℂˣ) : ℂ)⁻¹ * 2⁻¹ ^ A.card := by
      have h := hφ q (e A)
      rw [he, Units.smul_def, Units.smul_def, smul_smul, map_smul] at h
      obtain ⟨B, hB⟩ := P'.exists_mul_prod_inv_eq (φ.map_ne_zero_iff.2 (e.ne_zero A)) h.symm
      refine ⟨B, ?_⟩
      simpa [strongProj_strongIncl, scaling_weight P, scaling_weight P', t] using hB
    obtain ⟨B, hB⟩ := hA ∅
    obtain ⟨C, hC⟩ := hA Finset.univ
    rw [Finset.card_empty, pow_zero, mul_one] at hB
    rw [← hB, mul_assoc, ← pow_add] at hC
    have h := pow_right_injective₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      (Complex.ofReal_injective (by
        simpa using mul_left_cancel₀ (inv_ne_zero (zpow_ne_zero _ q.ne_zero)) hC))
    have hB' : B.card = 0 := by have := C.card_le_univ; omega
    exact Units.ext (inv_injective (by simpa [hB'] using hB.symm))
  have ht : Function.Injective fun m : ℤ => t ^ m := fun a b h =>
    zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
      (Complex.ofReal_injective (by simpa [t] using congrArg Units.val h))
  have hj : j = 0 := ht (by simpa using key 1)
  exact ⟨ht (by simpa [hj] using key t), hj⟩

end Degree

/-- If the entry of `g` stands in the second column of the matrix on the reduced space, the value of
the Knörrer functor is not the unit, whatever the weights and the character are. -/
theorem exchanged_value_not (a : Root 2 1 → ReducedPoint 2 → ℂ) (χ : EquivGroup Unit 2 2 →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions 2 2) :
    ¬IsTwistedValue (characterTwist χ hχ) a (fun k z => z.g.val k.col k.row)
      (unitMatrixFactorization 2) := by
  rintro ⟨K, w, ⟨P⟩, ⟨i⟩⟩
  obtain ⟨b, K', w', ⟨P'⟩, i'⟩ := (Exists.choose_spec (exists_hasUnitMatrix 2)).1
  obtain ⟨χ', hχ', ⟨i'⟩⟩ : ∃ χ' hχ', Nonempty ((knorrerFunctor 2).obj
      ((Quotient.functor _).obj ((characterTwist χ' hχ').obj K')) ≅ _) := ⟨_, _, i'⟩
  obtain ⟨_, _, -⟩ := KnorrerFunctorSanity.embedding (n := 2)
  let c : Root 2 1 := ⟨0, 0, 1, by decide⟩
  have hc (k : Root 2 1) : k = c := by revert k; decide
  let s : StrongGroup Unit 2 2 := ((), 1, Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero)
  have hs g : strongIncl Unit 2 2 s • groupPoint g = groupPoint g := scaling_smul_groupPoint _ _ g
  let u : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)
  have hu : (ReducedPoint.g (groupPoint u)).val c.col c.row = 1 := rfl
  have hw (k) : (w k s : ℂ) = 3⁻¹ := by
    have h := (P.column_smul s c (groupPoint u)).2
    rw [hs, hu] at h
    exact eq_inv_of_mul_eq_one_right (by simpa [s, hc k] using h.symm)
  have hw' (k) : (w' k s : ℂ) = 3 := congrArg Units.val (scaling_weight P' _ _ k)
  have hK : K.diff ∅ (groupPoint 1) = 0 := P.diff_eq_zero
    (fun k => (P.column_eq_zero (hs 1) k).1 fun h => by
      have h' := (hw k).symm.trans (congrArg Units.val h)
      norm_num [s] at h')
    fun k => Matrix.one_apply_ne k.row_lt_col.ne'
  have hK' := diff_groupPoint P'
  let t := strongIncl Unit 2 2 s
  obtain ⟨φ, hφs, hφ⟩ : ∃ φ : K.carrier ≃ₗ[ℂ] K'.carrier, (∀ v, φ (K.sign v) = K'.sign (φ v)) ∧
      ∀ v, φ ((χ t : ℂ) • K.rep t v) = (χ' t : ℂ) • K'.rep t (φ v) := by
    obtain ⟨φ, hφs, hφ⟩ := exists_equiv_of_iso
      ((knorrerFunctor 2).preimageIso (i ≪≫ i'.symm)) (z := groupPoint 1) hK hK'
    exact ⟨φ, hφs, hφ s (hs 1)⟩
  obtain ⟨e, -, he, hsign, -⟩ := P.exists_basis ∅
  have hv (A : Finset (Root 2 1)) : φ (e A) ≠ 0 := φ.map_ne_zero_iff.2 (e.ne_zero A)
  have hrep (A : Finset (Root 2 1)) :
      (χ' t : ℂ) • K'.rep t (φ (e A)) = (χ t * 3 ^ A.card : ℂ) • φ (e A) := by
    rw [← hφ, he, smul_smul, map_smul]
    simp [t, strongProj_strongIncl, hw]
  have hA (A : Finset (Root 2 1)) : A = ∅ ∨ A = {c} := by revert A; decide
  obtain ⟨A, hA', h0⟩ := P'.exists_even_prod (hv ∅) (by rw [← hφs, hsign]; simp)
    (by rw [eq_inv_smul_iff₀ (χ' t).ne_zero |>.2 (hrep ∅), smul_smul])
  obtain ⟨B, h3⟩ := P'.exists_mul_prod_inv_eq (hv {c}) (hrep {c})
  obtain rfl : A = ∅ := (hA A).resolve_right fun h => by simp [h] at hA'
  have h4 : (χ' t : ℂ) = χ t := by simpa [eq_inv_mul_iff_mul_eq₀ (χ' t).ne_zero] using h0
  rcases hA B with rfl | rfl
  · simp [h4] at h3
  · simp [h4, t, strongProj_strongIncl, hw'] at h3
    norm_num at h3

/-- `Y` is the twist of `X` by the character `ω`, with the parity shifted `m` times. -/
def IsParityTwist (m : ℕ) (ω : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ)
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ ψ hψ, (∀ h, ψ h = ω (strongProj _ n 2 h)) ∧ Y = if Odd m then
    EquivariantTensor.parityShift.obj ((characterTwist ψ hψ).obj X) else (characterTwist ψ hψ).obj X

/-- The matrix printed on p.65, `K(X₋₋) ⊗ K(g₋₋)` with all the equations in the first column, is
that of the unit twisted by the weights of the rows of `u`, with the parity shifted by their
number. -/
theorem unit_printed_columns (n : ℕ) :
    ∃ Y, IsParityTwist (n * (n - 1) / 2)
        (fun s => ∏ k : Root n 2 with k.copy = 1, unitWeight k s) (unitMatrixFactorization n) Y ∧
      ∃ β : Root n 2 → (configurationSpace n 2).Point → ℂ,
        Nonempty (KoszulPresentation unitRow
          (fun k => if k.copy = 0 then framedColumn k.row k.col else β k)
          (weightAction unitRowWeight) Y) := by
  obtain ⟨β, P, -⟩ := hasUnitMatrix_unitMatrixFactorization n
  obtain ⟨ψ, hψ, e, ⟨Q⟩⟩ := P.exists_exchange (Finset.univ.filter fun k => k.copy = 1)
    fun k hk => ⟨(unitRowCharacter k)⁻¹, inv_mem (unitRowCharacter_mem k), fun s => by
      have h : k ∉ framedRoots n := fun h => by simp_all [mem_framedRoots]
      rw [unitWeight_eq, if_neg h, ← coe_unitRowCharacter]
      rfl⟩
  rw [card_transitionRoots] at Q
  have hk : ∀ k : Root n 2, k.copy = 0 ↔ k.copy ≠ 1 := fun k => by omega
  refine ⟨_, ⟨ψ, hψ, e, rfl⟩, β, ⟨?_⟩⟩
  convert Q using 1
  · funext k z
    by_cases h : k.copy = 0 <;> simp_all [unitRow]
  · funext k
    by_cases h : k.copy = 0 <;> simp_all
  · refine congrArg weightAction (funext fun k => ?_)
    rw [unitWeight_eq]
    by_cases h : k.copy = 0 <;> simp_all [mem_framedRoots]

/-- On two strands no twist of a factorization with all the equations in the first column is the
unit, or another unit of convolution: with the columns in this order the proposition of p.65, as we formalise it in Lean, would
be false. -/
theorem printed_columns_not_unit {b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
    {χ : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}
    {Y Y' : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (P : KoszulPresentation unitRow b (weightAction χ) Y)
    {ω : StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ} (h : IsParityTwist 0 ω Y Y') :
    IsEmpty ((homotopyClass 2).obj Y' ≅ (homotopyClass 2).obj (unitMatrixFactorization 2)) ∧
      ¬ ∀ X, Nonempty ((convolution 2).obj ((homotopyClass 2).obj Y', X) ≅ X) := by
  obtain ⟨ψ, hψ, -, rfl⟩ := h
  refine ⟨isEmpty_iso_twist_unit P hψ, fun H => ?_⟩
  obtain ⟨i⟩ := H ((homotopyClass 2).obj (unitMatrixFactorization 2))
  obtain ⟨j⟩ := (unit_law ((homotopyClass 2).obj ((characterTwist ψ hψ).obj Y))).2
  exact (isEmpty_iso_twist_unit P hψ).false (j.symm ≪≫ i)

/-- The row of a crossing printed on p.67, `[u₂₁ y₂ / Δ | x̃₀]`, read on `𝒳_2`, belongs to the
negative crossing, twisted by the weight of this row and with the other parity. -/
theorem negative_printed_columns :
    let F := MixedFactorization (configurationSpace 2 2) (potential 2)
    ∃ X Y : F, IsShift X (negativeCrossingFactorization (n := 2) ⟨0, by decide⟩) ∧
      IsParityTwist 1 (crossingWeight (n := 2) ⟨0, by decide⟩ ownRoot) X Y ∧
      ∃ χ, Nonempty (KoszulPresentation
        (column (fun z => framedX z 1 0)
          fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det)
        (column yEntry tildeX) (weightAction χ) Y) := by
  obtain ⟨X, hX, ⟨P⟩⟩ := negative_two_strands
  obtain ⟨ψ, hψ, e, ⟨Q⟩⟩ := P.exists_exchange {ownRoot} fun k hk =>
    ⟨crossingRowCharacter (n := 2) ⟨0, by decide⟩ k, crossingRowCharacter_mem _ _, fun s => by
      have h : k ∈ crossingRoots (n := 2) ⟨0, by decide⟩ := by
        rw [Finset.mem_singleton.1 hk]
        exact mem_crossingRoots.2 (Or.inr (by decide))
      rw [crossingWeight_eq, if_pos h, ← coe_crossingRowCharacter]⟩
  rw [Finset.card_singleton] at Q
  refine ⟨X, _, hX, ⟨ψ, hψ, fun h => (e h).trans (Finset.prod_singleton _ _), rfl⟩,
    fun k => if k ∈ ({ownRoot} : Finset (Root 2 2)) then (crossingWeight ⟨0, by decide⟩ k)⁻¹
      else crossingWeight ⟨0, by decide⟩ k, ⟨?_⟩⟩
  convert Q using 1 <;> funext k <;> rcases eq_matrixRoot_or_ownRoot k with rfl | rfl <;>
    simp [column, show matrixRoot ≠ ownRoot by decide, show ownRoot ≠ matrixRoot by decide]

/-- With the equivariant structure printed on p.77 its matrix gives the unit, up to homotopy. -/
theorem unit_printed_structure :
    ∃ X, IsPrintedUnit X ∧
      Nonempty ((homotopyClass 2).obj X ≅ (homotopyClass 2).obj (unitMatrixFactorization 2)) :=
  let ⟨hX, h⟩ := hasUnitMatrix_and_isPrintedUnit
  ⟨_, h, unit_any_choice hX⟩

/-- With the one printed on p.78 and the shift there its matrix gives the negative crossing. -/
theorem negative_printed_structure :
    ∃ X Y, IsPrintedCrossing X ∧ IsShift X Y ∧ Nonempty ((homotopyClass 2).obj Y ≅
      (homotopyClass 2).obj (negativeCrossingFactorization ⟨0, by decide⟩)) :=
  let ⟨hX, h⟩ := hasCrossingMatrix_and_isPrintedCrossing
  let ⟨Y, hY⟩ := exists_isShift _
  ⟨_, Y, h, hY, negative_any_choice _ hX hY⟩

section Blob

open OblomkovRozansky.ClassesDistinct

/-- Twists keep isomorphisms up to homotopy. -/
theorem nonempty_iso_twist {n : ℕ} {χ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hχ : (fun h => (χ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2)
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : Nonempty ((homotopyClass n).obj X ≅ (homotopyClass n).obj Y)) :
    Nonempty ((homotopyClass n).obj ((characterTwist χ hχ).obj X) ≅
      (homotopyClass n).obj ((characterTwist χ hχ).obj Y)) :=
  h.map (EquivariantFactorization.twistHomotopyFunctor (twistCharacter χ hχ)).mapIso

/-- The proposition of p.78 on its `C_+`, which is the negative crossing: it is the cone of an
operator from the unit to the blob.  The action is multiplied by `λ μ` for `(qt)⁻¹` and by
`(b₂)₁₁ (b₁)₂₂⁻¹` for `⟨-1, -1⟩`. -/
theorem negative_is_cone :
    ∃ X B Z, IsPrintedUnit X ∧ IsPrintedBlob B ∧
      IsCone (fun s => s.2.2.1 * s.2.2.2)
        (fun s => s.2.2.1 * s.2.2.2 * (s.2.1 1 0 / s.2.1 0 1)) X B Z ∧
      Nonempty ((homotopyClass 2).obj Z ≅
        (homotopyClass 2).obj (negativeCrossingFactorization ⟨0, by decide⟩)) := by
  obtain ⟨Z, hZ, h⟩ := isRow_unit.exists_isCone isRow_blob isRow_crossing
    (ω := unitRowCharacter ownRoot * (muCharacter _ 2 2)⁻¹)
    (fun z => (crossingColumn_eq_mul z).trans (mul_comm _ _))
    (mul_mem (unitRowCharacter_mem _) (inv_mem muCharacter_mem))
    (fun s => Units.ext (by simp; field_simp)) fun s => Units.ext (by
      simp [blobCharacter]
      field_simp)
  let ψ := (scaleCharacter (GL (Fin 2) ℂ) 2 2 * muCharacter _ 2 2).comp (strongProj _ 2 2)
  have hψ : (fun h => (ψ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 :=
    (mul_mem scaleCharacter_mem muCharacter_mem).2.1
  refine ⟨_, _, (characterTwist ψ hψ).obj Z, hasUnitMatrix_and_isPrintedUnit.2,
    isPrintedBlob_factorization, ?_, ?_⟩
  · convert hZ.twist (θ := fun s => s.2.2.1 * s.2.2.2) hψ fun _ => rfl using 1
    · exact (mul_one _).symm
    · funext s
      refine congrArg (s.2.2.1 * s.2.2.2 * ·) (Units.ext ?_)
      simp [unitRowCharacter]
      field_simp
  · obtain ⟨i⟩ := nonempty_iso_twist hψ h
    obtain ⟨j⟩ := negative_any_choice _ hasCrossingMatrix_and_isPrintedCrossing.1
      ⟨ψ, hψ, fun _ => rfl, rfl⟩
    exact ⟨i ≪≫ j⟩

/-- The proposition of p.78 on its `C_-`, which is the positive crossing: it is the cone of an
operator from the blob, with the same degrees, to the unit with the degrees `q t` and `⟨-1, 1⟩`. -/
theorem positive_is_cone :
    ∃ B X Z, IsPrintedBlob B ∧ IsPrintedUnit X ∧
      IsCone (fun s => s.2.2.1 * s.2.2.2 * (s.2.1 1 0 / s.2.1 0 1))
        (fun s => (s.2.2.1 * s.2.2.2)⁻¹ * (s.2.1 0 0 / s.2.1 1 0)) B X Z ∧
      Nonempty ((homotopyClass 2).obj Z ≅
        (homotopyClass 2).obj (positiveCrossingFactorization ⟨0, by decide⟩)) := by
  obtain ⟨Z, hZ, h⟩ := isRow_blob.exists_isCone isRow_unit isRow_crossing
    (ω := (muCharacter _ 2 2 * blobCharacter)⁻¹) crossingColumn_eq_mul
    (inv_mem (mul_mem muCharacter_mem isRow_blob.character_mem))
    (fun s => Units.ext (by simp; field_simp)) fun s => Units.ext (by
      simp [blobCharacter]
      field_simp)
  let ψ := (scaleCharacter (GL (Fin 2) ℂ) 2 2 * muCharacter _ 2 2).comp (strongProj _ 2 2)
  have hψ : (fun h => (ψ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 :=
    (mul_mem scaleCharacter_mem muCharacter_mem).2.1
  let τ := copyEntry (GL (Fin 2) ℂ) (ℓ := 2) 0 (0 : Fin 2) * (copyEntry _ 1 1)⁻¹
  have hτ : (fun h => (τ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 :=
    (positiveCharacter (n := 2) ⟨0, by decide⟩).regular
  let δ := copyEntry (GL (Fin 2) ℂ) (ℓ := 2) 1 (0 : Fin 2) * copyEntry _ 1 1 *
    ((copyEntry _ 0 0)⁻¹ * (copyEntry _ 0 1)⁻¹)
  have hδ : (fun h => (δ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 :=
    mul_mem (mul_mem (copyEntry_mem _ _) (copyEntry_mem _ _))
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_inv_mem _ _))
  refine ⟨_, _, (characterTwist δ hδ).obj ((characterTwist τ hτ).obj
    ((characterTwist ψ hψ).obj Z)), isPrintedBlob_factorization,
    hasUnitMatrix_and_isPrintedUnit.2, ?_, ?_⟩
  · convert ((hZ.twist (θ := fun s => s.2.2.1 * s.2.2.2) hψ fun _ => rfl).twist
      (θ := fun s => s.2.1 0 0 * (s.2.1 1 1)⁻¹) hτ fun _ => rfl).twist
        (θ := fun s => s.2.1 1 0 * s.2.1 1 1 * ((s.2.1 0 0)⁻¹ * (s.2.1 0 1)⁻¹)) hδ
          fun _ => rfl using 1
    · funext s
      refine Units.ext ?_
      simp
      field_simp
    · funext s
      refine Units.ext ?_
      simp [blobCharacter_apply]
      field_simp
  · obtain ⟨i⟩ := nonempty_iso_twist_det hδ (fun s => by
        rw [div_eq_mul_inv, mul_inv]
        simp only [δ, MonoidHom.mul_apply, MonoidHom.inv_apply, copyEntry_strongIncl])
      ((characterTwist τ hτ).obj ((characterTwist ψ hψ).obj Z))
    obtain ⟨j⟩ := nonempty_iso_twist hτ (nonempty_iso_twist hψ h)
    obtain ⟨k⟩ := positive_any_choice _ hasCrossingMatrix_and_isPrintedCrossing.1
      ⟨ψ, hψ, fun _ => rfl, rfl⟩ (χ := τ) (hχ := hτ) fun _ => rfl
    exact ⟨(homotopyClass 2).mapIso i.symm ≪≫ j ≪≫ k⟩

/-- An element of the torus that fixes the origin, with the characters `χ₁ = 2` and `χ₂ = 1`. -/
def originElement : StrongGroup (GL (Fin 2) ℂ) 2 2 :=
  let t : Fin 2 → ℂˣ := fun j => if j = 0 then Units.mk0 2 two_ne_zero else 1
  (borelDiag t, fun _ => t, 1, 1)

theorem originElement_smul :
    strongIncl (GL (Fin 2) ℂ) 2 2 originElement • twoStrandOrigin = twoStrandOrigin := by
  show strongIncl (GL (Fin 2) ℂ) 2 2 originElement •
      (⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩ : ConfigPoint 2 2) = _
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · rw [smul_X]; simp [twoStrandOrigin]
  · rw [smul_g]; simp [originElement, twoStrandOrigin, strongIncl]
  · rw [smul_Y]; simp [twoStrandOrigin]

/-- No twist of the blob is the unit or a crossing. -/
theorem blob_not {B B' : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (h : IsPrintedBlob B) {ω : StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ} (h' : IsParityTwist 0 ω B B') :
    ¬ Nonempty ((homotopyClass 2).obj B' ≅ (homotopyClass 2).obj (unitMatrixFactorization 2)) ∧
      ¬ Nonempty ((homotopyClass 2).obj B' ≅
        (homotopyClass 2).obj (negativeCrossingFactorization ⟨0, by decide⟩)) ∧
      ¬ Nonempty ((homotopyClass 2).obj B' ≅
        (homotopyClass 2).obj (positiveCrossingFactorization ⟨0, by decide⟩)) := by
  obtain ⟨P, -⟩ := h
  obtain ⟨ψ, hψ, -, rfl⟩ := h'
  rw [if_neg (by decide)]
  have hz : transition twoStrandOrigin = 1 ∧ framedX twoStrandOrigin = 0 ∧
      ∀ k, ConfigPoint.Y twoStrandOrigin k = 0 := by
    refine ⟨?_, ?_, fun k => ?_⟩ <;> simp [transition, framedX, twoStrandOrigin]
  have hB : B.diff ∅ twoStrandOrigin = 0 := by
    refine P.diff_eq_zero (fun k => ?_) fun k => ?_ <;>
      rcases eq_matrixRoot_or_ownRoot k with rfl | rfl <;> simp [hz, yEntry]
  have hodd : ∀ A : Finset (Root 2 2), ¬ Even A.card →
      ∏ k ∈ A, (blobWeight k originElement : ℂ)⁻¹ = 1 / 2 := fun A hA => by
    rcases rootSets_two A with rfl | rfl | rfl | rfl
    · simp at hA
    · simp [blobWeight, unitWeight, originElement]
    · simp [blobWeight, originElement]
      norm_num
    · exact absurd (by decide) hA
  let g := strongIncl (GL (Fin 2) ℂ) 2 2 originElement
  have hodd' : ∀ v, B.sign v = -v → (ψ g : ℂ) • B.rep g v = (ψ g * (1 / 2) : ℂ) • v :=
    fun v hv => by rw [KoszulPresentation.rep_odd P hodd hv, smul_smul]
  have key : ∀ {a b : Root 2 2 → (configurationSpace 2 2).Point → ℂ} {χ}
      {Y₀ Y : MixedFactorization (configurationSpace 2 2) (potential 2)}
      (Q : KoszulPresentation a b (weightAction χ) Y₀) (i : Y₀.carrier ≃ₗ[ℂ] Y.carrier) {c : ℂ},
      (∀ k, a k twoStrandOrigin = 0 ∧ b k twoStrandOrigin = 0) →
      (∀ v, Y.diff ∅ twoStrandOrigin (i v) = i (Y₀.diff ∅ twoStrandOrigin v)) →
      (∀ v, Y.sign (i v) = i (Y₀.sign v)) →
      (∀ v, Y.rep g (i v) = c • i (Y₀.rep g v)) → c ≠ 0 →
      χ matrixRoot originElement ≠ χ ownRoot originElement →
      ¬ Nonempty ((homotopyClass 2).obj ((characterTwist ψ hψ).obj B) ≅
        (homotopyClass 2).obj Y) := by
    rintro a b χ Y₀ Y Q i c hab hd hs hr hc hne ⟨j⟩
    obtain ⟨e, -, he, hsign, -⟩ := Q.exists_basis ∅
    have hY₀ := Q.diff_eq_zero (fun k => (hab k).1) fun k => (hab k).2
    let r : Fin 2 → Root 2 2 := ![matrixRoot, ownRoot]
    refine (isEmpty_iso_of_odd (X := (characterTwist ψ hψ).obj B) (Y := Y)
      (w := fun k => i (e {r k})) (d := fun k => c * (χ (r k) originElement : ℂ)⁻¹) hB
      (LinearMap.ext fun v => ?_) originElement_smul hodd'
      (fun k => i.map_ne_zero_iff.2 (e.ne_zero _)) (fun k => ?_) (fun k => ?_) ?_).false j
    · obtain ⟨v, rfl⟩ := i.surjective v
      rw [hd, hY₀, LinearMap.zero_apply, map_zero]
      rfl
    · rw [hs, hsign, ← map_neg]
      simp
    · rw [hr, he, map_smul, smul_smul]
      simp [g, strongProj_strongIncl]
    · intro h
      exact hne (Units.ext (inv_injective (mul_left_cancel₀ hc h)))
  obtain ⟨Q, -⟩ := hasUnitMatrix_and_isPrintedUnit.2
  obtain ⟨R, -⟩ := hasCrossingMatrix_and_isPrintedCrossing.2
  let θ := (scaleCharacter (GL (Fin 2) ℂ) 2 2 * muCharacter _ 2 2).comp (strongProj _ 2 2)
  have hθ : (fun h => (θ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 :=
    (mul_mem scaleCharacter_mem muCharacter_mem).2.1
  let τ := copyEntry (GL (Fin 2) ℂ) (ℓ := 2) 0 (0 : Fin 2) * (copyEntry _ 1 1)⁻¹
  have hτ : (fun h => (τ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2 :=
    (positiveCharacter (n := 2) ⟨0, by decide⟩).regular
  have hne : ∀ {u v : ℂˣ}, (u : ℂ) = 2 → (v : ℂ) ≠ 2 → u ≠ v := fun hu hv h => hv (h ▸ hu)
  have hU : unitWeight matrixRoot originElement ≠ unitWeight ownRoot originElement :=
    hne (by simp [unitWeight, originElement]) (by simp [unitWeight, originElement]; norm_num)
  have hR : crossingWeight (n := 2) ⟨0, by decide⟩ matrixRoot originElement ≠
      crossingWeight (n := 2) ⟨0, by decide⟩ ownRoot originElement := by
    rw [crossingWeight, crossingWeight, if_neg (by decide), if_pos (by decide)]
    exact hne (by simp [unitWeight, originElement]) (by simp [originElement, leftStrand])
  refine ⟨fun ⟨i⟩ => ?_, fun ⟨i⟩ => ?_, fun ⟨i⟩ => ?_⟩
  · obtain ⟨j⟩ := unit_any_choice hasUnitMatrix_and_isPrintedUnit.1
    refine key Q (LinearEquiv.refl ℂ _) (fun k => ?_) (fun _ => rfl) (fun _ => rfl)
      (fun v => (one_smul ℂ _).symm) one_ne_zero hU ⟨i ≪≫ j.symm⟩
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl <;> simp [hz, yEntry]
  · obtain ⟨j⟩ := negative_any_choice _ hasCrossingMatrix_and_isPrintedCrossing.1
      ⟨θ, hθ, fun _ => rfl, rfl⟩
    refine key (Y := (characterTwist θ hθ).obj isRow_crossing.factorization) R
      (LinearEquiv.refl ℂ _) (fun k => ?_) (fun _ => rfl) (fun _ => rfl) (c := θ g)
      (fun v => rfl) (Units.ne_zero _) hR ⟨i ≪≫ j.symm⟩
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl <;> simp [hz, yEntry, tildeX]
  · obtain ⟨j⟩ := positive_any_choice _ hasCrossingMatrix_and_isPrintedCrossing.1
      ⟨θ, hθ, fun _ => rfl, rfl⟩ (χ := τ) (hχ := hτ) fun _ => rfl
    have hτθ : ∀ v : isRow_crossing.factorization.carrier, (τ g : ℂ) • (θ g : ℂ) •
        isRow_crossing.factorization.rep g v =
          (τ g * θ g : ℂ) • isRow_crossing.factorization.rep g v := fun v => smul_smul _ _ _
    refine key (Y := (characterTwist τ hτ).obj ((characterTwist θ hθ).obj
        isRow_crossing.factorization)) R (LinearEquiv.refl ℂ _) (fun k => ?_) (fun _ => rfl)
      (fun _ => rfl) (c := τ g * θ g) hτθ
      (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hR ⟨i ≪≫ j.symm⟩
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl <;> simp [hz, yEntry, tildeX]

/-- If two twists of a factorization are isomorphic up to homotopy, then an element of the torus
that fixes a zero of both columns has the same eigenvalues on them. -/
theorem exists_eigenvalue {a b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
    {w : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}
    {X : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (P : KoszulPresentation a b (weightAction w) X) {z : (configurationSpace 2 2).Point}
    (hz : ∀ k, a k z = 0 ∧ b k z = 0) {s : StrongGroup (GL (Fin 2) ℂ) 2 2}
    (hs : strongIncl _ 2 2 s • z = z) {χ ψ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ} {hχ hψ}
    (e : (homotopyClass 2).obj ((characterTwist χ hχ).obj X) ≅
      (homotopyClass 2).obj ((characterTwist ψ hψ).obj X)) (A : Finset (Root 2 2)) :
    ∃ B : Finset (Root 2 2), (ψ (strongIncl _ 2 2 s) : ℂ) * ∏ k ∈ B, (w k s : ℂ)⁻¹ =
      χ (strongIncl _ 2 2 s) * ∏ k ∈ A, (w k s : ℂ)⁻¹ := by
  have h0 : X.diff ∅ z = 0 := P.diff_eq_zero (fun k => (hz k).1) fun k => (hz k).2
  obtain ⟨φ, -, hφ⟩ := exists_equiv_of_iso e h0 h0
  obtain ⟨b, -, hb, -⟩ := P.exists_basis ∅
  have hA : X.rep (strongIncl _ 2 2 s) (b A) = (∏ k ∈ A, (w k s : ℂ)⁻¹) • b A := by
    simp [hb, strongProj_strongIncl]
  obtain ⟨B, hB⟩ := P.exists_mul_prod_inv_eq (h := strongIncl _ 2 2 s) (v := φ (b A))
    (c := ψ (strongIncl _ 2 2 s)) (d := χ (strongIncl _ 2 2 s) * ∏ k ∈ A, (w k s : ℂ)⁻¹)
    (φ.map_ne_zero_iff.2 (b.ne_zero A)) (by
      refine (hφ s hs (b A)).symm.trans ?_
      refine (congrArg φ ((congrArg (_ • ·) hA).trans (smul_smul _ _ _))).trans ?_
      exact φ.map_smul _ _)
  exact ⟨B, by simpa [strongProj_strongIncl] using hB⟩

/-- In no degree is the value on the row of p.67 itself the negative crossing. -/
theorem negative_value_not (i j : ℤ) :
    ¬IsShiftedValue i j (fun _ => printedLeft) (fun _ => printedRight)
      (negativeCrossingFactorization (n := 2) ⟨0, by decide⟩) := by
  rintro ⟨K, w, ⟨P⟩, ⟨e⟩⟩
  obtain ⟨f⟩ := printed_value P
  obtain ⟨r⟩ := nonempty_knorrer_twist
    (χ := (scaleCharacter Unit 2 2 ^ i * muCharacter Unit 2 2 ^ j)⁻¹.comp (strongProj Unit 2 2))
    (inv_mem (mul_mem (zpow_mem scaleCharacter_mem i) (zpow_mem muCharacter_mem j))).2.1
    (ψ := (scaleCharacter (GL (Fin 2) ℂ) 2 2 ^ i * muCharacter _ 2 2 ^ j)⁻¹.comp (strongProj _ 2 2))
    (inv_mem (mul_mem (zpow_mem scaleCharacter_mem i) (zpow_mem muCharacter_mem j))).2.1
    (fun _ => rfl) ((Quotient.functor _).obj K)
  have t := e.symm ≪≫ r ≪≫ (characterTwistHomotopy _ _).mapIso f
  obtain ⟨X, hX, hX'⟩ := exists_shift_eq_negativeCrossingFactorization (n := 2) ⟨0, by decide⟩
  have hn := ((twist_negativeCrossingFactorization (n := 2) ⟨0, by decide⟩).symm.trans
    (congrArg (EquivariantFactorization.twist _) hX'.symm)).trans
      (characterTwist_characterTwist X (positiveCharacter (n := 2) ⟨0, by decide⟩).regular _)
  have hq {χ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ} {hχ} (Y) :
    (characterTwistHomotopy χ hχ).obj ((homotopyClass 2).obj Y) =
      (homotopyClass 2).obj ((characterTwist χ hχ).obj Y) := rfl
  rw [hn, hq, characterTwist_characterTwist, characterTwist_characterTwist, ← hX'] at t
  have hz : transition twoStrandOrigin = 1 ∧ framedX twoStrandOrigin = 0 ∧
      ∀ k, ConfigPoint.Y twoStrandOrigin k = 0 := by
    refine ⟨?_, ?_, fun k => ?_⟩ <;> simp [transition, framedX, twoStrandOrigin]
  obtain ⟨β, Q, -⟩ := hX
  rw [(crossing_columns β).1, (crossing_columns β).2] at Q
  obtain ⟨B, hB⟩ := exists_eigenvalue Q (z := twoStrandOrigin) (fun k => by
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl <;> simp [hz, yEntry, tildeX])
    originElement_smul t {matrixRoot}
  have h₁ : (crossingWeight (n := 2) 0 matrixRoot originElement : ℂ) = 2 := by
    rw [crossingWeight, if_neg (by decide)]
    simp [unitWeight, originElement]
  have h₂ : (crossingWeight (n := 2) 0 ownRoot originElement : ℂ) = 1 := by
    rw [crossingWeight, if_pos (by decide)]
    simp [originElement, leftStrand]
  have h₃ : ((positiveCharacter (n := 2) 0).char (strongIncl _ 2 2 originElement) : ℂ) = 2 := by
    simp [positiveCharacter, copyEntry_strongIncl, originElement, leftStrand, rightStrand]
  have h₄ : originElement.2.2 = 1 := rfl
  rcases rootSets_two B with rfl | rfl | rfl | rfl <;>
    norm_num [strongProj_strongIncl, h₁, h₂, h₃, h₄] at hB

end Blob

/-- The product of no generators is invariant in the unit. -/
theorem unit_vector (n : ℕ) :
    ∃ v : (unitMatrixFactorization n).carrier, v ≠ 0 ∧ (unitMatrixFactorization n).sign v = v ∧
      ∀ h, (unitMatrixFactorization n).rep h v = v := by
  obtain ⟨_, P, -⟩ := hasUnitMatrix_unitMatrixFactorization n
  exact presentation_vector P

/-- It has the degree `(qt)⁻¹` in the negative crossing, so it is multiplied by the inverse. -/
theorem negative_vector (i : Fin (n - 1)) :
    ∃ v : (negativeCrossingFactorization i).carrier, v ≠ 0 ∧
      (negativeCrossingFactorization i).sign v = v ∧
      ∀ h, (negativeCrossingFactorization i).rep h v = (h.2.2.1 * h.2.2.2 : ℂ) • v := by
  obtain ⟨X, ⟨_, P, -⟩, e⟩ := exists_shift_eq_negativeCrossingFactorization i
  obtain ⟨v, h0, hs, hr⟩ := presentation_vector P
  rw [← e]
  refine ⟨v, h0, hs, fun h => ?_⟩
  show ((h.2.2.1 * h.2.2.2 : ℂˣ) : ℂ) • X.rep h v = _
  rw [hr, Units.val_mul]
  rfl

/-- In the positive crossing it has the degree `(qt)⁻¹` and the weights `-χ₁, χ₂`. -/
theorem positive_vector (i : Fin (n - 1)) :
    ∃ v : (positiveCrossingFactorization i).carrier, v ≠ 0 ∧
      (positiveCrossingFactorization i).sign v = v ∧
      ∀ h, (positiveCrossingFactorization i).rep h v = ((copyEntry _ 0 (leftStrand i) h : ℂ) /
        copyEntry _ 1 (rightStrand i) h * (h.2.2.1 * h.2.2.2)) • v := by
  obtain ⟨v, h0, hs, hr⟩ := negative_vector i
  rw [← twist_negativeCrossingFactorization]
  refine ⟨v, h0, hs, fun h => ?_⟩
  show ((copyEntry _ 0 (leftStrand i) h * (copyEntry _ 1 (rightStrand i) h)⁻¹ : ℂˣ) : ℂ) •
    (negativeCrossingFactorization i).rep h v = _
  rw [hr, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]

section Changes

variable {a b : Root 2 2 → (configurationSpace 2 2).Point → ℂ}
  {χ : Root 2 2 → StrongGroup (GL (Fin 2) ℂ) 2 2 → ℂˣ}
  {X : MixedFactorization (configurationSpace 2 2) (potential 2)}

/-- The coefficient of `θ_j` in the correction with one form of `θ_k`. -/
def correctionCoeff (P : KoszulPresentation a b (weightAction χ) X) (r k j : Root 2 2)
    (z : (configurationSpace 2 2).Point) : ℂ :=
  (Pi.basisFun ℂ _).ExteriorAlgebra.repr
    (P.gens.symm (X.diff {r} z (P.gens ((Pi.basisFun ℂ _).ExteriorAlgebra {k})))) {j}

theorem presentation_fixed (P : KoszulPresentation a b (weightAction χ) X) (q : Root 2 2) (t : ℂ)
    (v : X.carrier) : X.rep (rootSubgroup q t) v = v := by
  obtain ⟨v, rfl⟩ := P.gens.surjective v
  have h := P.rep_gens 1 v
  rw [map_one] at h
  rw [P.rep_gens, weightAction, strongProj_rootSubgroup]
  rw [weightAction, map_one] at h
  exact h.symm

/-- Where the row of `X̃` and the other first entry vanish, the correction with one form takes the
generator `θ₁` of this row to a multiple of `θ₂` that the matrix determines. -/
theorem change_two (P : KoszulPresentation a b (weightAction χ) X)
    (hb : b matrixRoot = framedColumn 0 1) {z : (configurationSpace 2 2).Point}
    (ha : ∀ k, a k z = 0) (h0 : b matrixRoot z = 0) :
    correctionCoeff P matrixRoot matrixRoot ownRoot z * b ownRoot z =
      2 * z.Y 1 0 1 * transition z 0 0 * transition z 1 0 / (transition z).det := by
  obtain ⟨e, he, -, hs, hd, -⟩ := P.exists_basis ∅
  have he' : e = (Pi.basisFun ℂ _).ExteriorAlgebra.map P.gens :=
    Module.Basis.eq_of_apply_eq fun A => by
      rw [he, Module.Basis.map_apply, show symmDiff ∅ A = A from bot_symmDiff A,
        Forms.shuffle_empty_right, one_smul]
  have h := lie_row_add (presentation_fixed P) hs (by simpa using hd) matrixRoot matrixRoot z
  have hz : X.diff ∅ z (e {matrixRoot}) = 0 :=
    e.repr.injective (Finsupp.ext fun A' => by rw [hd]; simp [koszulCoeff, ha, h0])
  have hr : (Finset.univ : Finset (Root 2 2)) = {matrixRoot, ownRoot} := by decide
  rw [hz, map_zero, map_zero, hr, Finset.sum_pair (by decide), h0, mul_zero, zero_add, hb,
    lie_framedColumn_two] at h
  have hc : correctionCoeff P matrixRoot matrixRoot ownRoot z =
      e.repr (X.diff {matrixRoot} z (e {matrixRoot})) {ownRoot} := by
    rw [he', Module.Basis.map_apply]
    rfl
  rw [hc]
  exact ((add_zero _).symm.trans h).symm

/-- On the unit the change of `θ₁` along the radical of the first copy is minus the `δ θ₁` of p.77,
`-2 y₂ u₁₁ θ₂`: the derivative of functions here is the source's `-δ`. -/
theorem unit_change {β : (configurationSpace 2 2).Point → ℂ}
    (P : KoszulPresentation (column (fun z => framedX z 1 0) β)
      (column yEntry fun z => transition z 1 0) (weightAction χ) X)
    {z : (configurationSpace 2 2).Point} (hx : framedX z 1 0 = 0) (hβ : β z = 0)
    (hy : yEntry z = 0) (hu : transition z 1 0 ≠ 0) :
    correctionCoeff P matrixRoot matrixRoot ownRoot z =
      2 * z.Y 1 0 1 * transition z 0 0 / (transition z).det := by
  have h := change_two P (funext fun z => (framedColumn_two z).symm) (z := z) (fun k => by
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
    exacts [hx, hβ]) hy
  refine mul_right_cancel₀ hu (h.trans ?_)
  ring

/-- On the negative crossing it is minus the `δ θ₁ = -2 u₁₁ θ₂` of p.78. -/
theorem crossing_change (P : KoszulPresentation (column (fun z => framedX z 1 0) tildeX)
      (column yEntry fun z => transition z 1 0 * z.Y 1 0 1 / (transition z).det) (weightAction χ) X)
    {z : (configurationSpace 2 2).Point} (hx : framedX z 1 0 = 0) (ht : tildeX z = 0)
    (hy : yEntry z = 0) (hu : transition z 1 0 * z.Y 1 0 1 / (transition z).det ≠ 0) :
    correctionCoeff P matrixRoot matrixRoot ownRoot z = 2 * transition z 0 0 := by
  have h := change_two P (funext fun z => (framedColumn_two z).symm) (z := z) (fun k => by
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
    exacts [hx, ht]) hy
  refine mul_right_cancel₀ hu (h.trans ?_)
  ring

/-- On the blob it is minus the `δ θ₁ = -2 u₂₁ u₁₁ θ₂'` of p.77. -/
theorem blob_change (P : KoszulPresentation
      (column (fun z => framedX z 1 0) fun z => transition z 1 0 * tildeX z)
      (column yEntry fun z => z.Y 1 0 1 / (transition z).det) (weightAction χ) X)
    {z : (configurationSpace 2 2).Point} (hx : framedX z 1 0 = 0)
    (ht : transition z 1 0 * tildeX z = 0) (hy : yEntry z = 0)
    (hu : z.Y 1 0 1 / (transition z).det ≠ 0) :
    correctionCoeff P matrixRoot matrixRoot ownRoot z =
      2 * transition z 1 0 * transition z 0 0 := by
  have h := change_two P (funext fun z => (framedColumn_two z).symm) (z := z) (fun k => by
    rcases eq_matrixRoot_or_ownRoot k with rfl | rfl
    exacts [hx, ht]) hy
  refine mul_right_cancel₀ hu (h.trans ?_)
  ring

/-- There are such points, so no choice of the corrections vanishes. -/
theorem crossing_corrections_ne_zero :
    ∃ z, (negativeCrossingFactorization (n := 2) ⟨0, by decide⟩).diff {matrixRoot} z ≠ 0 := by
  obtain ⟨X, ⟨χ, hχ, -, hX⟩, ⟨P⟩⟩ := negative_two_strands
  let z : (configurationSpace 2 2).Point :=
    (⟨0, ![1, Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)],
      fun _ => !![0, 1; 0, 0], fun _ i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩ :
      ConfigPoint 2 2)
  have hu : transition z = !![1, 0; 1, 1] := by
    simp [transition, z, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hx : framedX z = 0 := by simp [framedX, z]
  have hy : z.Y 0 0 1 = 1 ∧ z.Y 1 0 1 = 1 := by simp [z]
  refine ⟨z, fun h0 => ?_⟩
  rw [hX] at h0
  have h := crossing_change P (z := z) (by simp [hx]) (by simp [tildeX, hx])
    (by simp [yEntry, hu, hy]) (by simp [hu, hy])
  have h1 : X.diff {matrixRoot} z = 0 := h0
  simp [correctionCoeff, h1, hu] at h

end Changes

/-- On three strands the crossing of the last two changes the row of their entry alone: on the
slice the entries `u₂₁`, `u₃₁` stay and `u₃₂` gives way to `u₂₂ (x₂₂ - x₃₃) + u₃₂ x₂₃`. -/
theorem negative_three :
    ∃ a b : Root 3 2 → (configurationSpace 3 2).Point → ℂ, HasColumns ⟨1, by decide⟩ a b ∧
      ∀ z : (configurationSpace 3 2).Point, z.g 0 = 1 →
        b ⟨1, 0, 1, by decide⟩ z = (z.g 1).val 1 0 ∧
          b ⟨1, 0, 2, by decide⟩ z = (z.g 1).val 2 0 ∧
          a ⟨1, 1, 2, by decide⟩ z =
            (z.g 1).val 1 1 * (z.X 1 1 - z.X 2 2) + (z.g 1).val 2 1 * z.X 1 2 := by
  obtain ⟨X, ⟨β, P, -⟩, hX⟩ := exists_isShift_negative (n := 3) ⟨1, by decide⟩
  refine ⟨_, _, ⟨X, hX, ⟨P⟩⟩, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · rw [if_neg (by decide), if_neg (by decide)]
    simp [transition, hz]
  · rw [if_neg (by decide), if_neg (by decide)]
    simp [transition, hz]
  · rw [if_pos (by decide), crossingRow, if_pos (by decide)]
    simp [transition, framedX, hz, leftStrand, rightStrand]

/-- At `g₁ = g₂ = 1` the own row of a crossing is `[x_ii - x_jj | 0]`. -/
theorem crossing_at_identity (i : Fin (n - 1)) :
    ∃ a b : Root n 2 → (configurationSpace n 2).Point → ℂ, HasColumns i a b ∧
      ∀ z : (configurationSpace n 2).Point, z.g 0 = 1 → z.g 1 = 1 →
        a (crossingRoot i) z =
            z.X (leftStrand i) (leftStrand i) - z.X (rightStrand i) (rightStrand i) ∧
          b (crossingRoot i) z = 0 := by
  obtain ⟨X, ⟨β, P, -⟩, hX⟩ := exists_isShift_negative i
  refine ⟨_, _, ⟨X, hX, ⟨P⟩⟩, fun z h0 h1 => ⟨?_, ?_⟩⟩
  · rw [if_pos rfl, crossingRow, if_pos rfl]
    simp [transition, framedX, h0, h1, leftStrand, rightStrand, Fin.ext_iff]
  · rw [if_pos rfl, crossingColumn]
    simp [transition, h0, h1, leftStrand, rightStrand, Fin.ext_iff]

/-- On the parabolic of the two strands, where the other entries of `u` below the diagonal vanish,
the second entries at the block are those of two strands at the block of `u` and of the `Y`. -/
theorem columns_on_parabolic (i : Fin (n - 1)) (z : (configurationSpace n 2).Point)
    (hz : ∀ k l, l < k → (k, l) ≠ (rightStrand i, leftStrand i) → transition z k l = 0) :
    let D := transition z (leftStrand i) (leftStrand i) *
        transition z (rightStrand i) (rightStrand i) -
      transition z (leftStrand i) (rightStrand i) * transition z (rightStrand i) (leftStrand i)
    crossingColumn i z * D =
        transition z (rightStrand i) (leftStrand i) * z.Y 1 (leftStrand i) (rightStrand i) ∧
      framedColumn (leftStrand i) (rightStrand i) z * D =
        z.Y 0 (leftStrand i) (rightStrand i) * D -
          z.Y 1 (leftStrand i) (rightStrand i) *
            transition z (leftStrand i) (leftStrand i) ^ 2 := by
  intro D
  set lo := leftStrand i
  set hi := rightStrand i
  have hlov : (lo : ℕ) = i := rfl
  have hhiv : (hi : ℕ) = i + 1 := rfl
  let β : Fin n → Fin n := fun k => if k = hi then lo else k
  have hu : (transition z).BlockTriangular β := fun k l hkl => by
    refine hz k l ?_ fun e => ?_
    · simp only [β, Fin.lt_def] at hkl ⊢
      split_ifs at hkl with h1 h2 h3 <;> simp_all <;> omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      simp [β] at hkl
  have hinv := inverseTransition_mul z
  have : Invertible (transition z) := invertibleOfLeftInverse _ _ hinv
  have hv : (inverseTransition z).BlockTriangular β := by
    have h := blockTriangular_inv_of_blockTriangular hu
    rwa [Matrix.inv_eq_left_inv hinv] at h
  have hblock : ∀ p r, (p = lo ∨ p = hi) → (r = lo ∨ r = hi) →
      inverseTransition z p lo * transition z lo r +
        inverseTransition z p hi * transition z hi r = if p = r then 1 else 0 := fun p r hp hr => by
    rw [← Matrix.one_apply (α := ℂ) (i := p) (j := r), ← hinv, Matrix.mul_apply]
    symm
    refine Finset.sum_eq_add_of_mem lo hi (Finset.mem_univ _) (Finset.mem_univ _)
      (leftStrand_lt_rightStrand i).ne fun q _ hq => ?_
    have hp' : β p = lo := by rcases hp with rfl | rfl <;> simp [β]
    have hr' : β r = lo := by rcases hr with rfl | rfl <;> simp [β]
    rcases lt_or_gt_of_ne hq.1 with h | h
    · rw [hv (show β q < β p by simp only [hp', β, if_neg hq.2]; exact h), zero_mul]
    · rw [hu (show β r < β q by simp only [hr', β, if_neg hq.2]; exact h), mul_zero]
  have e11 := hblock lo lo (Or.inl rfl) (Or.inl rfl)
  have e12 := hblock lo hi (Or.inl rfl) (Or.inr rfl)
  have e21 := hblock hi lo (Or.inr rfl) (Or.inl rfl)
  have e22 := hblock hi hi (Or.inr rfl) (Or.inr rfl)
  have hne : lo ≠ hi := (leftStrand_lt_rightStrand i).ne
  rw [if_pos rfl] at e11 e22
  rw [if_neg hne] at e12
  rw [if_neg hne.symm] at e21
  refine ⟨?_, ?_⟩
  · simp only [crossingColumn, D]
    linear_combination
      transition z hi lo * z.Y 1 lo hi *
        ((inverseTransition z hi lo * transition z lo hi +
            inverseTransition z hi hi * transition z hi hi) * e11 + e22 -
          (inverseTransition z hi lo * transition z lo lo +
            inverseTransition z hi hi * transition z hi lo) * e12)
  · have hsum : (transition z * z.Y 1 * inverseTransition z) lo hi =
        transition z lo lo * z.Y 1 lo hi * inverseTransition z hi hi := by
      rw [Matrix.mul_apply, Finset.sum_eq_single hi, Matrix.mul_apply, Finset.sum_eq_single lo]
      · intro k _ hk
        rcases le_or_gt hi k with h | h
        · rw [z.Y_strict 1 k hi h, mul_zero]
        · have h' : k < lo := by
            simp only [Fin.lt_def] at h ⊢
            have : (k : ℕ) ≠ lo := fun e => hk (Fin.ext e)
            omega
          rw [hz lo k h' fun e => hne (congrArg Prod.fst e), zero_mul]
      · exact fun h => absurd (Finset.mem_univ lo) h
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with h | h
        · rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => ?_, zero_mul]
          rcases le_or_gt l k with h' | h'
          · rw [z.Y_strict 1 k l h', mul_zero]
          · have h'' : k < lo := by simp only [Fin.lt_def] at h h' ⊢; omega
            rw [hz lo k h'' fun e => hne (congrArg Prod.fst e), zero_mul]
        · rw [hv (show β hi < β l by
            simp only [β, if_true, if_neg h.ne']
            exact (leftStrand_lt_rightStrand i).trans h), mul_zero]
      · exact fun h => absurd (Finset.mem_univ hi) h
    rw [framedColumn, Matrix.sub_apply, hsum]
    simp only [D]
    linear_combination -(transition z lo lo * z.Y 1 lo hi) *
      (transition z lo lo * e22 - transition z lo hi * e21)

/-- A crossing is induced from two strands: on the parabolic of its strands the rows at the block
are those of p.78 at the blocks of `X̃`, of `u` and of the `Y`. -/
theorem crossing_on_parabolic (i : Fin (n - 1)) :
    let p := leftStrand i
    let q := rightStrand i
    let r : Root n 2 := ⟨0, p, q, leftStrand_lt_rightStrand i⟩
    ∃ a b, HasColumns i a b ∧ ∀ z : (configurationSpace n 2).Point,
      (∀ k l, l < k → (k, l) ≠ (q, p) → transition z k l = 0) →
        let x := framedX z
        let u := transition z
        let Δ := u p p * u q q - u p q * u q p
        a r z = x q p ∧ b r z * Δ = z.Y 0 p q * Δ - z.Y 1 p q * u p p ^ 2 ∧
          a (crossingRoot i) z = u p p * (x p p - x q q) + u q p * x p q ∧
          b (crossingRoot i) z * Δ = u q p * z.Y 1 p q := by
  intro p q r
  obtain ⟨X, ⟨β, P, -⟩, hX⟩ := exists_isShift_negative i
  have hr : r ≠ crossingRoot i := fun h => zero_ne_one (congrArg Root.copy h)
  refine ⟨_, _, ⟨X, hX, ⟨P⟩⟩, fun z hz => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [if_neg hr, if_pos rfl]
  · rw [if_neg hr, if_pos rfl]
    exact (columns_on_parabolic i z hz).2
  · rw [if_pos rfl, crossingRow, if_pos rfl]
  · rw [if_pos rfl]
    exact (columns_on_parabolic i z hz).1

/-- **Induced crossings.**  For all strands `i` and `i + 1` of a braid the two crossings come
through the functor `Ind_{i,i+1}` from the same factorization for two strands and from its twist by
`(-χ₁, χ₂)`, up to the action of `T_sc`. -/
theorem crossings_induced (i : Fin (n - 1)) :
    let Ind := fun K : MixedFactorization (reducedSpace 2) fun z => -reducedPotential 2 z =>
      (degreeShift (n * (n - 1)) 0).obj ((knorrerFunctor n).obj
        ((inclusionFunctor (a := i) (r := 2) (by omega)).obj ((Quotient.functor _).obj K))).as
    Nonempty ((homotopyClass n).obj (Ind reducedCrossing) ≅ (homotopyClass n).obj
        ((degreeShift (-1) (-1)).obj (positiveCrossingFactorization i))) ∧
      Nonempty ((homotopyClass n).obj (Ind ((characterTwist
          ((copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1)
          (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj reducedCrossing)) ≅
        (homotopyClass n).obj ((degreeShift (-1) (-1)).obj (negativeCrossingFactorization i))) := by
  have h := FurtherNotions.OblomkovRozansky.nonempty_strandImage_reducedCrossing i
  have h' := FurtherNotions.OblomkovRozansky.nonempty_strandImage_inverse i
    (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))
  intro Ind
  rw [FurtherNotions.OblomkovRozansky.degreeShift_obj, FurtherNotions.OblomkovRozansky.degreeShift_obj]
  exact ⟨h, h'⟩

/-- There are maps in both directions whose composites are homotopic to the identities. -/
def AreEquivalent (X Y : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X), EquivariantFactorization.homotopic (f ≫ g) (𝟙 X) ∧
    EquivariantFactorization.homotopic (g ≫ f) (𝟙 Y)

theorem areEquivalent_of_iso
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)}
    (h : Nonempty ((homotopyClass n).obj X ≅ (homotopyClass n).obj Y)) : AreEquivalent X Y := by
  obtain ⟨e⟩ := h
  obtain ⟨f, hf⟩ := (homotopyClass n).map_surjective e.hom
  obtain ⟨g, hg⟩ := (homotopyClass n).map_surjective e.inv
  refine ⟨f, g, (Quotient.functor_map_eq_iff _ _ _).1 ?_, (Quotient.functor_map_eq_iff _ _ _).1 ?_⟩
  · exact ((homotopyClass n).map_comp f g).trans (by rw [hf, hg, e.hom_inv_id]; rfl)
  · exact ((homotopyClass n).map_comp g f).trans (by rw [hf, hg, e.inv_hom_id]; rfl)

/-- In maps of factorizations: the convolution of the unit with any `X` is equivalent to `X`, and
that of the two crossings to the unit. -/
theorem laws_in_maps (i : Fin (n - 1)) :
    let q : MixedFactorization (configurationSpace n 2) (potential n) ⥤ _ :=
      Quotient.functor EquivariantFactorization.homotopic
    let conv := fun X Y => ((convolution n).obj (q.obj X, q.obj Y)).as
    (∀ X, AreEquivalent (conv (unitMatrixFactorization n) X) X ∧
        AreEquivalent (conv X (unitMatrixFactorization n)) X) ∧
      AreEquivalent (conv (positiveCrossingFactorization i) (negativeCrossingFactorization i))
        (unitMatrixFactorization n) :=
  ⟨fun X => (unit_law ((homotopyClass n).obj X)).imp areEquivalent_of_iso areEquivalent_of_iso,
    areEquivalent_of_iso (braid_relations i).1.1⟩

/-- The formula `C_-^(i) = C_+^(i)⟨-χ_i, χ_j⟩` of p.68: the negative crossing is the positive one,
with the action multiplied by the diagonal entry of the second triangular matrix at the strand
`i + 1` over that of the first at `i`. -/
theorem negative_of_positive (i : Fin (n - 1)) :
    let P := positiveCrossingFactorization i
    let N := negativeCrossingFactorization i
    ∃ e : N.carrier ≃ₗ[ℂ] P.carrier, (∀ v, e (N.sign v) = P.sign (e v)) ∧
      (∀ T z v, e (N.diff T z v) = P.diff T z (e v)) ∧
      ∀ h v, e (N.rep h v) = ((h.2.1 1).1.val (rightStrand i) (rightStrand i) /
        (h.2.1 0).1.val (leftStrand i) (leftStrand i)) • P.rep h (e v) := by
  refine ⟨LinearEquiv.refl ℂ _, fun _ => rfl, fun _ _ _ => rfl, fun h v => ?_⟩
  show (((copyEntry _ 0 (leftStrand i) h)⁻¹ * copyEntry _ 1 (rightStrand i) h : ℂˣ) : ℂ) •
    (positiveCrossingFactorization i).rep h v = _
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_comm, ← div_eq_mul_inv]
  rfl

end Generators

end OblomkovRozansky.KoszulMatricesSanity

end
