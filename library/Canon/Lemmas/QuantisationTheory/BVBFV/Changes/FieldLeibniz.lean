/-
The differential of a coefficient times collapsed fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleRegular
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation

/-!
# The differential of collapsed fields

The derivation of the fields, applied to a coefficient times fields, gives the differential of the
product less the product with the differentiated coefficient.

## Main definitions

* `QuantisationTheory.BVBFV.fieldMap`: the linear field of the differential of the fields.
* `QuantisationTheory.BVBFV.productForm`: the product in its own degree.

## Main results

* `QuantisationTheory.BVBFV.derivation_frontTerm_left`: the derivation on the collapsed fields.

This file contains lemmas and auxiliary definitions only.
-/

open Module Function
open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

variable (ι ρ deg) in
/-- The linear field of the differential of the fields on a clopen part and its complement. -/
def fieldMap (hA : IsClopen aPart) :
    GradedMap (compositeSpace n N ι ρ aPart deg) (compositeSpace n N ι ρ aPart deg) (-1) where
  components
    | Sum.inl _ => []
    | Sum.inr (inA, I, q) => [⟨Sum.inr (inA, I, q + 1),
        signedDerivativeLinear (s := bif inA then aPart else aPartᶜ)
          (by cases inA
              exacts [hA.compl.isClosed, hA.isClosed])
          (compositeDegree n inA I.1.length - q) q⟩]
  degree_eq
    | Sum.inl _, _, h => absurd h List.not_mem_nil
    | Sum.inr (inA, I, q), _, h => by
      obtain rfl := List.mem_singleton.1 h
      show compositeDegree n inA I.1.length - ((q + 1 : ℕ) : ℤ) = _ - (q : ℤ) + -1
      push_cast
      ring

/-- The derivation of the fields is that of this linear field. -/
theorem fieldDerivation_eq_derivation_fieldMap (hA : IsClopen aPart) {R : Type} [CommRing R]
    (F : List (compositeSpace n N ι ρ aPart deg).Point → R) :
    fieldDerivation F = derivation (fieldMap ι ρ deg hA) F := by
  suffices h : ∀ pre l, fieldDerivationAux F pre l =
      derivationAux (fieldMap ι ρ deg hA) F pre l from funext fun l => h [] l
  intro pre l
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    simp only [fieldDerivationAux, derivationAux, ih]
    rcases x with ⟨r | ⟨inA, I, q⟩, α⟩ <;> rfl

/-- The product of two forms. -/
def wedgeField (γ δ : GradedForm n N) : GradedForm n N :=
  ⟨γ.1 + δ.1, Manifold.wedgeForms γ.2 δ.2⟩

/-- The differential of a form. -/
def derivativeForm (γ : GradedForm n N) : GradedForm n N :=
  ⟨γ.1 + 1, Manifold.extDeriv (𝓡 n) γ.2⟩

/-- The product of a form with fields, in its degree. -/
def productForm (γ : GradedForm n N) (S : List (compositeSpace n N ι ρ aPart deg).Point) :
    GradedForm n N :=
  ⟨γ.1 + (S.map fieldDegree).sum, fieldProduct γ S (γ.1 + (S.map fieldDegree).sum)⟩

/-- The first field is absorbed by the coefficient. -/
theorem fieldProduct_cons (γ : GradedForm n N)
    (x : (compositeSpace n N ι ρ aPart deg).Point)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ) :
    fieldProduct γ (x :: S) q = fieldProduct (wedgeField γ (variableField x)) S q := by
  refine form_ext fun y v => ?_
  refine (fieldProduct_apply γ _ q y v).trans (Eq.trans ?_ (fieldProduct_apply _ S q y v).symm)
  rw [List.map_cons, ← variableField_at x y]
  exact (wedgeValue_wedgeAt_cons (γ.at' y) ((variableField x).at' y) _ v).symm

/-- The first field of a product. -/
theorem productForm_cons (γ : GradedForm n N) (x : (compositeSpace n N ι ρ aPart deg).Point)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) :
    productForm γ (x :: S) = productForm (wedgeField γ (variableField x)) S := by
  have hdeg : γ.1 + ((x :: S).map fieldDegree).sum =
      (wedgeField γ (variableField x)).1 + (S.map fieldDegree).sum := by
    simp only [wedgeField, variableField_fst, List.map_cons, List.sum_cons, Nat.add_assoc]
  unfold productForm
  rw [hdeg, fieldProduct_cons]

/-- The product with no fields. -/
theorem productForm_nil (γ : GradedForm n N) :
    productForm γ ([] : List (compositeSpace n N ι ρ aPart deg).Point) = γ := by
  obtain ⟨k, φ⟩ := γ
  refine congrArg (Sigma.mk k) (form_ext fun y v => ?_)
  exact (fieldProduct_apply _ _ k y v).trans (wedgeValue_singleton_apply _ v)

/-- **The Leibniz rule** under further fields. -/
theorem fieldProduct_derivativeForm_wedgeField (γ δ : GradedForm n N)
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ.2) (hω : Manifold.IsSmoothForm (𝓡 n) δ.2)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ) :
    fieldProduct (derivativeForm (wedgeField γ δ)) S q =
      fieldProduct (wedgeField (derivativeForm γ) δ) S q +
        ((-1 : ℝ) ^ γ.1) • fieldProduct (wedgeField γ (derivativeForm δ)) S q := by
  refine form_ext fun y v => ?_
  refine (fieldProduct_apply _ S q y v).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (fieldProduct_apply _ S q y v)
    (congrArg (((-1 : ℝ) ^ γ.1) * ·) (fieldProduct_apply _ S q y v))).symm)
  generalize S.map (fun x => variableForm x y) = l
  have hcast : ∀ {p p' : ℕ} (h : p = p') (a : EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ),
      (⟨p', castDegree h a⟩ : HomForm (EuclideanSpace ℝ (Fin n))) = ⟨p, a⟩ := by
    intro p p' h a
    subst h
    rfl
  let a : EuclideanSpace ℝ (Fin n) [⋀^Fin γ.1]→L[ℝ] ℝ := (γ.at' y).2
  let a' : EuclideanSpace ℝ (Fin n) [⋀^Fin (γ.1 + 1)]→L[ℝ] ℝ := ((derivativeForm γ).at' y).2
  let b : EuclideanSpace ℝ (Fin n) [⋀^Fin δ.1]→L[ℝ] ℝ := (δ.at' y).2
  let b' : EuclideanSpace ℝ (Fin n) [⋀^Fin (δ.1 + 1)]→L[ℝ] ℝ := ((derivativeForm δ).at' y).2
  have hhead : (derivativeForm (wedgeField γ δ)).at' y =
      ⟨γ.1 + δ.1 + 1, castDegree (Nat.add_right_comm γ.1 1 δ.1) (Manifold.wedgeAt a' b) +
        ((-1 : ℝ) ^ γ.1) • Manifold.wedgeAt a b'⟩ := by
    refine congrArg (Sigma.mk (γ.1 + δ.1 + 1)) (ContinuousAlternatingMap.ext fun w => ?_)
    refine (Manifold.WedgeAlgebra.extDeriv_wedgeForms_apply hγ hω y w).trans ?_
    exact congrArg₂ (· + ·) (castDegree_apply _ _ _).symm rfl
  rw [hhead]
  refine (wedgeValue_add [] l _ _ v).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [List.nil_append, hcast]
    rfl
  · exact wedgeValue_smul [] l _ _ v

/-- A product with a scaled field. -/
theorem fieldProduct_wedgeField_scaled (γ δ : GradedForm n N) (c : ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ) :
    fieldProduct (wedgeField γ (scaledForm c δ)) S q = c • fieldProduct (wedgeField γ δ) S q := by
  refine form_ext fun y v => ?_
  refine (fieldProduct_apply _ S q y v).trans (Eq.trans ?_
    (congrArg (c * ·) (fieldProduct_apply _ S q y v)).symm)
  have h : (wedgeField γ (scaledForm c δ)).at' y =
      ⟨γ.1 + δ.1, c • Manifold.wedgeAt (γ.at' y).2 (δ.at' y).2⟩ :=
    congrArg (Sigma.mk (γ.1 + δ.1))
      (Manifold.WedgeAlgebra.wedgeAt_smul_right (E := EuclideanSpace ℝ (Fin n)) c _ _)
  rw [h]
  exact wedgeValue_smul [] _ c _ v

/-- A smooth coefficient times a field is smooth on the part. -/
theorem wedgeField_mem {inA : Bool} {γ : GradedForm n N}
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1) {δ : GradedForm n N}
    (hω : Manifold.IsSmoothForm (𝓡 n) δ.2) :
    (wedgeField γ δ).2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) (γ.1 + δ.1) := by
  refine ⟨Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hγ.1 hω, fun y hy => ?_⟩
  have hz : (γ.at' y).2 = 0 := hγ.2 y hy
  have h0 : ∀ b : EuclideanSpace ℝ (Fin n) [⋀^Fin δ.1]→L[ℝ] ℝ,
      Manifold.wedgeAt (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin γ.1]→L[ℝ] ℝ) b = 0 := fun b => by
    rw [← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin γ.1]→L[ℝ] ℝ),
      Manifold.WedgeAlgebra.wedgeAt_smul_left, zero_smul]
  exact (congrArg (fun a => Manifold.wedgeAt a (δ.at' y).2) hz).trans (h0 _)

/-- The differential of a form on a closed part is on the part. -/
theorem derivativeForm_mem (hA : IsClopen aPart) {inA : Bool} {γ : GradedForm n N}
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1) :
    (derivativeForm γ).2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) (γ.1 + 1) :=
  extDeriv_mem_sideForms (s := bif inA then aPart else aPartᶜ)
    (by cases inA
        exacts [hA.compl.isClosed, hA.isClosed]) ⟨γ.2, hγ⟩

/-- The product of two signs of parities. -/
theorem signParity_mul (a b : ℤ) : signParity a * signParity b = signParity (a + b) := by
  simp [signParity, Int.negOnePow_add]

theorem signParity_congr_even {a b : ℤ} (h : Even (a - b)) : signParity a = signParity b := by
  rw [signParity, signParity, (Int.negOnePow_eq_iff a b).2 h]

/-- The terms with a differentiated field cancel. -/
theorem leibniz_signs (A B C : ℂ) {a₁ u v w R b e d f g : ℤ}
    (hB : Even (v + w + b - f)) (hC : Even (v + w + e - g))
    (hA : Even (a₁ + u - (v + w + R + e + d))) :
    signParity a₁ * (signParity u * A) +
        signParity v * (signParity w * (signParity R *
          (signParity b * B - signParity e * (C + signParity d * A)))) =
      signParity R * (signParity f * B - signParity g * C) := by
  have h1 := signParity_congr_even hA
  have h2 := signParity_congr_even hB
  have h3 := signParity_congr_even hC
  simp only [← signParity_mul] at h1 h2 h3
  linear_combination A * h1 + signParity R * B * h2 - signParity R * C * h3

theorem koszulSign_eq_signParity (a b : ℤ) : koszulSign ℂ a b = signParity (a * b) :=
  rfl

theorem fieldSign_eq_signParity (k : ℕ) (S : List (compositeSpace n N ι ρ aPart deg).Point) :
    ((fieldSign k S : ℤ) : ℂ) =
      signParity ((k : ℤ) * (compositeSpace n N ι ρ aPart deg).listDegree S +
        formParity (S.map fun x =>
          (fieldDegree x, (compositeSpace n N ι ρ aPart deg).degree x.1))) := by
  simp only [fieldSign, formParity, signParity, List.map_map, GradedSpace.listDegree]
  rfl

theorem neg_one_pow_eq_signParity (d : ℕ) : (((-1 : ℝ) ^ d : ℝ) : ℂ) = signParity (d : ℤ) := by
  simp [signParity, Int.coe_negOnePow_natCast]

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) {inA : Bool}
  {J : List ι} {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
  (r : List ((Bool × ι × ρ) × ℝ))

variable (inA J F) in
/-- The value of a functional on a form put in the place of one field. -/
def formValue (rest : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ)
    (δ : GradedForm n N) : ℂ :=
  (collapsedValue oN inA J δ.2 F rest).coeff m

/-- A front term through the value on the product. -/
theorem frontTerm_eq_formValue (γ : GradedForm n N)
    (S T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    frontTerm oN inA J γ F r S T m =
      signParity ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable) *
          (compositeSpace n N ι ρ aPart deg).listDegree S +
        ((γ.1 : ℤ) * (compositeSpace n N ι ρ aPart deg).listDegree S +
          formParity (S.map fun x =>
            (fieldDegree x, (compositeSpace n N ι ρ aPart deg).degree x.1)))) *
        formValue oN inA J F (r.map residualVariable ++ T) m (productForm γ S) := by
  rw [frontTerm, collapsedTerm, fieldSign_eq_signParity, koszulSign_eq_signParity, ← mul_assoc,
    signParity_mul]
  rfl

variable (hF : F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
include hF

/-- The Leibniz rule in the values. -/
theorem formValue_leibniz (hA : IsClopen aPart) {γ : GradedForm n N}
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1)
    {δ : GradedForm n N} (hω : Manifold.IsSmoothForm (𝓡 n) δ.2)
    (S rest : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    formValue oN inA J F rest m (productForm (derivativeForm (wedgeField γ δ)) S) =
      formValue oN inA J F rest m (productForm (wedgeField (derivativeForm γ) δ) S) +
        signParity (γ.1 : ℤ) *
          formValue oN inA J F rest m (productForm (wedgeField γ (derivativeForm δ)) S) := by
  have h1 : (wedgeField (derivativeForm γ) δ).2 ∈
      sideForms n N (bif inA then aPart else aPartᶜ) (γ.1 + 1 + δ.1) :=
    wedgeField_mem (γ := derivativeForm γ) (derivativeForm_mem hA hγ) hω
  have h2 := wedgeField_mem (aPart := aPart) hγ hω.extDeriv (δ := derivativeForm δ)
  simp only [formValue, productForm]
  rw [show (wedgeField (derivativeForm γ) δ).1 = (derivativeForm (wedgeField γ δ)).1 from
      Nat.add_right_comm γ.1 1 δ.1,
    show (wedgeField γ (derivativeForm δ)).1 = (derivativeForm (wedgeField γ δ)).1 from rfl,
    fieldProduct_derivativeForm_wedgeField γ δ hγ.1 hω,
    collapsedValue_add hF inA J (fieldProduct_mem_sideForms h1 _ _)
      (Submodule.smul_mem _ _ (fieldProduct_mem_sideForms h2 _ _)),
    collapsedValue_smul hF inA J (fieldProduct_mem_sideForms h2 _ _), HahnSeries.coeff_add,
    HahnSeries.coeff_smul, smul_eq_mul, neg_one_pow_eq_signParity]

/-- A differentiated field in front. -/
theorem formValue_fieldMap (hA : IsClopen aPart) {γ : GradedForm n N}
    (hγ : γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1) (s : Bool)
    (I : {I : List ι // I ≠ []}) (q : ℕ) (α : sideForms n N (bif s then aPart else aPartᶜ) q)
    (S rest : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    formValue oN inA J F rest m (productForm γ (⟨Sum.inr (s, I, q + 1),
        signedDerivative (bif s then aPart else aPartᶜ) (compositeDegree n s I.1.length - q) q α⟩ ::
          S)) =
      signParity (compositeDegree n s I.1.length - q) *
        formValue oN inA J F rest m
          (productForm (wedgeField γ (derivativeForm ⟨q, α.1⟩)) S) := by
  have hs : IsClosed (bif s then aPart else aPartᶜ) := by
    cases s
    exacts [hA.compl.isClosed, hA.isClosed]
  set u : ℝ := signValue (compositeDegree n s I.1.length - q).negOnePow with hu
  have hx : variableField (deg := deg) (ρ := ρ) (aPart := aPart)
      ⟨Sum.inr (s, I, q + 1), signedDerivative (bif s then aPart else aPartᶜ)
        (compositeDegree n s I.1.length - q) q α⟩ = scaledForm u (derivativeForm ⟨q, α.1⟩) :=
    congrArg (Sigma.mk (q + 1)) (funext fun y => signedDerivative_apply hs _ α y)
  have hmem : (wedgeField γ (derivativeForm ⟨q, α.1⟩)).2 ∈
      sideForms n N (bif inA then aPart else aPartᶜ) (γ.1 + (q + 1)) :=
    wedgeField_mem hγ α.2.1.extDeriv (δ := derivativeForm ⟨q, α.1⟩)
  rw [productForm_cons, hx]
  simp only [formValue, productForm]
  rw [show (wedgeField γ (scaledForm u (derivativeForm ⟨q, α.1⟩))).1 =
      (wedgeField γ (derivativeForm ⟨q, α.1⟩)).1 from rfl, fieldProduct_wedgeField_scaled,
    collapsedValue_smul hF inA J (fieldProduct_mem_sideForms hmem _ _), HahnSeries.coeff_smul,
    smul_eq_mul]
  simp [u, signValue, signParity]

/-- **The derivation on the collapsed fields**: the differential of the product less the product
with the differentiated coefficient. -/
theorem derivation_frontTerm_left (hA : IsClopen aPart)
    (T : List (compositeSpace n N ι ρ aPart deg).Point) (m : ℤ) :
    ∀ (S : List (compositeSpace n N ι ρ aPart deg).Point) (γ : GradedForm n N), OnPart inA S →
      γ.2 ∈ sideForms n N (bif inA then aPart else aPartᶜ) γ.1 →
      derivation (fieldMap ι ρ deg hA) (fun S' => frontTerm oN inA J γ F r S' T m) S =
        signParity ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable)) *
          (signParity ((compositeSpace n N ι ρ aPart deg).listDegree S +
              ((compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable) *
                  (compositeSpace n N ι ρ aPart deg).listDegree S +
                ((γ.1 : ℤ) * (compositeSpace n N ι ρ aPart deg).listDegree S +
                  formParity (S.map fun x =>
                    (fieldDegree x, (compositeSpace n N ι ρ aPart deg).degree x.1))))) *
              formValue oN inA J F (r.map residualVariable ++ T) m
                (derivativeForm (productForm γ S)) -
            frontTerm oN inA J (derivativeForm γ) F r S T m) := by
  set R := (compositeSpace n N ι ρ aPart deg).listDegree (r.map residualVariable) with hR
  intro S
  induction S with
  | nil =>
    intro γ _ _
    rw [derivation_nil, frontTerm_eq_formValue, productForm_nil, productForm_nil]
    simp [GradedSpace.listDegree, formParity, derivativeForm, sub_self]
  | cons x S ih =>
    intro γ hS hγ
    rcases x with ⟨e | ⟨s, I, q⟩, α⟩
    · obtain ⟨I, hI⟩ := hS _ List.mem_cons_self
      simp [CompositeIndex.block?] at hI
    set x : (compositeSpace n N ι ρ aPart deg).Point := ⟨Sum.inr (s, I, q), α⟩
    set p : ℤ := compositeDegree n s I.1.length - q with hp
    have hS' : OnPart inA S := fun z hz => hS z (List.mem_cons_of_mem _ hz)
    have hγ' := wedgeField_mem (aPart := aPart) hγ α.2.1 (δ := ⟨q, α.1⟩)
    set γ' : GradedForm n N := wedgeField γ ⟨q, α.1⟩ with hγ'def
    have hins : insertion x (fun S' => frontTerm oN inA J γ F r S' T m) =
        signParity (R * p + (γ.1 : ℤ) * p) • fun S' => frontTerm oN inA J γ' F r S' T m := by
      funext S'
      simp only [insertion, Pi.smul_apply, smul_eq_mul, frontTerm_eq_formValue, productForm_cons,
        ← hR, ← mul_assoc, signParity_mul]
      refine congrArg₂ (· * ·) (signParity_congr_even ?_) rfl
      simp only [List.map_cons, formParity, listDegree_cons, γ', wedgeField, fieldDegree, x,
        Sum.elim_inr, List.map_map, Function.comp_def]
      rw [show (compositeSpace n N ι ρ aPart deg).degree (Sum.inr (s, I, q)) = p from rfl,
        show (S'.map fun z => (compositeSpace n N ι ρ aPart deg).degree z.1).sum =
          (compositeSpace n N ι ρ aPart deg).listDegree S' from rfl]
      push_cast
      exact ⟨0, by ring⟩
    have happly : (fieldMap ι ρ deg hA).apply x = [⟨Sum.inr (s, I, q + 1),
        signedDerivative (bif s then aPart else aPartᶜ) p q α⟩] := rfl
    rw [derivation_cons, happly, hins, derivation_smul, Pi.smul_apply, smul_eq_mul,
      ih γ' hS' hγ', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      frontTerm_eq_formValue, frontTerm_eq_formValue, frontTerm_eq_formValue,
      hp]
    have hfirst := formValue_fieldMap oN (J := J) hF hA hγ s I q α S
      (r.map residualVariable ++ T) m
    have hleib := formValue_leibniz oN (J := J) hF hA hγ (δ := ⟨q, α.1⟩) α.2.1 S
      (r.map residualVariable ++ T) m
    rw [hfirst]
    simp only [γ'] at hleib ⊢
    rw [hleib, productForm_cons γ x, productForm_cons (derivativeForm γ) x,
      show variableField x = (⟨q, α.1⟩ : GradedForm n N) from rfl, koszulSign_eq_signParity,
      show (compositeSpace n N ι ρ aPart deg).degree x.1 =
        compositeDegree n s I.1.length - q from rfl]
    simp only [List.map_cons, formParity, listDegree_cons, List.map_map, Function.comp_def,
      wedgeField, derivativeForm, fieldDegree, Sum.elim_inr, x, ← hR]
    rw [show (compositeSpace n N ι ρ aPart deg).degree (Sum.inr (s, I, q)) = p from rfl,
      show (compositeSpace n N ι ρ aPart deg).degree (Sum.inr (s, I, q + 1)) = p - 1 by
        show compositeDegree n s I.1.length - ((q + 1 : ℕ) : ℤ) = _
        rw [hp]
        push_cast
        ring,
      show (S.map fun z => (compositeSpace n N ι ρ aPart deg).degree z.1).sum =
          (compositeSpace n N ι ρ aPart deg).listDegree S from rfl]
    push_cast
    refine leibniz_signs _ _ _ ?_ ?_ ?_
    · exact ⟨-(compositeDegree n s I.1.length - q), by ring⟩
    · exact ⟨-(compositeDegree n s I.1.length - q), by ring⟩
    · exact ⟨(compositeDegree n s I.1.length - q) - R - (γ.1 : ℤ), by ring⟩

end QuantisationTheory.BVBFV
