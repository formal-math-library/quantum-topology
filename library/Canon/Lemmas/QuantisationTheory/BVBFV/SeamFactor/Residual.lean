/-
Components and the form of the seam in residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamForms
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Bound
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Reduction
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState

/-!
# Components of a seam field and a residual coordinate

A component of a field on the seam and a residual coordinate is the integral over the seam of the
field with the restriction of the residual representative.  So the form of the seam between
residual coordinates of the two pieces is a component, with one coordinate replaced by the field
on the seam that its representative restricts to.

## Main definitions

* `QuantisationTheory.BVBFV.seamChi`, `QuantisationTheory.BVBFV.seamChiDual`: these restrictions.

## Main results

* `QuantisationTheory.BVBFV.leafValue_residual_seamVariableB`
* `QuantisationTheory.BVBFV.leafValue_residual_seamVariableA`
* `QuantisationTheory.BVBFV.leafPairing_seamVariableA_eq_seamCross`
* `QuantisationTheory.BVBFV.leafPairing_seamVariableB_eq_seamCross`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Manifold Function Set Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Signs

/-- A power of minus one is a sign. -/
theorem ofReal_neg_one_pow (m : ℕ) : (((-1 : ℝ) ^ m : ℝ) : ℂ) = signParity m := by
  rw [signParity_natCast]
  simp

/-- A real sign moves into a constant coefficient. -/
theorem smul_constantCoefficient (a : ℤ) (z : ℂ) (e : ℤ) :
    (((a.negOnePow : ℤˣ) : ℤ) : ℝ) • constantCoefficient z e =
      constantCoefficient (signParity a * z) e := by
  rcases Int.units_eq_one_or a.negOnePow with h | h <;>
    simp [signParity, h, constantCoefficient, hbarMonomial]

/-- The sign of the seam against the sign of the component, on the second piece. -/
theorem seamSign_switch {n p p' : ℕ} (hd : p + (n + 1 - p') = n) (hp' : p' ≤ n + 1) (J : ℝ) :
    signParity ((p : ℤ) * ((p' : ℤ) - 2)) * Complex.I *
        -(((-1) ^ (p * (n + 1 - p')) * J : ℝ) : ℂ) =
      Complex.I * (signParity ((1 - (p : ℤ)) * ((p' : ℤ) - 2)) *
        ((seamSign n (n + 1 - p') p * J : ℝ) : ℂ)) := by
  obtain rfl : p' = p + 1 := by omega
  obtain ⟨q, hq⟩ : ∃ q, n + 1 - (p + 1) = q := ⟨_, rfl⟩
  obtain rfl : n = p + q := by omega
  rw [hq, seamSign, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    ofReal_neg_one_pow, ofReal_neg_one_pow, ofReal_neg_one_pow,
    show signParity ((p : ℤ) * (((p + 1 : ℕ) : ℤ) - 2)) * Complex.I *
        -(signParity ((p * q : ℕ) : ℤ) * (J : ℂ)) =
      Complex.I * ((signParity ((p : ℤ) * (((p + 1 : ℕ) : ℤ) - 2)) * signParity (1 : ℕ) *
        signParity ((p * q : ℕ) : ℤ)) * (J : ℂ)) by
      rw [signParity_natCast 1]; ring,
    show ∀ a b c : ℂ, Complex.I * (a * (b * c * (J : ℂ))) = Complex.I * (a * b * c * (J : ℂ)) from
      fun a b c => by ring, ← signParity_add, ← signParity_add, ← signParity_add, ← signParity_add]
  refine congrArg (Complex.I * ·) (congrArg (· * (J : ℂ)) (signParity_congr ?_))
  have h2 : (2 : ZMod 2) = 0 := by decide
  push_cast
  linear_combination ((p : ZMod 2) * p - 2 * p + 1 - q) * h2

/-- The sign of the seam against the sign of the component, on the first piece. -/
theorem seamSign_dual {n p p' : ℕ} (J : ℝ) :
    signParity (((n + 1 - p' : ℕ) : ℤ) * (1 - (p : ℤ))) * ((-1) ^ n * Complex.I) * (J : ℂ) =
      signParity (((p' : ℤ) - 2) * (1 - (p : ℤ))) * (Complex.I *
        (signParity ((1 - (p : ℤ)) * ((p' : ℤ) - 2)) *
          ((seamSign n (n + 1 - p') p * J : ℝ) : ℂ))) := by
  generalize n + 1 - p' = m
  rw [seamSign, Complex.ofReal_mul, Complex.ofReal_mul, ofReal_neg_one_pow, ofReal_neg_one_pow,
    mul_comm ((p' : ℤ) - 2)]
  rw [show ∀ a b c d : ℂ, a * (Complex.I * (a * (b * c * d))) = a * a * b * c * (Complex.I * d)
      from fun a b c d => by ring, signParity_mul_self, one_mul, signParity_natCast n,
    show signParity ((m * (1 + p) : ℕ) : ℤ) = signParity ((m : ℤ) * (1 - (p : ℤ))) from
      signParity_congr (by
        have h2 : (2 : ZMod 2) = 0 := by decide
        push_cast
        linear_combination (m : ZMod 2) * p * h2)]
  ring

end Signs

section Forms

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] [T2Space X] [CompactSpace X]

/-- The integral of a product in the other order. -/
theorem integral_wedgeForms_swap (o : Manifold.Orientation (𝓡 n) X) {p q : ℕ}
    (α : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 n) o (wedgeForms α β) =
      (-1) ^ (p * q) * Manifold.integral (𝓡 n) o (wedgeForms β α) := by
  by_cases h : p + q = finrank ℝ (EuclideanSpace ℝ (Fin n))
  · rw [Manifold.LocalCohomology.wedgeForms_comm α β, Manifold.integral_smul_top o h, smul_eq_mul]
    refine congrArg (_ * ·) (Manifold.LocalCohomology.integral_congr_finCongr o (Nat.add_comm p q)
      fun x v => Manifold.LocalCohomology.castForm_apply _ _ x v)
  · rw [Manifold.integral, Manifold.integral, dif_neg h, dif_neg (by omega), mul_zero]

omit [T2Space X] [CompactSpace X] in
/-- A smooth form stays smooth when its degree is written differently. -/
theorem isSmoothForm_of_finCongr {m k : ℕ} (h : m = k)
    {η : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin m]→L[ℝ] ℝ}
    {η' : (x : X) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η)
    (hη' : ∀ (x : X) (v : Fin k → TangentSpace (𝓡 n) x), η' x v = η x (v ∘ finCongr h)) :
    IsSmoothForm (𝓡 n) η' := by
  subst h
  have he : η' = η := funext fun x => ContinuousAlternatingMap.ext fun v => hη' x v
  rwa [he]

end Forms

section Pairs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {gd : GaugeData n M N} {ι : Type}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- The integral over the boundary of the forms of two variables. -/
theorem integral_pairTopForm {x z : (gd.variables ι).Point} {q p : ℕ}
    (θ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (ρ : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin p]→L[ℝ] ℝ)
    (hx : ∀ y, boundaryForm (G := gd) (l := [x, z]) (0 : Fin 2) y =
      (⟨q, θ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))))
    (hz : ∀ y, residualForm (G := gd) (l := [x, z]) (1 : Fin 2) y =
      (⟨p, ρ y⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))) :
    Manifold.integral (𝓡 n) oN (pairTopForm x z) =
      Manifold.integral (𝓡 n) oN (wedgeForms θ (pullback (𝓡 n) (𝓡∂ (n + 1)) gd.incl ρ)) := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  by_cases h : q + p = n
  · refine Manifold.LocalCohomology.integral_congr_finCongr _ h.symm fun y v => ?_
    show wedgeForm n (pairForms x z y) v = _
    refine (wedgeForm_apply (V := EuclideanSpace ℝ (Fin n)) _ v).trans ?_
    simp only [pairForms, hx, hz]
    exact _root_.BVBFV.wedgeValue_pair (V := EuclideanSpace ℝ (Fin n)) _ _ h v
  · rw [show Manifold.integral (𝓡 n) oN
        (wedgeForms θ (pullback (𝓡 n) (𝓡∂ (n + 1)) gd.incl ρ)) = 0 by
      simp [Manifold.integral, hfr, h]]
    rw [integral_eq_finsum_firstPointCoefficient]
    refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
    show wedgeForm n (pairForms x z _) _ = 0
    refine (wedgeForm_apply _ _).trans ?_
    simp only [pairForms, hx, hz]
    exact wedgeValue_of_degreeSum_ne (fun he => h (by simpa [degreeSum, HomForm.comp] using he)) _

/-- Two boundary fields, or two residual coordinates, form no component. -/
theorem leafPairing_eq_zero_of_alike {x z : (gd.variables ι).Point}
    (h : isResidualVariable x = isResidualVariable z) : leafPairing oN x z = 0 := by
  have hf : ∀ x z : (gd.variables ι).Point,
      isResidualVariable x = isResidualVariable z → frontPairing oN x z = 0 := by
    intro x z h
    unfold frontPairing
    simp only [isResidualVariable] at h
    split
    next inA i hx hz => simp [hx, hz] at h
    next => rfl
  rw [leafPairing, hf x z h, hf z x h.symm, mul_zero, add_zero]

/-- The number of such a component. -/
theorem leafValue_eq_zero_of_alike {x z : (gd.variables ι).Point}
    (h : isResidualVariable x = isResidualVariable z) : leafValue oN x z = 0 := by
  rw [leafValue, leafPairing_eq_zero_of_alike h]
  simp

open Classical in
/-- A field `𝔹` of one component, first, and a residual coordinate. -/
theorem frontPairing_fieldB (i : ι) {q : ℕ} (β : sideForms n N gd.aPartᶜ q) (a : Bool) (i' : ι)
    (r : gd.Res) (v : ℝ) :
    frontPairing oN (⟨Sum.inr (false, ⟨[i], List.cons_ne_nil _ _⟩, q), β⟩ : (gd.variables ι).Point)
        ⟨Sum.inl (a, i', r), v⟩ =
      if a = true ∧ i' = i then constantCoefficient
        (signParity ((q : ℤ) * (1 - (gd.deg r : ℤ))) * ((-1) ^ n * Complex.I) *
          ((Manifold.integral (𝓡 n) oN (wedgeForms β.1
            (pullback (𝓡 n) (𝓡∂ (n + 1)) gd.incl (v • gd.chi r))) : ℝ) : ℂ)) (-1)
      else 0 := by
  show (if CanPair false i (⟨Sum.inl (a, i', r), v⟩ : (gd.variables ι).Point) then
    PowerSeries.C (pairWeight oN false _ _) else 0) = _
  by_cases h : a = true ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨r, rfl⟩, if_pos ⟨rfl, rfl⟩, constantCoefficient, pairWeight,
      integral_pairTopForm β.1 (v • gd.chi r) (fun _ => rfl) (fun _ => rfl)]
    simp [signParity, blockConstant, variableFormDegree]
    rfl
  · rw [if_neg fun ⟨r', hr⟩ => h (by cases hr; exact ⟨rfl, rfl⟩), if_neg h]

open Classical in
/-- A field `𝔸` of one component, first, and a residual coordinate. -/
theorem frontPairing_fieldA (i : ι) {q : ℕ} (α : sideForms n N gd.aPart q) (a : Bool) (i' : ι)
    (r : gd.Res) (v : ℝ) :
    frontPairing oN (⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, q), α⟩ : (gd.variables ι).Point)
        ⟨Sum.inl (a, i', r), v⟩ =
      if a = false ∧ i' = i then constantCoefficient
        (signParity ((q : ℤ) * ((gd.deg r : ℤ) - 2)) * Complex.I *
          ((Manifold.integral (𝓡 n) oN (wedgeForms α.1
            (pullback (𝓡 n) (𝓡∂ (n + 1)) gd.incl (v • gd.chiDual r))) : ℝ) : ℂ)) (-1)
      else 0 := by
  show (if CanPair true i (⟨Sum.inl (a, i', r), v⟩ : (gd.variables ι).Point) then
    PowerSeries.C (pairWeight oN true _ _) else 0) = _
  by_cases h : a = false ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨r, rfl⟩, if_pos ⟨rfl, rfl⟩, constantCoefficient, pairWeight,
      integral_pairTopForm α.1 (v • gd.chiDual r) (fun _ => rfl) (fun _ => rfl)]
    simp [signParity, blockConstant, variableFormDegree]
    rfl
  · rw [if_neg fun ⟨r', hr⟩ => h (by cases hr; exact ⟨rfl, rfl⟩), if_neg h]

end Pairs

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι : Type}

/-- The restriction to the seam of a multiple of a representative of the first piece. -/
def seamChi (r : c₁.gaugeData.Res) (v : ℝ) :
    (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ :=
  pullback (𝓡 n) (𝓡 n) G.seam₁
    (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (v • c₁.gaugeData.chi r))

/-- The restriction to the seam of a multiple of a dual representative of the second piece. -/
def seamChiDual (r : c₂.gaugeData.Res) (v : ℝ) :
    (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ :=
  pullback (𝓡 n) (𝓡 n) G.seam₂
    (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (v • c₂.gaugeData.chiDual r))

/-- These restrictions are smooth. -/
theorem isSmoothForm_seamChi (r : c₁.gaugeData.Res) (v : ℝ) :
    IsSmoothForm (𝓡 n) (seamChi G c₁ r v) :=
  (((gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1.const_smul v).pullback P₁.smooth_incl).pullback
    G.seam₁_spec.1

/-- These restrictions are smooth. -/
theorem isSmoothForm_seamChiDual (r : c₂.gaugeData.Res) (v : ℝ) :
    IsSmoothForm (𝓡 n) (seamChiDual G c₂ r v) :=
  (((gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1.const_smul v).pullback P₂.smooth_incl).pullback
    G.seam₂_spec.1

/-- The integral of a field on the seam of the first piece against a form on the piece. -/
theorem integral_seam₁ {q p : ℕ} (β : formsOn P₁ (range G.seam₁) q)
    {η : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (n + 1)) η) :
    Manifold.integral (𝓡 n) P₁.boundaryOrientation
        (wedgeForms β.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl η)) =
      Manifold.integral (𝓡 n) G.seamOrientation (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₁ β.1)
        (pullback (𝓡 n) (𝓡 n) G.seam₁ (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl η))) := by
  rw [← WedgeAlgebra.pullback_wedgeForms]
  exact integral_eq_of_preserves_range G.seam₁_spec.1 G.seam₁_spec.2.1.injective
    G.seam₁_spec.2.2.1 (WedgeAlgebra.isSmoothForm_wedgeForms β.2.1 (hη.pullback P₁.smooth_incl))
    fun y hy => BoundaryKernel.wedgeForms_eq_zero_left (β.2.2 y hy)

/-- The integral of a field on the seam of the second piece against a form on the piece. -/
theorem integral_seam₂ {q p : ℕ} (α : formsOn P₂ (range G.seam₂) q)
    {η : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ (n + 1)) η) :
    Manifold.integral (𝓡 n) P₂.boundaryOrientation
        (wedgeForms α.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl η)) =
      -Manifold.integral (𝓡 n) G.seamOrientation (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₂ α.1)
        (pullback (𝓡 n) (𝓡 n) G.seam₂ (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl η))) := by
  rw [← WedgeAlgebra.pullback_wedgeForms]
  exact integral_eq_neg_of_reverses_range G.seam₂_spec.1 G.seam₂_spec.2.1.injective
    G.seam₂_spec.2.2.1 (WedgeAlgebra.isSmoothForm_wedgeForms α.2.1 (hη.pullback P₂.smooth_incl))
    fun y hy => BoundaryKernel.wedgeForms_eq_zero_left (α.2.2 y hy)

variable {c₁ c₂}

open Classical in
/-- A field on the seam of the first piece, first, and a residual coordinate. -/
theorem frontPairing_seamVariableB (i : ι) {q : ℕ} (β : formsOn P₁ (range G.seam₁) q)
    (a : Bool) (i' : ι) (r : c₁.gaugeData.Res) (v : ℝ) :
    frontPairing P₁.boundaryOrientation (seamVariableB G (c₁ := c₁) i β)
        ⟨Sum.inl (a, i', r), v⟩ =
      if a = true ∧ i' = i then constantCoefficient
        (signParity ((q : ℤ) * (1 - (c₁.gaugeData.deg r : ℤ))) * ((-1) ^ n * Complex.I) *
          ((Manifold.integral (𝓡 n) G.seamOrientation
            (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) (seamChi G c₁ r v)) : ℝ) : ℂ)) (-1)
      else 0 :=
  (frontPairing_fieldB i _ a i' r v).trans (if_congr Iff.rfl (congrArg (constantCoefficient · (-1))
    (congrArg (fun x : ℝ => _ * (x : ℂ))
      (integral_seam₁ G β ((gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1.const_smul v)))) rfl)

open Classical in
/-- A field on the seam of the second piece, first, and a residual coordinate. -/
theorem frontPairing_seamVariableA (i : ι) {q : ℕ} (α : formsOn P₂ (range G.seam₂) q)
    (a : Bool) (i' : ι) (r : c₂.gaugeData.Res) (v : ℝ) :
    frontPairing P₂.boundaryOrientation (seamVariableA G (c₂ := c₂) i α)
        ⟨Sum.inl (a, i', r), v⟩ =
      if a = false ∧ i' = i then constantCoefficient
        (signParity ((q : ℤ) * ((c₂.gaugeData.deg r : ℤ) - 2)) * Complex.I *
          -((Manifold.integral (𝓡 n) G.seamOrientation
            (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₂ α.1) (seamChiDual G c₂ r v)) : ℝ) : ℂ)) (-1)
      else 0 :=
  (frontPairing_fieldA i _ a i' r v).trans (if_congr Iff.rfl (congrArg (constantCoefficient · (-1))
    (congrArg (_ * ·) ((congrArg Complex.ofReal (integral_seam₂ G α
      ((gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1.const_smul v))).trans (Complex.ofReal_neg _)))) rfl)

open Classical in
/-- **The number of the component of a residual coordinate and a field on the seam**, on the
first piece. -/
theorem leafValue_residual_seamVariableB (a : Bool) (i' : ι) (r : c₁.gaugeData.Res) (v : ℝ)
    (i : ι) {q : ℕ} (β : formsOn P₁ (range G.seam₁) q) :
    leafValue P₁.boundaryOrientation (⟨Sum.inl (a, i', r), v⟩ : (c₁.gaugeData.variables ι).Point)
        (seamVariableB G i β) =
      if a = true ∧ i' = i then
        signParity ((1 - (c₁.gaugeData.deg r : ℤ)) * ((n : ℤ) - 1)) * ((-1) ^ n * Complex.I) *
          ((Manifold.integral (𝓡 n) G.seamOrientation
            (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) (seamChi G c₁ r v)) : ℝ) : ℂ)
      else 0 := by
  rw [leafValue, leafPairing, frontPairing_seamVariableB G i β a i' r v,
    show frontPairing P₁.boundaryOrientation
      (⟨Sum.inl (a, i', r), v⟩ : (c₁.gaugeData.variables ι).Point) (seamVariableB G i β) = 0 from
        rfl, zero_add, coeff_koszulSign_mul_stateRing]
  by_cases h : a = true ∧ i' = i
  · rw [if_pos h, if_pos h, constantCoefficient, PowerSeries.coeff_zero_C, coeff_hbarMonomial,
      if_pos rfl, ← mul_assoc, ← mul_assoc, ← signParity_add]
    obtain ⟨rfl, -⟩ := h
    refine congrArg (fun z => signParity z * _ * _) ?_
    show (1 - (c₁.gaugeData.deg r : ℤ)) * (compositeDegree n false 1 - (q : ℤ)) + _ = _
    simp [compositeDegree]
    ring
  · rw [if_neg h, if_neg h]
    simp

open Classical in
/-- **The number of the component of a residual coordinate and a field on the seam**, on the
second piece. -/
theorem leafValue_residual_seamVariableA (a : Bool) (i' : ι) (r : c₂.gaugeData.Res) (v : ℝ)
    (i : ι) {q : ℕ} (α : formsOn P₂ (range G.seam₂) q) :
    leafValue P₂.boundaryOrientation (⟨Sum.inl (a, i', r), v⟩ : (c₂.gaugeData.variables ι).Point)
        (seamVariableA G i α) =
      if a = false ∧ i' = i then
        signParity ((c₂.gaugeData.deg r : ℤ) - 2) * Complex.I *
          -((Manifold.integral (𝓡 n) G.seamOrientation
            (wedgeForms (pullback (𝓡 n) (𝓡 n) G.seam₂ α.1) (seamChiDual G c₂ r v)) : ℝ) : ℂ)
      else 0 := by
  rw [leafValue, leafPairing, frontPairing_seamVariableA G i α a i' r v,
    show frontPairing P₂.boundaryOrientation
      (⟨Sum.inl (a, i', r), v⟩ : (c₂.gaugeData.variables ι).Point) (seamVariableA G i α) = 0 from
        rfl, zero_add, coeff_koszulSign_mul_stateRing]
  by_cases h : a = false ∧ i' = i
  · rw [if_pos h, if_pos h, constantCoefficient, PowerSeries.coeff_zero_C, coeff_hbarMonomial,
      if_pos rfl, ← mul_assoc, ← mul_assoc, ← signParity_add]
    obtain ⟨rfl, -⟩ := h
    refine congrArg (fun z => signParity z * _ * _) ?_
    show ((c₂.gaugeData.deg r : ℤ) - 2) * (compositeDegree n true 1 - (q : ℤ)) + _ = _
    simp [compositeDegree]
    ring
  · rw [if_neg h, if_neg h]
    simp

open Classical in
/-- The form of the seam between residual coordinates, as an integral over the seam. -/
theorem seamCross_eq_integral (a a' : Bool) (i i' : ι) (r : c₁.gaugeData.Res)
    (r' : c₂.gaugeData.Res) (v w : ℝ) :
    seamCross G c₁ c₂ (⟨Sum.inl (a, i, r), v⟩ : (c₁.gaugeData.variables ι).Point)
        ⟨Sum.inl (a', i', r'), w⟩ =
      if a = true ∧ a' = false ∧ i = i' then constantCoefficient (Complex.I *
        (signParity ((1 - (c₁.gaugeData.deg r : ℤ)) * ((c₂.gaugeData.deg r' : ℤ) - 2)) *
          ((seamSign n (n + 1 - c₂.gaugeData.deg r') (c₁.gaugeData.deg r) *
            Manifold.integral (𝓡 n) G.seamOrientation
              (wedgeForms (seamChiDual G c₂ r' w) (seamChi G c₁ r v)) : ℝ) : ℂ))) (-1)
      else 0 := by
  change constantCoefficient (Complex.I * ((v * w *
    seamMatrix G c₁ c₂ (a, i, Sum.inl r) (a', i', Sum.inr r') : ℝ) : ℂ)) (-1) = _
  by_cases h : a = true ∧ a' = false ∧ i = i'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl, rfl⟩, seamMatrix, if_pos rfl, BoundaryGluing.seamBilin_apply]
    obtain ⟨⟨p, hp⟩, j⟩ := r
    obtain ⟨⟨p', hp'⟩, j'⟩ := r'
    simp only [pairVector, ResidualBases.coordinateVector]
    have h0 : ∀ (x : ResidualFields P₁ (1 - (p : ℤ))) (w : PairResidual P₁ P₂ _),
        G.seamLinear (1 - (p : ℤ)) ((n : ℤ) - 1 - ((n + 1 - p' : ℕ) : ℤ)) (x, 0) w = 0 :=
      fun x w => G.seamLinear_eq_zero fun _ _ _ _ _ => by rw [map_zero, map_zero]; rfl
    erw [h0, zero_add, G.seamLinear_apply (g := (n : ℤ) - 1 - ((n + 1 - p' : ℕ) : ℤ))
        (h := 1 - (p : ℤ)) (q := n + 1 - p') (p := p) (by ring) (by ring)]
    have hB : (residualB P₂ (n + 1 - p') (c₂.basisB ⟨p', hp'⟩ j')).2 ⟨n + 1 - p', by ring⟩ =
        c₂.basisB ⟨p', hp'⟩ j' := Pi.single_eq_same _ _
    have hA : (residualA P₁ p (c₁.basisA ⟨p, hp⟩ j)).1 ⟨p, by ring⟩ = c₁.basisA ⟨p, hp⟩ j :=
      Pi.single_eq_same _ _
    rw [hB, hA, ← gf₂.classB_repB (n + 1 - p') (c₂.basisB ⟨p', hp'⟩ j'),
      ← gf₁.classA_repA p (c₁.basisA ⟨p, hp⟩ j), G.classSeamPairing_apply]
    have hc2 : seamChiDual G c₂ (⟨⟨p', hp'⟩, j'⟩ : c₂.gaugeData.Res) w =
        w • pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂)
          (gf₂.repB _ (c₂.basisB ⟨p', hp'⟩ j')).1.1 := by
      rw [Manifold.pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
        (G.seam₂_spec.1.mdifferentiable (by simp))]
      show pullback (𝓡 n) (𝓡 n) G.seam₂ (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl
        (w • (gf₂.repB _ (c₂.basisB ⟨p', hp'⟩ j')).1.1)) = _
      rw [Manifold.pullback_smul, Manifold.pullback_smul]
    have hc1 : seamChi G c₁ (⟨⟨p, hp⟩, j⟩ : c₁.gaugeData.Res) v =
        v • pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁)
          (gf₁.repA _ (c₁.basisA ⟨p, hp⟩ j)).1.1 := by
      rw [Manifold.pullback_comp (P₁.smooth_incl.mdifferentiable (by simp))
        (G.seam₁_spec.1.mdifferentiable (by simp))]
      show pullback (𝓡 n) (𝓡 n) G.seam₁ (pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl
        (v • (gf₁.repA _ (c₁.basisA ⟨p, hp⟩ j)).1.1)) = _
      rw [Manifold.pullback_smul, Manifold.pullback_smul]
    have hI : Manifold.integral (𝓡 n) G.seamOrientation
        (wedgeForms (seamChiDual G c₂ (⟨⟨p', hp'⟩, j'⟩ : c₂.gaugeData.Res) w)
          (seamChi G c₁ (⟨⟨p, hp⟩, j⟩ : c₁.gaugeData.Res) v)) =
        w * (v * Manifold.integral (𝓡 n) G.seamOrientation
          (wedgeForms
            (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂)
              (gf₂.repB _ (c₂.basisB ⟨p', hp'⟩ j')).1.1)
            (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁)
              (gf₁.repA _ (c₁.basisA ⟨p, hp⟩ j)).1.1))) := by
      rw [hc1, hc2]
      exact (integral_wedgeForms_smul_left G.seamOrientation w _ _).trans
        (congrArg (w * ·) (integral_wedgeForms_smul_right G.seamOrientation v _ _))
    rw [hI]
    refine congrArg (fun z => constantCoefficient (Complex.I * z) (-1)) ?_
    have key : ∀ X : ℝ, ((v * w * (koszulSign ℝ (1 - (p : ℤ))
        ((n : ℤ) - 1 - ((n + 1 - p' : ℕ) : ℤ)) * (seamSign n (n + 1 - p') p * X)) : ℝ) : ℂ) =
          signParity ((1 - (p : ℤ)) * ((p' : ℤ) - 2)) *
            ((seamSign n (n + 1 - p') p * (w * (v * X)) : ℝ) : ℂ) := by
      intro X
      rw [show ((p' : ℤ) - 2) = (n : ℤ) - 1 - ((n + 1 - p' : ℕ) : ℤ) by omega, koszulSign]
      simp only [signParity, Complex.ofReal_mul, Complex.ofReal_intCast]
      ring
    exact key _
  · rw [if_neg h]
    suffices h0 : seamMatrix G c₁ c₂ (a, i, Sum.inl r) (a', i', Sum.inr r') = 0 by
      simp [h0, constantCoefficient, hbarMonomial]
    unfold seamMatrix
    split_ifs with hi
    · refine G.seamBilin_eq_zero_of_seamPart ?_
      obtain ⟨p, j⟩ := r
      obtain ⟨p', j'⟩ := r'
      cases a
      · exact Or.inl (Prod.ext rfl rfl)
      · cases a'
        · exact absurd ⟨rfl, rfl, hi⟩ h
        · exact Or.inr (Prod.ext rfl rfl)
    · rfl

/-- **A coordinate of the first piece as a field on the seam of the second.** -/
theorem leafPairing_seamVariableA_eq_seamCross (i : ι) (r : c₁.gaugeData.Res) (v : ℝ)
    (α : formsOn P₂ (range G.seam₂) (c₁.gaugeData.deg r))
    (hα : pullback (𝓡 n) (𝓡 n) G.seam₂ α.1 = seamChi G c₁ r v)
    (z : (c₂.gaugeData.variables ι).Point) :
    leafPairing P₂.boundaryOrientation (seamVariableA G i α) z =
      seamCross G c₁ c₂ (⟨Sum.inl (true, i, r), v⟩ : (c₁.gaugeData.variables ι).Point) z := by
  classical
  obtain ⟨⟨a', i', r'⟩ | j, w⟩ := z
  swap
  · refine (leafPairing_eq_constantCoefficient _ _).trans ?_
    refine (congrArg (fun z => constantCoefficient z (-1)) (leafValue_eq_zero_of_alike ?_)).trans ?_
    · rfl
    show constantCoefficient 0 (-1) = _
    rw [constantCoefficient, hbarMonomial_zero, map_zero]
    exact (seamCross_inr_right G c₁ c₂ _ w).symm
  refine Eq.trans ?_ (seamCross_eq_integral G true a' i i' r r' v w).symm
  rw [leafPairing, frontPairing_seamVariableA G i α a' i' r' w,
    show frontPairing P₂.boundaryOrientation
      (⟨Sum.inl (a', i', r'), w⟩ : (c₂.gaugeData.variables ι).Point) (seamVariableA G i α) = 0 from
        rfl, mul_zero, add_zero, hα]
  by_cases h : a' = false ∧ i' = i
  · rw [if_pos h, if_pos ⟨rfl, h.1, h.2.symm⟩]
    refine congrArg (fun z => constantCoefficient z (-1)) ?_
    have hp' : c₂.gaugeData.deg r' ≤ n + 1 := Nat.le_of_lt_succ r'.1.2
    by_cases hd : c₁.gaugeData.deg r + (n + 1 - c₂.gaugeData.deg r') = n
    · rw [integral_wedgeForms_swap]
      exact seamSign_switch hd hp' _
    · rw [Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega),
        Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
      simp
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.2.2.symm⟩]

/-- **A coordinate of the second piece as a field on the seam of the first.** -/
theorem leafPairing_seamVariableB_eq_seamCross (i : ι) (r : c₂.gaugeData.Res) (w : ℝ)
    (β : formsOn P₁ (range G.seam₁) (n + 1 - c₂.gaugeData.deg r))
    (hβ : pullback (𝓡 n) (𝓡 n) G.seam₁ β.1 = seamChiDual G c₂ r w)
    (y : (c₁.gaugeData.variables ι).Point) :
    leafPairing P₁.boundaryOrientation (seamVariableB G i β) y =
      koszulSign StateRing ((c₂.gaugeData.variables ι).degree (Sum.inl (false, i, r)))
          ((c₁.gaugeData.variables ι).degree y.1) *
        seamCross G c₁ c₂ y (⟨Sum.inl (false, i, r), w⟩ : (c₂.gaugeData.variables ι).Point) := by
  classical
  obtain ⟨⟨a', i', r'⟩ | j, v⟩ := y
  swap
  · refine (leafPairing_eq_constantCoefficient _ _).trans ?_
    refine (congrArg (fun z => constantCoefficient z (-1)) (leafValue_eq_zero_of_alike ?_)).trans ?_
    · rfl
    show constantCoefficient 0 (-1) = _
    rw [constantCoefficient, hbarMonomial_zero, map_zero]
    refine Eq.symm ((congrArg (_ * ·) ?_).trans (mul_zero _))
    exact seamCross_inr_left G c₁ c₂ v _
  refine Eq.trans ?_ (congrArg (_ * ·) (seamCross_eq_integral G a' false i' i r' r v w).symm)
  rw [leafPairing, frontPairing_seamVariableB G i β a' i' r' v,
    show frontPairing P₁.boundaryOrientation
      (⟨Sum.inl (a', i', r'), v⟩ : (c₁.gaugeData.variables ι).Point) (seamVariableB G i β) = 0 from
        rfl, mul_zero, add_zero, hβ]
  by_cases h : a' = true ∧ i' = i
  · rw [if_pos h, if_pos ⟨h.1, rfl, h.2⟩]
    obtain ⟨rfl, rfl⟩ := h
    rw [FieldTheoryResults.BVBFV.koszulSign_mul_eq_smul, smul_constantCoefficient]
    refine congrArg (fun z => constantCoefficient z (-1)) ?_
    exact seamSign_dual _
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.2⟩, mul_zero]

end QuantisationTheory.BVBFV

end
