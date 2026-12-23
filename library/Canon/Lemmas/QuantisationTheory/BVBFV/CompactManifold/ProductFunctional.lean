/-
Regular functionals as integrals over products of compactified configuration spaces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Functional
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.ProductForms
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ProductTerms

/-!
# Regular functionals on products of compactified configuration spaces

A closed manifold is the union of a part for the fields `𝔸` and a part for the fields `𝔹`.  A
regular functional is a finite linear combination of integrals over products of compactified
configuration spaces of the two parts, which are manifolds with corners.  The integrand is the
product of a smooth form with the fields, the fields `𝔸` pulled back from points of the first part
and the fields `𝔹` from points of the second.

## Main definitions

* `QuantisationTheory.BVBFV.JoinedConfigurations`: the product of the spaces of the two parts.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationSum_iff_mem_span_prod`: **regular functionals**.

This file contains lemmas and auxiliary definitions only.
-/

open Function TopologicalSpace
open scoped Manifold ContDiff
open Manifold.LocalCohomology (castForm castForm_apply integral_castForm)
open FieldTheoryResults.BVBFV _root_.BVBFV Manifold Published3 Published3.DeRhamForms

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

open CompactifiedConfigurations

variable {n m₁ m₂ d k : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {ι : Type} [T2Space N]
  {e : EuclideanEmbedding n N} {oN : Manifold.Orientation (𝓡 n) N} {U V : Opens N} [CompactSpace U]
  [CompactSpace V]

/-- The product of the compactified configuration spaces of two parts of the manifold. -/
abbrev JoinedConfigurations (e : EuclideanEmbedding n N) (U V : Opens N) (m₁ m₂ : ℕ) : Type :=
  CompactifiedConfigurations (e.restrict U) m₁ × CompactifiedConfigurations (e.restrict V) m₂

/-- The model with corners of these products. -/
abbrev joinedModel (n m₁ m₂ : ℕ) : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n)))
    (ModelProd (EuclideanQuadrant (m₁ * n)) (EuclideanQuadrant (m₂ * n))) :=
  (modelWithCornersEuclideanQuadrant (m₁ * n)).prod (modelWithCornersEuclideanQuadrant (m₂ * n))

/-- The orientation of these products. -/
abbrev joinedOrientation (oN : Manifold.Orientation (𝓡 n) N) :
    Manifold.Orientation (joinedModel n m₁ m₂) (JoinedConfigurations e U V m₁ m₂) :=
  (orientation (oN.restrictOpens U)).prod (orientation (oN.restrictOpens V))

variable (e U V) in
/-- The map to one of the points of a configuration in both parts. -/
def joinedPoint (i : Fin (m₁ + m₂)) :
    C^∞⟮joinedModel n m₁ m₂, JoinedConfigurations e U V m₁ m₂; 𝓡 n, N⟯ :=
  ⟨fun z => joinedPoints z i, contMDiff_joinedPoints i⟩

/-- The derivative of the points of a configuration in both parts. -/
def joinedDeriv (z : JoinedConfigurations e U V m₁ m₂) :
    EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n)) →L[ℝ]
      PowerVector n (m₁ + m₂) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (configurationDeriv (n := n) (joinedModel n m₁ m₂)
    (fun _ => (Fin.elim0 : Fin 0 → Empty)) joinedPoints z)

theorem joinedDeriv_apply (z : JoinedConfigurations e U V m₁ m₂)
    (v : EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n))) :
    joinedDeriv z v = Fin.append (pointsDeriv z.1 v.1) (pointsDeriv z.2 v.2) :=
  configurationDeriv_joinedPoints z v

/-- **The integral over the product** of a smooth form is the integral over the configurations of
distinct points, the first of them in the first part and the others in the second. -/
theorem configurationIntegral_eq_integral_prod [CompactSpace N] (hUV : Disjoint (U : Set N) V)
    {θ : (z : JoinedConfigurations e U V m₁ m₂) →
      TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin ((m₁ + m₂) * n)]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (joinedModel n m₁ m₂) θ)
    {G : (Fin (m₁ + m₂) → N) →
      (Fin (0 * (n + 1) + (m₁ + m₂) * n) → ConfigurationVector n 0 (m₁ + m₂)) → ℝ}
    (hG : ∀ z, Injective (joinedPoints z) → ∀ v, θ z v = G (joinedPoints z) fun r =>
      (0, joinedDeriv z (v (Fin.cast (by rw [zero_mul, zero_add]) r))))
    (hG' : ∀ y, ¬((∀ i, y (Fin.castAdd m₂ i) ∈ U) ∧ ∀ i, y (Fin.natAdd m₁ i) ∈ V) →
      ∀ w, G y w = 0) :
    configurationIntegral (emptyOrientation n) oN (fun _ y w => (G y w : ℂ)) =
      (integral (joinedModel n m₁ m₂) (joinedOrientation oN) θ : ℝ) := by
  have h : (m₁ + m₂) * n = 0 * (n + 1) + (m₁ + m₂) * n := by rw [zero_mul, zero_add]
  have hc := isCompactification_prod e hUV oN m₁ m₂
  refine (hc.configurationIntegral_eq
    (α := fun z => Complex.ofRealCLM.compContinuousAlternatingMap (castForm h θ z)) (fun c v => ?_)
    (fun z hz v => ?_) fun _ y hy w => by rw [hG' y hy w, Complex.ofReal_zero]).2.trans ?_
  · exact Complex.continuous_ofReal.comp_continuousOn
      ((hθ.continuousInCharts _ c (v ∘ Fin.cast h)).congr fun z _ => castForm_apply h θ z _)
  · exact congrArg Complex.ofReal ((castForm_apply h θ z v).trans
      ((hG z (hc.bijOn.mapsTo hz).1.2.1 _).trans
        (congrArg (G (joinedPoints z)) (funext fun r => Prod.ext (funext fun v => v.elim0) rfl))))
  · rw [Manifold.integral_compReal, integral_castForm]
    rfl

variable {p : Fin k → Fin (m₁ + m₂)}
  {L : (Fin m₁ → N) → (Fin m₂ → N) → (PowerVector n m₁ × PowerVector n m₂) [⋀^Fin d]→L[ℝ] ℝ}
  {θ : smoothForms (joinedModel n m₁ m₂) (JoinedConfigurations e U V m₁ m₂) d}

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The first points of a configuration in both parts lie in the first part, the others do not. -/
theorem joinedPoints_mem_iff (hUV : (V : Set N) = (U : Set N)ᶜ)
    (z : JoinedConfigurations e U V m₁ m₂) (i : Fin (m₁ + m₂)) :
    joinedPoints z i ∈ (U : Set N) ↔ (i : ℕ) < m₁ := by
  induction i using Fin.addCases with
  | left i => simp [joinedPoints]
  | right i =>
    have h : (points z.2 i).1 ∉ (U : Set N) := hUV.subset (points z.2 i).2
    simpa [joinedPoints] using h

/-- A form on the product of the compactified configuration spaces is, at the configurations of
distinct points, a form on the configurations. -/
theorem exists_kernel (θ : (z : JoinedConfigurations e U V m₁ m₂) →
      TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin d]→L[ℝ] ℝ) :
    ∃ κ : (Fin m₁ → N) → (Fin m₂ → N) → (PowerVector n m₁ × PowerVector n m₂) [⋀^Fin d]→L[ℝ] ℝ,
      ∀ z, Injective (points z.1) → Injective (points z.2) → ∀ v, θ z v =
        κ (fun i => (points z.1 i).1) (fun i => (points z.2 i).1) fun j =>
          (pointsDeriv z.1 (v j).1, pointsDeriv z.2 (v j).2) := by
  obtain ⟨κ, hκ⟩ := exists_form_eq (S := {z | Injective (points z.1) ∧ Injective (points z.2)})
    (b := fun z : JoinedConfigurations e U V m₁ m₂ =>
      ((fun i => (points z.1 i).1 : Fin m₁ → N), (fun i => (points z.2 i).1 : Fin m₂ → N)))
    (fun z hz z' hz' h => Prod.ext
      (injOn_points hz.1 hz'.1 (funext fun i => Subtype.ext (congrFun (Prod.ext_iff.1 h).1 i)))
      (injOn_points hz.2 hz'.2 (funext fun i => Subtype.ext (congrFun (Prod.ext_iff.1 h).2 i))))
    (D := fun z => (pointsDeriv z.1).prodMap (pointsDeriv z.2))
    (fun z hz => (bijective_pointsDeriv hz.1).prodMap (bijective_pointsDeriv hz.2)) θ
  exact ⟨fun x y => κ (x, y), fun z h1 h2 => hκ z ⟨h1, h2⟩⟩

/-- The extension by zero at the points of a configuration in both parts. -/
theorem joinedForm_joinedPoints (hUV : (V : Set N) = (U : Set N)ᶜ)
    (z : JoinedConfigurations e U V m₁ m₂)
    (v : Fin d → EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n))) :
    joinedForm (U : Set N) L (joinedPoints z) (fun j => joinedDeriv z (v j)) =
      L (fun i => (points z.1 i).1) (fun i => (points z.2 i).1) fun j =>
        (pointsDeriv z.1 (v j).1, pointsDeriv z.2 (v j).2) := by
  have h1 (i : Fin m₁) : joinedPoints z (Fin.castAdd m₂ i) = (points z.1 i).1 := by
    simp [joinedPoints]
  have h2 (i : Fin m₂) : joinedPoints z (Fin.natAdd m₁ i) = (points z.2 i).1 := by
    simp [joinedPoints]
  rw [joinedForm, if_pos (joinedPoints_mem_iff hUV z),
    show joinedPoints z ∘ Fin.castAdd m₂ = _ from funext h1,
    show joinedPoints z ∘ Fin.natAdd m₁ = _ from funext h2]
  refine congrArg (L _ _) (funext fun j => ?_)
  show firstLast n m₁ m₂ (joinedDeriv z (v j)) = _
  rw [joinedDeriv_apply]
  exact Prod.ext (funext fun i => Fin.append_left _ _ i) (funext fun i => Fin.append_right _ _ i)

variable [CompactSpace N]

/-- **The integral of a term** over the product of the compactified configuration spaces. -/
theorem placedValue_joinedForm (hUV : (V : Set N) = (U : Set N)ᶜ)
    (hθ : ∀ z, Injective (points z.1) → Injective (points z.2) → ∀ v, θ.1 z v =
      L (fun i => (points z.1 i).1) (fun i => (points z.2 i).1) fun j =>
        (pointsDeriv z.1 (v j).1, pointsDeriv z.2 (v j).2)) (c : Fin k → WordKind ι) :
    placedValue oN p (joinedForm (U : Set N) L) c = (fun q β =>
      (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - q a) *
        ((m₁ + m₂) * n + d + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
          integral _ (joinedOrientation oN) ((of _ _ d θ * (List.ofFn fun a =>
            pullback (joinedPoint e U V (p a)) (of (𝓡 n) N (q a) (fieldForm (β a)))).prod)
              ((m₁ + m₂) * n)).1 : ℝ) : FieldFunction n N (U : Set N) c) := by
  funext q β
  rw [placedValue, Complex.ofReal_mul, Complex.ofReal_intCast]
  refine congrArg (_ * ·) (configurationIntegral_eq_integral_prod
    (hUV ▸ disjoint_compl_right) (Subtype.property _) (fun z hz v => ?_) fun y hy w => ?_)
  · have h1 : Injective (points z.1) := fun i j h => Fin.castAdd_injective m₁ m₂
      (hz (by simp [joinedPoints, h]))
    have h2 : Injective (points z.2) := fun i j h => Fin.natAdd_injective m₂ m₁
      (hz (by simp [joinedPoints, h]))
    refine (mul_prod_pullback_apply θ _ _ (joinedDeriv z) (fun a => .proj (p a))
      (fun v => (hθ z h1 h2 v).trans (joinedForm_joinedPoints hUV z v).symm) (fun a v => ?_)
        v).trans (wedgeValue_congr_cast _ (by rw [zero_mul, zero_add]) _)
    rfl
  · refine wedgeValue_eq_zero_of_mem (q := d) ?_ _
    rw [joinedForm, if_neg fun h => hy ⟨fun i => ?_, fun i => ?_⟩]
    · exact List.mem_cons_self
    · exact (h _).2 (by simp)
    · exact hUV.superset (mt (h _).1 (by simp))

private theorem value_eq_smul (hUV : (V : Set N) = (U : Set N)ᶜ) {c : Fin k → WordKind ι}
    {t : ProductTerm n N (U : Set N) fun a => (c a).1}
    {θ : smoothForms (joinedModel n t.pointsA t.pointsB)
      (JoinedConfigurations e U V t.pointsA t.pointsB) t.degree}
    (hθ : ∀ z, Injective (points z.1) → Injective (points z.2) → ∀ v, θ.1 z v =
      t.kernel (fun i => (points z.1 i).1) (fun i => (points z.2 i).1) fun j =>
        (pointsDeriv z.1 (v j).1, pointsDeriv z.2 (v j).2)) :
    t.value oN c = t.weight • (fun q β =>
      (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - q a) *
        ((t.pointsA + t.pointsB) * n + t.degree + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
          integral _ (joinedOrientation oN) ((of _ _ t.degree θ * (List.ofFn fun a =>
            pullback (joinedPoint e U V (t.place a)) (of (𝓡 n) N (q a) (fieldForm (β a)))).prod)
              ((t.pointsA + t.pointsB) * n)).1 : ℝ) : FieldFunction n N (U : Set N) c) :=
  congrArg (t.weight • ·) (placedValue_joinedForm hUV hθ c)

/-- **Regular functionals** of boundary fields are the finite linear combinations of the integrals
over products of compactified configuration spaces, manifolds with corners, of a smooth form times
the fields.  The fields `𝔸` are pulled back from the first `m₁` points, in their part `U` of the
boundary, and the fields `𝔹` from the last `m₂` points, in the other part `V`.  The sign brings the
parameters of the fields in front. -/
theorem isConfigurationSum_iff_mem_span_prod (e : EuclideanEmbedding n N)
    (hUV : (V : Set N) = (U : Set N)ᶜ) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N (U : Set N) c} :
    IsConfigurationSum oN c Φ ↔ Φ ∈ Submodule.span ℂ {Ψ : FieldFunction n N (U : Set N) c |
      ∃ (m₁ m₂ d : ℕ) (p : Fin k → Fin (m₁ + m₂)) (_ : ∀ a, (p a : ℕ) < m₁ ↔ (c a).1 = true)
        (θ : smoothForms (joinedModel n m₁ m₂) (JoinedConfigurations e U V m₁ m₂) d), ∀ q β,
          Ψ q β = (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - q a) *
            ((m₁ + m₂) * n + d + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
              integral _ (joinedOrientation oN) ((of _ _ d θ * (List.ofFn fun a =>
                pullback (joinedPoint e U V (p a)) (of (𝓡 n) N (q a) (fieldForm (β a)))).prod)
                  ((m₁ + m₂) * n)).1 : ℝ)} := by
  have hU : IsClopen (U : Set N) :=
    ⟨(isCompact_iff_compactSpace.2 ‹CompactSpace U›).isClosed, U.isOpen⟩
  constructor
  · intro h
    obtain ⟨ts, hts⟩ := (isConfigurationSum_iff_productTerm hU).1 h
    refine mem_of_eq_sum hts fun t => ?_
    obtain ⟨θ, hθ, hL⟩ :=
      (isSmoothOnProduct_iff_exists_compactified (L := t.kernel) e hUV).1 t.isSmooth
    refine Set.mem_of_eq_of_mem (value_eq_smul (θ := ⟨θ, hθ⟩) hUV hL) ?_
    exact Submodule.smul_mem _ t.weight (Submodule.subset_span
      ⟨t.pointsA, t.pointsB, t.degree, t.place, t.place_lt_iff, ⟨θ, hθ⟩, fun q β => rfl⟩)
  · intro h
    induction h using Submodule.span_induction with
    | mem Ψ h =>
      obtain ⟨m₁, m₂, d, p, hp, θ, hΨ⟩ := h
      obtain ⟨κ, hκ⟩ := exists_kernel θ.1
      refine (isConfigurationSum_iff_productTerm hU).2 ⟨[⟨1, m₁, m₂, p, hp, d, κ,
        (isSmoothOnProduct_iff_exists_compactified e hUV).2 ⟨θ.1, θ.2, hκ⟩⟩], fun q β => ?_⟩
      exact (hΨ q β).trans ((add_zero _).trans ((one_mul _).trans (congrFun₂
        (placedValue_joinedForm hUV hκ c) q β))).symm
    | zero => exact isConfigurationSum_zero oN c
    | add Ψ Ψ' _ _ h h' => exact h.add h'
    | smul z Ψ _ h => exact h.const_mul z

end QuantisationTheory.BVBFV

end
