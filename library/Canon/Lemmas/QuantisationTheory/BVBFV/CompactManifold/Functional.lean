/-
Regular functionals as integrals over the compactified configuration spaces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.DeRhamProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Orientation

/-!
# Regular functionals on the compactified configuration spaces

A regular functional of boundary fields is a finite linear combination of integrals over the
compactified configuration spaces, which are manifolds with corners.  The integrand is the product
of a smooth form on such a space with the fields, pulled back from their points.

## Main definitions

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.point`: the map to one of the points.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationSum_iff_mem_span`: **regular functionals**.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV Manifold Published3 Published3.DeRhamForms

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- Forms are carried along an injective map and invertible linear maps of their arguments. -/
theorem exists_form_eq {C Y E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {b : C → Y} {S : Set C}
    (hb : Set.InjOn b S) {D : C → E →L[ℝ] W} (hD : ∀ z ∈ S, Bijective (D z))
    (θ : C → E [⋀^Fin d]→L[ℝ] ℝ) :
    ∃ κ : Y → W [⋀^Fin d]→L[ℝ] ℝ, ∀ z ∈ S, ∀ v, θ z v = κ (b z) fun j => D z (v j) := by
  have h (y : Y) : ∃ α : W [⋀^Fin d]→L[ℝ] ℝ,
      ∀ z ∈ S, b z = y → ∀ v, θ z v = α fun j => D z (v j) := by
    by_cases hy : y ∈ b '' S
    · obtain ⟨z, hz, rfl⟩ := hy
      let L := (LinearEquiv.ofBijective (D z).toLinearMap (hD z hz)).toContinuousLinearEquiv
      refine ⟨(θ z).compContinuousLinearMap L.symm, fun z' hz' h v => ?_⟩
      obtain rfl := hb hz' hz h
      exact congrArg (θ z') (funext fun j => (L.symm_apply_apply (v j)).symm)
    · exact ⟨0, fun z hz h => absurd ⟨z, hz, h⟩ hy⟩
  choose κ hκ using h
  exact ⟨κ, fun z hz => hκ _ z hz rfl⟩

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N}

/-- The value of a composite field as a smooth form. -/
def fieldForm {c : FieldKind ι} (β : KindForms n N aPart c) : smoothForms (𝓡 n) N c.2.2 :=
  ⟨β.1, β.2.1⟩

/-- A functional that is a finite sum of elements of a subspace lies in it. -/
theorem mem_of_eq_sum {T : Type*} {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    {P : Submodule ℂ (FieldFunction n N aPart c)} {v : T → FieldFunction n N aPart c} {ts : List T}
    (h : ∀ q β, Φ q β = (ts.map fun t => v t q β).sum) (hv : ∀ t, v t ∈ P) : Φ ∈ P := by
  obtain rfl : Φ = fun q β => (ts.map fun t => v t q β).sum := funext₂ h
  clear h
  induction ts with
  | nil => exact P.zero_mem
  | cons t ts ih => exact P.add_mem (hv t) ih

variable [CompactSpace N] [T2Space N] {e : EuclideanEmbedding n N}
  {oN : Manifold.Orientation (𝓡 n) N}

namespace CompactifiedConfigurations

variable (e) in
/-- The map to one of the points of a compactified configuration. -/
def point (i : Fin m) :
    C^∞⟮modelWithCornersEuclideanQuadrant (m * n), CompactifiedConfigurations e m; 𝓡 n, N⟯ :=
  ⟨fun z => points z i, contMDiff_points i⟩

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The points of a configuration determine it if they are distinct. -/
theorem injOn_points :
    Set.InjOn points {z : CompactifiedConfigurations e m | Injective (points z)} :=
  fun _ hz _ _ h => (existsUnique_points_eq hz).unique rfl h.symm

/-- The derivative of the points is invertible if they are distinct. -/
theorem bijective_pointsDeriv {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    Bijective (pointsDeriv z) :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (pointsDeriv z).toLinearMap)
    (by rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype]; simp)).2
      (surjective_pointsDeriv hz), surjective_pointsDeriv hz⟩

end CompactifiedConfigurations

open CompactifiedConfigurations

variable {t : ConfigurationTerm n N k}
  {θ : smoothForms (modelWithCornersEuclideanQuadrant (t.points * n))
    (CompactifiedConfigurations e t.points) t.degree}

/-- **The integral of a term** of a regular functional is that over the compactified space. -/
theorem configurationIntegral_integrand
    (hθ : ∀ z, Injective (points z) → ∀ v,
      θ.1 z v = t.kernel (points z) fun j => pointsDeriv z (v j))
    {c : Fin k → WordKind ι} {q : Fin k → ℕ}
    (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    configurationIntegral (emptyOrientation n) oN (t.integrand (fun a => (c a).inDegree (q a)) β) =
      (integral _ (orientation oN) ((of _ _ t.degree θ * (List.ofFn fun a =>
        pullback (point e (t.place a)) (of (𝓡 n) N (q a) (fieldForm (β a)))).prod)
          (t.points * n)).1 : ℝ) := by
  refine configurationIntegral_eq e oN (Subtype.property _) fun z hz v => ?_
  exact (mul_prod_pullback_apply θ _ _ (pointsDeriv z) (fun a => .proj (t.place a)) (hθ z hz)
    (fun a v => rfl) v).trans (wedgeValue_congr_cast _ (by rw [zero_mul, zero_add]) _)

private theorem value_eq_smul (hθ : ∀ z, Injective (points z) → ∀ v,
      θ.1 z v = t.kernel (points z) fun j => pointsDeriv z (v j)) (c : Fin k → WordKind ι) :
    (t.value oN c : FieldFunction n N aPart c) = t.weight • (fun q β =>
      (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - q a) *
        (t.points * n + t.degree + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
          integral _ (orientation oN) ((of _ _ t.degree θ * (List.ofFn fun a =>
            pullback (point e (t.place a)) (of (𝓡 n) N (q a) (fieldForm (β a)))).prod)
              (t.points * n)).1 : ℝ) : FieldFunction n N aPart c) := by
  funext q β
  rw [ConfigurationTerm.value, configurationIntegral_integrand hθ β, mul_assoc, Pi.smul_apply,
    Pi.smul_apply, Complex.ofReal_mul, Complex.ofReal_intCast]
  rfl

/-- **Regular functionals** of boundary fields are the finite linear combinations of the integrals
over the compactified configuration spaces, manifolds with corners, of a smooth form times the
fields, each pulled back from one of the points.  The sign brings the parameters of the fields in
front. -/
theorem isConfigurationSum_iff_mem_span (e : EuclideanEmbedding n N) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N aPart c} :
    IsConfigurationSum oN c Φ ↔ Φ ∈ Submodule.span ℂ {Ψ : FieldFunction n N aPart c |
      ∃ (m d : ℕ) (p : Fin k → Fin m) (θ : smoothForms (modelWithCornersEuclideanQuadrant (m * n))
        (CompactifiedConfigurations e m) d), ∀ q β,
          Ψ q β = (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - q a) *
            (m * n + d + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
              integral _ (orientation oN) ((of _ _ d θ * (List.ofFn fun a =>
                pullback (point e (p a)) (of (𝓡 n) N (q a) (fieldForm (β a)))).prod)
                  (m * n)).1 : ℝ)} := by
  constructor
  · rintro ⟨ts, hts⟩
    refine mem_of_eq_sum hts fun t => ?_
    obtain ⟨θ, hθ, hκ⟩ := (isSmoothOnCompactification_iff_exists_compactified e).1 t.isSmooth
    refine Set.mem_of_eq_of_mem (value_eq_smul (θ := ⟨θ, hθ⟩) hκ c) ?_
    exact Submodule.smul_mem _ t.weight (Submodule.subset_span
      ⟨t.points, t.degree, t.place, ⟨θ, hθ⟩, fun q β => rfl⟩)
  · intro h
    induction h using Submodule.span_induction with
    | mem Ψ h =>
      obtain ⟨m, d, p, θ, hΨ⟩ := h
      obtain ⟨κ, hκ⟩ := exists_form_eq injOn_points (fun z => bijective_pointsDeriv) θ.1
      refine ⟨[⟨1, m, p, d, κ, (isSmoothOnCompactification_iff_exists_compactified e).2
        ⟨θ.1, θ.2, hκ⟩⟩], fun q β => ?_⟩
      exact (hΨ q β).trans ((add_zero _).trans ((congrFun₂ (value_eq_smul hκ c) q β).trans
        (one_mul _))).symm
    | zero => exact isConfigurationSum_zero oN c
    | add Ψ Ψ' _ _ h h' => exact h.add h'
    | smul z Ψ _ h => exact h.const_mul z

end QuantisationTheory.BVBFV

end
