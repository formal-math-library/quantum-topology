/-
Regular functionals as integrals with a field at every point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.FibreIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Products

/-!
# Regular functionals with a field at every point

A regular functional of boundary fields is a finite linear combination of integrals over products
of compactified configuration spaces of the two parts of the boundary, of a form times the fields.
Each point of the configurations can be taken to carry a field: a point without a field is
integrated out, which changes the form.

## Main definitions

* `QuantisationTheory.BVBFV.IsPointIntegral`: the form is got from a smooth form on configurations
  of more points by integrating some of them out.

## Main results

* `QuantisationTheory.BVBFV.isPointIntegral_of_isSmoothForm`: smooth forms are such forms.
* `QuantisationTheory.BVBFV.isConfigurationSum_iff_mem_span_surjective`: **regular functionals**.

This file contains lemmas and auxiliary definitions only.
-/

open Function TopologicalSpace
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV Manifold Published3 Published3.DeRhamForms

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

open CompactifiedConfigurations

variable {n m k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] {e : EuclideanEmbedding n N}

/-- **Points can be forgotten**: some of the points of a compactified configuration are a
compactified configuration, which depends smoothly on the first one. -/
theorem CompactifiedConfigurations.exists_points_comp [CompactSpace N] {σ : Fin k → Fin m}
    (hσ : Injective σ) :
    ∃ F : CompactifiedConfigurations e m → CompactifiedConfigurations e k,
      ContMDiff (modelWithCornersEuclideanQuadrant (m * n))
        (modelWithCornersEuclideanQuadrant (k * n)) ∞ F ∧
          ∀ z i, points (F z) i = points z (σ i) := by
  have hf : ContMDiff (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ, BlowupSpace e.dim k) ∞
      fun z : CompactifiedConfigurations e m => forgetPoints σ z.1 :=
    (forgetPoints (D := e.dim) σ).contMDiff.comp contMDiff_val
  have hF (z : CompactifiedConfigurations e m) : forgetPoints σ z.1 ∈ compactified e.toFun k :=
    map_mem_closure (forgetPoints σ).continuous z.2 fun _ ⟨y, hy, h⟩ =>
      ⟨y ∘ σ, hy.comp hσ, h ▸ (forgetPoints_blowupMap hσ (e.toFun ∘ y)).symm⟩
  exact ⟨fun z => ⟨_, hF z⟩, contMDiff_of_val hf, fun z i => e.isEmbedding.injective
    ((toFun_points _ i).trans (toFun_points z (σ i)).symm)⟩

variable {m₁ m₂ M₁ M₂ r d : ℕ} {U V : Opens N} [CompactSpace U] [CompactSpace V]

/-- Points can be forgotten in both parts. -/
theorem exists_joinedPoints_comp {σ : Fin (m₁ + m₂) → Fin (M₁ + M₂)} (hσ : Injective σ)
    (h : ∀ i, (σ i : ℕ) < M₁ ↔ (i : ℕ) < m₁) :
    ∃ f : C^∞⟮joinedModel n M₁ M₂, JoinedConfigurations e U V M₁ M₂;
        joinedModel n m₁ m₂, JoinedConfigurations e U V m₁ m₂⟯,
      ∀ z i, joinedPoints (f z) i = joinedPoints z (σ i) := by
  have h₁ (i : Fin m₁) : ∃ j, Fin.castAdd M₂ j = σ (Fin.castAdd m₂ i) :=
    ⟨(σ (Fin.castAdd m₂ i)).castLT ((h _).2 (by simp)), Fin.ext rfl⟩
  have h₂ (i : Fin m₂) : ∃ j, Fin.natAdd M₁ j = σ (Fin.natAdd m₁ i) :=
    ⟨Fin.subNat M₁ ((σ (Fin.natAdd m₁ i)).cast (Nat.add_comm M₁ M₂))
      (not_lt.1 (mt (h _).1 (by simp))), by simp⟩
  choose σ₁ hσ₁ using h₁
  choose σ₂ hσ₂ using h₂
  obtain ⟨F₁, hF₁, hp₁⟩ := exists_points_comp (e := e.restrict U) (σ := σ₁) fun i j hij =>
    Fin.castAdd_injective m₁ m₂ (hσ (by rw [← hσ₁, ← hσ₁, hij]))
  obtain ⟨F₂, hF₂, hp₂⟩ := exists_points_comp (e := e.restrict V) (σ := σ₂) fun i j hij =>
    Fin.natAdd_injective m₂ m₁ (hσ (by rw [← hσ₂, ← hσ₂, hij]))
  refine ⟨⟨fun z => (F₁ z.1, F₂ z.2), (hF₁.comp contMDiff_fst).prodMk (hF₂.comp contMDiff_snd)⟩,
    fun z i => ?_⟩
  induction i using Fin.addCases with
  | left i => simp [joinedPoints, hp₁, ← hσ₁]
  | right i => simp [joinedPoints, hp₂, ← hσ₂]

/-- The form `L` on the product of two compactified configuration spaces is got by **integrating
points out**: it is the integral of a smooth form `θ` on configurations of more points over the
fibres of the map `f` that forgets some of them.  Every smooth form is such a form, with no points
integrated out (`isPointIntegral_of_isSmoothForm`). -/
def IsPointIntegral (oN : Manifold.Orientation (𝓡 n) N)
    (L : (z : JoinedConfigurations e U V m₁ m₂) →
      TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ) : Prop :=
  ∃ (M₁ M₂ d : ℕ) (θ : smoothForms (joinedModel n M₁ M₂) (JoinedConfigurations e U V M₁ M₂) d)
    (f : C^∞⟮joinedModel n M₁ M₂, JoinedConfigurations e U V M₁ M₂;
      joinedModel n m₁ m₂, JoinedConfigurations e U V m₁ m₂⟯) (σ : Fin (m₁ + m₂) → Fin (M₁ + M₂)),
    Injective σ ∧ (∀ z i, joinedPoints (f z) i = joinedPoints z (σ i)) ∧
      IsIntegralOverFibres (joinedOrientation oN) (joinedOrientation oN) f θ.1 L

variable {ι : Type} {oN : Manifold.Orientation (𝓡 n) N}

/-- A smooth form is got by integrating no points out. -/
theorem isPointIntegral_of_isSmoothForm {L : (z : JoinedConfigurations e U V m₁ m₂) →
      TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ}
    (hL : IsSmoothForm (joinedModel n m₁ m₂) L) : IsPointIntegral oN L :=
  ⟨m₁, m₂, r, ⟨L, hL⟩, ContMDiffMap.id, id, injective_id, fun _ _ => rfl, hL.isSmoothFormOn _,
    fun {_ η} _ => congrArg (fun η => integral _ _ (wedgeForms L η)) (pullback_id η).symm⟩

/-- **The integral of a form with points integrated out** times fields is that of the first form
times the fields, and the signs agree. -/
theorem negOnePow_mul_integral_eq
    {θ : smoothForms (joinedModel n M₁ M₂) (JoinedConfigurations e U V M₁ M₂) d}
    {f : C^∞⟮joinedModel n M₁ M₂, JoinedConfigurations e U V M₁ M₂;
      joinedModel n m₁ m₂, JoinedConfigurations e U V m₁ m₂⟯} {σ : Fin (m₁ + m₂) → Fin (M₁ + M₂)}
    (hf : ∀ z i, joinedPoints (f z) i = joinedPoints z (σ i))
    {L : (z : JoinedConfigurations e U V m₁ m₂) →
      TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ}
    (hL : IsIntegralOverFibres (joinedOrientation oN) (joinedOrientation oN) f θ.1 L)
    (p : Fin k → Fin (m₁ + m₂)) {q : Fin k → ℕ} (β : ∀ a, smoothForms (𝓡 n) N (q a))
    (x : Fin k → ℤ) :
    (((∑ a, x a * ((m₁ + m₂) * n + r + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
      integral _ (joinedOrientation oN) (wedgeForms L ((List.ofFn fun a =>
        DeRhamForms.pullback (joinedPoint e U V (p a)) (of (𝓡 n) N (q a) (β a))).prod
          (∑ a, q a)).1) : ℝ) =
    ((∑ a, x a * ((M₁ + M₂) * n + d + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
      integral _ (joinedOrientation oN) ((of _ _ d θ * (List.ofFn fun a =>
        DeRhamForms.pullback (joinedPoint e U V (σ (p a))) (of (𝓡 n) N (q a) (β a))).prod)
          ((M₁ + M₂) * n)).1 := by
  have hD (m₁ m₂ : ℕ) : (m₁ + m₂) * n = Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (m₁ * n)) × EuclideanSpace ℝ (Fin (m₂ * n))) := by
    rw [← finrank_prod_eq, zero_mul, zero_add]
  rw [← hL.integral_prod (g := fun a => joinedPoint e U V (p a))
    (g' := fun a => joinedPoint e U V (σ (p a))) (fun a z => hf z (p a)) β (hD M₁ M₂)]
  by_cases h0 : integral _ (joinedOrientation oN) (wedgeForms L ((List.ofFn fun a =>
      DeRhamForms.pullback (joinedPoint e U V (p a)) (of (𝓡 n) N (q a) (β a))).prod
        (∑ a, q a)).1) = 0
  · rw [h0, mul_zero, mul_zero]
  · have h1 : r + ∑ a, q a = (m₁ + m₂) * n :=
      of_not_not fun h => h0 (dif_neg (hD m₁ m₂ ▸ h))
    have h2 : d + ∑ a, q a = (M₁ + M₂) * n :=
      of_not_not fun h => h0 ((hL.2 (Subtype.property _)).trans (dif_neg (hD M₁ M₂ ▸ h)))
    refine congrArg (fun z : ℤˣ => ((z : ℤ) : ℝ) * _) ((Int.negOnePow_eq_iff _ _).2 ?_)
    rw [← Finset.sum_sub_distrib, ← h1, ← h2]
    refine Finset.even_sum _ fun a _ => ?_
    rw [← mul_sub]
    refine Even.mul_left ⟨(r : ℤ) - d, ?_⟩ _
    push_cast
    ring

/-- The points without a field can be integrated out. -/
theorem exists_isIntegralOverFibres_surjective [CompactSpace N] (hUV : (V : Set N) = (U : Set N)ᶜ)
    {s : Fin k → Bool} {p' : Fin k → Fin (M₁ + M₂)} (hp' : ∀ a, (p' a : ℕ) < M₁ ↔ s a = true)
    (θ : smoothForms (joinedModel n M₁ M₂) (JoinedConfigurations e U V M₁ M₂) d) :
    ∃ (m₁ m₂ r : ℕ) (p : Fin k → Fin (m₁ + m₂)) (σ : Fin (m₁ + m₂) → Fin (M₁ + M₂))
      (f : C^∞⟮joinedModel n M₁ M₂, JoinedConfigurations e U V M₁ M₂;
        joinedModel n m₁ m₂, JoinedConfigurations e U V m₁ m₂⟯)
      (L : (z : JoinedConfigurations e U V m₁ m₂) →
        TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ),
      Surjective p ∧ (∀ a, (p a : ℕ) < m₁ ↔ s a = true) ∧ p' = σ ∘ p ∧ Injective σ ∧
        (∀ z i, joinedPoints (f z) i = joinedPoints z (σ i)) ∧
          IsIntegralOverFibres (joinedOrientation oN) (joinedOrientation oN) f θ.1 L := by
  obtain ⟨m₁, m₂, j, E, p, hp, hps, h⟩ := exists_sorted_places p' (s := s)
    fun a b h => Bool.eq_iff_iff.2 ((hp' a).symm.trans (h ▸ hp' b))
  have hσ : Injective (E ∘ Fin.castAdd j) := E.injective.comp (Fin.castAdd_injective _ j)
  obtain ⟨f, hf⟩ := exists_joinedPoints_comp (e := e) (U := U) (V := V) hσ fun i => by
    obtain ⟨a, rfl⟩ := hp i
    exact (congrFun h a ▸ hp' a).trans (hps a).symm
  obtain ⟨r, L, hL⟩ := exists_isIntegralOverFibres (oN := oN) hUV hσ hf θ
  exact ⟨m₁, m₂, r, p, _, f, L, hp, hps, h, hσ, hf, hL⟩

/-- **Regular functionals** of boundary fields are the finite linear combinations of the integrals
over products of compactified configuration spaces of a form `L` times the fields, with **a field at
every point**.  The fields `𝔸` are pulled back from the first `m₁` points, in their part `U` of the
boundary, and the fields `𝔹` from the last `m₂` points, in the other part `V`.  The form `L` is a
smooth form on configurations of more points with the points that carry no field integrated out.
The sign brings the parameters of the fields in front. -/
theorem isConfigurationSum_iff_mem_span_surjective [CompactSpace N] (e : EuclideanEmbedding n N)
    (hUV : (V : Set N) = (U : Set N)ᶜ) {c : Fin k → WordKind ι}
    {Φ : FieldFunction n N (U : Set N) c} :
    IsConfigurationSum oN c Φ ↔ Φ ∈ Submodule.span ℂ {Ψ : FieldFunction n N (U : Set N) c |
      ∃ (m₁ m₂ r : ℕ) (p : Fin k → Fin (m₁ + m₂)) (L : (z : JoinedConfigurations e U V m₁ m₂) →
          TangentSpace (joinedModel n m₁ m₂) z [⋀^Fin r]→L[ℝ] ℝ),
        Surjective p ∧ (∀ a, (p a : ℕ) < m₁ ↔ (c a).1 = true) ∧ IsPointIntegral oN L ∧ ∀ q β,
          Ψ q β = (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - q a) *
            ((m₁ + m₂) * n + r + ∑ b with b < a, q b : ℕ)).negOnePow : ℤ) *
              integral _ (joinedOrientation oN) (wedgeForms L ((List.ofFn fun a =>
                DeRhamForms.pullback (joinedPoint e U V (p a))
                  (of (𝓡 n) N (q a) (fieldForm (β a)))).prod (∑ a, q a)).1) : ℝ)} := by
  rw [isConfigurationSum_iff_mem_span_prod e hUV]
  refine ⟨fun h => Submodule.span_le.2 ?_ h, fun h => Submodule.span_le.2 ?_ h⟩
  · rintro Ψ ⟨M₁, M₂, d, p', hp', θ, hΨ⟩
    obtain ⟨m₁, m₂, r, p, σ, f, L, hp, hpc, rfl, hσ, hf, hL⟩ :=
      exists_isIntegralOverFibres_surjective (oN := oN) hUV hp' θ
    exact Submodule.subset_span ⟨m₁, m₂, r, p, L, hp, hpc, ⟨M₁, M₂, d, θ, f, σ, hσ, hf, hL⟩,
      fun q β => (hΨ q β).trans (congrArg Complex.ofReal
        (negOnePow_mul_integral_eq hf hL p (fun a => fieldForm (β a)) _).symm)⟩
  · rintro Ψ ⟨m₁, m₂, r, p, L, -, hpc, ⟨M₁, M₂, d, θ, f, σ, -, hf, hL⟩, hΨ⟩
    have hv := fun q β => (hΨ q β).trans (congrArg Complex.ofReal
      (negOnePow_mul_integral_eq hf hL p (fun a => fieldForm (β a)) _))
    rcases isEmpty_or_nonempty (JoinedConfigurations e U V M₁ M₂) with h0 | ⟨⟨z⟩⟩
    · refine Set.mem_of_eq_of_mem (funext₂ fun q β => ?_) (Submodule.zero_mem _)
      exact (hv q β).trans (by simp [integral, finsum_of_isEmpty])
    · exact Submodule.subset_span ⟨M₁, M₂, d, σ ∘ p, fun a =>
        (joinedPoints_mem_iff hUV z _).symm.trans
          (hf z (p a) ▸ (joinedPoints_mem_iff hUV (f z) (p a)).trans (hpc a)), θ, hv⟩

end QuantisationTheory.BVBFV

end
