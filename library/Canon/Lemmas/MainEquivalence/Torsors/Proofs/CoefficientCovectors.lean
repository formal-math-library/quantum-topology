import Canon.Lemmas.MainEquivalence.Torsors.TopCoefficients
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.VacuumKoszul

/-!
# Covectors of crystals with a coefficient

A field acts on a half-twisted crystal. If its top coefficient on a chart along exponentials is not
zero for one character, then the covectors of all characters at the origin belong to the crystal.

## Main results

* `SatakeTheory.MainEquivalence.isCovectorOf_covector_of_not_exactAt`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TensorProduct RightComodule
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.Smooth k R] {d n : ℕ} {V : RootedChart L T₀ R d n}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  (α : K →ₐ[k] End ((ofHalfTwisted L).obj N)) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁} {e : Module.End k T₀.P}
  (he : IsFamilyGrading T₀ e₀ e₁ e) (hV : ∀ a, V.toPoint.map (V.action a) = e (V.toPoint.map a))
  {f : Module.Dual k (Module.End k T₀.P)}
  (hf : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f)
  (hfe : ∀ m ≠ 2, weightDerivations T₀.P e m ≤ LinearMap.ker f) {v : Fin (d + n) → k}
  {hv : ∀ i, V.weights i ≠ 1 → v i = 0} {i : ℤ}
  (h : ¬ (weightedKoszul (V.rootWeighted v hv)
    ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧))).ExactAt 0)
  {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {q₀ : T₀.P₀.torsor.tot ⟶ τ.tot}
  {q₁ : T₀.P₁.torsor.tot ⟶ τ.tot} (hτ : IsRealisation τ T₀ q₀ q₁) {ξ : T₀.AdjointForm}
  (hξ : ∀ κ η, (∀ a, κ.1 a = -η a) → f η = ξ.toFun κ)

include he hV hf hfe h hξ in
/-- **The covectors of a crystal with a coefficient**: the top coefficient is not zero for the
character `v`; then the covector at the origin of any linear form `f` of weight 2 belongs to the
crystal. -/
theorem isCovectorOf_covector_of_not_exactAt :
    IsCovectorOf α (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀, q₀, q₁, hτ⟩) ξ hμ) := by
  let : Module ℚ ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)) :=
    Module.compHom _ ((algebraMap k (differentialOperators k
      ((squareRootGerbe L).p.obj V.rootPoint))).comp (algebraMap ℚ k))
  have h₁ := isCharacteristic_of_not_exactAt (chartAction α V.rootPoint i)
    (iSup_eigenspace_chartModule hv _) h (ε := V.origin) (η := V.values f)
      (fun j ↦ RingHom.mem_ker.1 (V.ker_origin ▸ Ideal.subset_span ⟨j, rfl⟩))
      fun j hj ↦ V.values_eq_zero hV hfe he.isGrading.mem hj
  obtain ⟨u, hu, hξ'⟩ := exists_hom_coordinates_eq hμ
    (fun _ _ hκ ↦ V.apply_eq_values hV hfe hμ he hf hκ) hτ hξ
  obtain ⟨N', hN, sq, hs, m, rfl⟩ := LanglandsSpectral.exists_squareRootPoint_push V.rootPoint u
  refine (isCovectorOf_iff α (P := ⟨_, N', hN, sq, hs⟩) (Field.toIsField k)
    (V.hasInfinitesimalLifting hμ) V.rootCoordinates m _).2
      ⟨K, inferInstance, inferInstance, Algebra.ofId k K, AlgHom.id k K, i, ?_⟩
  rw [← hu] at h₁
  simp only [← hξ'] at h₁
  exact h₁

end SatakeTheory.MainEquivalence
