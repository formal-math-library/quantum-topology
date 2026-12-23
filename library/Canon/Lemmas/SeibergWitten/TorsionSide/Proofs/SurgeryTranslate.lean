/-
The translate of the surgery equation through the torsor of Euler structures.
-/
import Canon.Bridge.Proofs.EulerStructure.CopyQuotient
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.HalfSpace
import Canon.Lemmas.EulerStructure.Quotient

/-!
# The translate of the surgery equation

Let `δ` identify the Euler structures of a surgered manifold with its first homology, every
structure being canonical for the translate by `δ` of one combinatorial structure.  Two fields
with charges `k`, `k'` have values of `δ` which differ by the meridians with half the differences
of the charges.  So for `k = c + 2 d` the class `δ - ∑ d i • μ i` is one translate for all charged
fields, and an equation for the torsion of one structure gives that of the base structure.

* `SeibergWitten.TorsionSide.exists_sub_eq_sum_of_hasCharge_changeModel`: the differences of `δ`.
* `SeibergWitten.TorsionSide.sub_sum_eq_of_hasCharge`: one translate.
* `SeibergWitten.TorsionSide.exists_equation_base`: the equation of the base structure.
-/

open CategoryTheory AlgebraicTopology Topology Set AddMonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SeibergWitten.TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]

section TwoModels

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
  [BoundarylessManifold (𝓡∂ 3) M]
  (h : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (id : M → M)) (h' : ContMDiff (𝓡 3) (𝓡∂ 3) 1 (id : M → M))
  {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : CWComplex.Finite (univ : Set M)] {e₀ : Topology.CWComplex.EulerStructure M}
  (δ : SmoothEulerStructure (𝓡∂ 3) M → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
  (hcan : ∀ S, SmoothEulerStructure.IsCanonical (𝓡∂ 3) T (δ S +ᵥ e₀) S)
  (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
  (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (L : Canon.SpatialFramedLink)
  (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
  (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
  (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
  (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
  (hμ : ∀ i (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, X.carrier)),
    Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ →
    (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) →
      μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ'))))))
  {v v' : ∀ x : M, TangentSpace (𝓡∂ 3) x}
  (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
  (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v')
  {k k' : Fin L.numComponents → ℤ}
  (hk : L.toLink.HasCharge X.orientation τ ψ σ (SmoothEulerStructure.pullField e
    (fun x => mfderiv (𝓡∂ 3) (𝓡 3) (id : M → M) x (v x)) (hv.changeModel h h')) k)
  (hk' : L.toLink.HasCharge X.orientation τ ψ σ (SmoothEulerStructure.pullField e
    (fun x => mfderiv (𝓡∂ 3) (𝓡 3) (id : M → M) x (v' x)) (hv'.changeModel h h')) k')

include hcan hτ hμ hk hk'

/-- **The differences of `δ` from the charges.** -/
theorem exists_sub_eq_sum_of_hasCharge_changeModel :
    ∃ m : Fin L.numComponents → ℤ, (∀ j, k j = k' j + 2 * m j) ∧
      δ (SmoothEulerStructure.mk v hv) - δ (SmoothEulerStructure.mk v' hv') =
        ∑ j, m j • μ j := by
  obtain ⟨m, hm, he⟩ := SmoothEulerStructure.IsCanonical.exists_vadd_eq_of_hasCharge
    (SmoothEulerStructure.IsCanonical.changeModel (cw := cw) (fin := fin) h h' (hcan _))
    (SmoothEulerStructure.IsCanonical.changeModel (cw := cw) (fin := fin) h h' (hcan _))
    X e L τ ψ σ hτ _ (hv.changeModel h h') rfl _ (hv'.changeModel h h') rfl hk hk' μ hμ
  refine ⟨m, hm, sub_eq_iff_eq_add.2 ?_⟩
  exact (Topology.CWComplex.EulerStructure.existsUnique_vadd_eq e₀ _).unique rfl
    ((add_vadd _ _ e₀).trans he.symm)

/-- **One translate.**  With `k = c + 2 d` and `k' = c + 2 d'`, `δ - ∑ d • μ` is the same for
both fields. -/
theorem sub_sum_eq_of_hasCharge (c d d' : Fin L.numComponents → ℤ)
    (hd : ∀ j, k j = c j + 2 * d j) (hd' : ∀ j, k' j = c j + 2 * d' j) :
    δ (SmoothEulerStructure.mk v hv) - ∑ j, d j • μ j =
      δ (SmoothEulerStructure.mk v' hv') - ∑ j, d' j • μ j := by
  obtain ⟨m, hm, he⟩ :=
    exists_sub_eq_sum_of_hasCharge_changeModel h h' δ hcan X e L τ ψ σ hτ μ hμ hv hv' hk hk'
  have hm' : ∀ j, m j = d j - d' j := fun j => by linarith [hm j, hd j, hd' j]
  rw [sub_eq_sub_iff_sub_eq_sub, he, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hm', sub_zsmul, sub_eq_add_neg]

end TwoModels

variable [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [BoundarylessManifold (𝓡∂ 3) M]

/-- **The equation of the base structure.**  An equation for the torsion of `S` with translate
`a` gives one for the torsion of the structure `S₀` with translate `δ S + a`. -/
theorem exists_equation_base (o : Manifold.Orientation (𝓡∂ 3) M) {w : HomologyOrientation M}
    {δS a : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {S S₀ : SmoothEulerStructure (𝓡∂ 3) M}
    (hδ : ∀ q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
        q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd δS)) * q₀)
    {G : Type*} [AddCommGroup G] (incl : G →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    {P : AddMonoidAlgebra ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))} {z : AddMonoidAlgebra ℤ G}
    (heq : ∃ ν' : ℤˣ, ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      q * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _ P) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • mapDomain (fun c => -(a + incl c)) z))) :
    ∃ ν' : ℤˣ, ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _ P) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • mapDomain (fun c => -(δS + a + incl c)) z)) := by
  obtain ⟨ν', hν'⟩ := heq
  obtain ⟨q, hq, -⟩ := SmoothEulerStructure.existsUnique_isMaximalAbelianTorsion_halfSpace o S w
  refine ⟨ν', fun q₀ hq₀ => ?_⟩
  have key := hν' q hq
  rw [hδ q q₀ hq hq₀, mul_assoc] at key
  have hinv : algebraMap _ (FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (-δS))) *
      algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd δS)) = 1 := by
    rw [← map_mul, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, map_one]
  rw [← one_mul (q₀ * _), ← hinv, mul_assoc, key, ← map_mul]
  refine congrArg _ ?_
  have htr : ∀ y : AddMonoidAlgebra ℤ G,
      mapDomain (fun c => -(δS + a + incl c)) y =
        single (-δS) 1 * mapDomain (fun c => -(a + incl c)) y := fun y => by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [mapDomain_add, mapDomain_add, mul_add, hf, hg]
    | single c r =>
      rw [mapDomain_single, mapDomain_single, single_mul_single, one_mul]
      congr 1
      abel
  rw [htr, ← mul_smul_comm, map_mul]
  congr 1
  simp [MonoidAlgebra.of_apply]

end SeibergWitten.TorsionSide

end
