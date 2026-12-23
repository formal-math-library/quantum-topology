/-
The surgery equation of Turaev's theorem from a charge.
-/
import Canon.Bridge.Proofs.EulerStructure.SurgeryFormulaPolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The surgery equation from a charge

`InvariantFromCounts` and `ChamberFromCounts` ask for the torsion of one structure times the
factors of the negated cores and classes of a piece as a translate of a polynomial.  For a charge
`k` of the field of that structure this follows from the surgery formula: the cores are the
meridians up to the signs `η`, the classes of the piece are read in the meridians by `π`, and
the polynomial is the one of the charge read at the negated exponents.

* `SeibergWitten.TorsionSide.exists_surgery_of_hasCharge`: the equation.
-/

open CategoryTheory AlgebraicTopology Topology Set Complex AddMonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

universe u

/-- The factors of negated classes with signs are those of the classes times a monomial. -/
theorem GroupRing.prod_single_neg_smul_sub_one {A ι : Type*} [AddCommGroup A] [Fintype ι]
    (μ : ι → A) (η : ι → ℤˣ) :
    ∏ i, (single (-((η i : ℤ) • μ i)) (1 : ℤ) - 1) =
      single (-∑ i, (if η i = 1 then (1 : ℤ) else 0) • μ i) (∏ i, -(η i : ℤ)) *
        ∏ i, (single (μ i) 1 - 1) := by
  have h : ∀ s : Finset ι, single (-∑ i ∈ s, (if η i = 1 then (1 : ℤ) else 0) • μ i)
      (∏ i ∈ s, -(η i : ℤ)) =
        ∏ i ∈ s, single (-((if η i = 1 then (1 : ℤ) else 0) • μ i)) (-(η i : ℤ)) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, neg_add, ← ih,
        single_mul_single]
  rw [h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Int.units_eq_one_or (η i) with hi | hi <;>
    simp [hi, mul_sub, single_mul_single, AddMonoidAlgebra.one_def]
  abel

namespace SeibergWitten.TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
  [BoundarylessManifold (𝓡∂ 3) M]

/-- **The surgery equation from a charge.**  `hsurg` of the theorems from the counts, with the
translate `∑ (a₀ i + [η i = 1]) • μ i`, holds for the structure of a field of charge `k` when
`z` read at the negated exponents is the polynomial of `k` and of the classes `cl`. -/
theorem exists_surgery_of_hasCharge
    (h : ContMDiff (𝓡∂ 3) (𝓡 3) 1 (id : M → M)) (h' : ContMDiff (𝓡 3) (𝓡∂ 3) 1 (id : M → M))
    (o : Manifold.Orientation (𝓡 3) M) (w : AlgebraicTopology.HomologyOrientation M)
    (X : Canon.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]
    (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving X.orientation o.toOther e)
    (L : Canon.SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (v : ∀ x : M, TangentSpace (𝓡∂ 3) x)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v) (k : Fin L.numComponents → ℤ)
    (hk : L.toLink.HasCharge X.orientation τ ψ σ
      (SmoothEulerStructure.pullField e (fun x => mfderiv (𝓡∂ 3) (𝓡 3) (id : M → M) x (v x))
        (hv.changeModel h h')) k)
    (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hμ : ∀ i (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, X.carrier)),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ →
      (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) →
        μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ'))))))
    (hμtor : ∀ i, ¬ IsOfFinAddOrder (μ i))
    {fA : (Fin L.numComponents → ℂ) → ℂ} (hfA : L.toLink.IsAlexanderConwayFunction fA)
    {G' κ : Type*} [AddCommGroup G'] [Fintype κ] (π : G' →+ Fin L.numComponents → ℤ)
    (incl : G' →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hincl : ∀ c, incl c = ∑ i, π c i • μ i) (η : Fin L.numComponents → ℤˣ) (cl : κ → G')
    (a₀ : Fin L.numComponents → ℤ) (z : AddMonoidAlgebra ℤ G')
    (hz : ∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
      (∏ j, (exp (-(2 * ∑ i, (π (cl j) i : ℂ) * s i)) - 1)) *
          ((∏ i, exp ((k i : ℂ) * s i)) * fA s) =
        z.coeff.sum fun c r =>
          (r : ℂ) * exp (-(2 * ∑ i, ((a₀ i + π c i : ℤ) : ℂ) * s i))) :
    ∃ ν' : ℤˣ, ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3)
        (SmoothEulerStructure.mk v hv) w q₀ →
      q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          (∏ b : Fin L.numComponents ⊕ κ,
            (single (-(Sum.elim (fun i => (η i : ℤ) • μ i) (incl ∘ cl) b)) 1 - 1))) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • mapDomain (fun c =>
            -((∑ i, (a₀ i + if η i = 1 then 1 else 0) • μ i) + incl c)) z)) := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let F : (Fin L.numComponents → ℤ) →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) :=
    AddMonoidHom.mk' (fun n => ∑ i, n i • μ i) fun a b =>
      (Finset.sum_congr rfl fun i _ => add_zsmul (μ i) (a i) (b i)).trans Finset.sum_add_distrib
  let D : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ) := ∏ j, (single (-π (cl j)) 1 - 1)
  obtain ⟨ν, hν⟩ := SmoothEulerStructure.exists_mul_eq_of_hasCharge o w X e he L τ ψ σ hτ _
    (hv.changeModel h h') k hk μ hμ hμtor hfA D (mapDomain (fun c => -(a₀ + π c)) z) fun s hs => by
      rw [show (mapDomain (fun c => -(a₀ + π c)) z).coeff =
          z.coeff.mapDomain (fun c => -(a₀ + π c)) from rfl,
        Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
        ← Canon.squaresHom_castExponents]
      refine Eq.trans (congrArg (· * _) ?_) ((hz s hs).trans (Finsupp.sum_congr fun c _ => ?_))
      · simp only [D, map_prod, map_sub, map_one, Canon.castExponents_single,
          Canon.squaresHom_single]
        exact Finset.prod_congr rfl fun j _ => by simp
      · refine congrArg _ (congrArg exp ?_)
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp; ring)
  refine ⟨(∏ i, -η i) * ν, fun q₀ hq₀ => ?_⟩
  have key := hν q₀ (SmoothEulerStructure.IsMaximalAbelianTorsion.changeModel h h' hq₀)
  have hD : ∀ j, single (-((incl ∘ cl) j)) (1 : ℤ) - 1 =
      mapDomainRingHom ℤ F (single (-π (cl j)) 1 - 1) := fun j => by
    rw [map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply, mapDomain_single, map_neg]
    simp [F, hincl]
  have htr : ∀ y : AddMonoidAlgebra ℤ G',
      single (-∑ i, (if η i = 1 then (1 : ℤ) else 0) • μ i) (∏ i, -(η i : ℤ)) *
      ((ν : ℤ) • mapDomain (fun n => ∑ i, n i • μ i) (mapDomain (fun c => -(a₀ + π c)) y)) =
      (((∏ i, -η i) * ν : ℤˣ) : ℤ) • mapDomain (fun c =>
        -((∑ i, (a₀ i + if η i = 1 then 1 else 0) • μ i) + incl c)) y := fun y => by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [AddMonoidAlgebra.mapDomain_add, smul_add, mul_add, hx, hy]
    | single c r =>
      simp only [mapDomain_single, smul_single, single_mul_single, Units.val_mul, Units.coe_prod,
        Units.val_neg, smul_eq_mul, mul_assoc]
      congr 1
      show _ + F (-(a₀ + π c)) = _
      rw [map_neg, map_add, hincl]
      simp only [F, AddMonoidHom.mk'_apply, add_zsmul, Finset.sum_add_distrib]
      abel
  rw [← htr z, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hD, GroupRing.prod_single_neg_smul_sub_one μ η,
    ← map_prod (mapDomainRingHom ℤ F)]
  change q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
    (_ * _ * mapDomain (fun n => ∑ i, n i • μ i) D)) = _
  simp only [map_mul, map_zsmul, map_prod, map_sub, map_one,
    AddMonoidAlgebra.toMultiplicative_single, MonoidAlgebra.of_apply] at key ⊢
  rw [← key]
  ring

end SeibergWitten.TorsionSide

end
