/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductUnique
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LoopDetection
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairActions
import Canon.Lemmas.SatakeTheory.LoopCoproduct.StructureTransfer

/-!
# Primitive classes for the multiplication of loops

The coproduct of a class on the affine Grassmannian, which is read off on the cohomology of
convolutions, is its inverse image along the multiplication of loops. So the primitive classes are
the classes `x` with `m^* x = x ⊗ 1 + 1 ⊗ x`.

## Main results

* `SatakeTheory.isCoproduct_iff_isLoopCoproduct`
* `SatakeTheory.isPrimitiveClass_iff_isLoopCoproduct`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra LanglandsSatake
  FurtherNotions.PrimitiveClass
open scoped DirectSum TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

section Kunneth

variable {P : BorelTorus k H X} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  [μ : (ρ.cohomology P γ).Monoidal]

include hG hγ in
/-- The two coproducts agree for the monoidal structure by the Künneth isomorphism. -/
theorem isCoproduct_iff_isLoopCoproduct_of_isKunnethStructure
    (hstep : ∀ θ ν : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant ν → ReachesSchubert ρ P ν → ReachesSchubert ρ P (θ + ν))
    (hconv : ρ.IsConvolutionProduct P fun A B => A ⊗ B)
    (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
    (hmon : (ρ.cohomologyGrading P γ).IsMonoidal) (hK : IsKunnethStructure P ρ γ hγ μ)
    (y : TotalCohomology ρ γ) (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) :
    IsCoproduct ρ γ P y t ↔ IsLoopCoproduct ρ γ y t := by
  obtain ⟨Ψ, lift, hK⟩ := hK
  obtain ⟨act, hact⟩ := exists_forall_isActionOf (ρ := ρ) (γ := γ) (P := P) hG hγ
  exact ⟨isLoopCoproduct_of_isCoproduct hγ hmon (readsOnWindows_loopReading hG hdelta hK)
      (detectsOnWindows_loopReading hG hstep hK),
    isCoproduct_of_isLoopCoproduct hγ hconv hmon hact (readsOnWindows_loopReading hG hdelta hK)⟩

end Kunneth

variable {P : Pinning k H X} {O : Type u} [CommRing O] [HopfAlgebra k O]
  [ConnectedSpace (PrimeSpectrum O)] (hGd : IsReductive k O) {Pd : Pinning k O (Module.Dual ℤ X)}
  (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H} {j : Fin ρ.count}
  (hj : ρ.IsAdjointRepresentation j)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hGd hdual hj hγ in
/-- One relation describes the coproducts for all monoidal structures by convolution. -/
theorem exists_forall_isCoproduct_iff_relation :
    ∃ R : TotalCohomology ρ γ → TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ → Prop,
      ∀ [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
        [(ρ.cohomology P.toBorelTorus γ).Monoidal],
        ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B) →
        (∀ wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ),
          (∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l) → wt.IsMonoidal) →
        (∀ i, (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
          (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass i γ))) →
        (∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ s : A ⊗ B ⟶ B ⊗ A,
          Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
              (ρ.cohomology P.toBorelTorus γ).map s =
            (β_ ((ρ.cohomology P.toBorelTorus γ).obj A)
                ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
              Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A) →
        ∀ y t, IsCoproduct ρ γ P.toBorelTorus y t ↔ R y t := by
  obtain ⟨φ, hφ⟩ := exists_forall_isCoproduct_iff hG hGd hdual hj hγ
  refine ⟨fun y t => ∀ c c' : O, valueAt (A := TotalCohomology ρ γ) φ (c * c') y =
    LinearMap.mul' k k (TensorProduct.map (valueAt (A := TotalCohomology ρ γ) φ c)
      (valueAt (A := TotalCohomology ρ γ) φ c') t), ?_⟩
  intro _ _ hconv hwtmon hder hswap y t
  obtain ⟨sym, hbr, ⟨S, _, β, hS, -⟩, -⟩ := exists_pinnedEquivalence_cohomology hG hGd hdual ρ j
    γ hγ (exists_adjoint_cohomologyCupMap_ne_zero hG P.toBorelTorus ρ hγ hj)
    (hwtmon _ fun _ _ => rfl) hder hswap
  have hwt : (fun A (l : Module.Dual ℤ X) =>
      ρ.cohomologyWeightPart P.toBorelTorus γ A l.toAddMonoidHom) = fun A l =>
      (weightGrading ρ P.toBorelTorus γ hG hγ).part A l.toAddMonoidHom := funext₂ fun A _ =>
    ρ.cohomologyWeightPart_eq_closureWeightPart P.toBorelTorus hG γ A _
  exact hφ S β hconv (hwt ▸ hS) y t

section Monoidal

variable [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Monoidal]
  (hconv : ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B))
  (hwtmon : ∀ wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ),
    (∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l) → wt.IsMonoidal)
  (hder : ∀ i, (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
    (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass i γ)))
  (hswap : ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ s : A ⊗ B ⟶ B ⊗ A,
    Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
        (ρ.cohomology P.toBorelTorus γ).map s =
      (β_ ((ρ.cohomology P.toBorelTorus γ).obj A) ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
        Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A)

include hG hGd hdual hj hγ hconv hwtmon hder hswap

/-- **The coproduct on `H*(Gr)` is the inverse image `m^*` along the multiplication of loops.** An
element `t` of `H*(Gr) ⊗ H*(Gr)` is the coproduct of `y`, read off on the cohomology of
convolutions, exactly when `m^* y = t` on the products of loops and lattices. -/
theorem isCoproduct_iff_isLoopCoproduct (y : TotalCohomology ρ γ)
    (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) :
    IsCoproduct ρ γ P.toBorelTorus y t ↔ IsLoopCoproduct ρ γ y t := by
  obtain ⟨R, hR⟩ := exists_forall_isCoproduct_iff_relation hG hGd hdual hj hγ
  refine (hR hconv hwtmon hder hswap y t).trans ?_
  obtain ⟨_, -, hconv', hdelta, μ, hmon, hwtmon', hder', hswap', hK⟩ :=
    exists_isKunnethStructure hG P.toBorelTorus ρ γ hγ
  exact (hR hconv' hwtmon' hder' hswap' y t).symm.trans
    (isCoproduct_iff_isLoopCoproduct_of_isKunnethStructure hG hγ
      (reachesSchubert_add_of_isDual hG hGd hdual hj hγ) hconv' hdelta hmon hK y t)

/-- **Primitive classes are the primitive elements for the multiplication of loops**: a class `x` on
the affine Grassmannian is primitive, in the sense of `SatakeTheory.IsPrimitiveClass`, exactly when
`m^* x = x ⊗ 1 + 1 ⊗ x`, for the inverse image `m^*` along the multiplication `m` of loops and
lattices and the unit `1` of the cup product. So the class `e` in the definition is the unit `1`. -/
theorem isPrimitiveClass_iff_isLoopCoproduct {a : ℕ} (x : grassmannianCohomology ρ γ a) :
    SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus x.1 ↔
      let x' := DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x
      IsLoopCoproduct ρ γ x' (x' ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x') := by
  obtain ⟨act, hact⟩ := exists_forall_isActionOf (P := P.toBorelTorus) hG hγ
  have hinj := injective_of_isActionOf hG hGd hdual hj hγ hact
  have hone {e : grassmannianCohomology ρ γ 0} (he : IsActionOf ρ γ P.toBorelTorus e.1 (𝟙 _)) :
      DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) 0 e =
        DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) 0 (unit ρ γ) :=
    hinj ((((isActionOf_iff _).1 (hact 0 e)).unique hγ ((isActionOf_iff _).1 he)).trans
      (((isActionOf_iff _).1 (hact 0 (unit ρ γ))).unique hγ
        ((isActionOf_iff _).1 (isActionOf_unitFamily γ _))).symm)
  have h := isCoproduct_iff_isLoopCoproduct hG hGd hdual hj hγ hconv hwtmon hder hswap
  constructor
  · rintro ⟨y, e, hy, he, hco⟩
    obtain rfl := Subtype.ext hy
    have hco' := (h _ _).1 hco
    rw [hone he] at hco'
    exact hco'
  · exact fun hx => ⟨x, unit ρ γ, rfl, isActionOf_unitFamily γ _, (h _ _).2 hx⟩

end Monoidal

end SatakeTheory

end
