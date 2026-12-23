import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.LowestWeight
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.SatakePinning.Proofs.Assembly
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ClassesOfInputs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.TwistedReaches

/-!
# The pinned equivalence from convolution on cohomology

Once every realisation and family of fundamental classes has a monoidal structure on the category
by convolution and one on cohomology that adds degrees and weights, with the cups as derivations
and lifts of the exchange, geometric Satake with the pinned dual group holds: the class of an
adjoint place is non-zero on the lowest weights.  For the clauses on primitive classes the
structure is asked in addition to make actions of classes commute with the factors of the cup;
that a class acting by zero is zero and that the homogeneous vectors of the centraliser are images
follow by induction on the cocharacters whose lowest classes reach their Schubert varieties.

## Main results

* `LanglandsSatake.satakePinning_of_monoidal`: the theorem from this input.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

open LanglandsStatement _root_.LanglandsStatement

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

set_option maxHeartbeats 3200000 in
-- the instances on the category of germs are found by unfolding
/-- **Geometric Satake with the pinned dual group from convolution on cohomology.** -/
theorem satakePinning_of_monoidal {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.Pinning k H X)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)) (hdual : P.IsDual Pd)
    (hmon : ∀ (ρ : MatrixRealisation k H)
      [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
      [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] (d : ℕ → ℕ)
      (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
      ∃ M : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus),
        (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus),
          MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)) ∧
        ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B) ∧
        ∃ μ : (ρ.cohomology P.toBorelTorus γ).Monoidal,
          (ρ.cohomologyGrading P.toBorelTorus γ).IsMonoidal ∧
          (∀ wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ),
            (∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l) → wt.IsMonoidal) ∧
          (∀ i, (ρ.cohomology P.toBorelTorus γ).IsMonoidalDerivation
            (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass i γ))) ∧
          (∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ s : A ⊗ B ⟶ B ⊗ A,
            Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) A B ≫
                (ρ.cohomology P.toBorelTorus γ).map s =
              (β_ ((ρ.cohomology P.toBorelTorus γ).obj A)
                  ((ρ.cohomology P.toBorelTorus γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P.toBorelTorus γ) B A) ∧
          ∀ (i : Fin ρ.count) (a : ℕ) (x : SatakeTheory.Paired.LevelClasses ρ a) η,
            SatakeTheory.Paired.IsActionOf ρ γ P.toBorelTorus x η →
            ∀ A B : ρ.SatakeCategory P.toBorelTorus,
              let F := ρ.cohomology P.toBorelTorus γ
              let c := ρ.cohomologyCupMap P.toBorelTorus
                (ρ.commutesWithCup_determinantClass i γ)
              let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
              t ≫ (c.app A ▷ F.obj B) = (c.app A ▷ F.obj B) ≫ t ∧
                t ≫ (F.obj A ◁ c.app B) = (F.obj A ◁ c.app B) ≫ t) :
    (∃ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j) ∧
    ∀ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j →
    letI := fun n =>
      SheafOfModules.hasExt.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))
    ∃ (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))),
    (∀ n, ∃ (e : ℕ) (γ : Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) e),
      IsFundamentalClass γ) ∧
    ∀ (d : ℕ → ℕ) (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
    ∃ (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (M : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : SymmetricCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : (ρ.cohomology P.toBorelTorus γ).Braided)
      (wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus),
        MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)) ∧
      ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B) ∧
      (∀ A l, wt.part A l = ρ.cohomologyWeightPart P.toBorelTorus γ A l) ∧ wt.IsMonoidal ∧
      let IsPair := IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
        (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
        (ρ.cohomologyCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent
      (∃ (S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Braided)
          (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β ∧
        (∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l →
            ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V)) ∧
        (∃ x : SatakeTheory.LevelClasses ρ 2,
          SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus x ∧
            SatakeTheory.IsActionOf ρ γ P.toBorelTorus x
                (ρ.cohomologyCupMap P.toBorelTorus hc) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β x Pd.principalNilpotent) ∧
        (∀ (a : ℕ), ∀ x ∈ SatakeTheory.grassmannianCohomology ρ γ a,
          ∃ η, SatakeTheory.IsActionOf ρ γ P.toBorelTorus x η) ∧
        (∀ (a : ℕ) (x : SatakeTheory.LevelClasses ρ a),
          SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus x →
            ∃ ξ, SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β x ξ) ∧
        (∀ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
          (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) →
          ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
        ∀ ζ : HopfAlgebra.PointDerivation k Hd, ⁅ζ, Pd.principalNilpotent⁆ = 0 ↔
          ∃ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
            (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
              SatakeTheory.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) ∧
            ζ = ∑ a ∈ s, ξ a) ∧
      ∀ (S S' : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Braided] [S'.Braided]
        (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule)
        (β' : S' ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        IsPair S β → IsPair S' β' →
          ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧
            Functor.whiskerRight θ.hom (ρ.cohomology P.toBorelTorus γ) ≫ β'.hom = β.hom := by
  refine ⟨exists_isAdjointRepresentation_of_isReductive hG, fun ρ j hj => ?_⟩
  have hl := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have hr := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  refine ⟨hl, hr, fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n,
    fun d γ hγ => ?_⟩
  obtain ⟨M, hlin, hconv, μ, -, hwtmon, hder, hswap, hpair⟩ := hmon ρ d γ hγ
  exact pinning_clauses hG P hGd Pd hdual ρ j γ hγ
    (exists_adjoint_cohomologyCupMap_ne_zero hG P.toBorelTorus ρ hγ hj) M hlin hconv μ
    (hwtmon _ fun _ _ => rfl) (hder j) hswap (fun a x η hη A e v hv => hη.app_mem_part hγ A e hv)
    (fun a x η hη => SatakeTheory.comp_eq_of_commute_unit_factor η _
      fun A => (hpair j a x η hη A _).1)
    fun sym hbr S _ β hS hIC =>
      letI : (ρ.cohomology P.toBorelTorus γ).Braided := { μ with braided := hbr }
      SatakeTheory.classes_of_step (wt := weightGrading ρ P.toBorelTorus γ hG hγ) hG hGd hdual hγ
        (fun _ _ => rfl) hS (fun a x η hη A B => (hpair j a x η hη A B).1) hIC
        fun θ m h0 hθ hcone hmin hm hr => SatakeTheory.reachesSchubert_add_of_reachesSchubert
          (wt := weightGrading ρ P.toBorelTorus γ hG hγ) hG hGd hdual hγ
          (ρ.commutesWithCup_determinantClass j γ) (fun _ _ => rfl) hS
          hconv.hasConvolutionMembers hIC hθ h0 hcone hmin hm hr

end SatakePackage.LanglandsSatake

end
