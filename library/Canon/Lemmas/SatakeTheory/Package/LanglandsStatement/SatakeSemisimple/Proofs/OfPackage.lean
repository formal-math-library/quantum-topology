import Canon.Lemmas.LanglandsStatement.Satake.ConvolutionMembers
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingClauses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SatakeSemisimple
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.SatakeSemisimple.Proofs.Assembly

/-!
# The Satake category from convolution on cohomology

Once every realisation and family of fundamental classes has a monoidal structure on the category
by convolution and one on cohomology that adds weights, with the cups as derivations and lifts of
the exchange, the category is semisimple and closed under convolution, with unit `IC_0`.

## Main results

* `LanglandsSatake.satakeSemisimple_of_monoidal`: the theorem from these inputs.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry

namespace SatakePackage.LanglandsSatake

open SatakePackage

open LanglandsStatement _root_.LanglandsStatement LanglandsStatement.MatrixRealisation
  _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- **The Satake category is semisimple and closed under convolution**, from convolution on
cohomology. -/
theorem satakeSemisimple_of_monoidal {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X)
    (hmon : ∀ (ρ : MatrixRealisation k H)
      [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
      [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] (d : ℕ → ℕ)
      (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
      ∃ M : MonoidalCategory (ρ.SatakeCategory P),
        (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
          MonoidalLinear k (ρ.SatakeCategory P)) ∧
        ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        ∃ μ : (ρ.cohomology P γ).Monoidal,
          (ρ.cohomologyGrading P γ).IsMonoidal ∧
          (∀ wt : (ρ.cohomology P γ).Grading (X →+ ℤ),
            (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) → wt.IsMonoidal) ∧
          (∀ i, (ρ.cohomology P γ).IsMonoidalDerivation
            (ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ))) ∧
          ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
              (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) :
    Nonempty (MatrixRealisation k H) ∧ ∀ ρ : MatrixRealisation k H,
      IsSemisimpleCategory (ρ.SatakeCategory P) ∧
      (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ A : ρ.SatakeCategory P,
        Simple A ↔ ∃ l, P.IsDominant l ∧ ρ.IsIntersectionCohomologySystem P l A) ∧
      (∀ l m A B, P.IsDominant l → P.IsDominant m → ρ.IsIntersectionCohomologySystem P l A →
        ρ.IsIntersectionCohomologySystem P m B → (Nonempty (A ≅ B) ↔ l = m)) ∧
      (∀ A B : ρ.SatakeCategory P, ∃ n₀, ∀ N, n₀ ≤ N →
        letI := HasDerivedCategory.standard
          (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + N) k)))
        ∃ C : ρ.SatakeModule P (N + N), Nonempty
          (((LanglandsSatake.convolution ρ N (N + N)).obj (StableSystem.obj A.obj (N + N))).obj
              (StableSystem.obj B.obj N) ≅ (DerivedCategory.singleFunctor _ 0).obj C.obj)) ∧
      ∃ M : MonoidalCategory (ρ.SatakeCategory P),
        ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
        ρ.IsIntersectionCohomologySystem P 0 (𝟙_ (ρ.SatakeCategory P)) := by
  refine semisimpleConvolution_clauses hG P (fun ρ => ?_)
    (fun ρ A B => ?_) fun ρ => ?_
  · refine isSemisimpleCategory_of_forall_monoidal hG P ρ fun d γ hγ => ?_
    obtain ⟨M, -, -, μ, -, hwt, hder, hswap⟩ := hmon ρ d γ hγ
    exact ⟨M, μ, hwt, hder, hswap⟩
  · have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
    have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
    choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
    obtain ⟨M, -, hconv, -⟩ := hmon ρ d γ hγ
    obtain ⟨e, he⟩ := hconv.hasConvolutionMembers
    obtain ⟨n₀, hn⟩ := he A B
    obtain ⟨m, hm⟩ := (A ⊗ B).property
    refine ⟨max n₀ m, fun N hN => ?_⟩
    let _ := fun n => HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    have := hn N (N + N) (by omega) (by omega)
    exact ⟨⟨_, hm (N + N) (by omega)⟩, ⟨(asIso (e A B N (N + N))).symm⟩⟩
  have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
  obtain ⟨M, -, hconv, μ, -, hwt, -, -⟩ := hmon ρ d γ hγ
  refine ⟨M, hconv, ?_⟩
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hne, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let _ : Abelian (ρ.SatakeCategory P) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hne
      has_finite_products := hfp }
  have := faithful_cohomology hG P ρ γ hγ
  have := finite_cohomology hG P ρ γ hγ
  obtain ⟨_, _⟩ := exact_cohomology hG P ρ γ hγ
  refine unit_isIntersectionCohomologySystem hG P ρ (ρ.cohomology P γ) (weightGrading ρ P γ hG hγ)
    (hwt _ fun _ _ => rfl) (fun c A hc hA => ?_)
    fun l A hl hne hA => exists_two_closureWeightPart_ne_bot hG P ρ γ hγ hl hne hA
  have hd := (isDominant_neg_of_orthogonal P hc).1
  have hne := closureWeightPart_self_ne_bot hG P ρ γ hγ hd hA
  have htop : (weightGrading ρ P γ hG hγ).part A c = ⊤ :=
    eq_top_iff.2 <| ((weightGrading ρ P γ hG hγ).iSup_eq_top A).ge.trans <| iSup_le fun a => by
      by_cases ha : (weightGrading ρ P γ hG hγ).part A a = ⊥
      · exact ha ▸ bot_le
      · rw [eq_of_grassmannianPoint_mem_central hG P ρ hc
          (mem_closure_of_closureWeightPart_ne_bot hG P ρ γ hγ hd hA ha)]
  have hle := finrank_closureWeightPart_le_one hG P ρ γ hγ hc hA
  refine ⟨le_antisymm ?_ ?_, hne⟩
  · rw [← finrank_top k ((ρ.cohomology P γ).obj A), ← htop]
    exact hle
  · rw [← finrank_top k ((ρ.cohomology P γ).obj A), ← htop]
    exact Submodule.one_le_finrank_iff.2 hne

end SatakePackage.LanglandsSatake

end
