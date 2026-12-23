import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourKernels
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainsOfPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MappedValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsOverExtensions

/-!
# Values of labelled kernels at pairs of bundles

Let a sheaf on pairs of bundles that agree off a divisor be a retract of the sheaf of a Hecke colour
on labelled chains, where the divisor has labels. Over an affine space let the second bundle come
from the first one by loops at the labels. Then the value of the sheaf is a retract of a product of
kernels.

## Main results

* `SatakeTheory.MainEquivalence.exists_labelledValue`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral InfinityCat SSet Simplicial
  Opposite MainEquivalence
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsStatement.HeckeActionOperad
open ClassicalLanglands (pushforwardDModule)
open LaurentSeries (mapCoeffAlgHom)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.MainEquivalence

/-- **The kernel of a colour over affine spaces**, as a sheaf. -/
theorem exists_toSkeleton_labelsChainSheaf {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    [InnerFibration (automorphicFamily.proj k H X)]
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
        ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
    {ι : Type u} (D : CellDatum k H ι Λ (Λ →+ ℤ))
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s r : ℕ} {e : Fin (n + 1) → Fin s}
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    {q : Fin (n + 1) → Fin (r + 1)}
    {hq : Function.Surjective q} {W : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hW : W.1 = ⟨_, v₀, hv₀⟩)
    {l : Fin (r + 1) → SheafClasses (CrystalPoint.schemePrestack X).deRham}
    {J : Fin (r + 1) → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : HasValuesAlong hL W hq fun j =>
      pullbackClass (deRhamMap (stepPoint hL)) (l j) * sheafClass (J j).as.as)
    {V : Fin (r + 1) → ρ.SatakeCategory P} (hV : ∀ j, HasWindowsOf hL hH 𝒜 F hρ C (J j) (V j))
    {B : BunPoint X (hopfGroup k H)} (hB₁ : Algebra.Smooth k B.algebra) (hB₂ : IsDomain B.algebra)
    {G : ULift.{u} (Fin (r + 1)) → FramedPoint B} (hB : AreApart fun j => (G j).point)
    {σ : Type u} (hσ : Finite σ) {A : CommAlgCat.{u} k}
    (i : CommAlgCat.of k (MvPolynomial σ B.algebra) ≅ A)
    {M : Modification A (fun j => (G j).point) B.torsor} {a : B.algebra ⟶ A}
    (ha : CommAlgCat.ofHom M.map = a)
    (hi : CommAlgCat.ofHom (IsScalarTower.toAlgHom k B.algebra _) ≫ i.hom = a)
    {g : Fin (r + 1) → LoopGroup k H B.algebra}
    {u : Fin (r + 1) → LoopGroup k H (MvPolynomial σ B.algebra)}
    (hu : ∀ j, ∃ x : ι → LaurentSeries (MvPolynomial σ B.algebra),
      u j = (D.lpos.map fun i => D.x i (x i)).prod)
    (hM : ∀ j, (G ⟨j⟩).HasClass M (loopTorsorClass k H A
      (((DiscChange.ofUnit a 1).loops H (g j))⁻¹ * (DiscChange.ofUnit i.hom 1).loops H (u j))))
    {c : (labelsActionFibre L e).obj} {φ : A ⟶ (labelsActionFibre L e).p.obj c} (hφ : IsIso φ)
    (hc : HasModification ((labelsModification L e).obj c) M φ)
    (hp : ∀ i, ((labelsModification L e).obj c).points ⟨i⟩ = testHom (a ≫ φ) ≫ (G ⟨q i⟩).point) :
    ∃ (S : CommAlgCat.{u} k) (p : B.algebra ⟶ S) (N : sheafColours (affineBase S).deRham),
      Algebra.Smooth k S ∧ IsDomain S ∧ Function.Injective p.hom ∧
        ∀ {c' : (labelsActionFibre L e).obj} (m : c ⟶ c') {f : S ⟶ (labelsActionFibre L e).p.obj c'}
          {ψ : A ⟶ (labelsActionFibre L e).p.obj c'}
          (_ : φ ≫ (labelsActionFibre L e).p.map m = ψ) (_ : a ≫ ψ = p ≫ f),
            toSkeleton ((colourPullback (deRhamMap (pointsTo c'))).obj
              ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)))) =
            pullbackClass (deRhamMap (ofFunctorMap (coyoneda.map f.op))) (toSkeleton N) *
            ∏ j, toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
              ⟨_, ![pointsMap k H (mapCoeffAlgHom (p ≫ f).hom) (g j), pointsMap k H
                (mapCoeffAlgHom ψ.hom) (pointsMap k H (mapCoeffAlgHom i.hom.hom) (u j))]⟩))).obj
                  (satakeKernel C (V j))) := by
  choose x hx using hu
  subst ha
  obtain ⟨S, hS₁, hS₂, p, hp', key⟩ := exists_pullbackClass_labelsChainSheaf_eq_prod hL hH 𝒜 F hρ C
    hG hv₀ hW hJ hV (D := D) hB i hi (M := M) (g := g)
    (u := fun j l => mapCoeffAlgHom i.hom.hom (x j l)) (fun j => by
      have h := hM j
      rw [DiscChange.loops_ofUnit_one, DiscChange.loops_ofUnit_one, hx, pointsMap_prod_x] at h
      exact h) hc hp
  obtain ⟨N, hN⟩ : ∃ N : sheafColours (affineBase S).deRham, toSkeleton N =
      ∏ j, pullbackClass (deRhamMap (pointsTo (Z := CrystalPoint.schemePrestack X)
        ⟨S, testHom p ≫ (G ⟨j⟩).point⟩)) (l j) := Quotient.exists_rep _
  refine ⟨S, p, N, hS₁, hS₂, hp', fun {c'} m f ψ hψ hf => ?_⟩
  have h := key m hψ hf
  rw [← hN] at h
  refine (Tori.toSkeleton_colourPullback _ _).trans (h.trans (congrArg (_ * ·)
    (Finset.prod_congr rfl fun j _ => toSkeleton_satakeKernel_congr C (V j) rfl (congrArg _ ?_))))
  rw [hx, pointsMap_prod_x]

/-- **Values of labelled kernels at pairs**: the value of a retract of the sheaf of a colour on
labelled chains is a retract of a product of kernels. -/
theorem exists_labelledValue {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    [InnerFibration (automorphicFamily.proj k H X)]
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
        ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
    {ι : Type u} (D : CellDatum k H ι Λ (Λ →+ ℤ))
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n t r : ℕ} {e : Fin (n + 1) → Fin t}
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    {q : Fin (n + 1) → Fin (r + 1)}
    {hq : Function.Surjective q} {W : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hW : W.1 = ⟨_, v₀, hv₀⟩)
    {l : Fin (r + 1) → SheafClasses (CrystalPoint.schemePrestack X).deRham}
    {J : Fin (r + 1) → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : HasValuesAlong hL W hq fun j =>
      pullbackClass (deRhamMap (stepPoint hL)) (l j) * sheafClass (J j).as.as)
    {V : Fin (r + 1) → ρ.SatakeCategory P} (hV : ∀ j, HasWindowsOf hL hH 𝒜 F hρ C (J j) (V j))
    {S : CommAlgCat.{u} k} {Q : (squareRootGerbe (lineOver L S)).obj}
    (hB₁ : Algebra.Smooth k Q.point.fst.algebra) (hB₂ : IsDomain Q.point.fst.algebra)
    {G : ULift.{u} (Fin (r + 1)) → FramedPoint Q.point.fst} (hB : AreApart fun j => (G j).point)
    {U U' : Over (Spec (CommRingCat.of k))} {p : U ⟶ (algSpec (.of k)).obj (op S)}
    {p' : U' ⟶ testScheme Q.point.fst.algebra} {q' : U' ⟶ U}
    {hq' : IsPullback q' p' p (testHom (rootStructure Q))} {v : U ⟶ X}
    {z : Fin (mapOperation (colourAction.{u + 1} n e)).tgt.size →
      (testScheme Q.point.fst.algebra ⟶ X)}
    (hz : ∀ i, z (actionLabels.{u} e i) = (G ⟨q i.down⟩).point)
    {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U'}
    {hd : d.hom ≫ lift (q' ≫ v) p' = graphsComplementι _}
    {c : (rootedPairsOff L p' (q' ≫ v)).toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
    (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction e)))
    {K : sheafColours (rootedPairsOff L p v).deRham}
    (ret : Retract ((colourPullback (deRhamMap (extendPairs L hq' v))).obj K)
      ((colourPullback (deRhamMap c)).obj ((toSheafColours _).obj
        (hoObj (labelsChainSheaf hG e hv₀)))))
    {w : (rootedPairsOff L p v).obj} (μ : Q ⟶ w.fst) {σ : Type u} (hσ : Finite σ)
    (i : CommAlgCat.of k (MvPolynomial σ Q.point.fst.algebra) ≅ w.fst.point.fst.algebra)
    (hi : CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.point.fst.algebra _) ≫ i.hom =
      μ.point.fst.map)
    {g : Fin (r + 1) → LoopGroup k H Q.point.fst.algebra}
    {u : Fin (r + 1) → LoopGroup k H (MvPolynomial σ Q.point.fst.algebra)}
    (hu : ∀ j, ∃ x : ι → LaurentSeries (MvPolynomial σ Q.point.fst.algebra),
      u j = (D.lpos.map fun i => D.x i (x i)).prod)
    {β : PartialBundle.restriction (p := p) v Q.point.fst (rootStructure Q) ⟶
      (restrictRoots L p v).obj w.snd} (hβ : β = (restrictRoots L p v).map μ ≫ w.iso.hom)
    {o : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) β.map.hom))
      (Q.point.fst.torsor.pullback (offToBase _ β.map.hom)) w.snd.point.fst.torsor}
    (ho : PartialBundle.IsOffMap (Q := w.snd.point.fst) β o)
    (hc : ∀ j, (G ⟨j⟩).HasClass (⟨β.map.hom, _, o⟩ : Modification _ _ Q.point.fst.torsor)
      (loopTorsorClass k H _ (((DiscChange.ofUnit (μ.point.fst.map ≫ w.iso.hom.map) 1).loops H
        (g j))⁻¹ * (DiscChange.ofUnit (i.hom ≫ w.iso.hom.map) 1).loops H (u j)))) :
    ∃ (R : CommAlgCat.{u} k) (a : Q.point.fst.algebra ⟶ R) (N : sheafColours (affineBase R).deRham),
      Algebra.Smooth k R ∧ IsDomain R ∧ Function.Injective a.hom ∧
        ∀ {w' : (rootedPairsOff L p v).obj} (m : w ⟶ w') (b : R ⟶ w'.fst.point.fst.algebra),
          μ.point.fst.map ≫ m.fst.point.fst.map = a ≫ b →
            ∃ Y, (toSkeleton Y : SheafClasses _) =
              toSkeleton ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map b.op)))).obj N) *
              ∏ j, kernelValue C (V j) (μ.point.fst.map ≫ m.fst.point.fst.map) (g j)
                (i.hom ≫ m.fst.point.fst.map) (u j) ∧
              Nonempty (Retract ((colourPullback (deRhamMap (pointsTo w'))).obj K) Y) := by
  obtain ⟨E, -, hE, ⟨θ⟩⟩ := exists_pairs_of_extension L hq' v
  have hμ : rootStructure Q ≫ μ.point.fst.map = fromBase (pairsToBase L) w :=
    ((restrictRoots L p v).map μ).base_map.trans (base_eq_fromBase w)
  obtain ⟨φ, hφ, hφ₁, hφ₂, hφ₃⟩ := exists_chain_hasModification L α hE θ μ hμ
    (σ := fun i => ⟨q i.down⟩) (fun ⟨j⟩ => let ⟨i, hi⟩ := hq j; ⟨⟨i⟩, congrArg ULift.up hi⟩)
      hz hβ ho
  have hw : IsIso w.iso.hom.map := inferInstanceAs (IsIso ((partialBundles _ _).p.map w.iso.hom))
  have hβ' : β.map = μ.point.fst.map ≫ w.iso.hom.map := congrArg (fun b => b.map) hβ
  obtain ⟨R, a, N, hR₁, hR₂, ha, key⟩ := exists_toSkeleton_labelsChainSheaf hL hH 𝒜 F hρ C D hG
    hv₀ hW hJ hV hB₁ hB₂ hB hσ (i ≪≫ asIso w.iso.hom.map) (M := ⟨_, _, o⟩)
    (a := μ.point.fst.map ≫ w.iso.hom.map) hβ'
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w.iso.hom.map) hi))
    hu hc hφ hφ₂ (fun l => (hφ₃ ⟨l⟩).trans (by rw [hβ']))
  refine ⟨R, a, N, hR₁, hR₂, ha, fun {w'} m b hb => ?_⟩
  have hμ' : rootStructure Q ≫ μ.point.fst.map ≫ m.fst.point.fst.map =
      fromBase (pairsToBase L) w' :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.fst.point.fst.map) hμ).trans
      (fromBase_comp_map (pairsToBase L) m))
  obtain ⟨i₁⟩ := nonempty_extensionPoint_iso (q := pairsToBase L) (a := w') hμ' θ K
  refine ⟨_, ?_, ⟨(Retract.ofIso i₁).trans
      ((ret.map (colourPullback (deRhamMap E))).map
        (colourPullback (deRhamMap (pointsTo (Z := ClassicalPrestack.fiberProduct _ _) _))))⟩⟩
  have h := toSkeleton_eq_prod_of_map C (F := E.comp c)
    (extensionPointMap (q := pairsToBase L) hμ m hμ' rfl) hφ₁ (g := μ.point.fst.map)
    (g' := i.hom) (p := a) (r := b) hb (N := N) (V := V) (l := g) (l' := u) (key _)
  exact toSkeleton_eq_of_comp h

end SatakeTheory.MainEquivalence

end
