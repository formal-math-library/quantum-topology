import Canon.Lemmas.MainEquivalence.Families.Proofs.SpreadSections
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.HeckeValues
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SymmetricCrystals

/-!
# Values of Hecke colours under Langlands functors

Let `c` be a Langlands functor with a left adjoint `e` on homotopy categories, and `T` a
half-twisted crystal. Let a symmetric sheaf on tuples of points be the direct image of the values of
a symmetric sheaf `Q` near tuples at local systems, times `c T`. A Satake map takes `Q` to a Hecke
colour. The value of this colour at `T` has a universal map from the symmetric sheaf beside `e 𝒪`,
and the permutations of the points keep this map.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main result

* `SatakeTheory.MainEquivalence.exists_isActedValue`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open DerivedGeometry LanglandsTheory
open DerivedGeometry.Prestack (isStableCategory_qcoh QCoh)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SSet Simplicial SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The value of a Hecke colour at a half-twisted crystal**, from the direct image of the values
of a symmetric sheaf `Q` near tuples of points at local systems. -/
theorem exists_isActedValue (hG : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S)
    (hL : IsDetLine L) (hLS : (localSystems X BG).IsPerfectArtinStack)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c) {n : ℕ}
    (hev : ∀ σ : Equiv.Perm (ULift.{u} (Fin (n + 1))),
      Prestack.prod.map (𝟙 _) (tuplesDiagonal X σ) ≫ restrictToTuple X BG _ =
        restrictToTuple X BG _ ≫ spreadDiagonal X BG σ)
    (Q : ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin (n + 1))) => spreadDiagonal X BG σ)
      fun σ τ => (spreadDiagonal_comp X BG τ σ).symm)
    (hQ : ∀ {r : ℕ} (q : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (r + 1)))
      (σ : Equiv.Perm (ULift.{u} (Fin (n + 1)))), (∀ i, q (σ i) = q i) →
        ∃ h, (colourPullback (Tori.distinctSpreadInclusion X BG (ULift.{u} (Fin (r + 1))) ≫
          spreadDiagonal X BG q)).map (Q.move σ).hom = eqToHom h)
    (T : StableHomotopy (isStableCategory_halfTwisted L))
    (M : TupleSheaf X (ULift.{u} (Fin (n + 1))))
    {α : (colourPullback (Prestack.prod.snd (localSystems X BG) _)).obj M.obj ⟶
      (valueTimesSheaf hev Q ((toSheafColours _).obj (hoObj (c.app _ T.as.as)))).obj}
    (hα : IsDirectImage _ α)
    (hM : ∀ σ : Equiv.Perm (ULift.{u} (Fin (n + 1))),
      (colourPullback (Prestack.prod.snd (localSystems X BG) _)).map (M.move σ).hom ≫
        pullImage (Prestack.prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) α = α ≫
          ((valueTimesSheaf hev Q ((toSheafColours _).obj (hoObj (c.app _ T.as.as)))).move σ).hom) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
      -- the colour
      (W : (QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) _⦋0⦌)
      (_ : (toSheafColours _).obj (hoObj W) ≅ Q.obj)
      (v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (LanglandsTheory.colourChain.{u} n) ⟶ moduleFamily k)
      (hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (LanglandsTheory.colourChain.{u} n) v₀)
      (T₀ : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
      (_ : S.app _ ((fromSpreadSheaves X BG n).app _ W).1 = T₀) (_ : T₀.1 = ⟨_, v₀, hv₀⟩)
      -- its value at `T`
      (v : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
        (((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham ⟶
          ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham))
      (hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)) (N : ActedSheaf hv)
      (N' : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1)))))
      (_ : (toSheafColours _).obj ((ofHalfTwistedProd L _).obj N') ≅ N.obj)
      (hvp : ∀ σ, v σ ≫ Tori.bundlePart X (squareRootGerbe L) _ =
        Tori.bundlePart X (squareRootGerbe L) _)
      (hvt : ∀ σ, v σ ≫ Tori.tuplePart (squareRootGerbe L) _ =
        Tori.tuplePart (squareRootGerbe L) _ ≫ tuplesDiagonal X σ)
      -- the map from the symmetric sheaf
      (ε : ((ActedSheaf.ofBase hvp ((toSheafColours _).obj ((ofHalfTwisted L).obj
          (e.obj (unitObject (localSystems X BG)))))).tensor
        (ActedSheaf.pullback M hv (Tori.tuplePart (squareRootGerbe L) _) hvt)).obj ⟶ N.obj),
      (∀ A : sheafColours (tuplesDeRham X _), Function.Bijective fun φ : A ⟶ M.obj =>
        (colourPullback (Tori.bundlePart X (squareRootGerbe L) _)).obj
            ((toSheafColours _).obj ((ofHalfTwisted L).obj
              (e.obj (unitObject (localSystems X BG))))) ◁
          (colourPullback (Tori.tuplePart (squareRootGerbe L) _)).map φ ≫ ε) ∧
      (∀ σ, (((ActedSheaf.ofBase hvp ((toSheafColours _).obj ((ofHalfTwisted L).obj
          (e.obj (unitObject (localSystems X BG)))))).tensor
        (ActedSheaf.pullback M hv (Tori.tuplePart (squareRootGerbe L) _) hvt)).move σ).hom ≫
          (colourPullback (v σ)).map ε = ε ≫ (N.move σ).hom) ∧
      IsActedValue hG hv₀ ((toSheafColours _).obj ((ofHalfTwisted L).obj T)) N := by
  by_contra hn
  obtain ⟨χ, hχ, i, hi, E, N, j, hj, ε, hε, hε'⟩ :=
    exists_symmetricValue hG hS hL hLS hc hc' adj hα hM
  obtain ⟨W, iW, v₀, hv₀, hW⟩ := exists_section_of_sheaf hS.1 Q.obj
  refine hn ⟨χ, hχ, (leftFibrations_chains (X := X) hG).2 L χ hχ, W, iW, v₀, hv₀, _, rfl, hW,
    fun σ => (prodSpaces X (squareRootGerbe L)).relabel (labelPerm n σ), _,
    valueSheaf hG hS.1 E j hj, N, (crystalsAtStartIso L _).app N,
    fun _ => Tori.bundleRelabel_bundlePart _ _, fun _ => Tori.bundleRelabel_tuplePart _ _, ε, hε,
    hε', ?_⟩
  exact @isActedValue_valueSheaf k _ _ _ H _ _ _ _ X _ BG L S χ hχ n hG hS.1 Q hQ W iW v₀ hv₀ hW
    i hi T E N j hj

end SatakeTheory.MainEquivalence

end
