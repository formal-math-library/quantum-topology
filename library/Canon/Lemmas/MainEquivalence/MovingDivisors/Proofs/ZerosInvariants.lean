import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LineModules
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.TypeInvariants
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoverInvariants
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.RepeatedZeros

/-!
# Universal invariant arrows over ordered zeros

Let `N` be the exterior product of a half-twisted crystal that is seen on an atlas of the bundles of
a type and of a symmetric sheaf `T` on tuples of points.  Over the ordered zeros of a section of a
line, `N` may have a universal invariant arrow to a sheaf on bundles over the base.  Then `T` has
one to any crystal with the class of the coefficient of this sheaf.

## Main results

* `MainEquivalence.nonempty_moduleCrystal_iso_hoTensor`: shifts of products with a line.
* `MainEquivalence.exists_isUniversalInvariant_hoTensor`: the arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial AlgebraicGeometry Opposite LanglandsSpectral
open ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap fiberProduct fiberProductFst
  fiberProductSnd)
open DerivedGeometry.Prestack (schemeDeRham SheafClasses)
open SatakeTheory.CoarseFunctor.Joint (moduleCrystal nonempty_moduleCrystal_shift_iso
  nonempty_hoTensor_shift_iso)

namespace MainEquivalence

open SatakeTheory SatakeTheory.MainEquivalence LanglandsTheory.BunPicard

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Crystals of shifted complexes that are products with a line. -/
theorem nonempty_moduleCrystal_iso_hoTensor {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    {C K D : DerivedCategory (ModuleCat.{u} (differentialOperators k S))} {m n : ℤ}
    (e : Nonempty (K ≅ D⟦n⟧))
    {l : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op S)))}
    (h : Nonempty ((moduleCrystal k S).obj D ≅
      (hoTensor l).obj ((moduleCrystal k S).obj (C⟦m⟧)))) :
    Nonempty ((moduleCrystal k S).obj K ≅
      (hoTensor l).obj ((moduleCrystal k S).obj (C⟦m + n⟧))) := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
    SchemeCrystals ((algSpec (.of k)).obj (op S)) := moduleCrystal k S
  obtain ⟨e⟩ := e
  obtain ⟨t⟩ := h
  obtain ⟨i⟩ := nonempty_moduleCrystal_shift_iso k S D n
  obtain ⟨j⟩ := nonempty_moduleCrystal_shift_iso k S (C⟦m⟧) n
  obtain ⟨s⟩ := nonempty_hoTensor_shift_iso l (E.obj (C⟦m⟧)) n
  let F : SchemeCrystals ((algSpec (.of k)).obj (op S)) ⥤
    SchemeCrystals ((algSpec (.of k)).obj (op S)) := shiftFunctor _ n
  exact ⟨E.mapIso e ≪≫ i ≪≫ F.mapIso t ≪≫ s.symm ≪≫
    (hoTensor l).mapIso (j.symm ≪≫ E.mapIso ((shiftFunctorAdd _ m n).app C).symm)⟩

variable {X P M : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [GrpObj P]
  [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {j : P ⟶ hopfGroup k H} [IsMonHom j]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {ι : Type u} [Fintype ι]
  {V₀ V : BunPoint X M} [Algebra.Smooth k V.algebra] (h₀ : Limits.IsInitial V₀.algebra)
  {f : V₀ ⟶ V} {b : BundlesOfType X π V₀} {b' : BundlesOfType X π V}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b'.right))]
  {β : b ⟶ (StructuredArrow.map f).obj b'}
  (hP : IsPushout b.hom.map f.map β.right.map b'.hom.map) {d : ℕ}
  (σ : CommAlgCat.of k (MvPolynomial (Fin d) k) ≅ b.right.algebra)
  {ψ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V₀} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
  {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {ψ₀ : (squareRootGerbe L).p.obj (R.obj b.right)} (hψ₀ : (i.inv.app b.right).map (ψ b) = ψ₀)
  {n : ℤ} {y : HoHalfTwisted L}
  {E : sheafColours (affineBase ((squareRootGerbe L).p.obj (R.obj b.right))).deRham}
  [ExactPairing (shiftedExponential e ψ₀ n) E]
  (w : E ⟶ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) (R.obj b.right)))).obj
    ((toSheafColours _).obj ((ofHalfTwisted L).obj y)))
  (hw : ∀ N : HoHalfTwisted L, Function.Bijective
    fun φ : (toSheafColours _).obj ((ofHalfTwisted L).obj y) ⟶
        (toSheafColours _).obj ((ofHalfTwisted L).obj N) =>
      w ≫ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) (R.obj b.right)))).map φ)
  (T : TupleSheaf X ι) {v : Equiv.Perm ι → (((squareRootGerbe L).prod (pointsStack X ι)).deRham ⟶
    ((squareRootGerbe L).prod (pointsStack X ι)).deRham)} {hv : ∀ σ τ, v σ ≫ v τ = v (σ * τ)}
  (hvp : ∀ σ, v σ ≫ Tori.bundlePart X (squareRootGerbe L) ι =
    Tori.bundlePart X (squareRootGerbe L) ι)
  (hvt : ∀ σ, v σ ≫ Tori.tuplePart (squareRootGerbe L) ι =
    Tori.tuplePart (squareRootGerbe L) ι ≫ tuplesDiagonal X σ)
  (N : ActedSheaf hv) {N' : HoHalfTwistedProd L (pointsStack X ι)}
  (hN : (toSheafColours _).obj ((ofHalfTwistedProd L _).obj N') ≅ N.obj)
  {ε : ((ActedSheaf.ofBase hvp ((toSheafColours _).obj ((ofHalfTwisted L).obj y))).tensor
    (ActedSheaf.pullback T hv (Tori.tuplePart (squareRootGerbe L) ι) hvt)).obj ⟶ N.obj}
  (hε : ∀ A : sheafColours (tuplesDeRham X ι), Function.Bijective fun φ : A ⟶ T.obj =>
    (colourPullback (Tori.bundlePart X (squareRootGerbe L) ι)).obj
        ((toSheafColours _).obj ((ofHalfTwisted L).obj y)) ◁
      (colourPullback (Tori.tuplePart (squareRootGerbe L) ι)).map φ ≫ ε)
  (hε' : ∀ σ, (((ActedSheaf.ofBase hvp ((toSheafColours _).obj ((ofHalfTwisted L).obj y))).tensor
      (ActedSheaf.pullback T hv (Tori.tuplePart (squareRootGerbe L) ι) hvt)).move σ).hom ≫
    (colourPullback (v σ)).map ε = ε ≫ (N.move σ).hom)
  -- the ordered zeros
  {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ (algSpec (.of k)).obj (op V.algebra)}
  {z : ι → (Z ⟶ X)} {a : Equiv.Perm ι → (Z ⟶ Z)} (ha : ∀ σ τ, a σ ≫ a τ = a (σ * τ))
  (hz : ∀ σ i, a σ ≫ z i = z (σ i)) (hp : ∀ σ, a σ ≫ p = p)
  {A : CommAlgCat.{u} k} {q : (algSpec (.of k)).obj (op A) ≅ Z}
  {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase V.algebra).toBasedCategory}
  (hφ : (affineMap φ).hom.toRingHom.Finite)
  (hq : q.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op)
  {r : Equiv.Perm ι → ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
  (hr : ∀ σ, q.hom ≫ a σ = (algSpec (.of k)).map (affineMap (r σ)).op ≫ q.hom)
  (hr' : ∀ σ τ, (r σ).comp (r τ) = r (σ * τ)) (hrφ : ∀ σ, (r σ).comp φ = φ)
  {G : (fiberProduct φ (rootBase L V.algebra)).deRham ⟶
    ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
  (hG : G ≫ Tori.bundlePart X (squareRootGerbe L) ι =
    deRhamMap (fiberProductSnd φ (rootBase L V.algebra)) ≫ deRhamMap (rootOver L))
  (hG' : G ≫ Tori.tuplePart (squareRootGerbe L) ι =
    deRhamMap (fiberProductFst φ (rootBase L V.algebra)) ≫ pointsToScheme (𝟙 _) ≫
      tupleMap fun i => q.hom ≫ z i)
  (hvG : ∀ σ, deRhamMap (moveFirst (rootBase L V.algebra) (hrφ σ)) ≫ G = G ≫ v σ)

include hw hN hε hε' hφ hG hG' he h₀ hP σ hψ hψ₀ hq hr in
/-- **Universal invariant arrows over ordered zeros** to crystals with the class of the coefficient
of a sheaf. -/
theorem exists_isUniversalInvariant_hoTensor
    {Φ : sheafColours (squareRootGerbe (lineOver L V.algebra)).deRham}
    {ν : (N.pullback (deRhamMap_moveFirst_comp hr' hrφ (rootBase L V.algebra)) G hvG).obj ⟶
      (colourPullback (deRhamMap (fiberProductSnd φ (rootBase L V.algebra)))).obj Φ}
    (hν : IsUniversalInvariant (fun _ : Unit =>
      (N.pullback (deRhamMap_moveFirst_comp hr' hrφ (rootBase L V.algebra)) G hvG).toBase
        fun σ => deRhamMap_moveFirst_snd (rootBase L V.algebra) (hrφ σ)) fun _ => ν)
    {l : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op V.algebra)))}
    {C : DerivedCategory (ModuleCat.{u} (differentialOperators k V.algebra))} {m : ℤ}
    (hl : Nonempty ((moduleCrystal k V.algebra).obj ((coefficientOver i (𝟙 _)
        (fun E => ψ ((StructuredArrow.map f).obj E)) b').obj Φ) ≅
      (hoTensor l).obj ((moduleCrystal k V.algebra).obj (C⟦m⟧)))) :
    ∃ t : (T.restrict ha hz).obj ⟶ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
        ((hoTensor l).obj ((moduleCrystal k V.algebra).obj (C⟦m + n⟧))),
      IsUniversalInvariant (fun _ : Unit => quotientArrows hp (T.restrict ha hz)) fun _ => t := by
  have hge : pointsToScheme q.hom ≫ tupleMap z =
      pointsToScheme (𝟙 _) ≫ tupleMap fun i => q.hom ≫ z i := by
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (schemeDeRham_map_comp_tupleMap q.hom z)).trans ?_)
    exact congrArg (· ≫ _) ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((schemeDeRham k).map_id _).symm))
  have hg (σ) : deRhamMap (r σ) ≫ pointsToScheme (𝟙 _) ≫ tupleMap (fun i => q.hom ≫ z i) =
      (pointsToScheme (𝟙 _) ≫ tupleMap fun i => q.hom ≫ z i) ≫ tuplesDiagonal X σ := by
    rw [← hge]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ tupleMap z)
      (deRhamMap_comp_pointsToScheme q.hom (hr σ))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (deRhamMap_tupleMap (hz σ))).trans (Category.assoc _ _ _).symm)))
  have hr₁ (σ τ) : deRhamMap (r σ) ≫ deRhamMap (r τ) = deRhamMap (r (σ * τ)) :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (hr' σ τ))
  have hr₂ (σ) : deRhamMap (r σ) ≫ deRhamMap φ = deRhamMap φ :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap (hrφ σ))
  obtain ⟨K, hK, μ, hμ⟩ := exists_isUniversalInvariant_coefficientOver (n := n) i h₀ hP σ hψ he hψ₀
    w hw T hvp hvt N hN hε hε' hφ hr' hrφ hg hG hG' hvG hν hr₁ hr₂
  exact exists_isUniversalInvariant_restrict T ha hz hp hq hr hr₁ hr₂ hge hg hμ
    (nonempty_moduleCrystal_iso_hoTensor hK hl)

end MainEquivalence

end
