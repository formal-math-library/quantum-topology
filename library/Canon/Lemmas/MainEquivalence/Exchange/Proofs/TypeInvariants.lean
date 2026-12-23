import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExteriorInvariants

/-!
# Universal invariant arrows to coefficients of families of bundles of a type

Let `y` be a half-twisted crystal that is seen on an atlas of the bundles of a type, such as the
vacuum object, and let `N` be its exterior product with a symmetric sheaf `T` on tuples of points.
A family of types has the base change of this atlas.  If the restriction of `N` to a finite cover of
the base of the family has a universal invariant arrow to a sheaf `Φ` on bundles over the base, then
the restriction of `T` has one to the coefficient of `Φ` on the base change.

## Main results

* `MainEquivalence.nonempty_isColimit_rootOfType`: roots on a base change.
* `MainEquivalence.exists_isUniversalInvariant_coefficientOver`: the arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial AlgebraicGeometry LanglandsSpectral
open ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open DerivedGeometry (ClassicalPrestack Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap fiberProduct fiberProductFst
  fiberProductSnd)

namespace MainEquivalence

open SatakeTheory SatakeTheory.MainEquivalence LanglandsTheory.BunPicard

section Colimits

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] {π : P ⟶ M}
  [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {j : P ⟶ hopfGroup k H} [IsMonHom j]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- **The algebra of the base change of an atlas** is the coproduct of the algebra of the atlas and
the functions on the base. -/
theorem nonempty_isColimit_rootOfType {V₀ V : BunPoint X M} (h₀ : Limits.IsInitial V₀.algebra)
    {f : V₀ ⟶ V} {b : BundlesOfType X π V₀} {b' : BundlesOfType X π V}
    {β : b ⟶ (StructuredArrow.map f).obj b'}
    (hP : IsPushout b.hom.map f.map β.right.map b'.hom.map) :
    Nonempty (Limits.IsColimit (Limits.BinaryCofan.mk ((squareRootGerbe L).p.map (R.map β.right))
      (rootMapOfType i (𝟙 V.algebra) b'))) := by
  let a (E : BunPoint X P) : E.algebra ≅ (squareRootGerbe L).p.obj (R.obj E) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.app E).symm
  have h : β.right.map ≫ (a b'.right).hom =
      (a b.right).hom ≫ (squareRootGerbe L).p.map (R.map β.right) :=
    congrArg BunPoint.Hom.map (i.inv.naturality β.right)
  have h' := hP.of_iso (f' := b.hom.map ≫ (a b.right).hom) (g' := f.map)
    (inl' := (squareRootGerbe L).p.map (R.map β.right)) (inr' := rootMapOfType i (𝟙 V.algebra) b')
    (.refl _) (a b.right) (.refl _) (a b'.right) (Category.id_comp _).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm) h rfl
  exact ⟨isCoproductOfIsInitialIsPushout _ _ _ _ h₀ h'.isColimit⟩

end Colimits

section Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [GrpObj P] [GrpObj M]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] {π : P ⟶ M}
  [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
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
  {A : CommAlgCat.{u} k}
  {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase V.algebra).toBasedCategory}
  (hφ : (affineMap φ).hom.toRingHom.Finite)
  {a : Equiv.Perm ι → ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
  (ha : ∀ σ τ, (a σ).comp (a τ) = a (σ * τ)) (haφ : ∀ σ, (a σ).comp φ = φ)
  {g : (affineBase A).deRham ⟶ tuplesDeRham X ι}
  (hg : ∀ σ, deRhamMap (a σ) ≫ g = g ≫ tuplesDiagonal X σ)
  {G : (fiberProduct φ (rootBase L V.algebra)).deRham ⟶
    ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
  (hG : G ≫ Tori.bundlePart X (squareRootGerbe L) ι =
    deRhamMap (fiberProductSnd φ (rootBase L V.algebra)) ≫ deRhamMap (rootOver L))
  (hG' : G ≫ Tori.tuplePart (squareRootGerbe L) ι =
    deRhamMap (fiberProductFst φ (rootBase L V.algebra)) ≫ g)
  (hvG : ∀ σ, deRhamMap (moveFirst (rootBase L V.algebra) (haφ σ)) ≫ G = G ≫ v σ)

include hw hN hε hε' hφ hG hG' he h₀ hP σ hψ hψ₀ in
/-- **Universal invariant arrows to coefficients of families**: `b'` is the base change of the atlas
`b`, and `ψ` is a function on bundles of the type. -/
theorem exists_isUniversalInvariant_coefficientOver
    {Φ : sheafColours (squareRootGerbe (lineOver L V.algebra)).deRham}
    {ν : (N.pullback (deRhamMap_moveFirst_comp ha haφ (rootBase L V.algebra)) G hvG).obj ⟶
      (colourPullback (deRhamMap (fiberProductSnd φ (rootBase L V.algebra)))).obj Φ}
    (hν : IsUniversalInvariant (fun _ : Unit =>
      (N.pullback (deRhamMap_moveFirst_comp ha haφ (rootBase L V.algebra)) G hvG).toBase
        fun σ => deRhamMap_moveFirst_snd (rootBase L V.algebra) (haφ σ)) fun _ => ν)
    (ha' : ∀ σ τ, deRhamMap (a σ) ≫ deRhamMap (a τ) = deRhamMap (a (σ * τ)))
    (haφ' : ∀ σ, deRhamMap (a σ) ≫ deRhamMap φ = deRhamMap φ) :
    ∃ K : sheafColours (affineBase V.algebra).deRham,
      Nonempty ((colourComplex (basePoint V.algebra)).obj K ≅ ((coefficientOver i (𝟙 _)
        (fun E => ψ ((StructuredArrow.map f).obj E)) b').obj Φ)⟦n⟧) ∧
      ∃ μ : (ActedSheaf.pullback T ha' g hg).obj ⟶ (colourPullback (deRhamMap φ)).obj K,
        IsUniversalInvariant (fun _ : Unit => (ActedSheaf.pullback T ha' g hg).toBase haφ')
          fun _ => μ := by
  have hS : Algebra.Smooth k ((squareRootGerbe (lineOver L V.algebra)).p.obj
    (rootOfType i (𝟙 _) b')) := ‹Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b'.right))›
  obtain ⟨K, hK, μ, hμ⟩ := exists_isUniversalInvariant_coefficient (L := L) (c₀ := R.obj b.right)
    (n := n) (ψ₀ := ψ₀) w hw (σ ≪≫ (bunStack X (hopfGroup k H)).p.mapIso (i.app b.right).symm) he T
    hvp hvt N hN hε hε' hφ ha haφ hg hG hG' hvG (c := rootOfType i (𝟙 _) b') (R.map β.right)
    (nonempty_isColimit_rootOfType i h₀ hP) hν ha' haφ'
  refine ⟨K, ?_, μ, hμ⟩
  have h₁ : (i.inv.app b.right).map ≫ (squareRootGerbe L).p.map (R.map β.right) =
      β.right.map ≫ (i.inv.app b'.right).map :=
    congrArg BunPoint.Hom.map (i.inv.naturality β.right).symm
  have h₂ : (squareRootGerbe L).p.map (R.map β.right) ψ₀ =
      (i.inv.app b'.right).map (ψ ((StructuredArrow.map f).obj b')) := by
    rw [← hψ₀]
    exact (ConcreteCategory.congr_hom h₁ _).trans (congrArg (i.inv.app b'.right).map (hψ β))
  have h₃ : colourCoefficient (rootOfType i (𝟙 V.algebra) b')
      (fromBase (rootBase L V.algebra) (rootOfType i (𝟙 V.algebra) b'))
        ((squareRootGerbe L).p.map (R.map β.right) ψ₀) =
      coefficientOver i (𝟙 _) (fun E => ψ ((StructuredArrow.map f).obj E)) b' :=
    congrArg₂ (colourCoefficient (rootOfType i (𝟙 V.algebra) b')) (fromBase_rootPoint _ _) h₂
  exact h₃ ▸ hK

end Joint

end MainEquivalence

end
