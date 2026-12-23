import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ZerosInvariants
import Canon.Lemmas.MainEquivalence.Punctured.FreePushouts
import Canon.Lemmas.MainEquivalence.Push.CommonPush
import Canon.MainEquivalence.ConstantType

/-!
# Universal invariant arrows for families with a push of constant type

Let the push of a bundle `V` for the torus along a section of a line be a constant bundle.  The
atlas of the bundles for the Borel subgroup with this constant type has a base change to the family
of `V`.  The universal invariant arrows over the ordered zeros of the section are arrows to
coefficients at this atlas.

## Main results

* `SatakeTheory.MainEquivalence.exists_atlas_over`: the atlas.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_constantType`: the arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial AlgebraicGeometry Opposite LanglandsSpectral
open ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor _root_.MainEquivalence
open HopfAlgebra DerivedGeometry.ClassicalPrestack
open DerivedGeometry (Prestack differentialOperators)
open DerivedGeometry.Prestack (schemeDeRham SheafClasses)
open SatakeTheory.CoarseFunctor.Joint (moduleCrystal)
open BunUnipotent (IsFreeExtension)
open LanglandsTheory.BunPicard (inducedFunctor)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {L : StackLine (bunStack X (hopfGroup k H))}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {F₀ : SchemeTorsor P.torusGroup X}
  {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)

omit [CharZero k] [IsSmoothProjectiveCurve X.hom] in
include i in
/-- **The atlas over a family** whose type is a base change of a constant one. -/
theorem exists_atlas_over {b₀ : BundlesOfType X (groupMap r) (constantType F₀)}
    (hb₀ : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F₀)) b₀)
    {n : ℕ} {x₀ : Fin n → b₀.right.algebra} (hx₀ : IsFreeExtension b₀.hom.map x₀)
    {V : BunPoint X P.torusGroup} [Algebra.Smooth k V.algebra] (f : constantType F₀ ⟶ V) :
    ∃ (z : BundlesOfType X (groupMap r) V) (β : b₀ ⟶ (StructuredArrow.map f).obj z)
      (x : Fin n → z.right.algebra)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj z.right))),
      IsPushout b₀.hom.map f.map β.right.map z.hom.map ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) z ∧ IsFreeExtension z.hom.map x := by
  obtain ⟨z, β, hP, hu⟩ := b₀.exists_baseChange f
  have hx := hx₀.of_isPushout hP.flip
  have hz : Algebra.Smooth k z.right.algebra := hx.smooth_of_smooth
  let e : z.right.algebra ≅ (squareRootGerbe L).p.obj (rt.obj z.right) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.app z.right).symm
  exact ⟨z, β, _, .of_equiv (CommAlgCat.algEquivOfIso e), hP, hb₀.of_baseChange f hu, hx⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {v : (bunUnipotentStack P X F₀).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {E : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (hE : IsExponentialCrystal E)
  {δ : ℤ}
  -- the vacuum object `A` on an atlas
  {b₀ : BundlesOfType X (groupMap r) (constantType F₀)}
  {n : ℕ} {x₀ : Fin n → b₀.right.algebra} (hx₀ : IsFreeExtension b₀.hom.map x₀)
  {A : HoHalfTwisted L}
  {E₀ : sheafColours (affineBase ((squareRootGerbe L).p.obj (rt.obj b₀.right))).deRham}
  [ExactPairing (shiftedExponential E ((i.inv.app b₀.right).map (lineValue v
    ((constantTypeFunctor hinj hr F₀).obj b₀))) δ) E₀]
  (w : E₀ ⟶ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L) (rt.obj b₀.right)))).obj
    ((toSheafColours _).obj ((ofHalfTwisted L).obj A)))
  (hw : ∀ N : HoHalfTwisted L, Function.Bijective
    fun φ : (toSheafColours _).obj ((ofHalfTwisted L).obj A) ⟶
        (toSheafColours _).obj ((ofHalfTwisted L).obj N) =>
      w ≫ (colourPullback (deRhamMap
        (pointsTo (Z := squareRootGerbe L) (rt.obj b₀.right)))).map φ)
  -- the value of a colour
  {ι : Type u} [Fintype ι] (M : TupleSheaf X ι)
  {s : Equiv.Perm ι → (((squareRootGerbe L).prod (pointsStack X ι)).deRham ⟶
    ((squareRootGerbe L).prod (pointsStack X ι)).deRham)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  (hsp : ∀ σ, s σ ≫ Tori.bundlePart X (squareRootGerbe L) ι =
    Tori.bundlePart X (squareRootGerbe L) ι)
  (hst : ∀ σ, s σ ≫ Tori.tuplePart (squareRootGerbe L) ι =
    Tori.tuplePart (squareRootGerbe L) ι ≫ tuplesDiagonal X σ)
  (N : ActedSheaf hs) {N' : HoHalfTwistedProd L (pointsStack X ι)}
  (hN : (toSheafColours _).obj ((ofHalfTwistedProd L _).obj N') ≅ N.obj)
  {ε : ((ActedSheaf.ofBase hsp ((toSheafColours _).obj ((ofHalfTwisted L).obj A))).tensor
    (ActedSheaf.pullback M hs (Tori.tuplePart (squareRootGerbe L) ι) hst)).obj ⟶ N.obj}
  (hε : ∀ A' : sheafColours (tuplesDeRham X ι), Function.Bijective fun φ : A' ⟶ M.obj =>
    (colourPullback (Tori.bundlePart X (squareRootGerbe L) ι)).obj
        ((toSheafColours _).obj ((ofHalfTwisted L).obj A)) ◁
      (colourPullback (Tori.tuplePart (squareRootGerbe L) ι)).map φ ≫ ε)
  (hε' : ∀ σ, (((ActedSheaf.ofBase hsp ((toSheafColours _).obj ((ofHalfTwisted L).obj A))).tensor
      (ActedSheaf.pullback M hs (Tori.tuplePart (squareRootGerbe L) ι) hst)).move σ).hom ≫
    (colourPullback (s σ)).map ε = ε ≫ (N.move σ).hom)
  -- the family and the atlas over it
  {c : Contraction P.torusGroup} {V : BunPoint X P.torusGroup} [Algebra.Smooth k V.algebra]
  {t : TypePush c V (constantType F₀)} {z₀ : BundlesOfType X (groupMap r) t.target}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj z₀.right))]
  {β : b₀ ⟶ (StructuredArrow.map t.toTarget).obj z₀}
  (hP : IsPushout b₀.hom.map t.toTarget.map β.right.map z₀.hom.map)
  -- the ordered zeros
  {T : Over (Spec (CommRingCat.of k))} {p : T ⟶ (algSpec (.of k)).obj (op V.algebra)}
  {y : ι → (T ⟶ X)} {a : Equiv.Perm ι → (T ⟶ T)} (h : t.sec.IsOrderedZeros p y a)
  {B : CommAlgCat.{u} k} {q : (algSpec (.of k)).obj (op B) ≅ T}
  {φ : (affineBase B).toBasedCategory ⥤ᵇ (affineBase V.algebra).toBasedCategory}
  (hφ : (affineMap φ).hom.toRingHom.Finite)
  (hq : q.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op)
  {b : Equiv.Perm ι → ((affineBase B).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory)}
  (hb : ∀ σ, q.hom ≫ a σ = (algSpec (.of k)).map (affineMap (b σ)).op ≫ q.hom)
  (hb' : ∀ σ τ, (b σ).comp (b τ) = b (σ * τ)) (hbφ : ∀ σ, (b σ).comp φ = φ)
  -- the value over them
  {G : (fiberProduct φ (rootBase L V.algebra)).deRham ⟶
    ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
  (hG : G ≫ Tori.bundlePart X (squareRootGerbe L) ι =
    deRhamMap (fiberProductSnd φ (rootBase L V.algebra)) ≫ deRhamMap (rootOver L))
  (hG' : G ≫ Tori.tuplePart (squareRootGerbe L) ι =
    deRhamMap (fiberProductFst φ (rootBase L V.algebra)) ≫ pointsToScheme (𝟙 _) ≫
      _root_.MainEquivalence.tupleMap fun i => q.hom ≫ y i)
  (hsG : ∀ σ, deRhamMap (moveFirst (rootBase L V.algebra) (hbφ σ)) ≫ G = G ≫ s σ)

include hE hx₀ hw hN hε hε' hP h hφ hq hb hG hG' in
/-- **Universal invariant arrows** over the ordered zeros of a section for which the push of a
bundle is constant. -/
theorem exists_isUniversalInvariant_constantType
    {Y : sheafColours (squareRootGerbe (lineOver L V.algebra)).deRham}
    {μ : (N.pullback (deRhamMap_moveFirst_comp hb' hbφ (rootBase L V.algebra)) G hsG).obj ⟶
      (colourPullback (deRhamMap (fiberProductSnd φ (rootBase L V.algebra)))).obj Y}
    (hμ : IsUniversalInvariant (fun _ : Unit =>
      (N.pullback (deRhamMap_moveFirst_comp hb' hbφ (rootBase L V.algebra)) G hsG).toBase
        fun σ => deRhamMap_moveFirst_snd (rootBase L V.algebra) (hbφ σ)) fun _ => μ)
    {l : SheafClasses ((schemeDeRham k).obj ((algSpec (.of k)).obj (op V.algebra)))}
    {C : DerivedCategory (ModuleCat.{u} (differentialOperators k V.algebra))} {m : ℤ}
    (hl : Nonempty ((moduleCrystal k V.algebra).obj ((coefficientOver i (𝟙 _)
        (fun E => lineValue v ((constantTypeFunctor hinj hr F₀).obj
          ((StructuredArrow.map t.toTarget).obj E))) z₀).obj Y) ≅
      (hoTensor l).obj ((moduleCrystal k V.algebra).obj (C⟦m⟧)))) :
    ∃ e : (M.restrict h.comp_mul h.comp_zero).obj ⟶
        (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj
          ((hoTensor l).obj ((moduleCrystal k V.algebra).obj (C⟦m + δ⟧))),
      IsUniversalInvariant
        (fun _ : Unit => quotientArrows h.comp_proj (M.restrict h.comp_mul h.comp_zero))
          fun _ => e := by
  obtain ⟨σ, -⟩ := hx₀.exists_iso_mvPolynomial (A := (constantType F₀).algebra)
  let ψ : (squareRootGerbe L).p.obj (rt.obj b₀.right) :=
    (i.inv.app b₀.right).map (lineValue v ((constantTypeFunctor hinj hr F₀).obj b₀))
  let _ : ExactPairing (shiftedExponential E ψ δ) E₀ := ‹_›
  exact exists_isUniversalInvariant_hoTensor (n := δ) (ψ₀ := ψ) i CommAlgCat.isInitialSelf hP σ
    (fun m => map_lineValue v ((constantTypeFunctor hinj hr F₀).map m)) hE rfl w hw M hsp hst N hN
    hε hε' h.comp_mul h.comp_zero h.comp_proj hφ hq hb hb' hbφ hG hG' hsG hμ hl

end SatakeTheory.MainEquivalence

end
