import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChangedChains
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ClassColour

/-!
# Values at roots of changed bundles

Let a crystal on pairs of a lattice and a point of a chart be given at each chain as the kernel of a
colour, multiplied with a half-twisted crystal at the first bundle.  If a loop changes the bundle of
the chart over a polynomial ring, and comes from the ring of coefficients with its point, then at
every square root over the changed bundle the crystal is the value of the half-twisted crystal,
multiplied with one that comes from the ring of coefficients.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_value_of_isIso`: products of values at isomorphic points.
* `SatakeTheory.MainEquivalence.exists_value_of_isChangedBy`: values at roots of changed bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory
open LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap pointSpec)
open SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow
open SatakeTheory.OneLabel
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

section Values

variable {k : Type u} [Field k] [CharZero k]

/-- Colours of inverse images along maps of schemes. -/
theorem nonempty_schemeInverse_toSheafColours_iso {S S' : Over (Spec (CommRingCat.of k))}
    (f : S ⟶ S') : Nonempty (schemeInverse f ⋙ toSheafColours ((Prestack.schemeDeRham k).obj S) ≅
      toSheafColours ((Prestack.schemeDeRham k).obj S') ⋙
        colourPullback ((Prestack.schemeDeRham k).map f)) :=
  ⟨(Operators.underlyingToColoursIso (LanglandsSpectral.isSymmetricMonoidalFunctor_pullback
    ((Prestack.schemeDeRham k).map f))).symm⟩

/-- **Products of crystals** are seen on isomorphic schemes. -/
theorem nonempty_product_iso_of_isIso {S S' : Over (Spec (CommRingCat.of k))} (e : S' ⟶ S)
    [IsIso e] {M₁ M₂ M₃ : SchemeCrystals S} {N₁ N₂ N₃ : SchemeCrystals S'}
    (i₁ : N₁ ≅ (schemeInverse e).obj M₁) (i₂ : N₂ ≅ (schemeInverse e).obj M₂)
    (i₃ : N₃ ≅ (schemeInverse e).obj M₃)
    (i : (toSheafColours _).obj N₁ ≅ (toSheafColours _).obj N₂ ⊗ (toSheafColours _).obj N₃) :
    Nonempty ((toSheafColours _).obj M₁ ≅
      (toSheafColours _).obj M₂ ⊗ (toSheafColours _).obj M₃) := by
  obtain ⟨j⟩ := nonempty_schemeInverse_toSheafColours_iso e
  let q := colourPullback ((Prestack.schemeDeRham k).map e)
  have : q.IsEquivalence :=
    Tori.isEquivalence_colourPullback (Prestack.isPointwiseEquivalence_of_isIso _)
  let t {N : SchemeCrystals S'} {M : SchemeCrystals S} (h : N ≅ (schemeInverse e).obj M) :
    (toSheafColours _).obj N ≅ q.obj ((toSheafColours _).obj M) :=
      (toSheafColours _).mapIso h ≪≫ j.app M
  exact ⟨q.preimageIso ((t i₁).symm ≪≫ i ≪≫ (t i₂ ⊗ᵢ t i₃) ≪≫ Functor.Monoidal.μIso q _ _)⟩

/-- **Products of crystals at isomorphic points**, with a crystal that comes from a base. -/
theorem nonempty_value_of_isIso {R B C : CommAlgCat.{u} k} (e : B ⟶ C) [IsIso e]
    {Z : Over (Spec (CommRingCat.of k))} {E : SchemeCrystals Z} {b : testScheme B ⟶ Z}
    {b' : testScheme C ⟶ Z} (hb : testHom e ≫ b = b') {f : R ⟶ B}
    {N : SchemeCrystals (testScheme R)} {M : SchemeCrystals (testScheme B)}
    {N₂ N₃ : SchemeCrystals (testScheme C)} (i₂ : N₂ ≅ (schemeInverse (testHom (f ≫ e))).obj N)
    (i₃ : N₃ ≅ (schemeInverse (testHom e)).obj M)
    (i : (toSheafColours _).obj ((schemeInverse b').obj E) ≅
      (toSheafColours _).obj N₂ ⊗ (toSheafColours _).obj N₃) :
    Nonempty ((toSheafColours _).obj ((schemeInverse b).obj E) ≅
      (colourPullback ((Prestack.schemeDeRham k).map (testHom f))).obj ((toSheafColours _).obj N) ⊗
        (toSheafColours _).obj M) := by
  subst hb
  have : IsIso (testHom e) := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map e.op))
  have i₂' : N₂ ≅ (schemeInverse (testHom e)).obj ((schemeInverse (testHom f)).obj N) :=
    i₂ ≪≫ eqToIso ((congrArg (fun q => (schemeInverse q).obj N)
      (PuncturedDiscData.testHom_comp f e)).trans (Functor.congr_obj (schemeInverse_comp _ _) N))
  obtain ⟨j⟩ := nonempty_product_iso_of_isIso (testHom e)
    (eqToIso (Functor.congr_obj (schemeInverse_comp (testHom e) b) E)) i₂' i₃ i
  obtain ⟨t⟩ := nonempty_schemeInverse_toSheafColours_iso (testHom f)
  exact ⟨j ≪≫ whiskerRightIso (t.app N) _⟩

end Values

/-- Lattices of loops over a larger algebra. -/
theorem testHom_comp_lift {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ρ : MatrixRealisation k H} {N : ℕ} {Z : Over (Spec (CommRingCat.of k))}
    {R B C : CommAlgCat.{u} k} (f : R ⟶ B) (r : B ⟶ C) {g : LoopGroup k H R}
    (hg : OneLabel.HasLevel ρ N g)
    (hg' : OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map (f ≫ r) g : LoopGroup k H C))
    {p : testScheme B ⟶ Z} {q : testScheme C ⟶ Z} (hq : testHom r ≫ p = q) :
    testHom r ≫ lift (testHom f ≫ loopPointOver hg) p = lift (loopPointOver hg') q := by
  have h : testHom (f ≫ r) ≫ loopPointOver hg = loopPointOver hg' :=
    Over.OverMorphism.ext (map_windowPoint hg (f ≫ r).hom)
  rw [← hq, ← h, PuncturedDiscData.testHom_comp, Category.assoc]
  exact comp_lift _ _ _

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v : (rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).obj}
  {a : Fin (besideColour.{u + 1} s).points.index.card}
  (ha : actingInputs (mapOperation (colourAction.{u + 1} 0 e)) = {a})
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode (colourAction.{u + 1} 0 e) a) ((forgetCurveRoots L _).obj v) i = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (J : HoCrystals (colourFibre hG s)) {R : CommAlgCat.{u} k}
  [Algebra.Smooth k R] {τ : Type u} [Finite τ]

include hy

/-- **The kernel at a chain under a bundle** over an affine space. -/
theorem exists_kernel_of_isIso {c : (actionFibre L e).obj}
    (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
      ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
    {B : CommAlgCat.{u} k} (i : CommAlgCat.of k (MvPolynomial τ R) ≅ B) {f : R ⟶ B}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (MvPolynomial τ R)) ≫ i.hom = f)
    (r : B ⟶ (actionFibre L e).p.obj c) [IsIso r]
    {ψ : (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ B} {y : testScheme R ⟶ X}
    (hψ : testHom ψ ≫ x = testHom f ≫ y)
    (h₁ : CommAlgCat.ofHom (lastModification ha (lastPoint c n)).map = ψ ≫ r)
    {g : LoopGroup k H R} (h₂ : (lastClass ha hy σ hV ht hx).cls (lastPoint c n) =
      loopTorsorClass k H _ ((loopGroupPresheaf k H).map (f ≫ r) g)) :
    ∃ N : SchemeCrystals (testScheme R), Nonempty ((chartRestriction c).obj
      ((hoPull (deRhamMap (chainColour hG e))).obj J) ≅
        (schemeInverse (testHom (f ≫ r))).obj N) := by
  refine exists_kernel_of_mvPolynomial hG ha n hy σ hV ht hx J (i ≪≫ asIso r) ?_ (y := y) ?_
    (g := g) h₂
  · rw [← hf]
    exact (Category.assoc _ _ _).symm
  · refine (actingPoint_eq_chainPoint ha n hy).trans ?_
    refine (congrArg (fun j => testHom j ≫ x) h₁).trans
      ((congrArg (· ≫ x) (PuncturedDiscData.testHom_comp ψ r)).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (testHom r ≫ ·) hψ)).trans ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ y) (PuncturedDiscData.testHom_comp f r).symm))

/-- **Values at roots of changed bundles** of a crystal whose values at chains are products. -/
theorem exists_value_of_isChangedBy {ρ : MatrixRealisation k H} {N : ℕ}
    {E : SchemeCrystals (ρ.latticeAmbient N k ⊗ testScheme
      ((rootedCurveFibre L (identityOperation (moduleObject.{u + 1} s))).p.obj v))}
    {F : HoCrystals (squareRootGerbe L)}
    (hE : ∀ (c : (actionFibre L e).obj)
      (n : v ⟶ (lastChain L (colourAction.{u + 1} 0 e)).obj
        ((toRootedTarget (toEnd (colourAction.{u + 1} 0 e))).obj c))
      {g : LoopGroup k H ((actionFibre L e).p.obj c)} (hg : OneLabel.HasLevel ρ N g),
      (lastClass ha hy σ hV ht hx).cls (lastPoint c n) = loopTorsorClass k H _ g →
        let s := toSheafColours (LanglandsStatement.schemeDeRham (pointSpec c))
        let q := schemeInverse (lift (loopPointOver hg) (chainParam ha (lastPoint c n)))
        let q' := chartRestriction (X := squareRootGerbe L)
          ((rootFunctor L (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e)))).obj c)
        Nonempty (s.obj (q.obj E) ≅
          s.obj ((chartRestriction c).obj ((hoPull (deRhamMap (chainColour hG e))).obj J)) ⊗
            s.obj (q'.obj F)))
    (w : SquareRootPoint L) (i : CommAlgCat.of k (MvPolynomial τ R) ≅ w.point.algebra)
    {f : R ⟶ w.point.algebra}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (MvPolynomial τ R)) ≫ i.hom = f)
    (ψ : (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ w.point.algebra)
    {y : testScheme R ⟶ X} (hψ : testHom ψ ≫ x = testHom f ≫ y) {g : LoopGroup k H R}
    (hg : OneLabel.HasLevel ρ N g)
    (hc : IsChangedBy hV ht hx σ ψ ((loopGroupPresheaf k H).map f g)) :
    ∃ K : sheafColours ((Prestack.schemeDeRham k).obj (testScheme R)), Nonempty
      ((toSheafColours _).obj ((schemeInverse
          (lift (testHom f ≫ loopPointOver hg) (testHom ψ))).obj E) ≅
        (colourPullback ((Prestack.schemeDeRham k).map (testHom f))).obj K ⊗
          (toSheafColours _).obj ((chartRestriction (X := squareRootGerbe L) w).obj F)) := by
  have hR : _root_.IsReduced w.point.algebra := by
    have := Algebra.Smooth.isReduced_of_field k (S := R)
    exact isReduced_of_injective i.inv.hom (ConcreteCategory.bijective_of_isIso i.inv).1
  obtain ⟨c, n, m, hm, h₁, h₂⟩ := exists_chain_of_isChangedBy ha hy σ hV ht hx hR hc
  let r : w.point.algebra ⟶ (actionFibre L e).p.obj c := (squareRootGerbe L).p.map m
  have : IsIso r := inferInstanceAs (IsIso ((squareRootGerbe L).p.map m))
  have hg' : OneLabel.HasLevel ρ N ((loopGroupPresheaf k H).map (f ≫ r) g : LoopGroup k H _) :=
    OneLabel.HasLevel.map hg (f ≫ r).hom
  have h₃ : (lastClass ha hy σ hV ht hx).cls (lastPoint c n) =
      loopTorsorClass k H _ ((loopGroupPresheaf k H).map (f ≫ r) g) := by
    have h₀ : (loopGroupPresheaf k H).map (f ≫ r) g =
        (loopGroupPresheaf k H).map r ((loopGroupPresheaf k H).map f g) :=
      Functor.map_comp_apply (loopGroupPresheaf k H) _ _ _
    rw [h₀]
    exact h₂
  obtain ⟨N₁, ⟨i₂⟩⟩ := exists_kernel_of_isIso hG ha hy σ hV ht hx J n i hf r hψ h₁ h₃
  obtain ⟨i₁⟩ := hE c n hg' h₃
  obtain ⟨i₃⟩ := nonempty_chartRestriction_map_iso m
  refine ⟨_, nonempty_value_of_isIso r (testHom_comp_lift f r hg hg' ?_) i₂ (i₃.symm.app F) i₁⟩
  exact (PuncturedDiscData.testHom_comp ψ r).symm.trans (congrArg testHom h₁.symm)

end SatakeTheory.MainEquivalence

end
