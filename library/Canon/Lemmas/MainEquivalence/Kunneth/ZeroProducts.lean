import Canon.Lemmas.MainEquivalence.Isogeny.FactorTransfers
import Canon.Lemmas.MainEquivalence.Kunneth.InducedProducts
import Canon.Lemmas.MainEquivalence.Kunneth.RootedHoms

/-!
# Products of chains with roots with a trivial bundle

Let a family of bundles over affine space be trivial at the point zero.  Then the products of chains
of modifications with its member there are the induced chains, with the same roots.

## Main definitions

* `MainEquivalence.homOverInduced`: the maps of products with a bundle that has sections to induced
  bundles.
* `MainEquivalence.zeroProducts`: the maps of chains with roots at the point zero.

## Main results

* `MainEquivalence.isRunPushed_homOverInduced`: the maps respect the relative determinants.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsStatement
open scoped MonObj

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {φ : H →ₐc[k] H₁}
  (h₁ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₁ : H₁ →ₐ[k] H) = 𝟙 (hopfGroup k H₁))
  (h₂ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H) =
    (1 : hopfGroup k H₁ ⟶ hopfGroup k H₂))
  [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {A B : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R ⟶ B.algebra}

/-- The lifts of the nodes given by a section on the curve. -/
@[simps] def NodeLifts.ofSection {R₀ : CommAlgCat.{u} k} {r : R ⟶ R₀}
    {s : X ⊗ testScheme R₀ ⟶ P.tot} (hs : s ≫ P.proj = X ◁ testHom r) (c : R₀ ⟶ A.algebra)
    (h : r ≫ c = a) : NodeLifts P A a where
  lift n := nodePoint A c n ≫ s
  lift_proj n := by
    rw [Category.assoc, hs]
    exact comp_eq_discPoint (isDiscToCurve_discPoint (n.disc A.points) c) h
  restrict h := by rw [← Category.assoc, functionsTestHom_nodePoint]

variable [Algebra.FiniteType k H] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  (T : ChainBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) A a)
  (σ : NodeLifts P A a) (p : LieProduct φ₁ φ₂) (ρ : LieRetraction φ) (hρ : ρ.map = lieMap φ₁)

include hρ in
/-- The two projections of adjoint sections agree. -/
theorem sectionsRetraction_inducedProducts :
    InducedBundles.sectionsRetraction ρ (inducedProducts h₁ h₂ T σ) = T.sectionsRetraction p := by
  have h : (InducedBundles.sectionsRetraction ρ (inducedProducts h₁ h₂ T σ)).map =
      (T.sectionsRetraction p).map := by
    rw [T.map_sectionsRetraction]
    funext L n
    refine LinearMap.ext fun s => ?_
    exact (sectionsAlong_eq_retractSections (D := A.discOn L) ρ hρ
      ((inducedProducts h₁ h₂ T σ).along (n.around L)) (T.pairs (n.around L)).alongLeft
      (factorAlong_left h₁ h₂ (T.pairs (n.around L)) (σ.lift_proj _)) s).symm
  revert h
  generalize InducedBundles.sectionsRetraction ρ (inducedProducts h₁ h₂ T σ) = r
  generalize T.sectionsRetraction p = r'
  obtain ⟨⟩ := r
  obtain ⟨⟩ := r'
  rintro ⟨⟩
  rfl

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H₁)]
  (hH₁ : IsReductive k H₁) (hH : IsReductive k H)

/-- The maps from products to induced bundles. -/
@[reducible] def homOverInduced (I : InducedBundles φ B) (f : ChainPoint.Hom A B) :
    NodeBundles.HomOver T.nodeBundles I.nodeBundles f :=
  (inducedProducts h₁ h₂ T σ).homOver I f

include hρ in
/-- They respect the relative determinants. -/
theorem isRunPushed_homOverInduced (I : InducedBundles φ B) (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D')
    {ω : A.RunDet D} {ω' : B.RunDet D'} (hω : ChainPoint.IsRunPushed f h ω ω') :
    ChainPoint.IsRunPushed (homOverInduced h₁ h₂ T σ I f).hom h
      ((p.detExtension hH₁ hH P).runDet T D ω) ((ρ.detTransfer hH₁ hH).runDet I D' ω') := by
  have key := ((T.sectionsRetraction p).isRunPushed_runDet_iff
    (InducedBundles.sectionsRetraction ρ I) hH₁ hH (homOverInduced h₁ h₂ T σ I f) (fun h s => by
      rw [← sectionsRetraction_inducedProducts h₁ h₂ T σ p ρ hρ]
      exact InducedBundles.pushSections_sectionsRetraction ρ (inducedProducts h₁ h₂ T σ) I f h s)
        h).2 hω
  delta LieRetraction.detTransfer LieProduct.detExtension LieRetraction.runDet LieProduct.runDet
  with_reducible_and_instances exact key

omit [Algebra.FiniteType k H] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H₁)] in
/-- They are natural. -/
theorem map_comp_homOverInduced (S : ChainBundles (productTransfer
      (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) B b)
    (τ : NodeLifts P B b) (I : InducedBundles φ A) (J : InducedBundles φ B) (f : ChainPoint.Hom A B)
    (hf : a ≫ f.map = b)
    (h : ∀ n, functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) ≫
      σ.lift (n.lift f.operation) = τ.lift n) :
    (T.map S f hf).comp (homOverInduced h₁ h₂ S τ J (ChainPoint.Hom.id B)).hom =
      (homOverInduced h₁ h₂ T σ I (ChainPoint.Hom.id A)).hom.comp (I.map J f) := by
  rw [← map_inducedProducts h₁ h₂ T S σ τ f hf h]
  exact ((InducedBundles.map_comp _ _ J f (ChainPoint.Hom.id B)).symm.trans
    (congrArg _ (f.comp_id.trans f.id_comp.symm))).trans
      (InducedBundles.map_comp _ I J (ChainPoint.Hom.id A) f)

section Coordinates

variable {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  {s : X ⊗ testScheme (CommAlgCat.of k k) ⟶ P.tot}
  (hs : s ≫ P.proj = X ◁ testHom (affinePoint e (0 : Fin n → CommAlgCat.of k k)))

/-- The lifts of the nodes at the point zero. -/
def zeroLifts (A : ChainPoint.{u, u + 1} X (hopfGroup k H₁)) :
    NodeLifts P A (affinePoint e (0 : Fin n → A.algebra)) :=
  .ofSection hs (CommAlgCat.ofHom (Algebra.ofId k A.algebra)) (by
    rw [affinePoint_comp]
    exact congrArg (affinePoint e) (funext fun _ => map_zero _))

/-- The products at the point zero. -/
abbrev zeroBundles (A : ChainPoint.{u, u + 1} X (hopfGroup k H₁)) :
    ChainBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
      (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) A (affinePoint e (0 : Fin n → A.algebra)) :=
  chainBundles _ A (affinePoint e 0)

/-- The map of the products at the point zero to the induced chain. -/
@[reducible] def zeroProduct (A : RootedChainPoint.{u, u + 1} k H₁ X) :
    RootedChainPoint.Hom (rootedBundles (p.detExtension hH₁ hH P) (zeroBundles e A.chain))
      (rootedChain (ρ.detTransfer hH₁ hH) (induced φ A.chain)) :=
  rootedHomInduced (p.detExtension hH₁ hH P) (ρ.detTransfer hH₁ hH)
    (RootedChainPoint.Hom.id A) (homOverInduced h₁ h₂ (zeroBundles e A.chain)
      (zeroLifts e hs A.chain) (induced φ A.chain) (ChainPoint.Hom.id A.chain))
    (isRunPushed_homOverInduced h₁ h₂ _ _ p ρ hρ hH₁ hH _ _)

/-- They are natural. -/
theorem zeroProduct_natural {A B : RootedChainPoint.{u, u + 1} k H₁ X}
    (f : RootedChainPoint.Hom A B)
    (hf : affinePoint e (0 : Fin n → A.chain.algebra) ≫ f.chain.map = affinePoint e 0) :
    (rootedBundlesMap (p.detExtension hH₁ hH P) (zeroBundles e A.chain) (zeroBundles e B.chain)
      f hf).comp (zeroProduct h₁ h₂ p ρ hρ hH₁ hH e hs B) =
      (zeroProduct h₁ h₂ p ρ hρ hH₁ hH e hs A).comp
        (rootedMap (ρ.detTransfer hH₁ hH) (induced φ A.chain) (induced φ B.chain) f) := by
  have hc := map_comp_homOverInduced h₁ h₂ (zeroBundles e A.chain) (zeroLifts e hs A.chain)
    (zeroBundles e B.chain) (zeroLifts e hs B.chain) (induced φ A.chain) (induced φ B.chain)
    f.chain hf fun m => by
      have hc : CommAlgCat.ofHom (Algebra.ofId k A.chain.algebra) ≫ f.chain.map =
          CommAlgCat.ofHom (Algebra.ofId k B.chain.algebra) :=
        CommAlgCat.hom_ext (AlgHom.ext f.chain.map.hom.commutes)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ s) (liftDiscHom_nodePoint f.chain hc m))
  refine RootedChainPoint.Hom.ext' hc fun {D D'} h h' x => ?_
  have hD : RootSet.IsComap f.chain.operation D D' :=
    (congrArg (RootSet.IsComap · D D') (Category.comp_id f.chain.operation)).mp h
  exact (RootedChainPoint.Hom.comp_root (rootedBundlesMap (p.detExtension hH₁ hH P)
    (zeroBundles e A.chain) (zeroBundles e B.chain) f hf) (zeroProduct h₁ h₂ p ρ hρ hH₁ hH e hs B)
      h hD (RootSet.isComap_id_iff.2 rfl) x).trans (RootedChainPoint.Hom.comp_root
        (zeroProduct h₁ h₂ p ρ hρ hH₁ hH e hs A) (rootedMap (ρ.detTransfer hH₁ hH)
          (induced φ A.chain) (induced φ B.chain) f) h' (RootSet.isComap_id_iff.2 rfl) hD x).symm

/-- **The products with a bundle that is trivial at the point zero** are there the induced
chains, naturally. -/
def zeroProducts : zeroElement k H₁ X n ⋙ bundleFunctor e (p.detExtension hH₁ hH P) ⟶
    rootedFunctor (ρ.detTransfer hH₁ hH) X where
  app := zeroProduct h₁ h₂ p ρ hρ hH₁ hH e hs
  naturality _ _ f := zeroProduct_natural h₁ h₂ p ρ hρ hH₁ hH e hs f
    (affinePoint_elements e ((zeroElement k H₁ X n).map f))

theorem isHomLift_zeroProducts (A : RootedChainPoint.{u, u + 1} k H₁ X) :
    (RootedChainPoint.toBase k H X).IsHomLift (𝟙 ((RootedChainPoint.toBase k H₁ X).obj A))
      ((zeroProducts h₁ h₂ p ρ hρ hH₁ hH e hs).app A) :=
  inferInstanceAs ((RootedChainPoint.toBase k H X).IsHomLift ((RootedChainPoint.toBase k H X).map
    ((zeroProducts h₁ h₂ p ρ hρ hH₁ hH e hs).app A)) _)

end Coordinates

end MainEquivalence

end
