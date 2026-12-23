import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadFibres
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.RootedImages
import Canon.Lemmas.SatakeTheory.Existence.Idle.ReadSquares

/-!
# Chains with roots read over two steps

Let chains over an operation be read over two steps, such that the union of the steps and one of
the steps are read from images of the chain.  Then two choices of roots of a chain, for the union
and for the step, give roots of the chain read.  So an idle step is inserted into a chain with
roots.

## Main definitions and results

* `SatakeTheory.readTransport`: the maps of chains from a chain read to images of the chain;
* `SatakeTheory.exists_readRooted`: the chains read with their roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory

section Images

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g}
  {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}
  {Q : ClassicalPrestack k} {ρ σ : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}}
  {h : Y ⟶ ρ.tgt} {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ}

omit [Algebra.FiniteType k H] in
/-- The components of a transformation of families of chains lie over the identity. -/
theorem isMapOver_app
    {c d : Q.toBasedCategory ⥤ᵇ (operationFibre (chainBase k H X) hC hC' ρ).toBasedCategory}
    (β : c ⟶ d) (q : Q.obj) : IsMapOver (chainBase k H X) (𝟙 ρ) (β.toNatTrans.app q).1 :=
  isMapOver_of_fiber hC hC' (R := Q.p.obj q) (a := ⟨c.obj q, c.w_obj q⟩)
    (b := ⟨d.obj q, d.w_obj q⟩) ⟨β.toNatTrans.app q, β.isHomLift rfl⟩

/-- The operation of the map to an image goes with a map of the operation read. -/
theorem follows_transport (hf : r.Follows (.self σ) f o) (a : RootedFibre k H X ρ) :
    (r.cast a.2.symm).Follows
      (.self (transportObj (RootedChainPoint.toBase k H X) hR o a).1.chain.operation)
      (eqToHom (otherOperation_castHom a.2.symm h) ≫ f ≫
        eqToHom (transportObj (RootedChainPoint.toBase k H X) hR o a).2.symm)
      (ChainPoint.Hom.operation (rootedTransportChain hR o a)) :=
  hf.castSelf a.2.symm (transportObj (RootedChainPoint.toBase k H X) hR o a).2.symm rfl
    (congrArg Prod.fst (map_transportHom (RootedChainPoint.toBase k H X) hR o a))

/-- The map from a chain read over another operation to an image of the chain. -/
@[reducible] def readImage (hf : r.Follows (.self σ) f o) (a : RootedFibre k H X ρ) :
    readChain a.1.chain (r.cast a.2.symm) ⟶
      (transportObj (RootedChainPoint.toBase k H X) hR o a).1.chain :=
  readMap (rootedTransportChain hR o a) (follows_transport hf a)

/-- It lies over the map of operations read. -/
theorem isMapOver_readImage (hf : r.Follows (.self σ) f o) (a : RootedFibre k H X ρ) :
    IsMapOver (chainBase k H X) f (readImage (hR := hR) hf a) :=
  ⟨otherOperation_castHom a.2.symm h, (transportObj (RootedChainPoint.toBase k H X) hR o a).2,
    transportObj_snd (RootedChainPoint.toBase k H X) hR o a, Prod.ext rfl
      (congrArg Prod.snd (map_transportHom (RootedChainPoint.toBase k H X) hR o a) :)⟩

/-- Maps of chains and of their images are read as maps of these. -/
theorem readImage_comp (hf : r.Follows (.self σ) f o) {a b : RootedFibre k H X ρ}
    (n : forgetObj a ⟶ forgetObj b)
    (x : forgetObj (transportObj (RootedChainPoint.toBase k H X) hR o a) ⟶
      forgetObj (transportObj (RootedChainPoint.toBase k H X) hR o b))
    (hx : rootedTransportChain hR o a ≫ x.1 = n.1 ≫ rootedTransportChain hR o b) :
    readImage hf a ≫ x.1 = readMap n.1 (follows_fibre r n) ≫ readImage hf b := by
  refine ((readMap_square (follows_fibre r n) (follows_transport hf b) (follows_transport hf a)
    (NodeReading.follows_self _) hx.symm ?_).trans
      (congrArg (ChainPoint.Hom.comp _) (readMap_self x.1 _))).symm
  exact (eqToHom_trans_assoc _ _ _).trans ((congrArg (_ ≫ ·) (chainFibre_hom_operation x)).trans
    (eqToHom_conj_comp _ _ _ _ _ _)).symm

variable (hC hC') in
/-- The maps from the chains read to the images of the chains. -/
def readTransport (hf : r.Follows (.self σ) f o) (a : Q.toBasedCategory ⥤ᵇ
      (operationFibre (RootedChainPoint.toBase k H X) hR hR' ρ).toBasedCategory) :
    ((a.comp (forgetRoots hR hR' hC hC' ρ)).comp (readFibre hC hC' r)).toFunctor ⋙
        Functor.Fiber.fiberInclusion ⟶
      ((a.comp (operationTransport (RootedChainPoint.toBase k H X) hR hR' o)).toFunctor ⋙
        Functor.Fiber.fiberInclusion) ⋙ RootedChainPoint.toChain k H X where
  app q := readImage hf (a.obj q)
  naturality _ _ m := (readImage_comp hf (forgetMap (a.map m)) (forgetMap ((operationTransport
    (RootedChainPoint.toBase k H X) hR hR' o).map (a.map m)))
      (congrArg (fun m => (RootedChainPoint.toChain k H X).map m) (existsUnique_transportMap
        (RootedChainPoint.toBase k H X) hR hR' o (a.map m)).choose_spec.1.2)).symm

end Images

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g}
  {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}
  {Q : ClassicalPrestack k} {ρ σ σ' : FactorisationOperation.{u + 1}}
  {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt} {r : NodeReading ρ h}
  {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ} {f' : otherOperation ρ h ⟶ σ'} {o' : ρ ⟶ σ'}

include hH in
/-- **Chains with roots are read over two steps**, when the union of the steps and one of the steps
are read from images of the chain, with two choices of roots for these. -/
theorem exists_readRooted (hf : r.Follows (.self σ) f o) (hf' : r.Follows (.self σ') f' o')
    (hs : IsStepSpan f f')
    {a b : Q.toBasedCategory ⥤ᵇ
      (operationFibre (RootedChainPoint.toBase k H X) hR hR' ρ).toBasedCategory}
    (β : a.comp (forgetRoots hR hR' hC hC' ρ) ⟶ b.comp (forgetRoots hR hR' hC hC' ρ)) :
    ∃ (Φ : Q.toBasedCategory ⥤ᵇ (operationFibre (RootedChainPoint.toBase k H X) hR hR'
        (otherOperation ρ h)).toBasedCategory)
      (e : (Φ.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ RootedChainPoint.toChain k H X =
        ((a.comp (forgetRoots hR hR' hC hC' ρ)).comp (readFibre hC hC' r)).toFunctor ⋙
          Functor.Fiber.fiberInclusion)
      (φ : Φ.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
        (a.comp (operationTransport (RootedChainPoint.toBase k H X) hR hR' o)).toFunctor ⋙
          Functor.Fiber.fiberInclusion)
      (ψ : Φ.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
        (b.comp (operationTransport (RootedChainPoint.toBase k H X) hR hR' o')).toFunctor ⋙
          Functor.Fiber.fiberInclusion),
      Φ.comp (forgetRoots hR hR' hC hC' (otherOperation ρ h)) =
        (a.comp (forgetRoots hR hR' hC hC' ρ)).comp (readFibre hC hC' r) ∧
      Functor.whiskerRight φ (RootedChainPoint.toChain k H X) =
        eqToHom e ≫ readTransport hC hC' hf a ∧
      Functor.whiskerRight ψ (RootedChainPoint.toChain k H X) = eqToHom e ≫
        Functor.whiskerRight (BasedCategory.whiskerRight β (readFibre hC hC' r)).toNatTrans
          Functor.Fiber.fiberInclusion ≫ readTransport hC hC' hf' b :=
  exists_toFibre_of_images hH hs (fun q => isMapOver_readImage hf (a.obj q)) fun q =>
    ((isMapOver_app (BasedCategory.whiskerRight β (readFibre hC hC' r)) q).comp
      (isMapOver_readImage hf' (b.obj q))).congr (Category.id_comp f')

end SatakeTheory

end
