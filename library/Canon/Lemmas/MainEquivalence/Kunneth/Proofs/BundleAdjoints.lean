import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveTransports
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleEmbedding
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.LiftedBundles
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FactoringLoci

/-!
# Crystals on chains on the curve along products with a bundle

Let a bundle of a second group on the curve depend on a point of affine space.  The product with it
maps the chains of modifications on the curve for a first group and a point of affine space to the
chains for the product of the groups with a lift of their last part.  A chain with such a lift is an
image if it is the product of its first factor with the bundle of the part, and this is a closed
condition.  So crystals have images along this map, if at most one colour acts.

## Main definitions and results

* `MainEquivalence.factorProducts`: the products of the first factors with the bundles of the parts.
* `MainEquivalence.cutOut_productPoints`: the chains that are such products are cut out.
* `MainEquivalence.isUniversallyLeftAdjointable_toBundleLifts`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori
  DerivedGeometry ModuleOperation
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L : StackLine (bunStack X (hopfGroup k H))}
  {n : ℕ} {e : MvPolynomial (Fin n) k ≃ₐ[k] R}
  {ℓ : LineExtension (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) L₁ L} {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}

namespace CurveBundles

variable {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']
  {𝓔 : TorsorTransfer G G' (X ⊗ testScheme R)} {A B C : GlobalChain.{u, u + 1} X G}
  {a : R ⟶ A.algebra} {b : R ⟶ B.algebra} {c : R ⟶ C.algebra} (T : CurveBundles 𝓔 A a)
  (S : CurveBundles 𝓔 B b) (U : CurveBundles 𝓔 C c)

/-- Commutative triangles of maps of chains go to commutative triangles. -/
theorem map_comp_map {f : GlobalChain.Hom A B} {g : GlobalChain.Hom B C} {l : GlobalChain.Hom A C}
    (hf : a ≫ f.map = b) (hg : b ≫ g.map = c) (hl : a ≫ l.map = c) (e : f.comp g = l) :
    (T.map S f hf).comp (S.map U g hg) = T.map U l hl := by
  subst e
  exact (T.map_comp S U f g hf hg hl).symm

/-- Maps that are identities go to identities. -/
theorem map_eq_id {f : GlobalChain.Hom A A} (h : a ≫ f.map = a) (e : f = .id A) :
    T.map T f h = .id T.chain := by
  subst e
  exact T.map_id h

end CurveBundles

section

variable (q q' : (bundleLifts e ℓ o).obj)

/-- The point of affine space of the part, over the algebra of the chain. -/
def partCoordinates : Fin n → q.fst.1.chain.algebra :=
  have := isIso_map_bundleOuterMap q
  fun i => (inv (GlobalChain.Hom.map (RootedGlobalChain.Hom.chain (bundleOuterMap q)))).hom
    (q.snd.1.2.down i)

theorem map_partCoordinates : (fun i => (GlobalChain.Hom.map
    (RootedGlobalChain.Hom.chain (bundleOuterMap q))).hom (partCoordinates q i)) =
      q.snd.1.2.down := by
  have := isIso_map_bundleOuterMap q
  exact funext fun i => ConcreteCategory.congr_hom (IsIso.inv_hom_id
    (GlobalChain.Hom.map (RootedGlobalChain.Hom.chain (bundleOuterMap q)))) (q.snd.1.2.down i)

variable {q q'}

/-- The maps to the images of the lifts of parts are natural. -/
theorem bundleOuterMap_naturality (l : q ⟶ q') :
    l.fst.1 ≫ bundleOuterMap q' = bundleOuterMap q ≫ (curveBundleFunctor e ℓ).map l.snd.1 :=
  comp_transportHom_comp_eq (hfac := rootedCurveBase_existsUnique_factor L) rfl l.w

theorem map_partCoordinates_eq (l : q ⟶ q') : (fun i => (GlobalChain.Hom.map
    (RootedGlobalChain.Hom.chain l.fst.1)).hom (partCoordinates q i)) = partCoordinates q' := by
  have := isIso_map_bundleOuterMap q'
  refine funext fun i => (ConcreteCategory.bijective_of_isIso (GlobalChain.Hom.map
    (RootedGlobalChain.Hom.chain (bundleOuterMap q')))).1 ?_
  have h := congrArg (fun m => GlobalChain.Hom.map (RootedGlobalChain.Hom.chain m))
    (bundleOuterMap_naturality l)
  refine (ConcreteCategory.congr_hom h _).trans (Eq.trans ?_
    (congrFun (map_partCoordinates q') i).symm)
  exact (congrArg (GlobalChain.Hom.map (RootedGlobalChain.Hom.chain l.snd.1.1)).hom
    (congrFun (map_partCoordinates q) i)).trans (congrFun (congrArg ULift.down l.snd.1.2) i)

variable [Algebra.FiniteType k H₁]

variable (q) in
/-- The product of the first factor of a chain with the bundle of its part. -/
abbrev factorBundles : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) ((globalChainFunctor φ₁ X).obj q.fst.1.chain)
      (affinePoint e (partCoordinates q)) :=
  curveBundles _ _ _

/-- The map of first factors. -/
abbrev factorHom (l : q ⟶ q') : (globalChainFunctor φ₁ X).obj q.fst.1.chain ⟶
    (globalChainFunctor φ₁ X).obj q'.fst.1.chain :=
  (globalChainFunctor φ₁ X).map (RootedGlobalChain.Hom.chain l.fst.1)

theorem affinePoint_factorHom (l : q ⟶ q') :
    (affinePoint e (partCoordinates q) : R ⟶ ((globalChainFunctor φ₁ X).obj q.fst.1.chain).algebra)
      ≫ GlobalChain.Hom.map (factorHom l) = affinePoint e (partCoordinates q') :=
  (affinePoint_comp e _ _).trans (congrArg (affinePoint e) (map_partCoordinates_eq l))

/-- The map of products. -/
def factorMap (l : q ⟶ q') : (factorBundles q).chain ⟶ (factorBundles q').chain :=
  (factorBundles q).map (factorBundles q') (factorHom l) (affinePoint_factorHom l)

theorem factorMap_comp {q'' : (bundleLifts e ℓ o).obj} (l : q ⟶ q') (l' : q' ⟶ q'') :
    factorMap (l ≫ l') = factorMap l ≫ factorMap l' :=
  ((factorBundles q).map_comp_map (factorBundles q') (factorBundles q'') (affinePoint_factorHom l)
    (affinePoint_factorHom l') (affinePoint_factorHom (l ≫ l'))
      ((globalChainFunctor φ₁ X).map_comp _ _).symm).symm

theorem factorMap_id : factorMap (𝟙 q) = 𝟙 (factorBundles q).chain :=
  (factorBundles q).map_eq_id (affinePoint_factorHom (𝟙 q)) ((globalChainFunctor φ₁ X).map_id _)

variable (e ℓ o) in
/-- **The products of the first factors** of chains with the bundles of their parts. -/
def factorProducts : (bundleLifts e ℓ o).toBasedCategory ⥤ᵇ
    (curveFibre X (hopfGroup k H) ρ).toBasedCategory where
  obj q := ⟨(factorBundles q).chain, q.fst.2⟩
  map {q q'} l := ⟨factorMap l, by
      have := l.fst.2
      exact IsHomLift.of_fac' _ _ _ q.fst.2 q'.fst.2 (IsHomLift.fac' (rootedCurveBase L ⋙
        CategoryTheory.Prod.fst _ _) (𝟙 ρ) l.fst.1)⟩
  map_id _ := Subtype.ext factorMap_id
  map_comp l l' := Subtype.ext (factorMap_comp l l')
  w := rfl

variable (q) in
/-- The bundles of the part. -/
abbrev partBundles : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) q.snd.1.1.chain (affinePoint e q.snd.1.2.down) :=
  curveBundles _ _ _

variable (q) in
/-- The map of the first factor of a chain to the chain of its part. -/
abbrev factorOuterMap : (globalChainFunctor φ₁ X).obj q.fst.1.chain ⟶ q.snd.1.1.chain :=
  (inducedGlobal φ₁ q.fst.1.chain).map (partBundles q).leftFactor
    (RootedGlobalChain.Hom.chain (bundleOuterMap q))

variable (q) in
theorem affinePoint_factorOuterMap :
    (affinePoint e (partCoordinates q) : R ⟶ ((globalChainFunctor φ₁ X).obj q.fst.1.chain).algebra)
      ≫ GlobalChain.Hom.map (factorOuterMap q) = affinePoint e q.snd.1.2.down :=
  (affinePoint_comp e _ _).trans (congrArg (affinePoint e) (map_partCoordinates q))

variable (q) in
/-- The map of the product to the bundles of the part. -/
def productOuterMap : (factorBundles q).chain ⟶ (partBundles q).chain :=
  (factorBundles q).map (partBundles q) (factorOuterMap q) (affinePoint_factorOuterMap q)

theorem factorOuterMap_naturality (l : q ⟶ q') : GlobalChain.Hom.comp (factorHom l)
    (factorOuterMap q') = GlobalChain.Hom.comp (factorOuterMap q)
      (RootedGlobalChain.Hom.chain l.snd.1.1) := by
  have h := congrArg RootedGlobalChain.Hom.chain (bundleOuterMap_naturality l)
  have h₁ := (inducedGlobal φ₁ q.fst.1.chain).map_comp (inducedGlobal φ₁ q'.fst.1.chain)
    (partBundles q').leftFactor (RootedGlobalChain.Hom.chain l.fst.1)
      (RootedGlobalChain.Hom.chain (bundleOuterMap q'))
  have h₂ := (inducedGlobal φ₁ q.fst.1.chain).map_comp (partBundles q).leftFactor
    (partBundles q').leftFactor (RootedGlobalChain.Hom.chain (bundleOuterMap q))
      (RootedGlobalChain.Hom.chain ((curveBundleFunctor e ℓ).map l.snd.1))
  have h₃ := CurveBundles.map_leftFactor (partBundles q) (partBundles q')
    (RootedGlobalChain.Hom.chain l.snd.1.1) (affinePoint_curveElements e l.snd.1)
  exact h₁.symm.trans ((congrArg ((inducedGlobal φ₁ q.fst.1.chain).map
    (partBundles q').leftFactor) h).trans (h₂.trans (congrArg (GlobalChain.Hom.comp
      (factorOuterMap q)) h₃)))

theorem productOuterMap_naturality (l : q ⟶ q') : factorMap l ≫ productOuterMap q' =
    productOuterMap q ≫ (partBundles q).map (partBundles q') (RootedGlobalChain.Hom.chain l.snd.1.1)
      (affinePoint_curveElements e l.snd.1) := by
  have h : affinePoint e (partCoordinates q) ≫ (GlobalChain.Hom.comp (factorHom l)
      (factorOuterMap q')).map = affinePoint e q'.snd.1.2.down :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (affinePoint_factorHom l)).trans
      (affinePoint_factorOuterMap q'))
  exact ((factorBundles q).map_comp_map (factorBundles q') (partBundles q')
    (affinePoint_factorHom l) (affinePoint_factorOuterMap q') h rfl).trans
      ((factorBundles q).map_comp_map (partBundles q) (partBundles q')
        (affinePoint_factorOuterMap q) (affinePoint_curveElements e l.snd.1) h
          (factorOuterMap_naturality l).symm).symm

variable (e ℓ o) in
/-- The points whose chain is the product of its first factor with the bundle of its part. -/
def productPoints : Set (bundleLifts e ℓ o).obj :=
  {q | ∃ w : (factorProducts e ℓ o).obj q ⟶ (forgetCurveRoots L ρ).obj q.fst,
    w.1 ≫ RootedGlobalChain.Hom.chain (bundleOuterMap q) = productOuterMap q}

/-- The points of the first group are products. -/
theorem toBundleLifts_obj_mem (a : (coordinateCurveFibre L₁ n ρ).obj) :
    (toBundleLifts e ℓ o).obj a ∈ productPoints e ℓ o := by
  let q := (toBundleLifts e ℓ o).obj a
  let T : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) a.1.1.chain (affinePoint e a.1.2.down) :=
      curveBundles _ _ _
  let τ := transportHom (coordinateCurveBase L₁ n) (exists_lift_elements _
    (rootedCurveBase_exists_lift L₁)) o a
  have h : bundleOuterMap q = (curveBundleFunctor e ℓ).map τ :=
    PointArrows.transportHom_comp_transportAlong _
      (existsUnique_factor_elements _ (rootedCurveBase_existsUnique_factor L₁)) _
        (rootedCurveBase_existsUnique_factor L) _ _ _ _
  have hz : partCoordinates q = a.1.2.down := by
    have := isIso_map_bundleOuterMap q
    refine funext fun i => (ConcreteCategory.bijective_of_isIso (GlobalChain.Hom.map
      (RootedGlobalChain.Hom.chain (bundleOuterMap q)))).1
        ((congrFun (map_partCoordinates q) i).trans
          ((congrFun (congrArg ULift.down τ.2) i).symm.trans ?_))
    exact (congrArg (fun m : q.fst.1 ⟶ (curveBundleFunctor e ℓ).obj q.snd.1 =>
      (GlobalChain.Hom.map (RootedGlobalChain.Hom.chain m)).hom (a.1.2.down i)) h).symm
  let f₀ : GlobalChain.Hom ((globalChainFunctor φ₁ X).obj q.fst.1.chain) a.1.1.chain :=
    (inducedGlobal φ₁ q.fst.1.chain).map T.leftFactor (GlobalChain.Hom.id T.chain)
  have h₀ : (affinePoint e (partCoordinates q) :
      R ⟶ ((globalChainFunctor φ₁ X).obj q.fst.1.chain).algebra) ≫ f₀.map =
        affinePoint e a.1.2.down := (Category.comp_id _).trans (congrArg (affinePoint e) hz)
  refine ⟨⟨(factorBundles q).map T f₀ h₀, IsHomLift.of_fac' _ _ _ a.2 a.2
    ((eqToHom_refl _ rfl).symm.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (eqToHom_trans _ _)).symm)⟩, ?_⟩
  have hτ := affinePoint_curveElements e τ
  have h₁ := (inducedGlobal φ₁ q.fst.1.chain).map_comp T.leftFactor (partBundles q).leftFactor
    (GlobalChain.Hom.id T.chain) (RootedGlobalChain.Hom.chain (bundleOuterMap q))
  have h₂ : RootedGlobalChain.Hom.chain (bundleOuterMap q) = T.map (partBundles q)
    (RootedGlobalChain.Hom.chain τ.1) hτ := congrArg RootedGlobalChain.Hom.chain h
  have h₃ := T.map_leftFactor (partBundles q) (RootedGlobalChain.Hom.chain τ.1) hτ
  have h₄ : GlobalChain.Hom.comp f₀ (RootedGlobalChain.Hom.chain τ.1) = factorOuterMap q :=
    (congrArg (GlobalChain.Hom.comp f₀) (h₃.symm.trans
      (congrArg (T.leftFactor.map (partBundles q).leftFactor) h₂.symm))).trans (h₁.symm.trans
        (congrArg ((inducedGlobal φ₁ q.fst.1.chain).map (partBundles q).leftFactor)
          (Category.id_comp (X := T.chain) (Y := (partBundles q).chain)
            (RootedGlobalChain.Hom.chain (bundleOuterMap q)))))
  exact (congrArg (GlobalChain.Hom.comp ((factorBundles q).map T f₀ h₀)) h₂).trans
    ((factorBundles q).map_comp_map T (partBundles q) h₀ hτ (affinePoint_factorOuterMap q) h₄)

end

variable [Algebra.FiniteType k H₁] [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **The products are cut out.** -/
theorem cutOut_productPoints (hH : IsReductive k H) (hρ : (actingInputs ρ).Subsingleton) :
    CutOut _ (productPoints e ℓ (toLastPart ρ))
      (avoiding _ (productPoints e ℓ (toLastPart ρ))) := by
  let E := fibreFunctor (curveBundleFunctor e ℓ) (𝟭 _) rfl (exists_lift_elements _
    (rootedCurveBase_exists_lift L₁)) (existsUnique_factor_elements _
      (rootedCurveBase_existsUnique_factor L₁)) (rootedCurveBase_exists_lift L)
        (rootedCurveBase_existsUnique_factor L) (lastPart ρ)
  exact (hasClosedLifts_curveTransport_toLastPart hH hρ).cutOut_of_maps
    (Q := bundleLifts e ℓ (toLastPart ρ)) (factorProducts e ℓ _)
    ((ClassicalPrestack.fiberProductFst _ _).comp (forgetCurveRoots L ρ))
    (fun q => (forgetCurveRoots L _).obj (E.obj q.snd)) (n := fun q => productOuterMap q)
    (m := fun q => RootedGlobalChain.Hom.chain (bundleOuterMap q))
    (fun q => fst_map_transportHom_comp (rootedCurveBase_exists_lift L) (a := q.fst) q.iso.hom)
    (fun q => fst_map_transportHom_comp (rootedCurveBase_exists_lift L) (a := q.fst) q.iso.hom)
    (fun q => isIso_map_bundleOuterMap q) fun l => ⟨(forgetCurveRoots L _).map (E.map l.snd),
      productOuterMap_naturality l,
      congrArg RootedGlobalChain.Hom.chain (bundleOuterMap_naturality l)⟩

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Every product receives a map from a chain of the first group.** -/
theorem exists_hom_of_mem_productPoints {q : (bundleLifts e ℓ o).obj}
    (hq : q ∈ productPoints e ℓ o) : ∃ a, Nonempty ((toBundleLifts e ℓ o).obj a ⟶ q) := by
  obtain ⟨w, hw⟩ := hq
  have hi : IsIso w.1 := isIso_of_comp_eq (p := curveBase X (hopfGroup k H)) w hw
    (isIso_map_bundleOuterMap q) (isIso_map_bundleOuterMap q)
  let v : (factorBundles q).chain ⟶ q.fst.1.chain := w.1
  have : IsIso v := hi
  have hv : GlobalChain.toOperation.map v = 𝟙 _ := by
    have := w.2
    exact (IsHomLift.fac' (curveBase X (hopfGroup k H) ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ)
      w.1).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  have hv' : GlobalChain.toOperation.map (inv v) = 𝟙 _ := by
    rw [Functor.map_inv]
    exact (IsIso.inv_eq_of_hom_inv_id (f := GlobalChain.toOperation.map v) (g := 𝟙 _)
      ((Category.comp_id _).trans hv))
  obtain ⟨a, ⟨j⟩⟩ := exists_iso_toBundleLifts (b := q)
    (A := (globalChainFunctor φ₁ X).obj q.fst.1.chain) q.fst.2 (z := partCoordinates q)
    (factorOuterMap q) (map_partCoordinates q) (inv v) hv'
    (inferInstanceAs (IsIso (GlobalChain.toAlgebra.map (inv v))))
    ((IsIso.inv_comp_eq v).2 hw.symm)
  exact ⟨a, ⟨j.inv⟩⟩

variable (e ℓ) in
/-- **Crystals on chains on the curve have images along products with a bundle**: the map to the
chains of the product of the groups with a lift of their last part is universally left adjointable,
if at most one colour acts. -/
theorem isUniversallyLeftAdjointable_toBundleLifts (hH : IsReductive k H)
    (hρ : (actingInputs ρ).Subsingleton) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (toBundleLifts e ℓ (toLastPart ρ))) :=
  (cutOut_productPoints hH hρ).isUniversallyLeftAdjointable_deRhamMap _
    (fun a _ => toBundleLifts_obj_mem a) (fun a b _ => bijective_toBundleLifts_map e ℓ a b)
      fun _ hq _ => exists_hom_of_mem_productPoints hq

end MainEquivalence
