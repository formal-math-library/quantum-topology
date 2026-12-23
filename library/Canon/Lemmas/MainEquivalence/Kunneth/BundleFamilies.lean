import Canon.Lemmas.MainEquivalence.Kunneth.RootedHoms

/-!
# Products with a bundle of a family

Let a bundle be an inverse image of a family of bundles.  The products of the bundles of a chain of
modifications with it are products with the family.  So they depend on the coordinates of a member
of the family only.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.PairMaps.compMap`: products with an inverse image of a torsor.
* `MainEquivalence.HasFactors`: the factors of maps of products over a map of chains.

## Main results

* `MainEquivalence.exists_bundleFunctor_hom`: the chains with roots of products with a bundle are
  those of products with the family.
* `MainEquivalence.exists_chainCoordinates_hom`: the coordinates of the affine line over an affine
  space.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsStatement LanglandsSpectral AlgebraicGeometry.SchemeTorsor

namespace AlgebraicGeometry.SchemeTorsor.PairMaps

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂] {π₁ : G ⟶ G₁}
  {π₂ : G ⟶ G₂} {Y Z Z' : Over B} {F : SchemeTorsor G Y} {E : SchemeTorsor G₁ Y}
  {P : SchemeTorsor G₂ Z} {Q : SchemeTorsor G₂ Z'} {y : Y ⟶ Z}

/-- **A product with an inverse image of a torsor** is a product with that torsor. -/
@[simps]
def compMap (T : PairMaps π₁ π₂ F E P y) {g : Z ⟶ Z'} (m : MapOver g P Q) {y' : Y ⟶ Z'}
    (h : y ≫ g = y') : PairMaps π₁ π₂ F E Q y' where
  left := T.left
  right := T.right ≫ m.hom
  left_proj := T.left_proj
  right_proj := by rw [Category.assoc, m.isPullback.w, ← h, ← Category.assoc, T.right_proj,
    Category.assoc]
  act_left := T.act_left
  act_right := by
    rw [← Category.assoc, T.act_right, Category.assoc, m.act_hom, comp_lift_assoc]
    simp

end AlgebraicGeometry.SchemeTorsor.PairMaps

namespace MainEquivalence

section Composites

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B C : ChainPoint.{u, w} X (hopfGroup k H₁)} {T : NodeBundles H₂ A} {S : NodeBundles H₂ B}
  {U : NodeBundles H₂ C} {f : ChainPoint.Hom A B} {g : ChainPoint.Hom B C}

/-- Composites of maps of bundles over maps of chains. -/
def NodeBundles.HomOver.comp (F : HomOver T S f) (G : HomOver S U g) : HomOver T U (f.comp g) :=
  ⟨(F.hom.comp G.hom).torsor, (F.hom.comp G.hom).naturality⟩

end Composites

section Factors

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H H₁ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] {G₂ : Over (Spec (CommRingCat.of k))} [GrpObj G₂]
  {π₁ : hopfGroup k H ⟶ hopfGroup k H₁} {π₂ : hopfGroup k H ⟶ G₂} [IsMonHom π₁] [IsMonHom π₂]
  [IsIso (lift π₁ π₂)] {R R' R'' : CommAlgCat.{u} k} {P : SchemeTorsor G₂ (X ⊗ testScheme R)}
  {P' : SchemeTorsor G₂ (X ⊗ testScheme R')} {P'' : SchemeTorsor G₂ (X ⊗ testScheme R'')}
  {A B C : ChainPoint.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} {b : R' ⟶ B.algebra}
  {c : R'' ⟶ C.algebra} (T : ChainBundles (productTransfer π₁ π₂ P) A a)
  (S : ChainBundles (productTransfer π₁ π₂ P') B b)
  {U : ChainBundles (productTransfer π₁ π₂ P'') C c}

/-- **The factors of a map of products** over a map of chains: the maps of the bundles of the chains
and a fixed map. -/
structure HasFactors {f : ChainPoint.Hom A B}
    (F : NodeBundles.HomOver T.nodeBundles S.nodeBundles f) (ρ : P'.tot ⟶ P.tot) : Prop where
  left (n : ChainNode B.operation) : CommSq (F.torsor n).hom (S.along n).left
    (T.along (n.lift f.operation)).left (f.torsor n).hom
  right (n : ChainNode B.operation) : CommSq (F.torsor n).hom (S.along n).right
    (T.along (n.lift f.operation)).right ρ

/-- The first factor of a restriction. -/
theorem commSq_restrict_left {n n' : ChainNode A.operation} (h : n ≤ n') :
    CommSq (T.restrict h).hom (T.along n').left (T.along n).left (A.restrict h).hom :=
  ⟨(T.along n).mapOver_left (T.along n') (functionsTestHom_nodePoint A a h) (A.restrict h)⟩

/-- The second factor of a restriction. -/
theorem commSq_restrict_right {n n' : ChainNode A.operation} (h : n ≤ n') :
    CommSq (T.restrict h).hom (T.along n').right (T.along n).right (𝟙 P.tot) :=
  ⟨((T.along n).mapOver_right (T.along n') (functionsTestHom_nodePoint A a h) (A.restrict h)).trans
    (Category.comp_id _).symm⟩

/-- **Maps to products with an inverse image.** -/
theorem exists_hasFactors (f : ChainPoint.Hom A B) {r : R ⟶ R'} (m : MapOver (X ◁ testHom r) P' P)
    (h : a ≫ f.map = r ≫ b) :
    ∃ F : NodeBundles.HomOver T.nodeBundles S.nodeBundles f, HasFactors T S F m.hom := by
  have hn (n : ChainNode B.operation) : nodePoint B b n ≫ X ◁ testHom r = nodePoint B (r ≫ b) n :=
    comp_eq_discPoint (isDiscToCurve_discPoint (n.disc B.points) b) rfl
  let t (n : ChainNode B.operation) := PairMaps.mapOver (T.along (n.lift f.operation))
    ((S.along n).compMap m (hn n)) (liftDiscHom_nodePoint f h n) (f.torsor n)
  have hl (n : ChainNode B.operation) : CommSq (t n).hom (S.along n).left
      (T.along (n.lift f.operation)).left (f.torsor n).hom := ⟨PairMaps.mapOver_left _ _ _ _⟩
  have hr (n : ChainNode B.operation) : CommSq (t n).hom (S.along n).right
      (T.along (n.lift f.operation)).right m.hom := ⟨PairMaps.mapOver_right _ _ _ _⟩
  refine ⟨⟨t, fun {n n'} h' => (T.along (n.lift f.operation)).hom_ext ?_ ?_⟩, hl, hr⟩
  · exact ((commSq_restrict_left S h').horiz_comp (hl n)).w.trans
      ((congrArg _ (f.naturality h')).trans ((hl n').horiz_comp (commSq_restrict_left T _)).w.symm)
  · exact ((commSq_restrict_right S h').horiz_comp (hr n)).w.trans
      ((congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        ((hr n').horiz_comp (commSq_restrict_right T _)).w.symm)

/-- The factors of the map of products with one bundle. -/
theorem hasFactors_homOver {b : R ⟶ B.algebra} (S : ChainBundles (productTransfer π₁ π₂ P) B b)
    (f : ChainPoint.Hom A B) (h : a ≫ f.map = b) : HasFactors T S (T.homOver S f h) (𝟙 P.tot) where
  left n := ⟨(T.along (n.lift f.operation)).mapOver_left (S.along n) (liftDiscHom_nodePoint f h n)
    (f.torsor n)⟩
  right n := ⟨((T.along (n.lift f.operation)).mapOver_right (S.along n)
    (liftDiscHom_nodePoint f h n) (f.torsor n)).trans (Category.comp_id _).symm⟩

namespace HasFactors

variable {T S} {f f' : ChainPoint.Hom A B} {g : ChainPoint.Hom B C}
  {F : NodeBundles.HomOver T.nodeBundles S.nodeBundles f}
  {F' : NodeBundles.HomOver T.nodeBundles S.nodeBundles f'}
  {G : NodeBundles.HomOver S.nodeBundles U.nodeBundles g} {ρ ρ' : P'.tot ⟶ P.tot}
  {σ : P''.tot ⟶ P'.tot}

/-- The factors of a composite. -/
theorem comp (hF : HasFactors T S F ρ) (hG : HasFactors S U G σ) :
    HasFactors T U (F.comp G) ((σ ≫ ρ) ≫ 𝟙 P.tot) where
  left n := ((hG.left n).horiz_comp (hF.left (n.lift g.operation))).horiz_comp
    (commSq_restrict_left T _)
  right n := ((hG.right n).horiz_comp (hF.right (n.lift g.operation))).horiz_comp
    (commSq_restrict_right T _)

/-- Maps of products are determined by their factors. -/
theorem hom_eq (hF : HasFactors T S F ρ) (hF' : HasFactors T S F' ρ') (h : f = f') (hρ : ρ = ρ') :
    F.hom = F'.hom := by
  subst h hρ
  have : F.torsor = F'.torsor := funext fun n => MapOver.ext
    ((T.along (n.lift f.operation)).hom_ext ((hF.left n).w.trans (hF'.left n).w.symm)
      ((hF.right n).w.trans (hF'.right n).w.symm))
  obtain ⟨_, _⟩ := F
  obtain ⟨_, _⟩ := F'
  subst this
  rfl

end HasFactors

end Factors

section Coordinates

variable {k : Type u} [Field k] {H₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k}

/-- **The coordinates of the affine line over an affine space**: those of the space and the
parameter, at which the chains have the value `1`. -/
theorem exists_chainCoordinates_hom {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R) :
    ∃ (e' : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial R)
      (S : chainCoordinates k H₁ X n ⟶ chainCoordinates k H₁ X (n + 1)),
      (∀ E (z : (chainCoordinates k H₁ X n).obj E), affinePoint (R := .of k (Polynomial R)) e'
        (S.app E z).down = CommAlgCat.ofHom ((Polynomial.aeval (1 : R)).restrictScalars k) ≫
          affinePoint e z.down) ∧
      ∀ A : CommAlgCat.{u} k, affinePoint (R := .of k (Polynomial R)) e' (0 : Fin (n + 1) → A) =
        CommAlgCat.ofHom ((Polynomial.aeval (0 : R)).restrictScalars k) ≫
          affinePoint e (0 : Fin n → A) := by
  let e' := (MvPolynomial.finSuccEquiv k n).trans (Polynomial.mapAlgEquiv e)
  have key {A : CommAlgCat.{u} k} (z : Fin n → A) {z' : Fin (n + 1) → A} {r : R} {c : k}
      (hr : algebraMap k R c = r) (h₀ : z' 0 = algebraMap k A c) (h : ∀ i, z' (Fin.succ i) = z i) :
      affinePoint (R := .of k (Polynomial R)) e' z' =
        CommAlgCat.ofHom ((Polynomial.aeval r).restrictScalars k) ≫ affinePoint e z := by
    have h' : MvPolynomial.aeval z' = (((MvPolynomial.aeval z).comp
        (e.symm : R →ₐ[k] MvPolynomial (Fin n) k)).comp
          ((Polynomial.aeval r).restrictScalars k)).comp (e' : _ →ₐ[k] Polynomial R) := by
      subst hr
      refine MvPolynomial.algHom_ext fun i => Fin.cases ?_ (fun j => ?_) i
      · simp [e', MvPolynomial.finSuccEquiv_X_zero, h₀]
      · simp [e', MvPolynomial.finSuccEquiv_X_succ, h]
    exact CommAlgCat.hom_ext (AlgHom.ext fun y => (DFunLike.congr_fun h' (e'.symm y)).trans
      (congrArg (fun y => MvPolynomial.aeval z (e.symm (Polynomial.aeval r y)))
        (e'.apply_symm_apply y)))
  refine ⟨e', { app E := ↾fun z => ULift.up (Fin.cons 1 z.down), naturality E E' f := ?_ },
    fun E z => key z.down (map_one _) (map_one _).symm fun _ => rfl,
    fun A => key 0 (map_zero _) (map_zero _).symm fun _ => rfl⟩
  ext z
  exact ULift.ext _ _ (funext fun i =>
    Fin.cases (map_one f.chain.map.hom).symm (fun j => rfl) i)

end Coordinates

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H₁ H₂ : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum H₁)] [Algebra.FiniteType k H]
  [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R R' : CommAlgCat.{u} k}
  {ι₁ : H₁ →ₐc[k] H} {ι₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)))]
  (p : LieProduct ι₁ ι₂) (hH₁ : IsReductive k H₁) (hH : IsReductive k H)
  {Q : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R')}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}

section Roots

variable {A B : RootedChainPoint.{u, w} k H₁ X} {a : R' ⟶ A.chain.algebra}
  {b : R ⟶ A.chain.algebra} {a' : R' ⟶ B.chain.algebra} {b' : R ⟶ B.chain.algebra}
  {T : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) Q) A.chain a}
  {S : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P) A.chain b}
  {T' : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) Q) B.chain a'}
  {S' : ChainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P) B.chain b'}
  {F : NodeBundles.HomOver T.nodeBundles S.nodeBundles (ChainPoint.Hom.id A.chain)}
  {F' : NodeBundles.HomOver T'.nodeBundles S'.nodeBundles (ChainPoint.Hom.id B.chain)}
  {ρ : P.tot ⟶ Q.tot} (hF : HasFactors T S F ρ) (hF' : HasFactors T' S' F' ρ)

/-- The map of chains with roots of a map of products with two bundles. -/
abbrev rootedFactorHom : RootedChainPoint.Hom (rootedBundles (p.detExtension hH₁ hH Q) T)
    (rootedBundles (p.detExtension hH₁ hH P) S) :=
  rootedHomOver (p.detExtension hH₁ hH Q) (p.detExtension hH₁ hH P) (RootedChainPoint.Hom.id A) F
    fun h => (p.isRunPushed_runDet_iff hH₁ hH T S F (fun n => (hF.left n).w) h).2

/-- It is natural. -/
theorem rootedFactorHom_natural (f : RootedChainPoint.Hom A B) (h : a ≫ f.chain.map = a')
    (h' : b ≫ f.chain.map = b') : (rootedBundlesMap (p.detExtension hH₁ hH Q) T T' f h).comp
      (rootedFactorHom p hH₁ hH hF') = (rootedFactorHom p hH₁ hH hF).comp
        (rootedBundlesMap (p.detExtension hH₁ hH P) S S' f h') := by
  have e := (RootedChainPoint.Hom.comp_id f).trans (RootedChainPoint.Hom.id_comp f).symm
  exact RootedChainPoint.Hom.ext' (((hasFactors_homOver T T' f.chain h).comp hF').hom_eq
    (hF.comp (hasFactors_homOver S S' f.chain h')) (congrArg RootedChainPoint.Hom.chain e)
    (congrArg (· ≫ 𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)))
    fun h₁ h₂ x => rootedHom_root_congr e h₁ h₂ x

end Roots

/-- **Products with a bundle of a family** are products with the family. -/
theorem exists_bundleFunctor_hom {r : R' ⟶ R} (m : MapOver (X ◁ testHom r) P Q) {n n' : ℕ}
    (e : MvPolynomial (Fin n) k ≃ₐ[k] R) (e' : MvPolynomial (Fin n') k ≃ₐ[k] R')
    (S : chainCoordinates k H₁ X n ⟶ chainCoordinates k H₁ X n')
    (hS : ∀ E z, affinePoint e' (S.app E z).down = r ≫ affinePoint e z.down) :
    ∃ β : NatTrans.mapElements S ⋙ bundleFunctor e' (p.detExtension hH₁ hH Q) ⟶
        bundleFunctor e (p.detExtension hH₁ hH P),
      ∀ A, (RootedChainPoint.toBase k H X).IsHomLift
        (𝟙 ((RootedChainPoint.toBase k H₁ X).obj A.1)) (β.app A) := by
  choose F hF using fun A : (chainCoordinates k H₁ X n).Elements => exists_hasFactors
    (chainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
      (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) Q) A.1.chain (affinePoint e' (S.app A.1 A.2).down))
    (chainBundles (productTransfer (algHomEquivSpec (ι₁ : H₁ →ₐ[k] H))
      (algHomEquivSpec (ι₂ : H₂ →ₐ[k] H)) P) A.1.chain (affinePoint e A.2.down))
    (ChainPoint.Hom.id A.1.chain) m ((Category.comp_id _).trans (hS A.1 A.2))
  exact ⟨{
    app A := rootedFactorHom p hH₁ hH (hF A)
    naturality A B f := rootedFactorHom_natural p hH₁ hH (hF A) (hF B) f.1 _ _ }, fun A =>
      IsHomLift.map (RootedChainPoint.toBase k H X) (rootedFactorHom p hH₁ hH (hF A))⟩

end MainEquivalence

end
