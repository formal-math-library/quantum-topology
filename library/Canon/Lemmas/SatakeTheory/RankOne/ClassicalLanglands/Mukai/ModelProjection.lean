import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.ProjectionFormula
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.KFlatTensorFunctor

/-!
# The projection formula on localisations of K-flat complexes

On localisations of K-flat complexes of quasi-coherent sheaves the derived direct image of a
tensor product with an inverse image is naturally equivalent, in both variables, to the tensor
product with the derived direct image.  The two functors are joined by natural transformations
of complexes, all of them quasi-isomorphisms: the K-flat replacements, the projection formula map
on Čech resolutions and the resolution maps.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.qcTensor`: tensor products of complexes as a bifunctor.
* `AlgebraicGeometry.Scheme.Modules.natEquiv_projection`: the chain of quasi-isomorphisms.
* `AlgebraicGeometry.Scheme.Modules.areNaturallyEquivalent_projection`: the projection formula.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits HomologicalComplex MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

attribute [local instance 10000] preservesZero_ι preservesZero_qcPullback
  preservesZero_qcPushforward

section Pairs

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

/-- The functor of two variables with given values. -/
def ofPairs (obj : A → B → C)
    (map : ∀ {a a' : A} {b b' : B}, (a ⟶ a') → (b ⟶ b') → (obj a b ⟶ obj a' b'))
    (map_id : ∀ a b, map (𝟙 a) (𝟙 b) = 𝟙 (obj a b))
    (map_comp : ∀ {a a' a'' : A} {b b' b'' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
      (g' : b' ⟶ b''), map (f ≫ f') (g ≫ g') = map f g ≫ map f' g') : A × B ⥤ C where
  obj p := obj p.1 p.2
  map φ := map φ.1 φ.2
  map_id p := map_id p.1 p.2
  map_comp φ ψ := map_comp φ.1 ψ.1 φ.2 ψ.2

/-- Tensor products in a full subcategory and in a category over the same one. -/
def tensorIsoOfFullyFaithful (J : C ⥤ B) [J.Full] [J.Faithful] {i : A ⥤ B} {S : A ⥤ C}
    (s : S ⋙ J ≅ i) {TA : A × A ⥤ A} {TB : B × B ⥤ B} {TC : C × C ⥤ C}
    (tA : TA ⋙ i ≅ i.prod i ⋙ TB) (tC : TC ⋙ J ≅ J.prod J ⋙ TB) :
    TA ⋙ S ≅ S.prod S ⋙ TC :=
  Functor.fullyFaithfulCancelRight J (Functor.isoWhiskerLeft TA s ≪≫ tA ≪≫
    Functor.isoWhiskerRight (NatIso.prod s.symm s.symm) TB ≪≫
    Functor.isoWhiskerLeft (S.prod S) tC.symm)

end Pairs

variable {X Y : Scheme.{u}}

/-- The complex of modules underlying a lifted one. -/
def liftQuasicoherentIso (K : CochainComplex X.Modules ℤ) (hK : hasQuasicoherentTerms X K) :
    ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj (liftQuasicoherent K hK) ≅ K :=
  Iso.refl _

/-- The underlying complexes are natural. -/
theorem liftQuasicoherentIso_naturality {K L : CochainComplex X.Modules ℤ}
    {hK : hasQuasicoherentTerms X K} {hL : hasQuasicoherentTerms X L} (g : K ⟶ L) :
    ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map
        (liftQuasicoherentMap (hK := hK) (hL := hL) g) ≫ (liftQuasicoherentIso L hL).hom =
      (liftQuasicoherentIso K hK).hom ≫ g :=
  (Category.comp_id _).trans (Category.id_comp g).symm

variable (X) in
/-- The tensor product of complexes of modules. -/
def complexTensor : HomologicalComplex X.Modules (.up ℤ) × HomologicalComplex X.Modules (.up ℤ) ⥤
    HomologicalComplex X.Modules (.up ℤ) :=
  ofPairs tensorComplex tensorComplexMap (fun _ _ ↦ mapBifunctorMap_id _ _ _ _)
    (fun _ _ _ _ ↦ mapBifunctorMap_comp _ _ _ _ _ _)

/-- The underlying map of a tensor product. -/
theorem map_qcTensorMap {G G' L L' : HomologicalComplex (qcProp X).FullSubcategory (.up ℤ)}
    (g : G ⟶ G') (φ : L ⟶ L') :
    ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map (qcTensorMap g φ) ≫
        (liftQuasicoherentIso _ (hasQuasicoherentTerms_tensorComplex G' L')).hom =
      (liftQuasicoherentIso _ (hasQuasicoherentTerms_tensorComplex G L)).hom ≫
        tensorComplexMap (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map g)
          (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ) :=
  liftQuasicoherentIso_naturality _

variable (X) in
/-- The tensor product of complexes of quasi-coherent modules. -/
def qcTensor : HomologicalComplex (qcProp X).FullSubcategory (.up ℤ) ×
    HomologicalComplex (qcProp X).FullSubcategory (.up ℤ) ⥤
      HomologicalComplex (qcProp X).FullSubcategory (.up ℤ) :=
  ofPairs (fun G L ↦ (qcTensorLeft G).obj L) qcTensorMap qcTensorMap_id qcTensorMap_comp

/-- The tensor product of complexes of quasi-coherent modules, as a complex of modules. -/
def qcTensorIso : qcTensor X ⋙ (qcProp X).ι.mapHomologicalComplex (.up ℤ) ≅
    ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).prod ((qcProp X).ι.mapHomologicalComplex (.up ℤ)) ⋙
      complexTensor X :=
  NatIso.ofComponents
    (fun p ↦ liftQuasicoherentIso _ (hasQuasicoherentTerms_tensorComplex p.1 p.2))
    fun φ ↦ map_qcTensorMap φ.1 φ.2

/-- A K-flat complex of quasi-coherent sheaves is K-flat as a complex of quasi-coherent modules. -/
theorem qcKFlat_ofKFlat (K : (isKFlatQuasicoherent X).FullSubcategory) :
    qcKFlat X ((ofKFlat X).obj K) :=
  ((qcKFlatEquivalence X).inverse.obj K).property

/-- The K-flat tensor product is the tensor product of the underlying complexes. -/
def ofKFlatTensorIso : kFlatTensor X ⋙ ofKFlat X ≅ (ofKFlat X).prod (ofKFlat X) ⋙ qcTensor X :=
  tensorIsoOfFullyFaithful ((qcProp X).ι.mapHomologicalComplex (.up ℤ))
    (i := (isKFlatQuasicoherent X).ι) (Iso.refl _) (TB := complexTensor X) (Iso.refl _) qcTensorIso

/-- A map joined to a quasi-isomorphism by isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_of_comp_hom {C : Type*} [Category* C] [HasZeroMorphisms C]
    [CategoryWithHomology C] {A A' B B' : CochainComplex C ℤ} {f : A ⟶ B} {g : A' ⟶ B'}
    {e : A ≅ A'} {e' : B ≅ B'} (h : f ≫ e'.hom = e.hom ≫ g) (hg : QuasiIso g) : QuasiIso f :=
  (quasiIso_iff_of_arrow_mk_iso f g (Arrow.isoMk e e' h.symm)).2 hg

/-- Tensoring with a K-flat complex preserves quasi-isomorphisms. -/
theorem quasiIso_qcTensorMap {G : CochainComplex (qcProp X).FullSubcategory ℤ}
    (hG : qcKFlat X G) {K L : CochainComplex (qcProp X).FullSubcategory ℤ} (φ : K ⟶ L)
    (hφ : QuasiIso φ) : QuasiIso (qcTensorMap (𝟙 G) φ) :=
  have := (quasiIso_qc_iff φ).1 hφ
  (quasiIso_qc_iff _).2 (quasiIso_of_comp_hom (by
      have e := map_qcTensorMap (𝟙 G) φ
      rw [CategoryTheory.Functor.map_id] at e
      exact e)
    (quasiIso_tensorComplexMap_left hG (fun n ↦ (K.X n).property) (fun n ↦ (L.X n).property)
      (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ)))

variable (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

section Chain

/-! The categories and functors of the chain are variables here, so that type checking compares
functors and never their values. -/

open CobordismGeneral.Localisation

/-- A K-flat tensor product with a replacement is the tensor product of complexes. -/
theorem natEquiv_tensor_replacement {E E' K C : Type (u + 1)} [Category.{u} E] [Category.{u} E']
    [Category.{u} K] [Category.{u} C] {D : SSet.{u + 1}} [Quasicategory D] {W : MorphismProperty C}
    {l : nerve C ⟶ D} (hl : ∀ e, nerveEdges W e → D.IsInvertibleEdge (l.app _ e)) {o : K ⥤ C}
    {t : C ⥤ K} {S : C ⥤ C} {ρ : t ⋙ o ⟶ S} {σ : 𝟭 C ⟶ S} (hρ : ∀ M, W (ρ.app M))
    (hσ : ∀ M, W (σ.app M)) {T : C × C ⥤ C} {T' : K × K ⥤ K} {τ : T' ⋙ o ⟶ o.prod o ⋙ T}
    (hτ : ∀ p, W (τ.app p)) (A : E ⥤ K) (B : E' ⥤ C)
    (hT : ∀ a {M N : C} (φ : M ⟶ N), W φ →
      W (T.map ((𝟙 (o.obj (A.obj a)), φ) : (o.obj (A.obj a), M) ⟶ (o.obj (A.obj a), N)))) :
    NatEquiv (nerveMap (A.prod (B ⋙ t) ⋙ T' ⋙ o) ≫ l) (nerveMap ((A ⋙ o).prod B ⋙ T) ≫ l) :=
  natEquiv_trans (natEquiv_nerveMap_comp_of_app hl (G := (A ⋙ o).prod (B ⋙ t ⋙ o) ⋙ T)
      (Functor.whiskerLeft (A.prod (B ⋙ t)) τ) fun _ ↦ hτ _)
    (natEquiv_trans (natEquiv_nerveMap_comp_of_app hl (G := (A ⋙ o).prod (B ⋙ S) ⋙ T)
        (Functor.whiskerRight (NatTrans.prod (𝟙 (A ⋙ o)) (Functor.whiskerLeft B ρ)) T)
        fun p ↦ hT p.1 _ (hρ _))
      (natEquiv_symm (natEquiv_nerveMap_comp_of_app hl (F := (A ⋙ o).prod B ⋙ T)
        (Functor.whiskerRight (NatTrans.prod (𝟙 (A ⋙ o)) (Functor.whiskerLeft B σ)) T)
        fun p ↦ hT p.1 _ (hσ _))))

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] [HasZeroMorphisms A]
  [HasZeroMorphisms B] [CategoryWithHomology A] [CategoryWithHomology B]

/-- The projection formula for functors joined by quasi-isomorphisms. -/
theorem natEquiv_projection {KX KY : Type (u + 1)} [Category.{u} KX] [Category.{u} KY]
    {D : SSet.{u + 1}} [Quasicategory D] {l : nerve (CochainComplex B ℤ) ⟶ D}
    (hl : ∀ e, nerveEdges (HomologicalComplex.quasiIso B (.up ℤ)) e →
      D.IsInvertibleEdge (l.app _ e))
    -- tensor products
    {TX : CochainComplex A ℤ → CochainComplex A ℤ ⥤ CochainComplex A ℤ}
    {mX : ∀ {G G' L L' : HomologicalComplex A (.up ℤ)}, (G ⟶ G') → (L ⟶ L') →
      ((TX G).obj L ⟶ (TX G').obj L')}
    {iX : ∀ G L : HomologicalComplex A (.up ℤ), mX (𝟙 G) (𝟙 L) = 𝟙 ((TX G).obj L)}
    {cX : ∀ {G G' G'' L L' L'' : HomologicalComplex A (.up ℤ)} (g : G ⟶ G') (g' : G' ⟶ G'')
      (φ : L ⟶ L') (φ' : L' ⟶ L''), mX (g ≫ g') (φ ≫ φ') = mX g φ ≫ mX g' φ'}
    {TY : CochainComplex B ℤ → CochainComplex B ℤ ⥤ CochainComplex B ℤ}
    {mY : ∀ {G G' L L' : HomologicalComplex B (.up ℤ)}, (G ⟶ G') → (L ⟶ L') →
      ((TY G).obj L ⟶ (TY G').obj L')}
    {iY : ∀ G L : HomologicalComplex B (.up ℤ), mY (𝟙 G) (𝟙 L) = 𝟙 ((TY G).obj L)}
    {cY : ∀ {G G' G'' L L' L'' : HomologicalComplex B (.up ℤ)} (g : G ⟶ G') (g' : G' ⟶ G'')
      (φ : L ⟶ L') (φ' : L' ⟶ L''), mY (g ≫ g') (φ ≫ φ') = mY g φ ≫ mY g' φ'}
    -- K-flat complexes
    {oX : KX ⥤ CochainComplex A ℤ} {TX' : KX × KX ⥤ KX}
    (τX : TX' ⋙ oX ≅ oX.prod oX ⋙ ofPairs (fun G L ↦ (TX G).obj L) mX iX cX)
    {oY : KY ⥤ CochainComplex B ℤ} {TY' : KY × KY ⥤ KY}
    (τY : TY' ⋙ oY ≅ oY.prod oY ⋙ ofPairs (fun G L ↦ (TY G).obj L) mY iY cY)
    {p' : KY ⥤ KX} {P : B ⥤ A} [P.PreservesZeroMorphisms]
    (hp : p' ⋙ oX = oY ⋙ P.mapHomologicalComplex (.up ℤ))
    (hTX : ∀ a {M N : CochainComplex A ℤ} (φ : M ⟶ N), QuasiIso φ →
      QuasiIso (mX (𝟙 ((P.mapHomologicalComplex (.up ℤ)).obj (oY.obj a))) φ))
    (hTY : ∀ a {M N : CochainComplex B ℤ} (φ : M ⟶ N), QuasiIso φ →
      QuasiIso (mY (𝟙 (oY.obj a)) φ))
    -- replacements
    {tX : CochainComplex A ℤ ⥤ KX} {RX SX : CochainComplex A ℤ ⥤ CochainComplex A ℤ}
    (hRX : tX ⋙ oX = RX) {ρX : RX ⟶ SX} {σX : 𝟭 _ ⟶ SX}
    (hρX : ∀ M, QuasiIso (ρX.app M)) (hσX : ∀ M, QuasiIso (σX.app M))
    {tY : CochainComplex B ℤ ⥤ KY} {RY SY : CochainComplex B ℤ ⥤ CochainComplex B ℤ}
    (hRY : tY ⋙ oY = RY) {ρY : RY ⟶ SY} {σY : 𝟭 _ ⟶ SY}
    (hρY : ∀ M, QuasiIso (ρY.app M)) (hσY : ∀ M, QuasiIso (σY.app M))
    -- the direct image
    {Q : CochainComplex A ℤ ⥤ CochainComplex A ℤ} {r : A ⥤ B} [r.PreservesZeroMorphisms]
    (hQ : ∀ {M N : CochainComplex A ℤ} (φ : M ⟶ N) [QuasiIso φ],
      QuasiIso ((r.mapHomologicalComplex (.up ℤ)).map (Q.map φ)))
    {γ : 𝟭 _ ⟶ Q} (hγ : ∀ M, QuasiIso (γ.app M))
    (hγ' : ∀ G L, QuasiIso ((r.mapHomologicalComplex (.up ℤ)).map
      (γ.app ((TX ((P.mapHomologicalComplex (.up ℤ)).obj (oY.obj G))).obj (Q.obj L)))))
    {π : ∀ (G : CochainComplex B ℤ) (L : CochainComplex A ℤ),
      (TY G).obj ((r.mapHomologicalComplex (.up ℤ)).obj L) ⟶ (r.mapHomologicalComplex (.up ℤ)).obj
        ((TX ((P.mapHomologicalComplex (.up ℤ)).obj G)).obj L)}
    (nπ : ∀ {G G' : HomologicalComplex B (.up ℤ)} (g : G ⟶ G')
      {L L' : HomologicalComplex A (.up ℤ)} (φ : L ⟶ L'),
      mY g ((r.mapHomologicalComplex (.up ℤ)).map φ) ≫ π G' L' =
        π G L ≫ (r.mapHomologicalComplex (.up ℤ)).map
          (mX ((P.mapHomologicalComplex (.up ℤ)).map g) φ))
    (hπ : ∀ G L, IsIso (π (oY.obj G) (Q.obj L))) :
    NatEquiv (nerveMap (p'.prod tX ⋙ TX' ⋙ oX ⋙ Q ⋙ r.mapHomologicalComplex (.up ℤ)) ≫ l)
      (nerveMap ((𝟭 KY).prod ((Q ⋙ r.mapHomologicalComplex (.up ℤ)) ⋙ tY) ⋙ TY' ⋙ oY) ≫ l) := by
  subst hRX hRY
  let r' := r.mapHomologicalComplex (.up ℤ)
  let p := P.mapHomologicalComplex (.up ℤ)
  let T := ofPairs (fun G L ↦ (TX G).obj L) mX iX cX
  have hl' (e) (he : nerveEdges (HomologicalComplex.quasiIso A (.up ℤ)) e) :
      D.IsInvertibleEdge ((nerveMap (Q ⋙ r') ≫ l).app _ e) :=
    hl ((nerveMap (Q ⋙ r')).app _ e)
      (have : QuasiIso (e : ComposableArrows _ 1).hom := he
      hQ (e : ComposableArrows _ 1).hom)
  have hTX' (a) {M N : CochainComplex A ℤ} (φ : M ⟶ N) (hφ : QuasiIso φ) :
      QuasiIso (mX (𝟙 (oX.obj (p'.obj a))) φ) := by
    rw [show oX.obj (p'.obj a) = p.obj (oY.obj a) from congrArg (fun F ↦ F.obj a) hp]
    exact hTX a φ hφ
  refine natEquiv_trans (natEquiv_tensor_replacement hl' hρX hσX (τ := τX.hom)
    (fun q ↦ (inferInstance : QuasiIso (τX.hom.app q))) p' (𝟭 _) hTX') (natEquiv_trans
      (natEquiv_nerveMap_comp_of_app hl' (G := (p' ⋙ oX).prod Q ⋙ T)
        (Functor.whiskerRight (NatTrans.prod (𝟙 (p' ⋙ oX)) γ) _) fun q ↦ hTX' q.1 _ (hγ _)) ?_)
  rw [hp]
  refine natEquiv_symm (natEquiv_trans (natEquiv_tensor_replacement hl hρY hσY (τ := τY.hom)
    (fun q ↦ (inferInstance : QuasiIso (τY.hom.app q))) (𝟭 KY) (Q ⋙ r') hTY) ?_)
  exact natEquiv_trans (natEquiv_nerveMap_comp_of_app hl
      (F := oY.prod (Q ⋙ r') ⋙ ofPairs (fun G L ↦ (TY G).obj L) mY iY cY)
      (G := (oY ⋙ p).prod Q ⋙ T ⋙ r')
      { app q := π (oY.obj q.1) (Q.obj q.2)
        naturality _ _ φ := nπ (oY.map φ.1) (Q.map φ.2) }
      fun q ↦ have := hπ q.1 q.2; (inferInstance : QuasiIso (π (oY.obj q.1) (Q.obj q.2))))
    (natEquiv_nerveMap_comp_of_app hl (F := (oY ⋙ p).prod Q ⋙ T ⋙ r')
      (G := ((oY ⋙ p).prod Q ⋙ T) ⋙ Q ⋙ r')
      (Functor.whiskerLeft ((oY ⋙ p).prod Q ⋙ T) (Functor.whiskerRight γ r'))
      fun q ↦ hγ' q.1 q.2)

end Chain

section Projection

variable [X.IsSeparated] [Y.IsSeparated] {ι : Type u} [LinearOrder ι] [Fintype ι]
  {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (hUcov : ⨆ i, U i = ⊤)
  {κ : Type u} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
  (hV : ∀ i, IsAffineOpen (V i)) (hVcov : ⨆ i, V i = ⊤)
  {ι' : Type} [LinearOrder ι'] [Fintype ι'] (U' : ι' → X.Opens)
  [∀ s : Finset ι', QuasiCompact (s.inf U').ι]
  (hUi : ∀ s : Finset ι', s.Nonempty → IsAffineHom (s.inf U').ι)
  (hUf : ∀ s : Finset ι', s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U' ⊓ f ⁻¹ᵁ W))
  (hU'cov : ⨆ i, U' i = ⊤)

include hUcov hVcov hUi hUf hU'cov in
/-- **The projection formula**, natural in both variables. -/
theorem areNaturallyEquivalent_projection {DX DY : SSet.{u + 1}} [Quasicategory DX]
    [Quasicategory DY] {locX : nerve (isKFlatQuasicoherent X).FullSubcategory ⟶ DX}
    {locY : nerve (isKFlatQuasicoherent Y).FullSubcategory ⟶ DY}
    (hlocX : IsLocalizationAt (nerveEdges (kFlatQuasiIso X)) locX)
    (hlocY : IsLocalizationAt (nerveEdges (kFlatQuasiIso Y)) locY)
    {L : DY ⟶ DX} {R : DX ⟶ DY} {TX : DX ⊗ DX ⟶ DX} {TY : DY ⊗ DY ⟶ DY}
    (hL : AreNaturallyEquivalent (locY ≫ L) (nerveMap (kFlatPullback f) ≫ locX))
    (hR : AreNaturallyEquivalent ((nerveMap (toKFlat hU) ≫ locX) ≫ R)
      (nerveMap (cechFunctor U' ⋙ (qcPushforward f).mapHomologicalComplex (.up ℤ)) ≫
        nerveMap (toKFlat hV) ≫ locY))
    (hTX : AreNaturallyEquivalent ((locX ⊗ₘ locX) ≫ TX)
      (nerveProdMap _ _ ≫ nerveMap (kFlatTensor X) ≫ locX))
    (hTY : AreNaturallyEquivalent ((locY ⊗ₘ locY) ≫ TY)
      (nerveProdMap _ _ ≫ nerveMap (kFlatTensor Y) ≫ locY)) :
    AreNaturallyEquivalent ((L ⊗ₘ 𝟙 DX) ≫ TX ≫ R) ((𝟙 DY ⊗ₘ R) ≫ TY) := by
  have hiX := isLocalizationAt_nerveMap_toKFlat hU hUcov hlocX
  have hiY := isLocalizationAt_nerveMap_toKFlat hV hVcov hlocY
  refine areNaturallyEquivalent_tensor_exchange hlocY (toKFlat hU) (toKFlat hV) hiX
    (kFlatPullback f) hL (ofKFlat X)
    (kFlat_roundTrip hU hUcov (D := ⟨DX, inferInstance⟩) (loc := ObjectProperty.homMk locX) hlocX)
    (ofKFlat Y)
    (kFlat_roundTrip hV hVcov (D := ⟨DY, inferInstance⟩) (loc := ObjectProperty.homMk locY) hlocY)
    _ hR _ hTY _ hTX (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv ?_)
  have hp : kFlatPullback f ⋙ ofKFlat X =
      ofKFlat Y ⋙ (qcPullback f).mapHomologicalComplex (.up ℤ) := rfl
  exact natEquiv_projection hiY.1 (TX := qcTensorLeft) (mX := qcTensorMap) (iX := qcTensorMap_id)
    (cX := qcTensorMap_comp) (TY := qcTensorLeft) (mY := qcTensorMap)
    (iY := qcTensorMap_id) (cY := qcTensorMap_comp) ofKFlatTensorIso ofKFlatTensorIso hp
    (fun G _ _ φ hφ ↦ quasiIso_qcTensorMap
      (G := ((qcPullback f).mapHomologicalComplex (.up ℤ)).obj ((ofKFlat Y).obj G))
      (qcKFlat_pullback f (qcKFlat_ofKFlat G)) φ hφ)
    (fun G _ _ φ hφ ↦ quasiIso_qcTensorMap (qcKFlat_ofKFlat G) φ hφ)
    (tX := toKFlat hU) rfl (quasiIso_kFlatReplacementToSections hU)
    (quasiIso_toSectionsReplacement hU hUcov)
    (tY := toKFlat hV) rfl (quasiIso_kFlatReplacementToSections hV)
    (quasiIso_toSectionsReplacement hV hVcov)
    (Q := cechFunctor U') (r := qcPushforward f)
    (quasiIso_map_cechFunctor_pushforward f U' hUf)
    (quasiIso_cechUnit_app U' hU'cov)
    (fun G L ↦ by
      have h := quasiIso_map_cechUnit_qcTensorLeft_cechFunctor f ((ofKFlat Y).obj G) U' hUi hUf L
      generalize qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj _) = T at h ⊢
      generalize (qcPushforward f).mapHomologicalComplex (.up ℤ) = r at h ⊢
      generalize cechUnit U' = γ at h ⊢
      generalize cechFunctor U' = Q at γ h ⊢
      as_aux_lemma => exact h)
    (π := projectionFormulaComplexHom f) (qcTensorMap_comp_projectionFormulaComplexHom f)
    (fun G L ↦ by
      have h := isIso_projectionFormulaComplexHom_cechFunctor f ((ofKFlat Y).obj G) U' hUi hUf L
      generalize projectionFormulaComplexHom f = π at h ⊢
      generalize (qcPushforward f).mapHomologicalComplex (.up ℤ) = r at π h ⊢
      generalize cechFunctor U' = Q at h ⊢
      generalize @qcTensorLeft Y = T, @qcTensorLeft X = T' at π h ⊢
      as_aux_lemma => exact h)

end Projection

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
