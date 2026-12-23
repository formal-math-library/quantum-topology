import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SupportedTensor
import Canon.Lemmas.Homology.MapBifunctorMap
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.KFlatModel
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor

/-!
# The projection formula on Čech resolutions

For `f : X ⟶ Y`, complexes of quasi-coherent modules `G` on `Y` and `L` on `X`, there is a natural
map `G ⊗ f_* L ⟶ f_* (f^* G ⊗ L)`. If `L` is the Čech resolution of a complex for a cover affine
over the base it is an isomorphism, and then `f^* G ⊗ L` is adapted to the direct image. Neither
needs K-flatness.

## Main definitions and results

* `Scheme.Modules.qcTensorMap`, `Scheme.Modules.qcTensorLeft`
* `Scheme.Modules.projectionFormulaComplexHom`
* `Scheme.Modules.isIso_projectionFormulaComplexHom_cechFunctor`
* `Scheme.Modules.quasiIso_map_cechUnit_qcTensorLeft_cechFunctor`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex

noncomputable section

-- one path to the instances on the integers, as in the files imported here: the kernel then
-- compares tensor products of complexes without unfolding them
attribute [local instance 10000] SemilatticeInf.toPartialOrder Lattice.toSemilatticeInf
  instLatticeInt

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.HomologicalComplex

section DegreewiseSplit

-- the zero morphisms are a variable of their own, so that the lemmas apply to every spelling of
-- them without unfolding
variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
  [hA : HasZeroMorphisms A] [hB : HasZeroMorphisms B] {K L M K' L' M' : CochainComplex A ℤ}

/-- A sequence of two maps of complexes that splits in each degree. -/
structure IsDegreewiseSplit (a : K ⟶ L) (b : L ⟶ M) : Prop where
  comp_eq_zero : a ≫ b = 0
  exists_splitting : ∀ n, ∃ (r : L.X n ⟶ K.X n) (s : M.X n ⟶ L.X n),
    a.f n ≫ r = 𝟙 _ ∧ s ≫ b.f n = 𝟙 _ ∧ r ≫ a.f n + b.f n ≫ s = 𝟙 _

namespace IsDegreewiseSplit

variable {a : K ⟶ L} {b : L ⟶ M} {a' : K' ⟶ L'} {b' : L' ⟶ M'}

/-- Additive functors keep degreewise split sequences. -/
lemma map (h : IsDegreewiseSplit a b) (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (hF : F.Additive) : IsDegreewiseSplit ((F.mapHomologicalComplex (.up ℤ)).map a)
      ((F.mapHomologicalComplex (.up ℤ)).map b) := by
  refine ⟨by rw [← Functor.map_comp, h.comp_eq_zero, Functor.map_zero], fun n ↦ ?_⟩
  obtain ⟨r, s, h₁, h₂, h₃⟩ := h.exists_splitting n
  refine ⟨F.map r, F.map s, ?_, ?_, ?_⟩
  · exact (F.map_comp _ _).symm.trans ((congr_arg _ h₁).trans (F.map_id _))
  · exact (F.map_comp _ _).symm.trans ((congr_arg _ h₂).trans (F.map_id _))
  · have := congr_arg F.map h₃
    rwa [F.map_add, F.map_comp, F.map_comp, F.map_id] at this

/-- In a map of degreewise split sequences that is invertible at both ends, the middle is
invertible. -/
theorem isIso_middle [Balanced A] [HasZeroObject A] (h : IsDegreewiseSplit a b)
    (h' : IsDegreewiseSplit a' b') {φ₁ : K ⟶ K'} {φ₂ : L ⟶ L'} {φ₃ : M ⟶ M'}
    (e₁ : a ≫ φ₂ = φ₁ ≫ a') (e₃ : b ≫ φ₃ = φ₂ ≫ b') (h₁ : IsIso φ₁) (h₃ : IsIso φ₃) :
    IsIso φ₂ := by
  obtain rfl : hA = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  have (n : ℤ) : IsIso (φ₂.f n) := by
    obtain ⟨r, s, hr, hs, hi⟩ := h.exists_splitting n
    obtain ⟨r', s', hr', hs', hi'⟩ := h'.exists_splitting n
    let φ : ShortComplex.mk a b h.comp_eq_zero ⟶ ShortComplex.mk a' b' h'.comp_eq_zero :=
      ⟨φ₁, φ₂, φ₃, e₁.symm, e₃.symm⟩
    have : IsIso ((eval A _ n).mapShortComplex.map φ).τ₁ :=
      inferInstanceAs (IsIso ((eval A _ n).map φ₁))
    have : IsIso ((eval A _ n).mapShortComplex.map φ).τ₃ :=
      inferInstanceAs (IsIso ((eval A _ n).map φ₃))
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ ((eval A _ n).mapShortComplex.map φ)
      (ShortComplex.Splitting.mk r s hr hs hi).shortExact
      (ShortComplex.Splitting.mk r' s' hr' hs' hi').shortExact
  exact Hom.isIso_of_components _

end IsDegreewiseSplit

end DegreewiseSplit

variable {A₁ A₂ A B₁ B₂ B : Type*} [Category A₁] [Category A₂] [Category A] [Category B₁]
  [Category B₂] [Category B] [Preadditive A₁] [Preadditive A₂] [Preadditive A] [Preadditive B₁]
  [Preadditive B₂] [Preadditive B] {F : A₁ ⥤ A₂ ⥤ A} [F.Additive]
  [∀ a, (F.obj a).Additive] {F' : B₁ ⥤ B₂ ⥤ B} [F'.Additive] [∀ b, (F'.obj b).Additive]
  (P : B ⥤ A) {G₁ : CochainComplex A₁ ℤ} {G₂ : CochainComplex A₂ ℤ} {L₁ : CochainComplex B₁ ℤ}
  {L₂ : CochainComplex B₂ ℤ} [HasMapBifunctor G₁ G₂ F (ComplexShape.up ℤ)]
  [HasMapBifunctor L₁ L₂ F' (ComplexShape.up ℤ)]
  (θ : ∀ p q, (F.obj (G₁.X p)).obj (G₂.X q) ⟶ P.obj ((F'.obj (L₁.X p)).obj (L₂.X q)))

/-- Maps on the summands commuting with both differentials give a map of total complexes. -/
theorem mapBifunctorDesc_map_d [P.Additive]
    (h₁ : ∀ p p' q, (F.map (G₁.d p p')).app (G₂.X q) ≫ θ p' q =
      θ p q ≫ P.map ((F'.map (L₁.d p p')).app (L₂.X q)))
    (h₂ : ∀ p q q', (F.obj (G₁.X p)).map (G₂.d q q') ≫ θ p q' =
      θ p q ≫ P.map ((F'.obj (L₁.X p)).map (L₂.d q q'))) (n m : ℤ) (hnm : n + 1 = m) :
    mapBifunctorDesc (fun p q h ↦ θ p q ≫
        P.map (ιMapBifunctor L₁ L₂ F' (ComplexShape.up ℤ) p q n h)) ≫
        P.map ((mapBifunctor L₁ L₂ F' (ComplexShape.up ℤ)).d n m) =
      (mapBifunctor G₁ G₂ F (ComplexShape.up ℤ)).d n m ≫ mapBifunctorDesc (fun p q h ↦ θ p q ≫
        P.map (ιMapBifunctor L₁ L₂ F' (ComplexShape.up ℤ) p q m h)) :=
  mapBifunctor.hom_ext fun p q (h : p + q = n) ↦ by
    have hp : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    have hq : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    rw [ι_mapBifunctorDesc_assoc, Category.assoc, ← Functor.map_comp, mapBifunctor.d_eq,
      mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
      mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, mapBifunctor.ι_D₁_assoc, mapBifunctor.ι_D₂_assoc,
      mapBifunctor.d₁_eq _ _ _ _ hp q m (by simp; omega),
      mapBifunctor.d₂_eq _ _ _ _ p hq m (by simp; omega),
      mapBifunctor.d₁_eq _ _ _ _ hp q m (by simp; omega),
      mapBifunctor.d₂_eq _ _ _ _ p hq m (by simp; omega)]
    simp only [Units.smul_def, Functor.map_add, Functor.map_zsmul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Functor.map_comp, Category.assoc, ι_mapBifunctorDesc,
      reassoc_of% h₁, reassoc_of% h₂, Preadditive.comp_add]

/-- Maps on the summands natural in both complexes give natural maps of total complexes. -/
theorem mapBifunctorMap_desc_map {G₁' : CochainComplex A₁ ℤ} {G₂' : CochainComplex A₂ ℤ}
    {L₁' : CochainComplex B₁ ℤ} {L₂' : CochainComplex B₂ ℤ}
    [HasMapBifunctor G₁' G₂' F (ComplexShape.up ℤ)] [HasMapBifunctor L₁' L₂' F' (ComplexShape.up ℤ)]
    (φ₁ : G₁ ⟶ G₁') (φ₂ : G₂ ⟶ G₂') (ψ₁ : L₁ ⟶ L₁') (ψ₂ : L₂ ⟶ L₂')
    (θ' : ∀ p q, (F.obj (G₁'.X p)).obj (G₂'.X q) ⟶ P.obj ((F'.obj (L₁'.X p)).obj (L₂'.X q)))
    (hθ : ∀ p q, ((F.map (φ₁.f p)).app (G₂.X q) ≫ (F.obj (G₁'.X p)).map (φ₂.f q)) ≫ θ' p q =
      θ p q ≫ P.map ((F'.map (ψ₁.f p)).app (L₂.X q) ≫ (F'.obj (L₁'.X p)).map (ψ₂.f q))) (n : ℤ) :
    (mapBifunctorMap φ₁ φ₂ F (ComplexShape.up ℤ)).f n ≫ mapBifunctorDesc (fun p q h ↦
        θ' p q ≫ P.map (ιMapBifunctor L₁' L₂' F' (ComplexShape.up ℤ) p q n h)) =
      mapBifunctorDesc (fun p q h ↦ θ p q ≫
          P.map (ιMapBifunctor L₁ L₂ F' (ComplexShape.up ℤ) p q n h)) ≫
        P.map ((mapBifunctorMap ψ₁ ψ₂ F' (ComplexShape.up ℤ)).f n) :=
  mapBifunctor.hom_ext fun p q h ↦ by
    rw [ι_mapBifunctorMap_assoc, ι_mapBifunctorDesc, ι_mapBifunctorDesc_assoc, Category.assoc,
      ← Functor.map_comp, ι_mapBifunctorMap, ← Category.assoc, ← Category.assoc, hθ,
      Category.assoc, ← Functor.map_comp, Category.assoc]

section DegreeMap

variable (F G₁) {G₂' G₂'' : CochainComplex A₂ ℤ} [HasMapBifunctor G₁ G₂' F (ComplexShape.up ℤ)]
  [HasMapBifunctor G₁ G₂'' F (ComplexShape.up ℤ)]

/-- The map in degree `n` of total complexes given by maps of the terms of the second complex,
compatible with the differentials or not. -/
def degreeMap (u : ∀ q, G₂.X q ⟶ G₂'.X q) (n : ℤ) :
    (mapBifunctor G₁ G₂ F (ComplexShape.up ℤ)).X n ⟶
      (mapBifunctor G₁ G₂' F (ComplexShape.up ℤ)).X n :=
  mapBifunctorDesc fun p q h ↦
    (F.obj (G₁.X p)).map (u q) ≫ ιMapBifunctor G₁ G₂' F (ComplexShape.up ℤ) p q n h

lemma degreeMap_comp (u : ∀ q, G₂.X q ⟶ G₂'.X q) (v : ∀ q, G₂'.X q ⟶ G₂''.X q) (n : ℤ) :
    degreeMap F G₁ u n ≫ degreeMap F G₁ v n = degreeMap F G₁ (fun q ↦ u q ≫ v q) n :=
  mapBifunctor.hom_ext fun p q h ↦ by simp [degreeMap]

lemma degreeMap_add (u v : ∀ q, G₂.X q ⟶ G₂'.X q) (n : ℤ) :
    degreeMap F G₁ u n + degreeMap F G₁ v n = degreeMap F G₁ (fun q ↦ u q + v q) n :=
  mapBifunctor.hom_ext fun p q h ↦ by
    simp [degreeMap, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

lemma degreeMap_id (n : ℤ) : degreeMap F G₁ (fun q ↦ 𝟙 (G₂.X q)) n = 𝟙 _ :=
  mapBifunctor.hom_ext fun p q h ↦ by simp [degreeMap]

lemma mapBifunctorMap_id_f {a : G₁ ⟶ G₁} (ha : a = 𝟙 G₁) (φ : G₂ ⟶ G₂') (n : ℤ) :
    (mapBifunctorMap a φ F (ComplexShape.up ℤ)).f n = degreeMap F G₁ φ.f n := by
  subst ha
  exact mapBifunctor.hom_ext fun p q h ↦ by simp [degreeMap]

end DegreeMap

end SatakeTheory.RankOne.HomologicalComplex

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-! ### Instances as single constants -/

theorem preservesZero_ι (X : Scheme.{u}) : (qcProp X).ι.PreservesZeroMorphisms :=
  inferInstance

theorem preservesZero_qcPullback (f : X ⟶ Y) : (qcPullback f).PreservesZeroMorphisms :=
  inferInstance

theorem preservesZero_qcPushforward (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    (qcPushforward f).PreservesZeroMorphisms :=
  inferInstance

attribute [local instance 10000] preservesZero_ι preservesZero_qcPullback
  preservesZero_qcPushforward

/-- The tensor product of two complexes of quasi-coherent modules has quasi-coherent terms. (The
property is named, so that the proofs for two complexes are compared through the complexes.) -/
theorem hasQuasicoherentTerms_tensorComplex (G L : CochainComplex (qcProp X).FullSubcategory ℤ) :
    hasQuasicoherentTerms X (tensorComplex (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj G)
      (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L)) :=
  isQuasicoherent_tensorComplex (fun n ↦ (G.X n).property) fun n ↦ (L.X n).property

section Lift

variable {K L M : CochainComplex X.Modules ℤ} {hK : hasQuasicoherentTerms X K}
  {hL : hasQuasicoherentTerms X L} {hM : hasQuasicoherentTerms X M}

/-- A map of complexes with quasi-coherent terms, as one of complexes of quasi-coherent modules. -/
def liftQuasicoherentMap (g : K ⟶ L) : liftQuasicoherent K hK ⟶ liftQuasicoherent L hL where
  f n := (qcProp X).homMk (g.f n)
  comm' i j _ := InducedCategory.hom_ext (g.comm i j)

/-- A lifted map equal to the identity is the identity. -/
theorem liftQuasicoherentMap_eq_id {g : K ⟶ K} (h : g = 𝟙 K) :
    liftQuasicoherentMap g = 𝟙 (liftQuasicoherent K hK) := by
  subst h; rfl

/-- A lifted map equal to a composite is a composite. -/
theorem liftQuasicoherentMap_eq_comp {g : K ⟶ L} {g' : L ⟶ M} {k : K ⟶ M} (h : k = g ≫ g') :
    liftQuasicoherentMap (hK := hK) (hL := hM) k =
      liftQuasicoherentMap (hL := hL) g ≫ liftQuasicoherentMap g' := by
  subst h; rfl

end Lift

section Tensor

variable {G G' G'' L L' L'' : CochainComplex (qcProp X).FullSubcategory ℤ}

/-- The tensor product of two maps of complexes of quasi-coherent modules. -/
def qcTensorMap (g : G ⟶ G') (φ : L ⟶ L') :
    liftQuasicoherent _ (hasQuasicoherentTerms_tensorComplex G L) ⟶
      liftQuasicoherent _ (hasQuasicoherentTerms_tensorComplex G' L') :=
  liftQuasicoherentMap (tensorComplexMap (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map g)
    (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ))

theorem qcTensorMap_id (G L : CochainComplex (qcProp X).FullSubcategory ℤ) :
    qcTensorMap (𝟙 G) (𝟙 L) = 𝟙 _ :=
  liftQuasicoherentMap_eq_id <| by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact mapBifunctorMap_id _ _ _ _

theorem qcTensorMap_comp (g : G ⟶ G') (g' : G' ⟶ G'') (φ : L ⟶ L') (φ' : L' ⟶ L'') :
    qcTensorMap (g ≫ g') (φ ≫ φ') = qcTensorMap g φ ≫ qcTensorMap g' φ' :=
  liftQuasicoherentMap_eq_comp <| by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact mapBifunctorMap_comp _ _ _ _ _ _

variable (G) in
/-- Tensoring a complex of quasi-coherent modules with a fixed one on the left. -/
def qcTensorLeft :
    CochainComplex (qcProp X).FullSubcategory ℤ ⥤ CochainComplex (qcProp X).FullSubcategory ℤ where
  obj L := liftQuasicoherent
    (tensorComplex (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj G)
      (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L))
    (hasQuasicoherentTerms_tensorComplex G L)
  map φ := qcTensorMap (𝟙 G) φ
  map_id L := qcTensorMap_id G L
  map_comp φ ψ := (congrArg (qcTensorMap · (φ ≫ ψ)) (Category.comp_id (𝟙 G)).symm).trans
    (qcTensorMap_comp _ _ _ _)

end Tensor

section Degreewise

variable (G : CochainComplex (qcProp X).FullSubcategory ℤ)
  {L L' L'' : CochainComplex (qcProp X).FullSubcategory ℤ}

/-- The map in degree `n` of tensor products given by maps in all degrees, compatible with the
differentials or not. -/
def qcTensorDegreeMap (u : ∀ q, L.X q ⟶ L'.X q) (n : ℤ) :
    ((qcTensorLeft G).obj L).X n ⟶ ((qcTensorLeft G).obj L').X n :=
  (qcProp X).homMk <| HomologicalComplex.degreeMap (tensorFunctor X)
    (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj G)
    (G₂ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L)
    (G₂' := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L') (fun q ↦ (u q).hom) n

/-- The degree maps compose. -/
lemma qcTensorDegreeMap_comp (u : ∀ q, L.X q ⟶ L'.X q) (v : ∀ q, L'.X q ⟶ L''.X q) (n : ℤ) :
    qcTensorDegreeMap G u n ≫ qcTensorDegreeMap G v n =
      qcTensorDegreeMap G (fun q ↦ u q ≫ v q) n :=
  InducedCategory.hom_ext <| HomologicalComplex.degreeMap_comp (tensorFunctor X)
    (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj G)
    (G₂ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L)
    (G₂' := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L')
    (G₂'' := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L'')
    (fun q ↦ (u q).hom) (fun q ↦ (v q).hom) n

/-- The degree maps are additive. -/
lemma qcTensorDegreeMap_add (u v : ∀ q, L.X q ⟶ L'.X q) (n : ℤ) :
    qcTensorDegreeMap G u n + qcTensorDegreeMap G v n =
      qcTensorDegreeMap G (fun q ↦ u q + v q) n :=
  InducedCategory.hom_ext <| HomologicalComplex.degreeMap_add (tensorFunctor X)
    (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj G)
    (G₂ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L)
    (G₂' := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L')
    (fun q ↦ (u q).hom) (fun q ↦ (v q).hom) n

/-- The degree maps of identities are identities. -/
lemma qcTensorDegreeMap_id (u : ∀ q, L.X q ⟶ L.X q) (hu : ∀ q, u q = 𝟙 _) (n : ℤ) :
    qcTensorDegreeMap G u n = 𝟙 _ := by
  obtain rfl : u = fun q ↦ 𝟙 _ := funext hu
  exact InducedCategory.hom_ext <| HomologicalComplex.degreeMap_id (tensorFunctor X)
    (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj G)
    (G₂ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L) n

/-- Tensoring a map of complexes is given by its degree maps. -/
lemma qcTensorLeft_map_f (φ : L ⟶ L') (n : ℤ) :
    ((qcTensorLeft G).map φ).f n = qcTensorDegreeMap G φ.f n :=
  InducedCategory.hom_ext <| HomologicalComplex.mapBifunctorMap_id_f (tensorFunctor X)
    (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj G) (CategoryTheory.Functor.map_id _ _)
    (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ) n

/-- Tensoring preserves degreewise split sequences. -/
lemma isDegreewiseSplit_qcTensorLeft {a : L ⟶ L'} {b : L' ⟶ L''}
    (h : HomologicalComplex.IsDegreewiseSplit a b) :
    HomologicalComplex.IsDegreewiseSplit ((qcTensorLeft G).map a) ((qcTensorLeft G).map b) where
  comp_eq_zero := by
    rw [← Functor.map_comp, h.comp_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun p ↦ InducedCategory.hom_ext
      (mapBifunctor.hom_ext fun c d e ↦ ?_)
    refine (ι_mapBifunctorMap _ _ _ _ c d p e).trans ?_
    simp
  exists_splitting n := by
    choose r s hr hs hi using h.exists_splitting
    refine ⟨qcTensorDegreeMap G r n, qcTensorDegreeMap G s n, ?_, ?_, ?_⟩
    · rw [qcTensorLeft_map_f, qcTensorDegreeMap_comp]
      exact qcTensorDegreeMap_id G _ hr n
    · rw [qcTensorLeft_map_f, qcTensorDegreeMap_comp]
      exact qcTensorDegreeMap_id G _ hs n
    · rw [qcTensorLeft_map_f, qcTensorLeft_map_f, qcTensorDegreeMap_comp, qcTensorDegreeMap_comp,
        qcTensorDegreeMap_add]
      exact qcTensorDegreeMap_id G _ hi n

end Degreewise

/-- A map out of a coproduct to the image of a coproduct given by isomorphisms on the summands is
an isomorphism if the functor preserves the coproduct. -/
lemma isIso_sigmaDesc_comp_map {J : Type} (F : X.Modules ⥤ Y.Modules) {A : J → Y.Modules}
    {T : J → X.Modules} [PreservesColimit (Discrete.functor T) F] (u : ∀ j, A j ⟶ F.obj (T j))
    [∀ j, IsIso (u j)] : IsIso (Sigma.desc fun j ↦ u j ≫ F.map (Sigma.ι T j)) := by
  have h : (Sigma.desc fun j ↦ u j ≫ F.map (Sigma.ι T j)) =
      Limits.Sigma.map u ≫ sigmaComparison F T :=
    Sigma.hom_ext _ _ fun j ↦ by simp
  rw [h]
  infer_instance

variable (f : X ⟶ Y)

-- a commutative square as an ordinary definition: the kernel then compares two of them object by
-- object and map by map
private def Square {C : Type*} [Category C] {A A' B B' : C} (a : A ⟶ A') (b : A' ⟶ B') (c : A ⟶ B)
    (d : B ⟶ B') : Prop :=
  a ≫ b = c ≫ d

section TensorComplexDesc

-- the complexes are variables here, so that type checking never unfolds their tensor products
variable {G₁ G₁' G₂ G₂' : CochainComplex Y.Modules ℤ} {L₁ L₁' L₂ L₂' : CochainComplex X.Modules ℤ}

/-- The map of tensor products in degree `n` with given maps on the summands. -/
def tensorComplexDesc (θ : ∀ p q, Modules.tensorObj (G₁.X p) (G₂.X q) ⟶
    (pushforward f).obj (Modules.tensorObj (L₁.X p) (L₂.X q))) (n : ℤ) :
    (tensorComplex G₁ G₂).X n ⟶ (pushforward f).obj ((tensorComplex L₁ L₂).X n) :=
  mapBifunctorDesc (F := tensorFunctor Y) fun p q h ↦ θ p q ≫ (pushforward f).map
    (ιMapBifunctor L₁ L₂ (tensorFunctor X) (ComplexShape.up ℤ) p q n h)

/-- Maps on the summands commuting with the differentials give a map of tensor products. -/
theorem tensorComplexDesc_comp_d (θ : ∀ p q, Modules.tensorObj (G₁.X p) (G₂.X q) ⟶
      (pushforward f).obj (Modules.tensorObj (L₁.X p) (L₂.X q)))
    (h₁ : ∀ p p' q, tensorMap (G₁.d p p') (𝟙 (G₂.X q)) ≫ θ p' q =
      θ p q ≫ (pushforward f).map (tensorMap (L₁.d p p') (𝟙 (L₂.X q))))
    (h₂ : ∀ p q q', tensorMap (𝟙 (G₁.X p)) (G₂.d q q') ≫ θ p q' =
      θ p q ≫ (pushforward f).map (tensorMap (𝟙 (L₁.X p)) (L₂.d q q'))) (n m : ℤ)
    (hnm : n + 1 = m) :
    tensorComplexDesc f θ n ≫ (pushforward f).map ((tensorComplex L₁ L₂).d n m) =
      (tensorComplex G₁ G₂).d n m ≫ tensorComplexDesc f θ m :=
  HomologicalComplex.mapBifunctorDesc_map_d (pushforward f) (F := tensorFunctor Y)
    (F' := tensorFunctor X) θ h₁ h₂ n m hnm

/-- Maps on the summands natural in both complexes give natural maps of tensor products. -/
theorem tensorComplexMap_comp_tensorComplexDesc (φ₁ : G₁ ⟶ G₁') (φ₂ : G₂ ⟶ G₂') (ψ₁ : L₁ ⟶ L₁')
    (ψ₂ : L₂ ⟶ L₂')
    {θ : ∀ p q, Modules.tensorObj (G₁.X p) (G₂.X q) ⟶
      (pushforward f).obj (Modules.tensorObj (L₁.X p) (L₂.X q))}
    {θ' : ∀ p q, Modules.tensorObj (G₁'.X p) (G₂'.X q) ⟶
      (pushforward f).obj (Modules.tensorObj (L₁'.X p) (L₂'.X q))}
    (hθ : ∀ p q, tensorMap (φ₁.f p) (φ₂.f q) ≫ θ' p q =
      θ p q ≫ (pushforward f).map (tensorMap (ψ₁.f p) (ψ₂.f q))) (n : ℤ) :
    (tensorComplexMap φ₁ φ₂).f n ≫ tensorComplexDesc f θ' n =
      tensorComplexDesc f θ n ≫ (pushforward f).map ((tensorComplexMap ψ₁ ψ₂).f n) := by
  have e {X : Scheme.{u}} {M M' N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
      tensorMap a b = ((tensorFunctor X).map a).app N ≫ ((tensorFunctor X).obj M').map b :=
    (congrArg₂ tensorMap (Category.comp_id a) (Category.id_comp b)).symm.trans
      (tensorMap_comp _ _ _ _)
  exact HomologicalComplex.mapBifunctorMap_desc_map (pushforward f) (F := tensorFunctor Y)
    (F' := tensorFunctor X) θ φ₁ φ₂ ψ₁ ψ₂ θ' (fun p q ↦ by rw [← e, ← e, hθ]) n

private def TensorSquare {M M' N N' : Y.Modules} {P P' Q Q' : X.Modules}
    (θ : Modules.tensorObj M N ⟶ (pushforward f).obj (Modules.tensorObj P Q))
    (θ' : Modules.tensorObj M' N' ⟶ (pushforward f).obj (Modules.tensorObj P' Q'))
    (a : M ⟶ M') (b : N ⟶ N') (c : P ⟶ P') (d : Q ⟶ Q') : Prop :=
  tensorMap a b ≫ θ' = θ ≫ (pushforward f).map (tensorMap c d)

private theorem comp_d_of_tensorSquare {θ : ∀ p q, Modules.tensorObj (G₁.X p) (G₂.X q) ⟶
      (pushforward f).obj (Modules.tensorObj (L₁.X p) (L₂.X q))}
    (h₁ : ∀ p p' q, TensorSquare f (θ p q) (θ p' q) (G₁.d p p') (𝟙 _) (L₁.d p p') (𝟙 _))
    (h₂ : ∀ p q q', TensorSquare f (θ p q) (θ p q') (𝟙 _) (G₂.d q q') (𝟙 _) (L₂.d q q'))
    (n m : ℤ) (hnm : n + 1 = m) :
    tensorComplexDesc f θ n ≫ (pushforward f).map ((tensorComplex L₁ L₂).d n m) =
      (tensorComplex G₁ G₂).d n m ≫ tensorComplexDesc f θ m :=
  tensorComplexDesc_comp_d f θ h₁ h₂ n m hnm

private theorem map_comp_of_tensorSquare {φ₁ : G₁ ⟶ G₁'} {φ₂ : G₂ ⟶ G₂'} {ψ₁ : L₁ ⟶ L₁'}
    {ψ₂ : L₂ ⟶ L₂'}
    {θ : ∀ p q, Modules.tensorObj (G₁.X p) (G₂.X q) ⟶
      (pushforward f).obj (Modules.tensorObj (L₁.X p) (L₂.X q))}
    {θ' : ∀ p q, Modules.tensorObj (G₁'.X p) (G₂'.X q) ⟶
      (pushforward f).obj (Modules.tensorObj (L₁'.X p) (L₂'.X q))}
    (hθ : ∀ p q, TensorSquare f (θ p q) (θ' p q) (φ₁.f p) (φ₂.f q) (ψ₁.f p) (ψ₂.f q)) (n : ℤ) :
    (tensorComplexMap φ₁ φ₂).f n ≫ tensorComplexDesc f θ' n =
      tensorComplexDesc f θ n ≫ (pushforward f).map ((tensorComplexMap ψ₁ ψ₂).f n) :=
  tensorComplexMap_comp_tensorComplexDesc f φ₁ φ₂ ψ₁ ψ₂ hθ n

end TensorComplexDesc

private theorem tensorSquare_map {M M' : Y.Modules} {N N' : X.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    TensorSquare f (projectionFormulaHom f M N) (projectionFormulaHom f M' N') a
      ((pushforward f).map b) ((Modules.pullback f).map a) b :=
  projectionFormulaHom_naturality f a b

private theorem tensorSquare_left {M M' : Y.Modules} (a : M ⟶ M') (N : X.Modules) :
    TensorSquare f (projectionFormulaHom f M N) (projectionFormulaHom f M' N) a (𝟙 _)
      ((Modules.pullback f).map a) (𝟙 _) := by
  rw [← CategoryTheory.Functor.map_id (pushforward f) N]
  exact tensorSquare_map f a (𝟙 N)

private theorem tensorSquare_right (M : Y.Modules) {N N' : X.Modules} (b : N ⟶ N') :
    TensorSquare f (projectionFormulaHom f M N) (projectionFormulaHom f M N') (𝟙 _)
      ((pushforward f).map b) (𝟙 _) b := by
  rw [← CategoryTheory.Functor.map_id (Modules.pullback f) M]
  exact tensorSquare_map f (𝟙 M) b

variable [QuasiCompact f] [QuasiSeparated f]

/-- The projection formula map in degree `n`. -/
def projectionFormulaComplexX (G : CochainComplex (qcProp Y).FullSubcategory ℤ)
    (L : CochainComplex (qcProp X).FullSubcategory ℤ) (n : ℤ) :
    (tensorComplex (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj G)
      (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L))).X n ⟶
      (pushforward f).obj ((tensorComplex (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G))
        (((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L)).X n) :=
  tensorComplexDesc f
      (G₁ := ((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj G)
      (G₂ := ((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L))
      (L₁ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G))
      (L₂ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L)
      (fun p q ↦ projectionFormulaHom f (G.X p).obj (L.X q).obj) n

/-- **The projection formula map** `G ⊗ f_* L ⟶ f_* (f^* G ⊗ L)` of complexes. -/
def projectionFormulaComplexHom (G : CochainComplex (qcProp Y).FullSubcategory ℤ)
    (L : CochainComplex (qcProp X).FullSubcategory ℤ) :
    (qcTensorLeft G).obj (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L) ⟶
      ((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj
        ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj L) where
  f n := (qcProp Y).homMk (projectionFormulaComplexX f G L n)
  comm' n m (hnm : n + 1 = m) := InducedCategory.hom_ext <| comp_d_of_tensorSquare f
      (G₁ := ((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj G)
      (G₂ := ((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcPushforward f).mapHomologicalComplex (.up ℤ)).obj L))
      (L₁ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj
        (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G))
      (L₂ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).obj L)
      (fun p p' q ↦ tensorSquare_left f (G.d p p').hom (L.X q).obj)
      (fun p q q' ↦ tensorSquare_right f (G.X p).obj (L.d q q').hom) n m hnm

/-- The projection formula map is natural in both complexes. -/
lemma qcTensorMap_comp_projectionFormulaComplexHom
    {G G' : CochainComplex (qcProp Y).FullSubcategory ℤ} (g : G ⟶ G')
    {L L' : CochainComplex (qcProp X).FullSubcategory ℤ} (φ : L ⟶ L') :
    qcTensorMap g (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map φ) ≫
        projectionFormulaComplexHom f G' L' =
      projectionFormulaComplexHom f G L ≫ ((qcPushforward f).mapHomologicalComplex (.up ℤ)).map
        (qcTensorMap (((qcPullback f).mapHomologicalComplex (.up ℤ)).map g) φ) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ InducedCategory.hom_ext <| map_comp_of_tensorSquare f
    (φ₁ := ((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).map g)
    (φ₂ := ((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).map
      (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map φ))
    (ψ₁ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map
      (((qcPullback f).mapHomologicalComplex (.up ℤ)).map g))
    (ψ₂ := ((qcProp X).ι.mapHomologicalComplex (.up ℤ)).map φ)
    (fun p q ↦ tensorSquare_map f (g.f p).hom (φ.f q).hom) n

/-- The projection formula map is natural in the complex on the source. -/
lemma projectionFormulaComplexHom_naturality (G : CochainComplex (qcProp Y).FullSubcategory ℤ)
    {L L' : CochainComplex (qcProp X).FullSubcategory ℤ} (φ : L ⟶ L') :
    (qcTensorLeft G).map (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map φ) ≫
        projectionFormulaComplexHom f G L' =
      projectionFormulaComplexHom f G L ≫ ((qcPushforward f).mapHomologicalComplex (.up ℤ)).map
        ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).map φ) := by
  have h : Square _ _ _ _ := (qcTensorMap_comp_projectionFormulaComplexHom f (𝟙 G) φ).trans
    (congrArg (fun u ↦ projectionFormulaComplexHom f G L ≫
      ((qcPushforward f).mapHomologicalComplex (.up ℤ)).map (qcTensorMap u φ))
        (CategoryTheory.Functor.map_id _ G))
  have h' : Square ((qcTensorLeft G).map (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map φ))
      _ _ (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map
        ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).map φ)) := h
  exact h'

variable (G : CochainComplex (qcProp Y).FullSubcategory ℤ)

/-- Where the terms are supported in an open affine over the base, the projection formula map is
invertible. -/
lemma isIso_projectionFormulaComplexHom_of_supported {D : X.Opens} [IsAffineHom D.ι]
    (hD : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ f ⁻¹ᵁ W))
    (L : CochainComplex (qcProp X).FullSubcategory ℤ)
    (hL : ∀ n, ∀ W : X.Opens, Function.Bijective ((L.X n).obj.res (inf_le_left : W ⊓ D ≤ W))) :
    IsIso (projectionFormulaComplexHom f G L) := by
  have (n : ℤ) : IsIso ((projectionFormulaComplexHom f G L).f n) := by
    let T := fun i : ↥((ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)) ⁻¹' {n}) ↦ Modules.tensorObj ((Modules.pullback f).obj (G.X i.1.1).obj)
        (L.X i.1.2).obj
    have hqc (i) : (T i).IsQuasicoherent :=
      have := isQuasicoherent_pullback_obj f (G.X i.1.1).obj
      isQuasicoherent_tensorObj _ _
    have := @preservesColimit_pushforward_of_supported X Y D _ T hqc f _ _ _ hD fun i ↦
      have := isQuasicoherent_pullback_obj f (G.X i.1.1).obj
      bijective_res_tensorObj_of_supported _ _ (hL _)
    have : IsIso (projectionFormulaComplexX f G L n) :=
      @isIso_sigmaDesc_comp_map X Y _ (pushforward f) _ T _
        (fun i ↦ projectionFormulaHom f (G.X i.1.1).obj (L.X i.1.2).obj)
        fun i ↦ isIso_projectionFormulaHom_of_supported f _ _ hD (hL _)
    have : IsIso ((qcProp Y).ι.map ((projectionFormulaComplexHom f G L).f n)) := this
    exact isIso_of_fully_faithful (qcProp Y).ι _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The terms of a tensor product with a supported complex are supported. -/
lemma bijective_res_qcTensorLeft_of_supported {D : X.Opens} [IsAffineHom D.ι]
    (G L : CochainComplex (qcProp X).FullSubcategory ℤ)
    (hL : ∀ n, ∀ W : X.Opens, Function.Bijective ((L.X n).obj.res (inf_le_left : W ⊓ D ≤ W)))
    (n : ℤ) (W : X.Opens) :
    Function.Bijective (((qcTensorLeft G).obj L).X n |>.obj.res (inf_le_left : W ⊓ D ≤ W)) :=
  @bijective_res_sigma_of_supported _ _ _ (fun i : ↥((ComplexShape.π (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⁻¹' {n}) ↦ Modules.tensorObj (G.X i.1.1).obj
      (L.X i.1.2).obj)
    (fun _ ↦ isQuasicoherent_tensorObj _ _) _
    (fun _ ↦ bijective_res_tensorObj_of_supported _ _ (hL _)) W

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]

private theorem isDegreewiseSplit_of_splitting {A : Type*} [Category A] [Preadditive A]
    (S : ShortComplex (CochainComplex A ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval A (.up ℤ) n)).Splitting) :
    HomologicalComplex.IsDegreewiseSplit S.f S.g :=
  ⟨S.zero, fun n ↦ ⟨(σ n).r, (σ n).s, (σ n).f_r, (σ n).s_g, (σ n).id⟩⟩

/-- The projection formula and adaptedness pass to degreewise split extensions. -/
lemma isIso_and_quasiIso_of_split {K₁ K₂ K₃ : CochainComplex (qcProp X).FullSubcategory ℤ}
    {a : K₁ ⟶ K₂} {b : K₂ ⟶ K₃} (h : HomologicalComplex.IsDegreewiseSplit a b) {V : X.Opens}
    (h₁ : IsIso (projectionFormulaComplexHom f G K₁) ∧
      QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app
        ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj K₁))))
    (h₃ : IsIso (projectionFormulaComplexHom f G K₃) ∧
      QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app
        ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj K₃)))) :
    IsIso (projectionFormulaComplexHom f G K₂) ∧
      QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app
        ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj K₂))) := by
  have h' := isDegreewiseSplit_qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G) h
  refine ⟨(isDegreewiseSplit_qcTensorLeft G (h.map (qcPushforward f) inferInstance)).isIso_middle
    (h'.map (qcPushforward f) inferInstance) (projectionFormulaComplexHom_naturality f G a)
    (projectionFormulaComplexHom_naturality f G b) h₁.1 h₃.1, ?_⟩
  choose r s hr hs hi using h'.exists_splitting
  exact quasiIso_sections_cechUnit_of_splitting U (S := ShortComplex.mk _ _ h'.comp_eq_zero)
    (fun n ↦ ⟨r n, s n, hr n, hs n, hi n⟩) h₁.2 h₃.2

/-- **The projection formula and adaptedness** for totalisations of systems supported in
intersections of the cover. -/
lemma isIso_and_quasiIso_of_total {F : Finset (Finset ι)}
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
    (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
    (hF : AlternatingCech.IsUpperFamily F)
    (K : Finset ι ⥤ CochainComplex (qcProp X).FullSubcategory ℤ)
    (hne : ∀ s ∈ F, s.Nonempty)
    (hK : ∀ s ∈ F, ∀ n (W : X.Opens),
      Function.Bijective (((K.obj s).X n).obj.res (inf_le_left : W ⊓ s.inf U ≤ W))) (V : X.Opens) :
    IsIso (projectionFormulaComplexHom f G (AlternatingCech.total K hF)) ∧
      QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app
        ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj
          (AlternatingCech.total K hF)))) := by
  let T := qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne'
    · have hz (p : ℤ) : IsZero ((AlternatingCech.total K hF).X p) :=
        (IsZero.iff_id_eq_zero _).2
          (AlternatingCech.hom_ext fun s hs ↦ absurd hs (Finset.notMem_empty s))
      have hzT (p : ℤ) : IsZero ((T.obj (AlternatingCech.total K hF)).X p) := by
        refine (IsZero.iff_id_eq_zero _).2
          (InducedCategory.hom_ext (mapBifunctor.hom_ext fun a b h ↦ ?_))
        exact IsZero.eq_of_src (((tensorFunctor X).obj _).map_isZero
          ((qcProp X).ι.map_isZero (hz b))) _ _
      have hzS (p : ℤ) : IsZero (((qcTensorLeft G).obj (((qcPushforward f).mapHomologicalComplex
          (.up ℤ)).obj (AlternatingCech.total K hF))).X p) := by
        refine (IsZero.iff_id_eq_zero _).2
          (InducedCategory.hom_ext (mapBifunctor.hom_ext fun a b h ↦ ?_))
        exact IsZero.eq_of_src (((tensorFunctor Y).obj _).map_isZero
          ((qcProp Y).ι.map_isZero ((qcPushforward f).map_isZero (hz b)))) _ _
      have hzC (p : ℤ) : IsZero (((cechFunctor U).obj (T.obj (AlternatingCech.total K hF))).X p) :=
        (IsZero.iff_id_eq_zero _).2 (AlternatingCech.hom_ext fun s _ q _ ↦
          (((qcCechSystem U).flip.obj s).map_isZero (hzT q)).eq_of_tgt _ _)
      refine ⟨?_, ?_⟩
      · have (p : ℤ) : IsIso ((projectionFormulaComplexHom f G (AlternatingCech.total K hF)).f p) :=
          ⟨0, (hzS p).eq_of_src _ _, ((qcPushforward f).map_isZero (hzT p)).eq_of_src _ _⟩
        exact HomologicalComplex.Hom.isIso_of_components _
      · have (p : ℤ) : IsIso ((((affineSections V).mapHomologicalComplex (.up ℤ)).map
            ((cechUnit U).app (T.obj (AlternatingCech.total K hF)))).f p) :=
          ⟨0, ((affineSections V).map_isZero (hzT p)).eq_of_src _ _,
            ((affineSections V).map_isZero (hzC p)).eq_of_src _ _⟩
        have := HomologicalComplex.Hom.isIso_of_components
          (((affineSections V).mapHomologicalComplex (.up ℤ)).map
            ((cechUnit U).app (T.obj (AlternatingCech.total K hF))))
        infer_instance
    · obtain ⟨s, hs, hmin⟩ := F.exists_min_image Finset.card hne'
      let S := AlternatingCech.levelSequence K hF hmin
      let σ := AlternatingCech.levelSplitting K hF hs hmin
      have := hUi s (hne s hs)
      have hsupp (p : ℤ) (W : X.Opens) :
          Function.Bijective ((S.X₃.X p).obj.res (inf_le_left : W ⊓ s.inf U ≤ W)) :=
        hK s hs (p + ((1 : ℤ) - s.card)) W
      have h₁ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hs)
        (AlternatingCech.isUpperFamily_erase hF hmin)
        (fun t ht ↦ hne t (Finset.mem_of_mem_erase ht))
        (fun t ht ↦ hK t (Finset.mem_of_mem_erase ht)) rfl
      have h₃ := isIso_projectionFormulaComplexHom_of_supported f G (hUf s (hne s hs)) S.X₃ hsupp
      have h₃' : QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map
          ((cechUnit U).app (T.obj S.X₃))) := by
        obtain ⟨j, hj⟩ := hne s hs
        exact quasiIso_sections_cechUnit_of_restrict_bijective U _ j (fun p W ↦
          bijective_res_inf_of_le (Finset.inf_le hj)
            (bijective_res_qcTensorLeft_of_supported _ S.X₃ hsupp p) W) V
      exact isIso_and_quasiIso_of_split f G U
        (K₁ := AlternatingCech.total K (AlternatingCech.isUpperFamily_erase hF hmin))
        (K₂ := AlternatingCech.total K hF) (a := S.f) (b := S.g)
        (isDegreewiseSplit_of_splitting S σ) h₁ ⟨h₃, h₃'⟩

omit [LinearOrder ι] [Fintype ι] in
/-- The levels of the Čech resolution are supported in the intersections. -/
lemma bijective_res_qcCechComplexSystem (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    (s : Finset ι) (n : ℤ) (W : X.Opens) :
    Function.Bijective ((((qcCechComplexSystem U).obj K).obj s).X n |>.obj.res
      (inf_le_left : W ⊓ s.inf U ≤ W)) :=
  bijective_res_of_iso_pushforward (Iso.refl _) W

variable (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι)
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  (K : CochainComplex (qcProp X).FullSubcategory ℤ)

include hUi hUf

/-- **The projection formula** on Čech resolutions. -/
theorem isIso_projectionFormulaComplexHom_cechFunctor :
    IsIso (projectionFormulaComplexHom f G ((cechFunctor U).obj K)) := by
  have e : (cechFunctor U).obj K = AlternatingCech.total ((qcCechComplexSystem U).obj K)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι) := rfl
  rw [e]
  exact (isIso_and_quasiIso_of_total f G U hUi hUf _ _
    (fun _ hs ↦ AlternatingCech.mem_nonemptyFamily.1 hs)
    (fun s _ ↦ bijective_res_qcCechComplexSystem U K s) ⊤).1

/-- **Tensor products with Čech resolutions are adapted** to the direct image. -/
theorem quasiIso_map_cechUnit_qcTensorLeft_cechFunctor :
    QuasiIso (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app
      ((qcTensorLeft (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj G)).obj
        ((cechFunctor U).obj K)))) := by
  have e : (cechFunctor U).obj K = AlternatingCech.total ((qcCechComplexSystem U).obj K)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι) := rfl
  rw [e]
  exact quasiIso_of_affineSections (fun _ : Unit ↦ (⊤ : Y.Opens)) ciSup_const _ fun W _ _ ↦
    (isIso_and_quasiIso_of_total f G U hUi hUf _ _
      (fun _ hs ↦ AlternatingCech.mem_nonemptyFamily.1 hs)
      (fun s _ ↦ bijective_res_qcCechComplexSystem U K s) (f ⁻¹ᵁ W)).2

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
