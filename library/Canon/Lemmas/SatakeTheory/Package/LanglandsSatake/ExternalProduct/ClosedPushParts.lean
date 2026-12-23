import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.EffaceableHomologyNatural
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.ClosedRestrictionParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorUnit

/-!
# External products and the right adjoint of a closed pushforward, part by part

Let `s : V ⟶ W` be a closed immersion and `s' = s × 1`.  Over the product of the part of `V` with
dimensions `(a, b)` and a part of `Y`, the right adjoint of the pushforward along `s'` takes
`K ⊠ N` to `R K ⊠ N`, `R` that of `s`: naturally in `K` for the functions `N = O`, and naturally
in `N` for every `K`.

## Main results

* `LanglandsSatake.nonempty_externalProduct_flip_structureModule_iso`
* `LanglandsSatake.nonempty_restrict_pullback_embeddingRestriction_iso`
* `LanglandsSatake.nonempty_restrict_externalProduct_embeddingRestriction_iso`

The isomorphisms are composed for arbitrary functors, so that the kernel never unfolds those of
D-modules.
-/

noncomputable section

universe v₁ v₂ u₁ u₂ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.RelativeBimodule DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] {V W Y : Over (Spec (CommRingCat.of k))}

section Assembly

variable {A A' B B' C D : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* C] [Category* D]

/-- If two inverse images commute on bounded objects, and one of them is exact, they commute with
homology in one degree. -/
def pullbackHomologyIso {DA DA' DB DB' Db Dm : Type*} [Category* DA] [Category* DA']
    [Category* DB] [Category* DB'] [Category* Db] [Category* Dm] {P : A ⥤ A'} {Q : B ⥤ B'}
    {σ : A ⥤ DA} {σ' : A' ⥤ DA'} {f : DA ⥤ DA'} {s : DA ⥤ DB} {s' : DA' ⥤ DB'} {h q : DB ⥤ DB'}
    {H : DB ⥤ B} {H' : DB' ⥤ B'} {ι : Db ⥤ DA} {κ : Dm ⥤ DB} {L : A ⥤ Db} {M : A ⥤ Dm}
    (l : L ⋙ ι ≅ σ) (m : M ⋙ κ ≅ σ ⋙ s) (a : σ ⋙ f ≅ P ⋙ σ') (b : ι ⋙ f ⋙ s' ≅ ι ⋙ s ⋙ h)
    (c : κ ⋙ h ≅ κ ⋙ q) (d : q ⋙ H' ≅ H ⋙ Q) : P ⋙ σ' ⋙ s' ⋙ H' ≅ (σ ⋙ s ⋙ H) ⋙ Q :=
  Functor.isoWhiskerRight a.symm (s' ⋙ H') ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight l.symm (f ⋙ s') ≪≫
      Functor.isoWhiskerLeft L b ≪≫ Functor.isoWhiskerRight l (s ⋙ h) ≪≫
      Functor.isoWhiskerRight m.symm h ≪≫ Functor.isoWhiskerLeft M c ≪≫
      Functor.isoWhiskerRight m q) H' ≪≫
    Functor.isoWhiskerLeft (σ ⋙ s) d

/-- Functors that agree after `r` are exchanged with inverse images if their models are. -/
def restrictExchangeIso {DA DB : Type*} [Category* DA] [Category* DB] {U P : A ⥤ A'}
    {V Q : B ⥤ B'} {R S : A ⥤ B} {R' : A' ⥤ B'} {σ : A' ⥤ DA} {s : DA ⥤ DB} {H : DB ⥤ B'}
    {r : B' ⥤ D} (u : U ≅ P) (v : V ≅ Q) (a : R' ⋙ r ≅ σ ⋙ s ⋙ H ⋙ r)
    (c : P ⋙ σ ⋙ s ⋙ H ≅ S ⋙ Q) (g : R ⋙ V ⋙ r ≅ S ⋙ V ⋙ r) :
    (U ⋙ R') ⋙ r ≅ (R ⋙ V) ⋙ r :=
  Functor.isoWhiskerRight u (R' ⋙ r) ≪≫ Functor.isoWhiskerLeft P a ≪≫
    Functor.isoWhiskerRight c r ≪≫ Functor.isoWhiskerLeft S (Functor.isoWhiskerRight v.symm r) ≪≫
    g.symm

/-- An exchange in the first variable, read in the second and for isomorphic functors. -/
def flipExchangeIso {G : A ⥤ C ⥤ A'} {G' : B ⥤ C ⥤ B'} {P T : A ⥤ B} {P' T' : A' ⥤ B'}
    (e : P ⋙ G' ≅ G ⋙ (Functor.whiskeringRight _ _ _).obj P') (t : T ≅ P) (t' : T' ≅ P') :
    G.flip ⋙ (Functor.whiskeringRight _ _ _).obj T' ≅
      G'.flip ⋙ (Functor.whiskeringLeft _ _ _).obj T :=
  let c : G ⋙ (Functor.whiskeringRight _ _ _).obj T' ≅ T ⋙ G' :=
    Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso t') ≪≫ e.symm ≪≫
      Functor.isoWhiskerRight t.symm _
  NatIso.ofComponents
    (fun N => NatIso.ofComponents (fun M => (c.app M).app N)
      fun f => congr_app (c.hom.naturality f) N)
    fun g => NatTrans.ext <| funext fun M => (c.hom.app M).naturality g

/-- The same exchange at one object, after `r`. -/
def restrictFlipExchangeIso {DA DB : Type*} [Category* DA] [Category* DB] {G : A ⥤ C ⥤ A'}
    {G' : B ⥤ C ⥤ B'} {R' : A' ⥤ B'} {σ : A' ⥤ DA} {s : DA ⥤ DB} {H : DB ⥤ B'} {r : B' ⥤ D}
    {K : A} {L L' : B} (a : R' ⋙ r ≅ σ ⋙ s ⋙ H ⋙ r)
    (c : G.flip.flip.obj K ⋙ σ ⋙ s ⋙ H ≅ G'.flip.flip.obj L')
    (g : (G' ⋙ (Functor.whiskeringRight _ _ _).obj r).obj L ≅
      (G' ⋙ (Functor.whiskeringRight _ _ _).obj r).obj L') :
    (G.obj K ⋙ R') ⋙ r ≅ G'.obj L ⋙ r :=
  Functor.isoWhiskerLeft (G.obj K) a ≪≫ Functor.isoWhiskerRight c r ≪≫ g.symm

/-- A functor of two variables followed by an additive functor is additive in the first. -/
theorem additive_whiskeringRight [Preadditive B] [Preadditive B'] [Preadditive D]
    (G : B ⥤ C ⥤ B') (r : B' ⥤ D) [r.Additive] [∀ N, (G.flip.obj N).Additive] :
    (G ⋙ (Functor.whiskeringRight _ _ _).obj r).Additive :=
  ⟨fun {_ _ f g} => NatTrans.ext <| funext fun N =>
    (congrArg r.map ((G.flip.obj N).map_add (f := f) (g := g))).trans r.map_add⟩

end Assembly

section Split

variable [Smooth V.hom] [Smooth W.hom] [CompactSpace V.left] (s : V ⟶ W) {E : Type u₁}
  [Category.{v₁} E] [Preadditive E]
  (F : SheafOfModules.{u} (differentialOperatorSheaf V) ⥤ E) [F.Additive]

/-- The split of the modules by the parts of constant dimensions. -/
def dimensionPairSplitFamily :=
  haveI := finite_nonempty_of_cover (pairwise_disjoint_dimensionPairLocus s)
    (iSup_dimensionPairLocus s)
  restrictSplitFamily (R := differentialOperatorSheaf V)
    (W := fun i : {i // dimensionPairLocus s i ≠ ⊥} => dimensionPairLocus s i.1)
    (fun _ _ h => pairwise_disjoint_dimensionPairLocus s fun e => h (Subtype.ext e))
    (iSup_nonempty_parts (iSup_dimensionPairLocus s))

variable (p : ℕ × ℕ)
  (hF : ∀ L, IsZero ((restrictModules (dimensionPairLocus s p)
    (differentialOperatorSheaf V)).obj L) → IsZero (F.obj L))

include hF in
/-- A functor seeing only one part takes natural isomorphisms there to natural isomorphisms. -/
theorem nonempty_comp_iso_of_part {B : Type u₂} [Category.{v₂} B]
    {Φ Φ' : B ⥤ SheafOfModules.{u} (differentialOperatorSheaf V)}
    (φ : Φ ⋙ restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V) ≅
      Φ' ⋙ restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V)) :
    Nonempty (Φ ⋙ F ≅ Φ' ⋙ F) := by
  have := finite_nonempty_of_cover (pairwise_disjoint_dimensionPairLocus s)
    (iSup_dimensionPairLocus s)
  refine ⟨(dimensionPairSplitFamily s).whiskerIsoOfParts (F := F)
    (s := {i : {i // dimensionPairLocus s i ≠ ⊥} | i.1 = p})
    (fun i hi N => hF _ ?_) fun i hi => ?_⟩
  · exact isZero_restrictModules_directImageModules
      (pairwise_disjoint_dimensionPairLocus s hi) N
  · obtain ⟨i, hp⟩ := i
    obtain rfl : i = p := hi
    exact φ

include hF in
/-- A functor seeing only one part takes modules isomorphic there to isomorphic objects. -/
theorem nonempty_obj_iso_of_part {M M' : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (e : (restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V)).obj M ≅
      (restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V)).obj M') :
    Nonempty (F.obj M ≅ F.obj M') := by
  obtain ⟨η⟩ := nonempty_comp_iso_of_part s F p hF
    (Φ := (Functor.const (Discrete PUnit.{1})).obj M)
    (Φ' := (Functor.const (Discrete PUnit.{1})).obj M')
    (NatIso.ofComponents (fun _ => e) (by simp))
  exact ⟨η.app ⟨⟨⟩⟩⟩

end Split

/-- Over the product of a part of constant dimensions and a part of `Y` the dimensions are
constant. -/
theorem le_dimensionPairLocus_prodMap (s : V ⟶ W) (p : ℕ × ℕ) (e : ℕ) :
    (prod.fst : V ⨯ Y ⟶ V).left ⁻¹ᵁ dimensionPairLocus s p ⊓
        (prod.snd : V ⨯ Y ⟶ Y).left ⁻¹ᵁ dimensionLocus Y e ≤
      dimensionPairLocus (prod.map s (𝟙 Y)) (p.1 + e, p.2 + e) := fun z hz =>
  ⟨mem_dimensionLocus_prod hz.1.1 hz.2, mem_dimensionLocus_prod
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.map_fst, Over.comp_left,
      Scheme.Hom.comp_apply]; exact hz.1.2)
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.map_snd, Category.comp_id]
        exact hz.2)⟩

variable [CharZero k] [Smooth V.hom] [Smooth W.hom] [Smooth Y.hom]

section Unit

variable (V Y) [Smooth (V ⨯ Y).hom]

omit [Smooth V.hom] in
/-- **The external product with the functions is the inverse image along the projection**,
naturally. -/
theorem nonempty_externalProduct_flip_structureModule_iso :
    Nonempty ((externalProduct V Y).flip.obj (structureModule Y) ≅
      modulePullback (prod.fst : V ⨯ Y ⟶ V)) := by
  obtain ⟨e⟩ := nonempty_externalProduct_flip_obj_iso (X := V) (structureModule Y)
  let t : (tensorFunctor (V ⨯ Y)).flip.obj ((transferBimodule
      (prod.snd : V ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj (structureModule Y)) ≅ 𝟭 _ :=
    (tensorFunctor (V ⨯ Y)).flip.mapIso (transferPullbackEvalIso (prod.snd : V ⨯ Y ⟶ Y)) ≪≫
      tensorFunctorUnit.symm
  exact ⟨e ≪≫ Functor.isoWhiskerLeft _ t ≪≫ Functor.rightUnitor _⟩

end Unit

section Square

variable {V' W' : Over (Spec (CommRingCat.of k))} [Smooth V'.hom] [Smooth W'.hom]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf V))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf W))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf V'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf W'))]

/-- **The cohomology of derived inverse images commutes with smooth inverse images.** -/
def inverseImageHomologyIso {s : V ⟶ W} {s' : V' ⟶ W'} {fV : V' ⟶ V} {fW : W' ⟶ W}
    [Smooth fV.left] [Smooth fW.left] (h : s' ≫ fW = fV ≫ s) (d : ℤ) :
    modulePullback fW ⋙ singleFunctor _ 0 ⋙ derivedInverseImage s' ⋙ homologyFunctor _ d ≅
      (singleFunctor _ 0 ⋙ derivedInverseImage s ⋙ homologyFunctor _ d) ⋙ modulePullback fV :=
  haveI := preservesFiniteLimits_transferPullback fV
  haveI := preservesFiniteColimits_transferPullback fV
  pullbackHomologyIso
    (ObjectProperty.liftCompιIso (TStructure.t
      (C := SheafOfModules.{u} (differentialOperatorSheaf W))).bounded (singleFunctor _ 0)
        fun _ => ⟨⟨0, inferInstance⟩, 0, inferInstance⟩)
    (ObjectProperty.liftCompιIso (TStructure.t
      (C := SheafOfModules.{u} (differentialOperatorSheaf V))).minus
        (singleFunctor _ 0 ⋙ derivedInverseImage s)
          fun M => ⟨0, isLE_derivedInverseImage_single s M⟩)
    (derivedInverseImageSingleIso fW 0)
    (derivedInverseImageCompIso s' fW ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg
      (fun g => derivedInverseImage g) h)) ≪≫ (derivedInverseImageCompIso fV s).symm)
    ((isStalkFlat_transferBimodule fV).derivedTensorIsoOfFlat
        (_root_.ClassicalLanglands.constantsHom V))
    ((modulePullback fV).mapDerivedHomologyIso d)

end Square

variable [IsAlgClosed k] [QuasiCompact V.hom] [Smooth (V ⨯ Y).hom] [Smooth (W ⨯ Y).hom]
  [QuasiCompact (V ⨯ Y).hom] (s : V ⟶ W) [IsClosedImmersion s.left]
  [IsClosedImmersion (prod.map s (𝟙 Y)).left] (p : ℕ × ℕ) (e : ℕ) {D : (V ⨯ Y).left.Opens}
  (hD : D ≤ (prod.fst : V ⨯ Y ⟶ V).left ⁻¹ᵁ dimensionPairLocus s p ⊓
    (prod.snd : V ⨯ Y ⟶ Y).left ⁻¹ᵁ dimensionLocus Y e)

include hD in
/-- **Over such a part the right adjoints commute with inverse images from the first factor**,
naturally in the module. -/
theorem nonempty_restrict_pullback_embeddingRestriction_iso :
    Nonempty (((externalProduct W Y).flip.obj (structureModule Y) ⋙
        (transferBimoduleLeft (prod.map s (𝟙 Y))).embeddingRestriction) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y)) ≅
      ((transferBimoduleLeft s).embeddingRestriction ⋙
        (externalProduct V Y).flip.obj (structureModule Y)) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y))) := by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  have : CompactSpace V.left := compactSpace_of_quasiCompact V
  have : Smooth (prod.fst : W ⨯ Y ⟶ W).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_left W Y).flip inferInstance
  have : Smooth (prod.fst : V ⨯ Y ⟶ V).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_left V Y).flip inferInstance
  have hd : ((p.1 + e : ℕ) : ℤ) - (p.2 + e : ℕ) = (p.1 : ℤ) - p.2 := by push_cast; ring
  obtain ⟨a'⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} (prod.map s (𝟙 Y))
    (p.1 + e, p.2 + e) (hD.trans (le_dimensionPairLocus_prodMap s p e))
  rw [hd] at a'
  obtain ⟨a⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} s p
    (le_refl (dimensionPairLocus s p))
  obtain ⟨g⟩ := nonempty_comp_iso_of_part s ((externalProduct V Y).flip.obj (structureModule Y) ⋙
      restrictModules D (differentialOperatorSheaf (V ⨯ Y))) p
    (fun L hL => isZero_restrictModules_externalProduct (structureModule Y)
      (hD.trans inf_le_left) hL) (Φ := (transferBimoduleLeft s).embeddingRestriction)
    (Φ' := singleFunctor _ 0 ⋙ derivedInverseImage s ⋙ homologyFunctor _ ((p.1 : ℤ) - p.2))
    (a ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm)
  obtain ⟨uW⟩ := nonempty_externalProduct_flip_structureModule_iso W Y
  obtain ⟨uV⟩ := nonempty_externalProduct_flip_structureModule_iso V Y
  exact ⟨restrictExchangeIso uW uV a'
    (inverseImageHomologyIso (prod.map_fst s (𝟙 Y)) ((p.1 : ℤ) - p.2)) g⟩

include hD in
/-- **Over such a part the right adjoints commute with external products**, naturally in the
second factor. -/
theorem nonempty_restrict_externalProduct_embeddingRestriction_iso
    (K : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    Nonempty (((externalProduct W Y).obj K ⋙
        (transferBimoduleLeft (prod.map s (𝟙 Y))).embeddingRestriction) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y)) ≅
      (externalProduct V Y).obj ((transferBimoduleLeft s).embeddingRestriction.obj K) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y))) := by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  have : CompactSpace V.left := compactSpace_of_quasiCompact V
  rcases eq_or_ne D ⊥ with rfl | hne
  · have hzero := fun M : SheafOfModules.{u} (differentialOperatorSheaf (V ⨯ Y)) =>
      isZero_restrictModules_of_isZeroOn (isZeroOn_bot M)
    exact ⟨NatIso.ofComponents (fun N => (hzero _).iso (hzero _))
      fun _ => (hzero _).eq_of_tgt _ _⟩
  obtain ⟨z, hz⟩ := (Opens.ne_bot_iff_nonempty _).1 hne
  have hle := SixOperations.le_of_mem_dimensionPairLocus s (hD hz).1
  have hd : (p.1 : ℤ) - p.2 = -((p.2 - p.1 : ℕ) : ℤ) := by omega
  have hd' : ((p.1 + e : ℕ) : ℤ) - (p.2 + e : ℕ) = -((p.2 - p.1 : ℕ) : ℤ) := by omega
  obtain ⟨a'⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} (prod.map s (𝟙 Y))
    (p.1 + e, p.2 + e) (hD.trans (le_dimensionPairLocus_prodMap s p e))
  rw [hd'] at a'
  obtain ⟨a⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} s p
    (le_refl (dimensionPairLocus s p))
  rw [hd] at a
  have : ∀ N, ((externalProduct W Y).flip.obj N).Additive := fun N =>
    Functor.additive_of_preserves_binary_products _
  have : ∀ N, ((externalProduct V Y).flip.obj N).Additive := fun N =>
    Functor.additive_of_preserves_binary_products _
  obtain ⟨c⟩ := nonempty_homology_exchange_natural (derivedInverseImage (prod.map s (𝟙 Y)))
    (derivedInverseImage s) (externalProduct W Y).flip (externalProduct V Y).flip
    (flipExchangeIso (externalProductBaseExchange (Y := Y) s) (derivedTensorSingleHomologyIso _ _)
      (derivedTensorSingleHomologyIso _ _))
    (fun M => by
      obtain ⟨Q, π, hπ, hQ⟩ := exists_epi_projective_stalks M
      exact ⟨Q, π, hπ, fun i hi =>
        ⟨fun N => isZero_homology_derivedInverseImage_externalProduct s N Q hQ hi.ne,
          isZero_homology_derivedInverseImage_of_projective s Q hQ hi.ne⟩⟩) K (p.2 - p.1)
  have := additive_whiskeringRight (externalProduct V Y)
    (restrictModules D (differentialOperatorSheaf (V ⨯ Y)))
  obtain ⟨g⟩ := nonempty_obj_iso_of_part s (externalProduct V Y ⋙
      (Functor.whiskeringRight _ _ _).obj (restrictModules D (differentialOperatorSheaf (V ⨯ Y)))) p
    (fun L hL => Functor.isZero _ fun N =>
      isZero_restrictModules_externalProduct N (hD.trans inf_le_left) hL)
    (M := (transferBimoduleLeft s).embeddingRestriction.obj K)
    (M' := (homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf V))
      (-((p.2 - p.1 : ℕ) : ℤ))).obj ((derivedInverseImage s).obj ((singleFunctor _ 0).obj K)))
    (a.app K)
  exact ⟨restrictFlipExchangeIso a' c g⟩

end SatakePackage.LanglandsSatake

end
