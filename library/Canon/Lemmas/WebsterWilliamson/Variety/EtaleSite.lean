import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeSystems

/-!
# The étale site of a variety and its lisse-étale site

Let `X` be a separated scheme of finite type over a field `k`, regarded as its quotient by the
trivial group. The sheaves on the lisse-étale site of `X` over `k` have restrictions to the étale
site of `X`. A sheaf that is compatible with inverse images is constructible if and only if its
restriction is.

## Main definitions

* `WebsterWilliamson.SmallSite.toVariety X R`: the restriction to the étale site of `X`.
* `WebsterWilliamson.SmallSite.ofVariety X R`: its left adjoint, the inverse image.
* `WebsterWilliamson.SmallSite.constructibleEtaleSheaf R X`: the constructible sheaves of modules on
  the étale site.

## Main results

* `WebsterWilliamson.SmallSite.constructibleEtaleSheaf_toVariety`
* `WebsterWilliamson.SmallSite.isConstructibleSheaf_of_toVariety`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology
open EtaleDuality.AffineEtale (ring ringMap specMap_ringMap mem_topology_iff)

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson

/-- The composition of a fibration for étale morphisms with an equivalence is one. -/
theorem IsEtaleFibration.comp {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {ρ : D ⥤ C} {W : MorphismProperty C} (hρ : IsEtaleFibration ρ ⊤ W) (G : E ⥤ D)
    [G.IsEquivalence] : IsEtaleFibration (G ⋙ ρ) ⊤ W where
  map_mem _ := hρ.map_mem trivial
  exists_lift b hb := by
    obtain ⟨q, f, e, -, h⟩ := hρ.exists_lift b hb
    let i := G.objObjPreimageIso q
    exact ⟨G.objPreimage q, G.preimage (i.hom ≫ f), ρ.mapIso i ≪≫ e, trivial, by simp [h]⟩
  exists_map h b _ g w := by
    obtain ⟨f, h₁, h₂⟩ := hρ.exists_map (G.map h) (G.map b) trivial g w
    exact ⟨G.preimage f, G.map_injective (by simpa using h₁), by simpa using h₂⟩

namespace SmallSite

section Iso

variable {X Y : Scheme.{0}} (e : X ≅ Y)

/-- Isomorphic schemes have equivalent affine étale sites. -/
def affineEtaleCongr : X.AffineEtale ≌ Y.AffineEtale :=
  MorphismProperty.Comma.mapRightIso _ ((Functor.const (Discrete PUnit.{1})).mapIso e)

instance : (affineEtaleCongr e).functor.IsCocontinuous (Scheme.AffineEtale.topology X)
    (Scheme.AffineEtale.topology Y) where
  cover_lift {c R} hR := mem_topology_iff.2 fun x ↦ by
    obtain ⟨d, g, hg, y, hy⟩ := mem_topology_iff.1 hR x
    let i := (affineEtaleCongr e).counitIso.app d
    obtain ⟨f, hf⟩ := (affineEtaleCongr e).functor.map_surjective (i.hom ≫ g)
    refine ⟨_, f, ?_, PrimeSpectrum.comap (ringMap i.inv).hom y, ?_⟩
    · change R ((affineEtaleCongr e).functor.map f)
      rw [hf]
      exact R.downward_closed hg i.hom
    · have h : i.inv ≫ (affineEtaleCongr e).functor.map f = g := (Iso.inv_comp_eq i).2 hf
      refine Eq.trans ?_ hy
      rw [← h]
      rfl

instance : (affineEtaleCongr e).inverse.IsDenseSubsite (Scheme.AffineEtale.topology Y)
    (Scheme.AffineEtale.topology X) :=
  have : (affineEtaleCongr e).inverse.IsCocontinuous (Scheme.AffineEtale.topology Y)
      (Scheme.AffineEtale.topology X) :=
    inferInstanceAs ((affineEtaleCongr e.symm).functor.IsCocontinuous _ _)
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _ _

end Iso

open QuotientStack LisseEtale

variable {k : Type} [Field k] (X : Over (Spec (.of k)))

/-- A scheme over `k` is its base change to `k`. -/
def baseChangeSelf : X.left ≅ baseChange X k :=
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    inferInstanceAs (IsIso (Spec.map (𝟙 _)))
  (asIso (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k k))))).symm

variable [LocallyOfFiniteType X.hom]

/-- The affine étale schemes over a scheme over `k`, as objects of its lisse-étale site. -/
def schemeToLisse : X.left.AffineEtale ⥤ LisseEtale (schemeStack X) k :=
  (affineEtaleCongr (baseChangeSelf X)).functor ⋙ etaleToLisse X k

theorem isEtaleFibration_schemeToLisse :
    IsEtaleFibration (schemeToLisse X) ⊤ (LisseEtale.etale (schemeStack X) k) :=
  (isEtaleFibration_etaleToLisse X k).comp _

variable [IsSeparated X.hom] (R : Type) [CommRing R]

/-- The sheaves on the affine étale site of the base change are the sheaves on the étale site. -/
def etaleSheafEquivalence :
    Sheaf (Scheme.AffineEtale.topology (baseChange X k)) (ModuleCat.{0} R) ≌
      Sheaf X.left.smallEtaleTopology (ModuleCat.{0} R) :=
  ((affineEtaleCongr (baseChangeSelf X)).sheafCongr _ _ _).symm.trans
    (Scheme.AffineEtale.sheafEquiv X.left _)

/-- The restriction of the sheaves on the lisse-étale site of `X` to the étale site of `X`. -/
abbrev toVariety : Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R) ⥤
    Sheaf X.left.smallEtaleTopology (ModuleCat.{0} R) :=
  toEtaleSite X k R ⋙ (etaleSheafEquivalence X R).functor

/-- The inverse image of the sheaves on the étale site of `X`. -/
abbrev ofVariety : Sheaf X.left.smallEtaleTopology (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R) :=
  (etaleSheafEquivalence X R).inverse ⋙ ofEtaleSite X k R

/-- The inverse image of sheaves is left adjoint to the restriction. -/
def varietyAdjunction : ofVariety X R ⊣ toVariety X R :=
  (etaleSheafEquivalence X R).symm.toAdjunction.comp (etaleSiteAdjunction X k R)

instance : (ofEtaleSite X k R).IsLeftAdjoint := (etaleSiteAdjunction X k R).isLeftAdjoint

instance : PreservesFiniteLimits (ofEtaleSite X k R) :=
  have : (ofEtaleSite X k R).Additive := (etaleSiteAdjunction X k R).left_adjoint_additive
  have := IsLocallyFlat.preservesMonomorphisms (etaleSiteAdjunction X k R)
  EtaleDuality.preservesFiniteLimits_of_preservesMonomorphisms _

instance : (ofEtaleSite X k R).Full := (etaleSiteAdjunction X k R).fullyFaithfulLOfIsIsoUnit.full

instance : (ofEtaleSite X k R).Faithful :=
  (etaleSiteAdjunction X k R).fullyFaithfulLOfIsIsoUnit.faithful

instance : (toVariety X R).Additive := Functor.additive_of_preserves_binary_products _

instance : (ofVariety X R).Additive := (varietyAdjunction X R).left_adjoint_additive

/-- The constructible sheaves of modules on the étale site of a scheme. -/
def constructibleEtaleSheaf (X : Scheme.{0}) :
    ObjectProperty (Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) := fun M ↦
  X.IsStratifiedConstructibleEtale
    ((sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M)

variable {X R} {V : Sheaf (lisseEtaleTopology (schemeStack X) k) (ModuleCat.{0} R)}

omit [IsSeparated X.hom] in
theorem noetherianSpace [QuasiCompact X.hom] : TopologicalSpace.NoetherianSpace X.left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  infer_instance

/-- The restriction of a constructible sheaf to the étale site of `X` is constructible. -/
theorem constructibleEtaleSheaf_toVariety [QuasiCompact X.hom]
    (h : SchemeSite.IsConstructibleSheaf (toTop _ k) (LisseEtale.etale _ k) V) :
    constructibleEtaleSheaf R X.left ((toVariety X R).obj V) := by
  have := noetherianSpace (X := X)
  refine isStratifiedConstructibleEtale_iff.2 fun Z hZ hZ' ↦ ?_
  obtain ⟨x, hx⟩ := hZ'.1
  obtain ⟨A, j, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := X.left) (x := x) (U := ⊤) trivial
  let c : X.left.AffineEtale := .mk j
  obtain ⟨U, hU, ⟨z, hz, hz'⟩, h₁⟩ := h.1 ((schemeToLisse X).obj c) (j ⁻¹' Z)
    (hZ.preimage j.continuous) ⟨⟨y, hx⟩, hZ'.2.preimage j.isOpenEmbedding⟩
  refine ⟨j '' U, j.isOpenEmbedding.isOpenMap _ hU, ⟨j z, hz, z, hz', rfl⟩, ?_⟩
  have h₂ := ((isEtaleFibration_schemeToLisse X).isLocallyConstantOn_iff (isSchemeSite _ k)
    (p := c)).2 h₁
  have h₃ : j ⁻¹' (Z ∩ j '' U) ⊆ j ⁻¹' Z ∩ U := fun y hy ↦
    ⟨hy.1, j.isOpenEmbedding.injective.mem_set_image.1 hy.2⟩
  exact (isLocallyConstantOn_abelianSheaf (K := ((affineEtaleCongr (baseChangeSelf X)).sheafCongr
    _ _ _).inverse.obj ((toEtaleSite X k R).obj V)) (c := c) (h₂.mono h₃)).mono
      fun x hx ↦ ⟨hx, hx.2.imp fun _ ↦ And.right⟩

/-- A sheaf that is compatible with inverse images is constructible, if its restriction to the étale
site of `X` is. -/
theorem isConstructibleSheaf_of_toVariety [QuasiCompact X.hom] {a : R} [Finite (R ⧸ Ideal.span {a})]
    (ha : ∀ (p : (LisseEtale (schemeStack X) k)ᵒᵖ) (s : V.obj.obj p), a • s = 0)
    (hV : ∀ {p q : LisseEtale (schemeStack X) k} (f : p ⟶ q),
      SchemeSite.IsInverseImage (toTop _ k) (LisseEtale.etale _ k) V.obj f)
    (h : constructibleEtaleSheaf R X.left ((toVariety X R).obj V)) :
    SchemeSite.IsConstructibleSheaf (toTop _ k) (LisseEtale.etale _ k) V := by
  have := noetherianSpace (X := X)
  let e := affineEtaleCongr (baseChangeSelf X)
  refine ⟨fun p Z _ hZ ↦ (isEtaleFibration_schemeToLisse X).exists_isLocallyConstantOn
    (isSchemeSite _ k) hV (fun p P ↦ ?_) (fun c Z hZ hZ' ↦ ?_) p Z hZ, hV⟩
  · obtain ⟨q, a, c, h₁, h₂, h₃, ⟨x⟩⟩ := exists_isOpenEmbedding P
    exact ⟨q, a, e.functor.objPreimage c, h₁, h₂, h₃,
      ⟨x ≫ (etaleToLisse X k).map (e.functor.objObjPreimageIso c).inv⟩⟩
  · obtain ⟨U, hU, h₁, h₂⟩ := isStratifiedConstructibleEtale_iff.1 h (closure (c.hom '' Z))
      isClosed_closure (hZ'.image c.hom c.hom.continuous.continuousOn).closure
    refine ⟨c.hom ⁻¹' U, hU.preimage c.hom.continuous, ?_, ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := (closure_inter_open_nonempty_iff hU).1 h₁
      exact ⟨y, hy, hy'⟩
    · exact (isLocallyConstantOn_of_abelianSheaf (a := a) (c := c) (K := (e.sheafCongr _ _
        _).inverse.obj ((toEtaleSite X k R).obj V)) (fun d s ↦ ha _ s) h₂).mono
          fun y hy ↦ ⟨subset_closure ⟨y, hy.1, rfl⟩, hy.2⟩

end SmallSite

end WebsterWilliamson
