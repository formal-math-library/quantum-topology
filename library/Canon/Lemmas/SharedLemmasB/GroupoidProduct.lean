/-
The Deligne–Kelly tensor product, tested on isomorphisms or on all natural transformations.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.PrComparison
import Canon.PrTensor.Cells

/-!
# Deligne–Kelly products are tested on isomorphisms

The structure `CategoryTheory.Pr.DeligneKellyTensor` asks for an equivalence of groupoids: only the
isomorphisms between functors out of the product are compared.  The condition
`PrTensor.IsDeligneKellyProduct`, on which the products of tensor categories rest, asks for an
equivalence of categories with all natural transformations.  Both describe the same functors, as a
natural transformation is an entry of a triangular automorphism of a sum.

## Main results

* `SharedLemmasB.GroupoidProduct.full_precomp`, `SharedLemmasB.GroupoidProduct.faithful_precomp`: the
  natural transformations out of a Deligne–Kelly tensor product are those of the restrictions.
* `SharedLemmasB.GroupoidProduct.exists_deligneKellyTensor_iff`: the structure is made of the functors
  which satisfy the condition.
* `SharedLemmasB.GroupoidProduct.exists_product_iff`: the products of tensor categories are the
  monoidal functors which underlie a Deligne–Kelly tensor product.
-/

open CategoryTheory CategoryTheory.Limits HigherFusion PrTensor

universe w v u

noncomputable section

namespace SharedLemmasB.GroupoidProduct

section Sum

variable {k : Type w} [CommRing k] {P E : Pr.{w, v, u} k}

/-- A locally presentable linear category has binary biproducts. -/
theorem hasBinaryBiproducts (E : Pr.{w, v, u} k) : HasBinaryBiproducts E := by
  obtain ⟨κ, _, h⟩ := IsLocallyPresentable.exists_cardinal.{v} E
  have := h.toHasColimitsOfSize
  have : HasColimitsOfShape (Discrete WalkingPair) E :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{v})
  exact HasBinaryBiproducts.of_hasBinaryCoproducts

variable [HasBinaryBiproducts E]

/-- The sum of two functors that preserve colimits preserves them. -/
theorem preservesColimits_biprodFunctor (F G : P ⥤ E) [PreservesColimitsOfSize.{v, v} F]
    [PreservesColimitsOfSize.{v, v} G] : PreservesColimitsOfSize.{v, v} (biprodFunctor F G) := by
  refine ⟨fun {J _} => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  let i : F ⟶ biprodFunctor F G := ⟨fun _ => biprod.inl, fun _ _ _ => (biprod.inl_map _ _).symm⟩
  let j : G ⟶ biprodFunctor F G := ⟨fun _ => biprod.inr, fun _ _ _ => (biprod.inr_map _ _).symm⟩
  have hF := isColimitOfPreserves F hc
  have hG := isColimitOfPreserves G hc
  let a (s : Cocone (K ⋙ biprodFunctor F G)) : Cocone (K ⋙ F) :=
    (Cocone.precompose (Functor.whiskerLeft K i)).obj s
  let b (s : Cocone (K ⋙ biprodFunctor F G)) : Cocone (K ⋙ G) :=
    (Cocone.precompose (Functor.whiskerLeft K j)).obj s
  exact
    { desc := fun s => biprod.desc (hF.desc (a s)) (hG.desc (b s))
      fac := fun s x => biprod.hom_ext' _ _
        ((biprod.inl_map_assoc _ _ _).trans
          ((congrArg _ (biprod.inl_desc _ _)).trans (hF.fac (a s) x)))
        ((biprod.inr_map_assoc _ _ _).trans
          ((congrArg _ (biprod.inr_desc _ _)).trans (hG.fac (b s) x)))
      uniq := fun s m hm => biprod.hom_ext' _ _
        ((hF.uniq (a s) _ fun x => (biprod.inl_map_assoc _ _ _).symm.trans
          (congrArg (biprod.inl ≫ ·) (hm x))).trans (biprod.inl_desc _ _).symm)
        ((hG.uniq (b s) _ fun x => (biprod.inr_map_assoc _ _ _).symm.trans
          (congrArg (biprod.inr ≫ ·) (hm x))).trans (biprod.inr_desc _ _).symm) }

/-- The sum of two morphisms of `Pr`. -/
def sum (F G : P ⟶ E) : P ⟶ E where
  functor := biprodFunctor F.functor G.functor
  additive := ⟨fun {x y f g} => by
    change biprod.map (F.functor.map (f + g)) (G.functor.map (f + g)) =
      biprod.map (F.functor.map f) (G.functor.map f) +
        biprod.map (F.functor.map g) (G.functor.map g)
    ext <;> simp⟩
  linear := ⟨fun {x y} f r => by
    change biprod.map (F.functor.map (r • f)) (G.functor.map (r • f)) =
      r • biprod.map (F.functor.map f) (G.functor.map f)
    ext <;> simp⟩
  preservesColimits := preservesColimits_biprodFunctor _ _

end Sum

section Restriction

variable {k : Type w} [CommRing k] {A B : Pr.{w, v, u} k} (K : Pr.DeligneKellyTensor A B)
  (E : Pr.{w, v, u} k)

/-- Triangular endomorphisms of sums are natural. -/
theorem map_comp_shear {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
    {X X' Y Y' : C} {x : X ⟶ X'} {y : Y ⟶ Y'} {t : X ⟶ Y} {t' : X' ⟶ Y'} (h : x ≫ t' = t ≫ y) :
    biprod.map x y ≫ (𝟙 _ + biprod.fst ≫ t' ≫ biprod.inr) =
      (𝟙 _ + biprod.fst ≫ t ≫ biprod.inr) ≫ biprod.map x y := by
  simp [Preadditive.add_comp, Preadditive.comp_add, reassoc_of% h]

/-- A triangular endomorphism of a sum has the given entry. -/
theorem inl_shear_snd {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
    {X Y : C} (t : X ⟶ Y) :
    biprod.inl ≫ (𝟙 _ + biprod.fst ≫ t ≫ biprod.inr) ≫ biprod.snd = t := by
  simp [Preadditive.add_comp, Preadditive.comp_add]

/-- Natural transformations out of a Deligne–Kelly tensor product are determined by their
restrictions to the products of objects. -/
theorem faithful_precomp : (Pr.precomp K.ι E).Faithful where
  map_injective {F G α β} h := by
    have := hasBinaryBiproducts E
    have := K.core_faithful E
    let s (γ : F ⟶ G) : (⟨sum F G⟩ : Core (K.pt ⟶ E)) ⟶ ⟨sum F G⟩ :=
      .mk (Pr.Hom.mkIso (shearNatIso γ))
    have hs : s α = s β := (Pr.precomp K.ι E).core.map_injective (Core.hom_ext (NatTrans.ext
      (funext fun a => NatTrans.ext (funext fun b => congrArg (fun t => (shearIso _ _ _ t).hom)
        (congr_app (congr_app h a) b)))))
    refine NatTrans.ext (funext fun p => ?_)
    have hp : (shearIso F.functor G.functor p (NatTrans.app α p)).hom =
        (shearIso F.functor G.functor p (NatTrans.app β p)).hom :=
      congrArg (fun t => NatTrans.app t.iso.hom p) hs
    exact (inl_shear_snd _).symm.trans
      ((congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) hp).trans (inl_shear_snd _))

/-- Natural transformations between the restrictions of two functors to the products of objects
extend to the Deligne–Kelly tensor product. -/
theorem full_precomp : (Pr.precomp K.ι E).Full where
  map_surjective {F G} θ := by
    have := hasBinaryBiproducts E
    have := K.core_full E
    let e : (Pr.precomp K.ι E).obj (sum F G) ≅ (Pr.precomp K.ι E).obj (sum F G) :=
      NatIso.ofComponents (fun a => NatIso.ofComponents
        (fun b => shearIso F.functor G.functor _ ((θ.app a).app b))
          fun {b b'} f => map_comp_shear ((θ.app a).naturality f)) fun {a a'} f =>
        NatTrans.ext (funext fun b => map_comp_shear (congr_app (θ.naturality f) b))
    let s : Core (K.pt ⟶ E) := ⟨sum F G⟩
    obtain ⟨φ, hφ⟩ := (Pr.precomp K.ι E).core.map_surjective (X := s) (Y := s) (.mk e)
    let i : biprodFunctor F.functor G.functor ⟶ biprodFunctor F.functor G.functor := φ.iso.hom
    let η : F.functor ⟶ G.functor :=
      { app := fun p => biprod.inl ≫ i.app p ≫ biprod.snd
        naturality := fun p q f => by
          have h := congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) (i.naturality f)
          simpa [biprodFunctor] using h }
    refine ⟨η, NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))⟩
    have h : i.app ((K.ι.obj a).obj b) = (shearIso F.functor G.functor _ ((θ.app a).app b)).hom :=
      congrArg (fun t => (t.iso.hom.app a).app b) hφ
    exact (congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) h).trans (inl_shear_snd _)

end Restriction

section Structure

variable {k : Type u} [Field k] {A B P : Pr.{u, u, u + 1} k} {S : A ⥤ B ⥤ P}

/-- A cocontinuous linear functor as a morphism of `Pr`. -/
def toHom {E : Pr.{u, u, u + 1} k} (G : (cocontinuousLinear k P E).FullSubcategory) : P ⟶ E where
  functor := G.obj
  additive := G.property.1
  linear := G.property.2.1
  preservesColimits := G.property.2.2

/-- A morphism of `Pr` as a cocontinuous linear functor. -/
def ofHom {E : Pr.{u, u, u + 1} k} (F : P ⟶ E) : (cocontinuousLinear k P E).FullSubcategory :=
  ⟨F.functor, F.additive, F.linear, F.preservesColimits⟩

/-- **The structure and the condition.** A functor of two variables underlies a Deligne–Kelly
tensor product, which is tested on isomorphisms, exactly when it exhibits its target as a
Deligne–Kelly product, which is tested on all natural transformations. -/
theorem exists_deligneKellyTensor_iff :
    (∃ K : Pr.DeligneKellyTensor A B,
      (⟨K.pt, K.ι⟩ : Σ P : Pr.{u, u, u + 1} k, A ⥤ B ⥤ P) = ⟨P, S⟩) ↔
      IsDeligneKellyProduct k S := by
  constructor
  · rintro ⟨K, h⟩
    cases h
    refine ⟨inferInstance, PrTensorLemmas.isCocontinuousBilinear_of_isBilinearCocontinuous _
      K.isBilinearCocontinuous, fun L _ _ _ _ => ?_⟩
    let D : Pr.{u, u, u + 1} k := ⟨L⟩
    have := full_precomp K D
    have := faithful_precomp K D
    exact
      { faithful := ⟨fun {G G'} α β h => ObjectProperty.hom_ext _
          ((Pr.precomp K.ι D).map_injective (X := toHom (E := D) G) (Y := toHom (E := D) G')
            (congrArg (fun f => f.hom) h))⟩
        full := ⟨fun {G G'} θ => by
          obtain ⟨η, hη⟩ := (Pr.precomp K.ι D).map_surjective (X := toHom (E := D) G)
            (Y := toHom (E := D) G') θ.hom
          exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩⟩
        essSurj := ⟨fun F => by
          obtain ⟨G, ⟨e⟩⟩ := K.exists_iso D F.obj
            (PrTensorLemmas.isBilinearCocontinuous_of_isCocontinuousBilinear (E := D) _ F.property)
          exact ⟨ofHom G, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
  · intro h
    let Φ (E : Pr.{u, u, u + 1} k) := postcompBilinear k E S h.isCocontinuousBilinear
    have (E : Pr.{u, u, u + 1} k) : (Φ E).IsEquivalence := h.isEquivalence E
    refine ⟨{ pt := P
              ι := S
              isBilinearCocontinuous :=
                PrTensorLemmas.isBilinearCocontinuous_of_isCocontinuousBilinear _
                  h.isCocontinuousBilinear
              core_full := fun E => ⟨fun {F G} φ => ?_⟩
              core_faithful := fun E => ⟨fun {F G} φ ψ e => ?_⟩
              exists_iso := fun E G hG => ?_ }, rfl⟩
    · let θ : (Φ E).obj (ofHom F.of) ≅ (Φ E).obj (ofHom G.of) := ObjectProperty.isoMk _ φ.iso
      exact ⟨.mk (Pr.Hom.mkIso ((cocontinuousLinear k P E).ι.mapIso ((Φ E).preimageIso θ))),
        Core.hom_ext (congrArg (fun f => f.hom) ((Φ E).map_preimage θ.hom))⟩
    · have h' : (ObjectProperty.homMk φ.iso.hom : ofHom F.of ⟶ ofHom G.of) =
          ObjectProperty.homMk ψ.iso.hom :=
        (Φ E).map_injective (ObjectProperty.hom_ext _ (congrArg (fun m => m.iso.hom) e))
      exact Core.hom_ext (congrArg (fun f => f.hom) h')
    · obtain ⟨F, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := Φ E)
        ⟨G, PrTensorLemmas.isCocontinuousBilinear_of_isBilinearCocontinuous _ hG⟩
      exact ⟨toHom F, ⟨(cocontinuousBilinear k A B E).ι.mapIso e⟩⟩

end Structure

section Product

variable {k : Type u} [Field k]

/-- The category underlying a tensor category of the presentable setting, as an object of `Pr`. -/
def underlying (C : TensCat k) : Pr.{u, u, u + 1} k :=
  have := C.isPrTensor.locallyPresentable
  ⟨C.carrier⟩

/-- **Products of tensor categories.** A monoidal functor of two variables is a presentation of its
target as a product of two tensor categories exactly when it underlies a Deligne–Kelly tensor
product of their categories. -/
theorem exists_product_iff {C D E : TensCat k} (F : C.carrier × D.carrier ⥤ E.carrier)
    [h : F.Monoidal] :
    (∃ T : TensCat.Product C D E, (⟨T.functor, T.monoidal⟩ : Σ F : _ ⥤ _, F.Monoidal) = ⟨F, h⟩) ↔
      ∃ K : Pr.DeligneKellyTensor (underlying C) (underlying D),
        (⟨K.pt, K.ι⟩ : Σ P : Pr.{u, u, u + 1} k, underlying C ⥤ underlying D ⥤ P) =
          ⟨underlying E, Functor.curry.obj F⟩ := by
  rw [exists_deligneKellyTensor_iff]
  constructor
  · rintro ⟨T, hT⟩
    cases hT
    exact T.isDeligneKellyProduct
  · exact fun hF => ⟨⟨F, hF⟩, rfl⟩

end Product

end SharedLemmasB.GroupoidProduct
