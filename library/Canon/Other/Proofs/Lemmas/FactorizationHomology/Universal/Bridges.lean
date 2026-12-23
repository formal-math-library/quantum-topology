import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations

/-!
# Universal cocones are factorization homology

The universal property of a cocone with all transformations restricts to the one with isomorphisms,
and is carried along equivalences of the categories of values.

## Main results

* `Canon.DiscCocone.IsUniversal.isFactorizationHomology`: universal cocones are factorization
  homology.
* `Canon.DiscCocone.IsUniversal.postcomp_equivalence`: universality along an equivalence.
-/

open CategoryTheory Limits

noncomputable section

namespace Canon

universe w v u vE uE uM uD

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}

/-- An isomorphism of cocones with their transformations is an isomorphism of cocones. -/
def DiscCoconeCat.homOfIso {X Y : DiscCoconeCat k A E o} (f : X ≅ Y) :
    X.cocone.Hom Y.cocone where
  iso r :=
    { hom := f.hom.app r
      inv := f.inv.app r
      hom_inv_id := congrArg (fun g => DiscCocone.Transformation.app g r) f.hom_inv_id
      inv_hom_id := congrArg (fun g => DiscCocone.Transformation.app g r) f.inv_hom_id }
  relabel_comm := f.hom.relabel_comm
  fuse_comm := f.hom.fuse_comm
  unit_comm := f.hom.unit_comm

/-- An isomorphism of cocones, backwards. -/
def DiscCocone.Hom.symm {σ σ' : DiscCocone k A E o} (f : σ.Hom σ') : σ'.Hom σ where
  iso r := (f.iso r).symm
  relabel_comm {r} τ := by
    rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, f.relabel_comm τ,
      ← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerRight_comp]
    simp
  fuse_comm r := by
    rw [Iso.symm_hom, Iso.symm_hom,
      ← cancel_epi (Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.pair r).precomp)
        (f.iso (r + 2)).hom),
      ← Functor.whiskerLeft_comp_assoc, Iso.hom_inv_id, ← Category.assoc, ← f.fuse_comm r,
      Category.assoc, ← Functor.whiskerRight_comp]
    simp
  unit_comm r := by
    rw [Iso.symm_hom, Iso.symm_hom,
      ← cancel_epi (Functor.whiskerLeft (FundamentalGroupoid.map (DiscConfiguration.drop r).precomp)
        (f.iso r).hom),
      ← Functor.whiskerLeft_comp_assoc, Iso.hom_inv_id, ← Category.assoc, ← f.unit_comm r,
      Category.assoc, ← Functor.whiskerRight_comp]
    simp

/-- An isomorphism of cocones is an isomorphism of cocones with their transformations. -/
def DiscCocone.Hom.toIso {σ σ' : DiscCocone k A E o} (f : σ.Hom σ') :
    (⟨σ⟩ : DiscCoconeCat k A E o) ≅ ⟨σ'⟩ where
  hom := f.toTransformation
  inv := f.symm.toTransformation
  hom_inv_id := DiscCocone.Transformation.ext (funext fun r => (f.iso r).hom_inv_id)
  inv_hom_id := DiscCocone.Transformation.ext (funext fun r => (f.iso r).inv_hom_id)

variable {D : PresentableLinearCategory.{w, v, uD} k} {σ : DiscCocone k A D o}

/-- A morphism of presentable linear categories, as an object of the colimit preserving linear
functors. -/
def PresentableLinearCategory.Hom.toCocontinuous {D E : PresentableLinearCategory.{w, v, uD} k}
    (Φ : D ⟶ E) : ObjectProperty.FullSubcategory (fun F : D.carrier ⥤ E.carrier =>
      ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) :=
  ⟨Φ.functor, Φ.additive, Φ.linear, Φ.preservesColimits⟩

/-- A universal cocone is a factorization homology. -/
theorem DiscCocone.IsUniversal.isFactorizationHomology (h : σ.IsUniversal) :
    σ.IsFactorizationHomology := fun E => by
  have := h E
  refine { faithful := ⟨fun {Φ Ψ η θ} e => ?_⟩, full := ⟨fun {Φ Ψ} f => ?_⟩,
           essSurj := ⟨fun τ => ?_⟩ }
  · have h₁ := (σ.postcompTransformations E).map_injective (X := Φ.toCocontinuous)
      (Y := Ψ.toCocontinuous) (a₁ := ⟨η.iso.hom⟩) (a₂ := ⟨θ.iso.hom⟩)
      (congrArg DiscCocone.Hom.toTransformation e)
    exact PresentableLinearCategory.hom₂_ext fun X =>
      congrArg (fun t => t.hom.app X) h₁
  · let i : (σ.postcompTransformations E).obj Φ.toCocontinuous ≅
        (σ.postcompTransformations E).obj Ψ.toCocontinuous := f.toIso
    let j := (ObjectProperty.ι _).mapIso ((σ.postcompTransformations E).preimageIso i)
    refine ⟨⟨j⟩, DiscCocone.Hom.ext (funext fun r => Iso.ext ?_)⟩
    exact congrArg (fun t => DiscCocone.Transformation.app t r)
      ((σ.postcompTransformations E).map_preimage i.hom)
  · obtain ⟨⟨F, hF⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := σ.postcompTransformations E) ⟨τ⟩
    let Φ : D ⟶ E :=
      { functor := F, additive := hF.1, linear := hF.2.1, preservesColimits := hF.2.2 }
    exact ⟨Φ, ⟨{ hom := DiscCoconeCat.homOfIso i
                 inv := DiscCoconeCat.homOfIso i.symm
                 hom_inv_id := DiscCocone.Hom.ext (funext fun r => Iso.ext
                   (congrArg (fun g => DiscCocone.Transformation.app g r) i.hom_inv_id))
                 inv_hom_id := DiscCocone.Hom.ext (funext fun r => Iso.ext
                   (congrArg (fun g => DiscCocone.Transformation.app g r) i.inv_hom_id)) }⟩⟩

/-- A universal cocone followed by a linear equivalence is universal. -/
theorem DiscCocone.IsUniversal.postcomp_equivalence {D' : PresentableLinearCategory.{w, v, uD} k}
    (h : σ.IsUniversal) (e : D.carrier ≌ D'.carrier) [e.functor.Additive]
    [e.functor.Linear k] : (σ.postcomp e.functor).IsUniversal := fun E => by
  let R : ObjectProperty.FullSubcategory (fun F : D'.carrier ⥤ E.carrier =>
      ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) ⥤
        ObjectProperty.FullSubcategory (fun F : D.carrier ⥤ E.carrier =>
      ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) :=
    ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj e.functor)
      fun Φ => by
        obtain ⟨_, _, _⟩ := Φ.2
        exact ⟨inferInstanceAs (e.functor ⋙ Φ.1).Additive,
          inferInstanceAs ((e.functor ⋙ Φ.1).Linear k),
          inferInstanceAs (PreservesColimitsOfSize.{v, v} (e.functor ⋙ Φ.1))⟩
  have : R.EssSurj := ⟨fun Φ => by
    obtain ⟨_, _, _⟩ := Φ.2
    exact ⟨⟨e.inverse ⋙ Φ.1, inferInstanceAs (e.inverse ⋙ Φ.1).Additive,
      inferInstanceAs ((e.inverse ⋙ Φ.1).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (e.inverse ⋙ Φ.1))⟩,
      ⟨ObjectProperty.isoMk _ (e.funInvIdAssoc Φ.1)⟩⟩⟩
  have : R.IsEquivalence := { }
  have := h E
  refine Functor.isEquivalence_of_iso (F := R ⋙ σ.postcompTransformations E) ?_
  refine NatIso.ofComponents (fun Φ => DiscCocone.Hom.toIso
    { iso := fun r => Iso.refl _
      relabel_comm := fun τ => by
        ext x X; exact (Category.comp_id _).trans (Category.id_comp _).symm
      fuse_comm := fun r => by
        ext x X; exact (Category.comp_id _).trans (Category.id_comp _).symm
      unit_comm := fun r => by
        ext x X; exact (Category.comp_id _).trans (Category.id_comp _).symm })
    fun η => DiscCocone.Transformation.ext (funext fun r => ?_)
  ext x X
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Canon

end
