import Canon.Lemmas.EtaleDuality.Engine.AffineSite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleNeighbourhoods

/-!
# The small étale site of a scheme over a quotient stack

Let `p` be an affine scheme over a quotient stack. The affine schemes that are étale over `p` are
schemes over the stack as well. This gives a fully faithful functor from the small étale site of `p`
to the objects of the lisse-étale site over `p`. It is flat, continuous and cocontinuous.

## Main definitions

* `WebsterWilliamson.QuotientStack.ofSmall p`: the functor.

## Main results

* `WebsterWilliamson.QuotientStack.exists_iso_ofSmall`: its essential image are the étale schemes
  over `p`.
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

open EtaleDuality.AffineEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- A morphism of schemes over the stack is an isomorphism, if the map of functions is. -/
theorem LisseEtale.isIso_of_bijective {p q : LisseEtale S F} {f : p ⟶ q}
    (hf : Function.Bijective f.algHom) : IsIso f := by
  let e : q.ring ≃ₐ[k] p.ring := .ofBijective f.algHom hf
  have h₁ : f.algHom.comp e.symm.toAlgHom = AlgHom.id k _ := AlgHom.ext e.apply_symm_apply
  have h₂ : e.symm.toAlgHom.comp f.algHom = AlgHom.id k _ := AlgHom.ext e.symm_apply_apply
  let g : q ⟶ p := .mk e.symm.toAlgHom
    (by rw [← f.comp_structureMap, ← AlgHom.comp_assoc, h₂, AlgHom.id_comp])
    (mapGroup e.symm.toAlgHom f.translation)⁻¹ (by
      rw [inv_smul_eq_iff, ← mapPoint_smul, f.translation_smul, ← mapPoint_comp, h₂, mapPoint_id])
  refine ⟨g, Hom.ext h₁ ?_, Hom.ext h₂ (mul_inv_cancel _)⟩
  change mapGroup f.algHom (mapGroup e.symm.toAlgHom f.translation)⁻¹ * f.translation = 1
  rw [map_inv, ← mapGroup_comp, h₁, mapGroup_id, inv_mul_cancel]

/-- The scheme of an object of the lisse-étale site. -/
abbrev LisseEtale.spectrum (p : LisseEtale S F) : Scheme.{0} := Spec (.of p.ring)

variable {p : LisseEtale S F}

section

variable (U V : p.spectrum.AffineEtale)

/-- The functions on an étale scheme over `p` are an algebra over those on `p`. -/
abbrev smallAlgebra : Algebra p.ring (ring U) := (Spec.preimage U.hom).hom.toAlgebra

attribute [local instance] smallAlgebra

/-- The functions on an étale scheme over `p` are an algebra over `k`. -/
abbrev smallBaseAlgebra : Algebra k (ring U) :=
  ((algebraMap p.ring (ring U)).comp (algebraMap k p.ring)).toAlgebra

attribute [local instance] smallBaseAlgebra

instance : IsScalarTower k p.ring (ring U) := .of_algebraMap_eq fun _ ↦ rfl

theorem specMap_algebraMap : Spec.map (CommRingCat.ofHom (algebraMap p.ring (ring U))) = U.hom :=
  Spec.map_preimage U.hom

instance : Algebra.Etale p.ring (ring U) := by
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap p.ring (ring U)))) := by
    rw [specMap_algebraMap]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this

variable {U V}

theorem ringMap_algebraMap (f : U ⟶ V) (c : p.ring) :
    ringMap f (algebraMap p.ring (ring V) c) = algebraMap p.ring (ring U) c := by
  have h := specMap_ringMap f
  rw [← specMap_algebraMap U, ← specMap_algebraMap V, ← Spec.map_comp] at h
  exact congr(($(Spec.map_injective h)).hom c)

/-- The map of functions of a morphism of affine étale schemes. -/
def ringAlgHom (f : U ⟶ V) : ring V →ₐ[p.ring] ring U :=
  ⟨(ringMap f).hom, ringMap_algebraMap f⟩

end

attribute [local instance] smallAlgebra smallBaseAlgebra

section

variable {A B : Type} [CommRing A] [Algebra k A] [Algebra p.ring A] [IsScalarTower k p.ring A]
  [Algebra.Etale p.ring A] [CommRing B] [Algebra k B] [Algebra p.ring B] [IsScalarTower k p.ring B]
  [Algebra.Etale p.ring B]

/-- A map between étale algebras gives a morphism in the lisse-étale site. -/
def ofEtaleHom (f : A →ₐ[p.ring] B) : p.ofEtale B ⟶ p.ofEtale A :=
  .mk (p := p.ofEtale B) (q := p.ofEtale A) (f.restrictScalars k)
    (AlgHom.ext fun c ↦ f.commutes (p.structureMap c)) 1 <|
      (one_smul _ _).trans <| (congrArg (mapPoint · p.point) (AlgHom.ext fun c ↦
        (f.commutes c).symm)).trans (mapPoint_comp ..)

theorem ofEtaleHom_comp_ofEtaleMap (f : A →ₐ[p.ring] B) :
    ofEtaleHom f ≫ p.ofEtaleMap A = p.ofEtaleMap B :=
  LisseEtale.Hom.ext (AlgHom.ext f.commutes) ((mul_one _).trans (map_one _))

end

variable (p) in
/-- The schemes that are étale over an object of the lisse-étale site are objects over it. -/
def ofSmall : p.spectrum.AffineEtale ⥤ Over p where
  obj U := Over.mk (p.ofEtaleMap (ring U))
  map f := Over.homMk (ofEtaleHom (ringAlgHom f)) (ofEtaleHom_comp_ofEtaleMap _)
  map_id _ := Over.OverMorphism.ext <| LisseEtale.Hom.ext rfl rfl
  map_comp _ _ := Over.OverMorphism.ext <| LisseEtale.Hom.ext rfl <|
    ((mul_one _).trans (map_one _)).symm

section

variable {U V : p.spectrum.AffineEtale} {Y : Over p}

/-- The map of functions of a morphism to an étale scheme over `p`. -/
def functionMap (f : Y ⟶ (ofSmall p).obj U) : ring U →+* Y.left.ring :=
  (LisseEtale.Hom.algHom f.left).toRingHom

theorem functionMap_algebraMap (f : Y ⟶ (ofSmall p).obj U) (c : p.ring) :
    functionMap f (algebraMap p.ring (ring U) c) = LisseEtale.Hom.algHom Y.hom c :=
  congr(LisseEtale.Hom.algHom $(Over.w f) c)

/-- Morphisms to an étale scheme over `p` are determined by the map of functions. -/
theorem functionMap_injective :
    Function.Injective (functionMap : (Y ⟶ (ofSmall p).obj U) → (ring U →+* Y.left.ring)) :=
  fun f g h ↦ Over.OverMorphism.ext <| LisseEtale.hom_ext_of_comp (p.ofEtaleMap (ring U))
    (AlgHom.coe_ringHom_injective h) ((Over.w f).trans (Over.w g).symm)

/-- A map of functions over `p` gives a morphism to an étale scheme over `p`. -/
theorem exists_functionMap_eq {f : ring U →+* Y.left.ring}
    (hf : ∀ c, f (algebraMap p.ring (ring U) c) = LisseEtale.Hom.algHom Y.hom c) :
    ∃ g : Y ⟶ (ofSmall p).obj U, functionMap g = f := by
  let f' : ring U →ₐ[k] Y.left.ring :=
    ⟨f, fun c ↦ (hf (algebraMap k p.ring c)).trans ((LisseEtale.Hom.algHom Y.hom).commutes c)⟩
  have h : f'.comp (IsScalarTower.toAlgHom k p.ring (ring U)) = LisseEtale.Hom.algHom Y.hom :=
    AlgHom.ext hf
  let g : Y.left ⟶ p.ofEtale (ring U) := .mk (q := p.ofEtale (ring U)) f'
    ((AlgHom.comp_assoc ..).symm.trans ((congrArg (·.comp p.structureMap) h).trans
      (LisseEtale.Hom.comp_structureMap Y.hom))) (LisseEtale.Hom.translation Y.hom)
    ((LisseEtale.Hom.translation_smul Y.hom).trans ((congrArg (mapPoint · p.point) h.symm).trans
      (mapPoint_comp ..)))
  exact ⟨Over.homMk g (LisseEtale.Hom.ext h ((congrArg (· * _) (map_one _)).trans (one_mul _))),
    rfl⟩

end

theorem functionMap_map {U V : p.spectrum.AffineEtale} (f : U ⟶ V) :
    functionMap ((ofSmall p).map f) = (ringMap f).hom :=
  rfl

/-- A map of functions over `p` gives a morphism of affine étale schemes. -/
theorem exists_ringMap_eq {U V : p.spectrum.AffineEtale} {f : ring V →+* ring U}
    (hf : ∀ c, f (algebraMap p.ring (ring V) c) = algebraMap p.ring (ring U) c) :
    ∃ g : U ⟶ V, (ringMap g).hom = f := by
  refine ⟨homMk (CommRingCat.ofHom f) ?_, rfl⟩
  refine (congrArg (_ ≫ ·) (specMap_algebraMap V).symm).trans ((Spec.map_comp _ _).symm.trans ?_)
  exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hf))).trans (specMap_algebraMap U)

section

variable (A : Type) [CommRing A] [Algebra p.ring A] [Algebra.Etale p.ring A]

variable (p) in
/-- The scheme of an étale algebra. -/
def smallOfAlgebra : p.spectrum.AffineEtale :=
  .mk (Spec.map (CommRingCat.ofHom (algebraMap p.ring A)))

theorem algebraMap_smallOfAlgebra (c : p.ring) :
    algebraMap p.ring (ring (smallOfAlgebra p A)) c = algebraMap p.ring A c :=
  congr(($(Spec.map_injective (specMap_algebraMap (smallOfAlgebra p A)))).hom c)

variable {A}

theorem exists_ringMap_smallOfAlgebra {U : p.spectrum.AffineEtale} {f : ring U →+* A}
    (hf : ∀ c, f (algebraMap p.ring (ring U) c) = algebraMap p.ring A c) :
    ∃ g : smallOfAlgebra p A ⟶ U, (ringMap g).hom = f :=
  exists_ringMap_eq fun c ↦ (hf c).trans (algebraMap_smallOfAlgebra A c).symm

end

/-- A map from an étale algebra gives a morphism to its scheme. -/
theorem exists_functionMap_smallOfAlgebra {Y : Over p} {A : Type} [CommRing A] [Algebra p.ring A]
    [Algebra.Etale p.ring A] {f : A →+* Y.left.ring}
    (hf : ∀ c, f (algebraMap p.ring A c) = LisseEtale.Hom.algHom Y.hom c) :
    ∃ g : Y ⟶ (ofSmall p).obj (smallOfAlgebra p A), functionMap g = f :=
  exists_functionMap_eq fun c ↦ (congrArg f (algebraMap_smallOfAlgebra A c)).trans (hf c)

/-- A morphism to an étale scheme over `p`, as a map of algebras. -/
abbrev functionAlgHom {U : p.spectrum.AffineEtale} {Y : Over p} (f : Y ⟶ (ofSmall p).obj U) :
    letI := (LisseEtale.Hom.algHom Y.hom).toRingHom.toAlgebra
    ring U →ₐ[p.ring] Y.left.ring :=
  letI := (LisseEtale.Hom.algHom Y.hom).toRingHom.toAlgebra
  ⟨functionMap f, functionMap_algebraMap f⟩

instance : RepresentablyFlat (ofSmall p) where
  cofiltered Y :=
    { nonempty := by
        obtain ⟨a, -⟩ := exists_functionMap_smallOfAlgebra (A := p.ring) (Y := Y)
          (f := (LisseEtale.Hom.algHom Y.hom).toRingHom) fun _ ↦ rfl
        exact ⟨StructuredArrow.mk a⟩
      cone_objs X₁ X₂ := by
        let := (LisseEtale.Hom.algHom Y.hom).toRingHom.toAlgebra
        let a : Y ⟶ (ofSmall p).obj X₁.right := X₁.hom
        let b : Y ⟶ (ofSmall p).obj X₂.right := X₂.hom
        have : Algebra.Etale p.ring (ring X₁.right ⊗[p.ring] ring X₂.right) :=
          .comp p.ring (ring X₁.right) _
        let i₁ : ring X₁.right →ₐ[p.ring] ring X₁.right ⊗[p.ring] ring X₂.right :=
          Algebra.TensorProduct.includeLeft
        let i₂ : ring X₂.right →ₐ[p.ring] ring X₁.right ⊗[p.ring] ring X₂.right :=
          Algebra.TensorProduct.includeRight
        let μ := Algebra.TensorProduct.productMap (functionAlgHom a) (functionAlgHom b)
        obtain ⟨c, hc⟩ := exists_functionMap_smallOfAlgebra (Y := Y) (f := μ.toRingHom) μ.commutes
        obtain ⟨u, hu⟩ :=
          exists_ringMap_smallOfAlgebra (U := X₁.right) (f := i₁.toRingHom) i₁.commutes
        obtain ⟨v, hv⟩ :=
          exists_ringMap_smallOfAlgebra (U := X₂.right) (f := i₂.toRingHom) i₂.commutes
        refine ⟨StructuredArrow.mk c, StructuredArrow.homMk u (functionMap_injective ?_),
          StructuredArrow.homMk v (functionMap_injective ?_), trivial⟩
        · exact (congrArg₂ RingHom.comp hc hu).trans (congrArg AlgHom.toRingHom
            (Algebra.TensorProduct.productMap_left (functionAlgHom a) (functionAlgHom b)))
        · exact (congrArg₂ RingHom.comp hc hv).trans (congrArg AlgHom.toRingHom
            (Algebra.TensorProduct.productMap_right (functionAlgHom a) (functionAlgHom b)))
      cone_maps X₁ X₂ f g := by
        let := (LisseEtale.Hom.algHom Y.hom).toRingHom.toAlgebra
        let a : Y ⟶ (ofSmall p).obj X₁.right := X₁.hom
        let f' := ringAlgHom f.right
        let g' := ringAlgHom g.right
        have hf : (functionAlgHom a).comp f' = functionAlgHom X₂.hom :=
          AlgHom.ext fun x ↦ congr(functionMap $(StructuredArrow.w f) x)
        have hg : (functionAlgHom a).comp g' = functionAlgHom X₂.hom :=
          AlgHom.ext fun x ↦ congr(functionMap $(StructuredArrow.w g) x)
        let μ := Algebra.TensorProduct.productMap f' g'
        let d := μ (Algebra.FormallyUnramified.elem p.ring (ring X₂.right))
        have hμ : (functionAlgHom a).comp μ =
            (functionAlgHom X₂.hom).comp (Algebra.TensorProduct.lmul' p.ring) := by
          refine Algebra.TensorProduct.ext ?_ (AlgHom.ext fun x ↦ ?_)
          · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, Algebra.TensorProduct.productMap_left, hf,
              Algebra.TensorProduct.lmul'_comp_includeLeft, AlgHom.comp_id]
          · exact (congrArg (functionAlgHom a)
              (Algebra.TensorProduct.productMap_right_apply f' g' x)).trans
                ((congr($hg x)).trans (congrArg (functionAlgHom X₂.hom) (by simp)))
        have hd : functionMap a d = 1 := (congr($hμ _)).trans <|
          (congrArg (functionAlgHom X₂.hom) Algebra.FormallyUnramified.lmul_elem).trans (map_one _)
        have : Algebra.Etale (ring X₁.right) (Localization.Away d) := .of_isLocalizationAway d
        have : Algebra.Etale p.ring (Localization.Away d) := .comp p.ring (ring X₁.right) _
        obtain ⟨u, hu⟩ := exists_ringMap_smallOfAlgebra (U := X₁.right)
          (f := algebraMap (ring X₁.right) (Localization.Away d)) fun c ↦
            (IsScalarTower.algebraMap_apply p.ring (ring X₁.right) (Localization.Away d) c).symm
        have hu' : IsUnit (functionMap a d) := hd ▸ isUnit_one
        obtain ⟨c, hc⟩ := exists_functionMap_smallOfAlgebra (Y := Y)
          (f := IsLocalization.Away.lift (S := Localization.Away d) d hu') fun c ↦ by
            rw [IsScalarTower.algebraMap_apply p.ring (ring X₁.right), IsLocalization.Away.lift_eq]
            exact functionMap_algebraMap a c
        refine ⟨StructuredArrow.mk c, StructuredArrow.homMk u (functionMap_injective ?_), ?_⟩
        · exact (congrArg₂ RingHom.comp hc hu).trans
            (IsLocalization.Away.lift_comp (S := Localization.Away d) d hu')
        · have e (x : ring X₂.right) :
              algebraMap (ring X₁.right) (Localization.Away d) (f' x) = algebraMap _ _ (g' x) := by
            have hx := congrArg μ (Algebra.FormallyUnramified.one_tmul_mul_elem (R := p.ring) x)
            rw [map_mul, map_mul, Algebra.TensorProduct.productMap_apply_tmul,
              Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, one_mul, mul_one] at hx
            refine ((IsLocalization.Away.algebraMap_isUnit d).mul_right_cancel ?_).symm
            rw [← map_mul, ← map_mul]
            exact congrArg _ hx
          exact StructuredArrow.ext _ _ (hom_ext (CommRingCat.hom_ext (RingHom.ext fun x ↦
            congr($hu (f' x)).trans ((e x).trans congr($hu (g' x)).symm)))) }

instance : (ofSmall p).Full where
  map_surjective b :=
    let ⟨g, hg⟩ := exists_ringMap_eq (functionMap_algebraMap b)
    ⟨g, functionMap_injective ((functionMap_map g).trans hg)⟩

instance : (ofSmall p).Faithful where
  map_injective h := hom_ext (CommRingCat.hom_ext (congrArg functionMap h))

/-- The étale schemes over `p` are the essential image of the small étale site. -/
theorem exists_iso_ofSmall {Y : Over p} (hY : LisseEtale.IsEtale Y.hom) :
    ∃ U, Nonempty (Y ≅ (ofSmall p).obj U) := by
  let := (LisseEtale.Hom.algHom Y.hom).toRingHom.toAlgebra
  have : Algebra.Etale p.ring Y.left.ring := hY
  obtain ⟨g, hg⟩ := exists_functionMap_smallOfAlgebra (Y := Y) (f := .id Y.left.ring) fun _ ↦ rfl
  have : IsIso ((Over.forget p).map g) := LisseEtale.isIso_of_bijective <| by
    change Function.Bijective (functionMap g)
    rw [hg]
    exact Function.bijective_id
  have : IsIso g := isIso_of_reflects_iso g (Over.forget p)
  exact ⟨_, ⟨asIso g⟩⟩

theorem isEtale_ofSmall_hom (U : p.spectrum.AffineEtale) :
    LisseEtale.IsEtale ((ofSmall p).obj U).hom :=
  p.isEtale_ofEtaleMap _

theorem isEtale_ofSmall_map {U V : p.spectrum.AffineEtale} (f : U ⟶ V) :
    LisseEtale.IsEtale ((ofSmall p).map f).left :=
  .of_comp (p.isEtale_ofEtaleMap (ring V)) <|
    (congrArg LisseEtale.IsEtale (Over.w ((ofSmall p).map f))).mpr (p.isEtale_ofEtaleMap (ring U))

theorem coverPreserving_ofSmall : CoverPreserving (Scheme.AffineEtale.topology p.spectrum)
    ((lisseEtaleTopology S F).over p) (ofSmall p) where
  cover_preserve {U R} hR P := by
    obtain ⟨V, f, hf, Q, rfl⟩ := mem_topology_iff.1 hR P
    exact ⟨_, _, Sieve.image_mem_functorPushforward _ _ (Sieve.image_mem_functorPushforward _ _ hf),
      isEtale_ofSmall_map f, Q, rfl⟩

instance : (ofSmall p).IsContinuous (Scheme.AffineEtale.topology p.spectrum)
    ((lisseEtaleTopology S F).over p) :=
  Functor.isContinuous_iff_coverPreserving.2 coverPreserving_ofSmall

instance : (ofSmall p).IsCocontinuous (Scheme.AffineEtale.topology p.spectrum)
    ((lisseEtaleTopology S F).over p) where
  cover_lift {U R} hR := mem_topology_iff.2 fun P ↦ by
    obtain ⟨q, f, hf, hf', Q, rfl⟩ := hR P
    let Y := (ofSmall p).obj U
    let Y' : Over p := Over.mk (f ≫ Y.hom)
    let f' : Y' ⟶ Y := Over.homMk f
    obtain ⟨V, ⟨e⟩⟩ := exists_iso_ofSmall (Y := Y') (hf'.comp (p.isEtale_ofEtaleMap (ring U)))
    obtain ⟨g, hg⟩ := (ofSmall p).map_surjective (e.inv ≫ f')
    refine ⟨V, g, ?_, Q.comap (functionMap e.hom), ?_⟩
    · change R ((ofSmall p).map g)
      rw [hg]
      exact R.downward_closed ((Sieve.overEquiv_iff R f).1 hf) e.inv
    · have h : e.hom ≫ (ofSmall p).map g = f' := by rw [hg, e.hom_inv_id_assoc]
      exact congr(PrimeSpectrum.comap (functionMap $h) Q)

end WebsterWilliamson.QuotientStack
