import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesFunctor

/-!
# Sheaves on the lisse-étale site of a quotient stack

Let the quotient stack `S` be the quotient of a scheme `X` by a group scheme `G`. The smooth maps to
`S` from affine schemes over `F` that lift to the space are enough for the lisse-étale site of the
base change to `F` of the quotient stack of `G` acting on `X`: étale locally, every smooth map to
the base change is such a map. So the two sites have the same sheaves.

## Main results

* `WebsterWilliamson.QuotientStack.SchemeAction.exists_isEtale_map`: smooth maps to the base change
  lift étale locally.
* `WebsterWilliamson.QuotientStack.SchemeAction.isDenseSubsite_toSmoothOver`,
  `WebsterWilliamson.QuotientStack.SchemeAction.isEquivalence_toSmoothOver`: the sites have the same
  sheaves.
-/

open AlgebraicGeometry CategoryTheory Bicategory MonoidalCategory CartesianMonoidalCategory Opposite
open Pseudofunctor.CoGrothendieck

open scoped MonObj

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k]

/-- In a covering for the étale topology, every point has an étale neighbourhood that is the
spectrum of an algebra. -/
theorem exists_spec_of_mem_etaleTopology {T : Over (Spec (.of k))} {R : Sieve T}
    (hR : R ∈ (Scheme.etaleTopology.over _) T) (t : T.left) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (f : spec k A ⟶ T), R f ∧ Etale f.left ∧
      t ∈ Set.range f.left := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h⟩ := Scheme.mem_grothendieckTopology_iff.1 hR
  obtain ⟨i, t, rfl⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1 t
  obtain ⟨j, t, rfl⟩ := (𝒰.X i).affineCover.exists_eq t
  let g := (𝒰.X i).affineCover.f j ≫ 𝒰.f i
  obtain ⟨⟨A⟩, ⟨e⟩⟩ := (essImage_algSpec (G := Over.mk (g ≫ T.hom))).2
    (inferInstanceAs (IsAffine ((𝒰.X i).affineCover.X j)))
  let f : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g
  have hf : R f := (Sieve.overEquiv_iff R g).1 (Sieve.downward_closed _ (h _ _ ⟨i⟩) _)
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  refine ⟨A, inferInstance, inferInstance, e.hom ≫ f, R.downward_closed hf _,
    inferInstanceAs (Etale (e.hom.left ≫ g)), e.inv.left t, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e.inv_hom_id_assoc]
  rfl

namespace SchemeAction

/-- A scheme that is smooth over the base change to `Z` of the quotient of `X` by `G` is locally of
finite type over `Z`. -/
theorem locallyOfFiniteType_of_smooth {G X T Z : Over (Spec (.of k))} [GrpObj G]
    [LocallyOfFiniteType X.hom] {f : T ⊗ G ⟶ X} {r : T ⟶ Z}
    (h : Smooth (lift f (fst T G ≫ r)).left) : LocallyOfFiniteType r.left := by
  let e : T ⟶ T ⊗ G := lift (𝟙 T) 1
  have he : e ≫ fst T G = 𝟙 T := lift_fst _ _
  have : LocallyOfFiniteType (snd X Z).left :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd X.hom Z.hom))
  have : LocallyOfFiniteType e.left := by
    have : LocallyOfFiniteType (e.left ≫ (fst T G).left) := by
      rw [← Over.comp_left, he]
      exact inferInstanceAs (LocallyOfFiniteType (𝟙 T.left))
    exact locallyOfFiniteType_of_comp _ (fst T G).left
  have h' : r = e ≫ lift f (fst T G ≫ r) ≫ snd X Z := by
    rw [lift_snd, reassoc_of% he]
  rw [h', Over.comp_left, Over.comp_left]
  infer_instance

variable {S : QuotientStack k} {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  (P : S.SchemeAction G X) {M : LocallyDiscrete (Over (Spec (.of k)))ᵒᵖ ⥤ᵖ Cat.{0, w}}
  {φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) M} (hφ : IsQuotientStack φ)
  [IsAffineHom G.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsSeparable k F]

theorem isEtale_toSmoothOver_map_iff {p q : LisseEtale S F} (f : p ⟶ q) :
    SmoothOver.IsEtale ((P.toSmoothOver F hφ).map f) ↔ LisseEtale.IsEtale f :=
  HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom f.algHom.toRingHom)

variable [(forget M).IsFiberedInGroupoids]

/-- **Smooth maps to the base change of a quotient stack lift to the space étale locally**: every
point of a scheme that is smooth over the base change to `F` has an étale neighbourhood that is
given by a point of the space with values in an algebra of finite type over `F`. -/
theorem exists_isEtale_map (y : SmoothOver ((forget M).baseProjection (spec k F)))
    (t : y.obj.left.base.left) : ∃ (p : LisseEtale S F) (f : (P.toSmoothOver F hφ).obj p ⟶ y),
      SmoothOver.IsEtale f ∧ t ∈ Set.range f.hom.left.base.left := by
  have := hφ.smooth
  obtain ⟨R, hR, h⟩ := hφ.exists_hom_total y.obj.left
  obtain ⟨A, _, _, f, hf, hf', ht⟩ := exists_spec_of_mem_etaleTopology hR t
  obtain ⟨x, m, rfl⟩ := h f hf
  obtain ⟨x, rfl⟩ := (P.pointEquiv A).surjective x
  obtain ⟨s, hs⟩ := specMap_surjective (m.base ≫ y.obj.hom)
  let m' : ActionPoint.totalOver φ (P.pointEquiv A x) (specMap s) ⟶ y.obj :=
    CostructuredArrow.homMk m hs.symm
  have : Etale m.base.left := hf'
  have h₁ := (hφ.isSchematicAt_baseProjection_iff _ _).1 (isSchematicAt_of_hom y.property m'
    (inferInstanceAs (Smooth m.base.left)))
  have h₂ : s.toRingHom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom s.toRingHom)).1 (locallyOfFiniteType_of_smooth h₁)
  exact ⟨⟨⟨.of k A, s, x⟩, h₂, (P.isSmooth_iff s h₂ x).2 h₁⟩, ⟨m'⟩, hf', ht⟩

variable (F)

theorem isCoverDense_toSmoothOver :
    (P.toSmoothOver F hφ).IsCoverDense (SmoothOver.topology _) where
  is_cover y t := by
    obtain ⟨p, f, hf, ht⟩ := P.exists_isEtale_map hφ y t
    exact ⟨_, f, Presieve.in_coverByImage _ f, hf, ht⟩

/-- The smooth maps that lift to the space are a dense subsite of the lisse-étale site of the base
change. -/
instance isDenseSubsite_toSmoothOver :
    (P.toSmoothOver F hφ).IsDenseSubsite (lisseEtaleTopology S F) (SmoothOver.topology _) where
  isCoverDense' := P.isCoverDense_toSmoothOver hφ F
  functorPushforward_mem_iff {p R} := by
    let u := P.toSmoothOver F hφ
    refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
    · obtain ⟨y, f, ⟨q, g, a, hg, e⟩, hf, t, rfl⟩ := h t
      obtain ⟨r, b, hb, t, rfl⟩ := P.exists_isEtale_map hφ y t
      obtain ⟨c, hc⟩ := u.map_surjective (b ≫ a)
      have e' : u.map (c ≫ g) = b ≫ f := by
        rw [u.map_comp, hc, e, Category.assoc]
      refine ⟨r, c ≫ g, R.downward_closed hg c, ?_, t, congr(($e').hom.left.base.left t)⟩
      rw [← P.isEtale_toSmoothOver_map_iff hφ, e']
      exact hb.comp hf
    · obtain ⟨q, f, hf, hf', t, rfl⟩ := h t
      exact ⟨_, u.map f, Sieve.image_mem_functorPushforward _ _ hf,
        (P.isEtale_toSmoothOver_map_iff hφ f).2 hf', t, rfl⟩

/-- **Sheaves on the lisse-étale site of a quotient stack.** Restriction is an equivalence from the
sheaves on the lisse-étale site of the base change to the sheaves on the smooth maps that lift to
the space. -/
instance isEquivalence_toSmoothOver (R : Type) [CommRing R] :
    ((P.toSmoothOver F hφ).sheafPushforwardContinuous (ModuleCat.{0} R) (lisseEtaleTopology S F)
      (SmoothOver.topology _)).IsEquivalence := by
  have (y : (SmoothOver ((forget M).baseProjection (spec k F)))ᵒᵖ) : Limits.HasLimitsOfShape
      (StructuredArrow y (P.toSmoothOver F hφ).op) (ModuleCat.{0} R) :=
    Limits.hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  infer_instance

end SchemeAction

end WebsterWilliamson.QuotientStack
