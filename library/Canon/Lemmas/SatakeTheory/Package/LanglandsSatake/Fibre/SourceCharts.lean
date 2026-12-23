import Canon.Lemmas.LanglandsSatake.Fibre.ParameterProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyMaps

/-!
# Charts of sources of families and their products over the parameter

Let `q : G ⨯ S ⟶ Y ⨯ S` and the closed immersion `e : X ⨯ S ⟶ Y ⨯ S` keep the parameter and let
`D` be an open of `G ⨯ S`. A source chart over an open `U` of `X` is a closed immersion of a
product `Z ⨯ S` in `familyOpen q e fst U` over a map `Z ⟶ X`, covering what is outside `D`. Charts
over a cover make the direct image to `S` of the module of the family constant. The product over
`S` of two source charts is one, so the charts of a factor give those of the family of pairs, whose
map is such a product with a constant last factor.

## Main definitions

* `LanglandsSatake.prodVarietyParameterMap`
* `LanglandsSatake.SourceChart`, `LanglandsSatake.SourceChart.prod`,
  `LanglandsSatake.SourceChart.constantFactor`

## Main results

* `LanglandsSatake.constant_push_of_sourceCharts`
* `LanglandsSatake.insertFactor_eq_parameterProdMap`, `LanglandsSatake.familyQ_eq_parameterProdMap`:
  the family of pairs is such a product.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k]

section Lift

variable {A X : SmoothVariety k} (f : A ⟶ X) (U : X.obj.left.Opens)
  (h : Set.range (toSchemeHom f) ⊆ (U : Set X.obj.left))

/-- A map into an open as a map to that open. -/
def openLift : A ⟶ restrictOpen X U :=
  have hsub : Set.range (toSchemeHom f) ⊆ Set.range U.ι := fun _ ht => U.range_ι.ge (h ht)
  let l : A.obj.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι (toSchemeHom f) hsub
  ObjectProperty.homMk (Over.homMk l
    ((IsOpenImmersion.lift_fac_assoc U.ι (toSchemeHom f) hsub X.obj.hom).trans (Over.w f.hom)))

@[reassoc]
theorem openLift_comp : openLift f U h ≫ openInclusion X U = f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι (toSchemeHom f) _))

/-- An immersion with range closed in an open is a closed immersion in that open. -/
theorem isClosedImmersion_openLift [IsImmersion (toSchemeHom f)]
    (hcl : closure (Set.range (toSchemeHom f)) ∩ U ⊆ Set.range (toSchemeHom f)) :
    IsClosedImmersion (toSchemeHom (openLift f U h)) := by
  have he : toSchemeHom (openLift f U h) ≫ U.ι = toSchemeHom f :=
    IsOpenImmersion.lift_fac U.ι (toSchemeHom f) _
  have : IsImmersion (toSchemeHom (openLift f U h) ≫ U.ι) := he.symm ▸ inferInstance
  have : IsImmersion (toSchemeHom (openLift f U h)) := IsImmersion.of_comp _ U.ι
  refine IsClosedImmersion.iff_isPreimmersion.2 ⟨inferInstance, ?_⟩
  have hr : Set.range (toSchemeHom (openLift f U h)) =
      U.ι ⁻¹' closure (Set.range (toSchemeHom f)) := by
    refine Set.ext fun t => ⟨?_, fun ht => ?_⟩
    · rintro ⟨a, rfl⟩
      exact subset_closure ⟨a, congr($he a).symm⟩
    · obtain ⟨a, ha⟩ := hcl ⟨ht, U.range_ι.le ⟨t, rfl⟩⟩
      exact ⟨a, U.ι.injective (congr($he a).trans ha)⟩
  rw [hr]
  exact isClosed_closure.preimage U.ι.continuous

omit f h in
/-- The range of a closed immersion in an open is closed there. -/
theorem closure_range_inter_subset (γ : A ⟶ restrictOpen X U)
    [IsClosedImmersion (toSchemeHom γ)] :
    closure (Set.range (toSchemeHom (γ ≫ openInclusion X U))) ∩ U ⊆
      Set.range (toSchemeHom (γ ≫ openInclusion X U)) := by
  rintro t ⟨ht, htU⟩
  have hr : Set.range (toSchemeHom (γ ≫ openInclusion X U)) =
      U.ι '' Set.range (toSchemeHom γ) := Set.range_comp U.ι (toSchemeHom γ)
  obtain ⟨t', rfl⟩ := U.range_ι.ge htU
  rw [hr] at ht ⊢
  refine ⟨t', (toSchemeHom γ).isClosedEmbedding.isClosed_range.closure_subset ?_, rfl⟩
  exact U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _ ▸ ht

end Lift

variable {G₁ G₂ X₁ X₂ Y₁ Y₂ G X Y S : SmoothVariety k}

/-- The product over the parameter of two maps of varieties. -/
def prodVarietyParameterMap (f : prodVariety X₁ S ⟶ prodVariety Y₁ S)
    (g : prodVariety X₂ S ⟶ prodVariety Y₂ S) :
    prodVariety (prodVariety X₁ X₂) S ⟶ prodVariety (prodVariety Y₁ Y₂) S :=
  ObjectProperty.homMk (parameterProdMap f.hom g.hom)

instance isClosedImmersion_id (X : SmoothVariety k) : IsClosedImmersion (toSchemeHom (𝟙 X)) :=
  inferInstanceAs (IsClosedImmersion (𝟙 X.obj.left))

/-- **A chart of the source of a family.** -/
structure SourceChart (q : prodVariety G S ⟶ prodVariety Y S)
    (e : prodVariety X S ⟶ prodVariety Y S) [IsClosedImmersion (toSchemeHom e)]
    (D : (prodVariety G S).obj.left.Opens) (off : X.obj.left.Opens) (U : X.obj.left.Opens) where
  /-- The source without the parameter. -/
  source : SmoothVariety k
  /-- The chart. -/
  γ : prodVariety source S ⟶
    restrictOpen (prodVariety G S) (familyOpen q e (prodVarietyFst X S) U)
  isClosedImmersion_γ : IsClosedImmersion (toSchemeHom γ)
  /-- The point of `X` under a point of the source. -/
  point₀ : source ⟶ X
  γ_comp : γ ≫ openInclusion (prodVariety G S) _ ≫ q = prodVarietyMap point₀ S ≫ e
  mem_off : ∀ x : point (k := k) ⟶ prodVariety source S,
    pointImage (x ≫ γ ≫ openInclusion (prodVariety G S) _) ∈ D →
      pointImage (x ≫ prodVarietyFst source S ≫ point₀) ∈ off
  cover : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U →
    o ∈ D ∨ o ∈ Set.range (toSchemeHom (γ ≫ openInclusion (prodVariety G S) _))

section Chart

variable {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off U : X.obj.left.Opens}

/-- A source chart as a chart of the family whose pairing is the identity. -/
def SourceChart.toFamilyChart (F : SourceChart q e D off U)
    (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _) :
    FamilyChart (prodVarietyFst X S) e q D off (𝟙 (prodVariety G S)) (prodVarietySnd G S) q e
      (prodVarietyFst X S) U :=
  let γ' : prodVariety F.source S ⟶ restrictOpen (prodVariety G S)
      (toSchemeHom (𝟙 (prodVariety G S)) ⁻¹ᵁ familyOpen q e (prodVarietyFst X S) U) := F.γ
  letI : IsClosedImmersion (toSchemeHom γ') := F.isClosedImmersion_γ
  FamilyChart.ofProduct (prodVarietyFst X S) e q D off (𝟙 _) (prodVarietySnd G S) q e
    (prodVarietyFst X S) γ' (prodVarietyMap F.point₀ S) F.point₀ (𝟙 F.source) (Iso.refl _) F.γ
    (prodVarietyMap F.point₀ S) F.point₀ F.γ_comp
    (ObjectProperty.hom_ext _ (prod.map_fst _ _)) F.mem_off
    (by
      rw [Iso.refl_hom, Category.id_comp, show prodVarietyMap (𝟙 F.source) S = 𝟙 _ from
        ObjectProperty.hom_ext _ Limits.prod.map_id_id, Category.id_comp]
      refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
      refine (cancel_mono (Scheme.Opens.ι _)).1 ?_
      exact (Category.assoc _ _ _).trans (congrArg (toSchemeHom F.γ ≫ ·)
        ((Scheme.Hom.resLE_comp_ι _ _).trans (Category.comp_id _))))
    (fun o => by
      rcases F.cover _ o.2 with h | ⟨z, hz⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, Subtype.ext hz⟩)
    (by
      rw [← hq, ← Category.assoc, ← Category.assoc, Category.assoc F.γ, F.γ_comp, Category.assoc,
        he]
      exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _)))
    F.γ_comp (ObjectProperty.hom_ext _ (prod.map_fst _ _))

end Chart

section Prod

variable (G₁ G₂ S) in
/-- The projection of a product to its first factor with the parameter. -/
abbrev parameterFst : prodVariety (prodVariety G₁ G₂) S ⟶ prodVariety G₁ S :=
  prodVarietyMap (prodVarietyFst G₁ G₂) S

end Prod

section Constant

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off : X.obj.left.Opens} (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  {M : Hol.{w} X} (hM : I.operations.vanishesOn X off M) {A : Hol.{w} (prodVariety G S)}
  (a : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull (prodVarietyFst X S)).obj M)))
  (hA : I.operations.vanishesOn (prodVariety G S) D A)
  (ha : ∀ x : point (k := k) ⟶ prodVariety G S, pointImage x ∉ D → IsIso ((P.holPull x).map a))

include I hq he hM hA ha in
/-- **Source charts over a cover of the support make the direct image to the parameter
constant.** -/
theorem constant_push_of_sourceCharts [(I.operations.pull (toPoint S)).Full]
    (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i)) :
    constantObjects I.operations S ((P.holPush (prodVarietySnd G S)).obj A) := by
  refine (constantObjects I.operations S).prop_of_iso
    ((P.holPush (prodVarietySnd G S)).mapIso ((I.operations.push_id _).some.app A))
    (constant_push_of_familyCharts (π := 𝟙 (prodVariety G S)) (base := prodVarietySnd G S)
      (p := q) (c := e) (l := prodVarietyFst X S) P I hM a hA ha U₀ hsupp U hcover
      (fun i => (F i).toFamilyChart hq he) fun i => ⟨eqToIso ?_⟩)
  exact congrArg (fun g => (P.holPull g).obj M)
    (Category.id_comp (prodVarietyFst (F i).source S ≫ (F i).point₀))

end Constant

section Families

open LanglandsStatement Polynomial

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc
  prod.map_fst prod.map_snd prod.map_fst_assoc prod.map_snd_assoc

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {R : Type u}
  [CommRing R] [Algebra k R] {a B : ℕ}

/-- A further factor is a product over the parameter with an identity. -/
theorem insertFactor_eq_parameterProdMap (Z : Over (Spec (CommRingCat.of k)))
    {X Y : Over (Spec (CommRingCat.of k))} (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R) :
    insertFactor Z e = parameterProdMap e (𝟙 (Z ⨯ baseOver k R)) := by
  have h : prod.lift ((prod.fst : (X ⨯ Z) ⨯ baseOver k R ⟶ _) ≫ prod.fst) prod.snd =
      prod.map prod.fst (𝟙 _) := by
    apply Limits.prod.hom_ext <;> simp
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext <;> simp [insertFactor, parameterProdMap, h]
  · simp [insertFactor, parameterProdMap]

/-- The map `q` of pairs is such a product. -/
theorem familyQ_eq_parameterProdMap (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyQ ρ B f hf hfa = parameterProdMap (familyLattice ρ B f hf hfa) (𝟙 _) :=
  insertFactor_eq_parameterProdMap _ _

end Families

end SatakePackage.LanglandsSatake

end
