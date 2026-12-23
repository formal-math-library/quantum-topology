import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Stalk
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ZeroExtension

/-!
# Comparisons with extensions by zero

A functor whose values have zero stalks off a locally closed `Z` is its composite with extension
by zero from `Z`. So a span of natural maps invertible on the stalks in `Z` identifies such a
functor with a composite with that extension by zero. Hence restriction along an open immersion
commutes with extension by zero, and so does the external product, in both variables at once.

## Main declarations

* `SatakeTheory.supportComparisonIso`: the identification.
* `SatakeTheory.restrictExtendByZeroIso`: for restriction along an open immersion.
* `SatakeTheory.nonempty_boxExtendByZeroIso`: for the external product.
-/

universe v u u'

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake SheafOfModules
  DerivedTensor

open scoped TensorProduct

noncomputable section

namespace SatakePackage.SatakeTheory

section Space

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z : Set X}
  (hZ : IsLocallyClosed Z)

/-- Extension by zero inverts a map invertible on the stalks in the subset. -/
theorem isIso_extendByZero_map {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (hf : ∀ x ∈ Z, IsIso ((stalkAb R x).map f)) : IsIso ((extendByZero hZ).map f) :=
  isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ Z
    · have := hf x hx
      have : IsIso ((stalkAb R x).map ((extendByZero hZ).map f) ≫
          (stalkExtendByZeroIso hZ N hx).hom) := by
        rw [stalkExtendByZeroIso_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ N hx).hom
    · exact isIso_of_source_target_iso_zero _ (isZero_stalkAb_extendByZero hZ M hx).isoZero
        (isZero_stalkAb_extendByZero hZ N hx).isoZero

variable {A : Type u'} [Category.{v} A] {H K P : A ⥤ SheafOfModules.{u} R}
  (hH : ∀ a x, x ∉ Z → IsZero ((stalkAb R x).obj (H.obj a)))

include hH in
/-- On a module with zero stalks off the subset the projection to the extension by zero is
invertible. -/
theorem isIso_extendByZeroπ_of_isZero (a : A) : IsIso (extendByZeroπ hZ (H.obj a)) :=
  isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ Z
    · exact isIso_stalkAb_extendByZeroπ hZ _ hx
    · refine isIso_of_source_target_iso_zero _ (IsZero.isoZero ?_)
        (isZero_stalkAb_extendByZero hZ _ hx).isoZero
      by_cases hc : x ∈ coborderOpens hZ
      · have := isIso_stalkAb_sectionsSupportedInι (H.obj a) hc
        exact (hH a x hx).of_iso
          (asIso ((stalkAb R x).map (sectionsSupportedInι (H.obj a) (coborderOpens hZ))))
      · exact isZero_stalkAb_sectionsSupportedIn _ hc

include hH in
/-- On a module with zero stalks off the subset the inclusion of the sections supported in its
coborder is invertible. -/
theorem isIso_sectionsSupportedInι_of_isZero (a : A) :
    IsIso (sectionsSupportedInι (H.obj a) (coborderOpens hZ)) :=
  isIso_of_stalkAb _ fun x => by
    by_cases hx : x ∈ coborderOpens hZ
    · exact isIso_stalkAb_sectionsSupportedInι _ hx
    · exact isIso_of_source_target_iso_zero _
        (isZero_stalkAb_sectionsSupportedIn _ hx).isoZero
        (hH a x fun h => hx (subset_coborder h)).isoZero

/-- A functor with values supported on the subset is its composite with extension by zero. -/
def supportedSelfIso : H ⋙ extendByZero (R := R) hZ ≅ H :=
  NatIso.ofComponents (fun a =>
    haveI := isIso_extendByZeroπ_of_isZero hZ hH a
    haveI := isIso_sectionsSupportedInι_of_isZero hZ hH a
    (asIso (extendByZeroπ hZ (H.obj a))).symm ≪≫
      asIso (sectionsSupportedInι (H.obj a) (coborderOpens hZ))) fun {a b} f => by
    have := isIso_extendByZeroπ_of_isZero hZ hH a
    have := isIso_extendByZeroπ_of_isZero hZ hH b
    dsimp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Iso.symm_hom, asIso_hom,
      asIso_inv]
    rw [← cancel_epi (extendByZeroπ hZ (H.obj a)), ← Category.assoc, extendByZeroπ_map,
      Category.assoc, IsIso.hom_inv_id_assoc, sectionsSupportedInMap_ι, ← Category.assoc,
      IsIso.hom_inv_id_assoc]

variable (α : P ⟶ H) (β : P ⟶ K) (hα : ∀ a, ∀ x ∈ Z, IsIso ((stalkAb R x).map (α.app a)))
  (hβ : ∀ a, ∀ x ∈ Z, IsIso ((stalkAb R x).map (β.app a)))

/-- **A functor supported on the subset with a span to another invertible on the stalks there** is
the composite of the other with extension by zero. -/
def supportComparisonIso : H ≅ K ⋙ extendByZero (R := R) hZ :=
  haveI : IsIso (Functor.whiskerRight α (extendByZero (R := R) hZ)) :=
    haveI (a : A) : IsIso ((Functor.whiskerRight α (extendByZero (R := R) hZ)).app a) :=
      isIso_extendByZero_map hZ (α.app a) (hα a)
    NatIso.isIso_of_isIso_app _
  haveI : IsIso (Functor.whiskerRight β (extendByZero (R := R) hZ)) :=
    haveI (a : A) : IsIso ((Functor.whiskerRight β (extendByZero (R := R) hZ)).app a) :=
      isIso_extendByZero_map hZ (β.app a) (hβ a)
    NatIso.isIso_of_isIso_app _
  (supportedSelfIso hZ hH).symm ≪≫
    (asIso (Functor.whiskerRight α (extendByZero (R := R) hZ))).symm ≪≫
      asIso (Functor.whiskerRight β (extendByZero (R := R) hZ))

variable (R) in
/-- The sections supported in the coborder map to the extension by zero, naturally. -/
def coborderProjection :
    sectionsSupportedInFunctor (R := R) (coborderOpens hZ) ⟶ extendByZero hZ where
  app M := extendByZeroπ hZ M
  naturality _ _ f := (extendByZeroπ_map hZ f).symm

variable (R) in
/-- The sections supported in an open map to all sections, naturally. -/
def supportedInclusion (U : Opens X) : sectionsSupportedInFunctor (R := R) U ⟶ 𝟭 _ where
  app M := sectionsSupportedInι M U
  naturality _ _ f := sectionsSupportedInMap_ι f U

end Space

/-- The sections of two modules supported in opens map to all sections under a functor of two
variables, naturally. -/
def pairInclusion {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {E : Type*} [Category E]
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S ⥤ E) (U : Opens X) (V : Opens Y) :
    (sectionsSupportedInFunctor (R := R) U).prod (sectionsSupportedInFunctor (R := S) V) ⋙
      Functor.uncurry.obj F ⟶ Functor.uncurry.obj F where
  app a := (Functor.uncurry.obj F).map
    (show ((sectionsSupportedInFunctor U).obj a.1, (sectionsSupportedInFunctor V).obj a.2) ⟶ a from
      (sectionsSupportedInι a.1 U, sectionsSupportedInι a.2 V))
  naturality a b g := by
    rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Prod.ext (sectionsSupportedInMap_ι g.1 U) (sectionsSupportedInMap_ι g.2 V))

/-- A functor of two variables whose stalks vanish and whose maps are invertible with those of its
variables turns a pair of extensions by zero into an extension by zero. -/
def pairSupportIso {X Y T : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {Q : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S ⥤ SheafOfModules.{u} Q) {C : Set X}
    (hC : IsLocallyClosed C) {D : Set Y} (hD : IsLocallyClosed D) {Z : Set T}
    (hZ : IsLocallyClosed Z) (p : T → X) (q : T → Y) (h : Z = p ⁻¹' C ∩ q ⁻¹' D)
    (h₀ : ∀ M N t, (IsZero ((stalkAb R (p t)).obj M) ∨ IsZero ((stalkAb S (q t)).obj N)) →
      IsZero ((stalkAb Q t).obj ((F.obj M).obj N)))
    (h₁ : ∀ {a b : SheafOfModules.{u} R × SheafOfModules.{u} S} (f : a ⟶ b) (t : T),
      IsIso ((stalkAb R (p t)).map f.1) → IsIso ((stalkAb S (q t)).map f.2) →
      IsIso ((stalkAb Q t).map ((Functor.uncurry.obj F).map f))) :
    (zeroExtension hC).prod (zeroExtension hD) ⋙ Functor.uncurry.obj F ≅
      Functor.uncurry.obj F ⋙ zeroExtension hZ :=
  supportComparisonIso
    (H := (zeroExtension hC).prod (zeroExtension hD) ⋙ Functor.uncurry.obj F)
    (K := Functor.uncurry.obj F)
    (P := (sectionsSupportedInFunctor (coborderOpens hC)).prod
      (sectionsSupportedInFunctor (coborderOpens hD)) ⋙ Functor.uncurry.obj F)
    hZ
    (fun _ t ht => h₀ _ _ t (by
      subst h
      rcases Classical.not_and_iff_not_or_not.1 ht with hc | hd
      · exact .inl (isZero_stalkAb_extendByZero hC _ hc)
      · exact .inr (isZero_stalkAb_extendByZero hD _ hd)))
    (Functor.whiskerRight (NatTrans.prod (coborderProjection _ hC) (coborderProjection _ hD))
      (Functor.uncurry.obj F))
    (pairInclusion F (coborderOpens hC) (coborderOpens hD))
    (fun a t ht => h₁ ((NatTrans.prod (coborderProjection _ hC) (coborderProjection _ hD)).app a) t
      (isIso_stalkAb_extendByZeroπ hC a.1 (h.subset ht).1)
      (isIso_stalkAb_extendByZeroπ hD a.2 (h.subset ht).2))
    (fun a t ht => by
      dsimp only [pairInclusion]
      refine h₁ _ t ?_ ?_
      · exact isIso_stalkAb_sectionsSupportedInι a.1 (subset_coborder (h.subset ht).1)
      · exact isIso_stalkAb_sectionsSupportedInι a.2 (subset_coborder (h.subset ht).2))

/-- An exact functor which kills the kernel and the cokernel of a map inverts it. -/
theorem isIso_map_of_isZero {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D]
    [Abelian D] (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {M N : C} (f : M ⟶ N) (hk : IsZero (T.obj (kernel f))) (hc : IsZero (T.obj (cokernel f))) :
    IsIso (T.map f) :=
  have := Preadditive.mono_of_isZero_kernel (T.map f) (hk.of_iso (PreservesKernel.iso T f).symm)
  have := Preadditive.epi_of_isZero_cokernel (T.map f)
    (hc.of_iso (PreservesCokernel.iso T f).symm)
  isIso_of_mono_of_epi _

/-- A map invertible on a stalk has kernel and cokernel with zero stalk there. -/
theorem isZero_stalk_kernel_cokernel {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) {x : X} (h : IsIso ((stalkAb R x).map f)) :
    IsZero ((stalkAb R x).obj (kernel f)) ∧ IsZero ((stalkAb R x).obj (cokernel f)) :=
  ⟨(isZero_kernel_of_mono ((stalkAb R x).map f)).of_iso (PreservesKernel.iso _ f),
    (isZero_cokernel_of_epi ((stalkAb R x).map f)).of_iso (PreservesCokernel.iso _ f)⟩

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k]

section Restriction

variable {Y V : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]

/-- Restriction has zero stalks where the module has. -/
theorem isZero_stalkAb_restrictDModules (M : SheafOfModules.{u} (differentialOperatorSheaf Y))
    {v : V.left} (h : IsZero ((stalkAb (differentialOperatorSheaf Y) (j.left v)).obj M)) :
    IsZero ((stalkAb (differentialOperatorSheaf V) v).obj ((restrictDModules j).obj M)) := by
  refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun t => ?_)
  obtain ⟨W, hv, s, rfl⟩ := exists_stalkGerm_eq t
  have hjv : j.left v ∈ j.left ''ᵁ W := ⟨v, hv, rfl⟩
  have h0 : (TopCat.Presheaf.germ M.val.presheaf (j.left ''ᵁ W) (j.left v) hjv).hom s =
      (TopCat.Presheaf.germ M.val.presheaf (j.left ''ᵁ W) (j.left v) hjv).hom 0 :=
    @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero h) _ _
  obtain ⟨T, hT, iT, iT', hs⟩ := TopCat.Presheaf.germ_eq M.val.presheaf _ hjv hjv s 0 h0
  refine (show stalkGerm _ W v hv s = stalkGerm _ W v hv 0 from ?_).trans (map_zero _)
  refine TopCat.Presheaf.germ_ext _ (j.left ⁻¹ᵁ T) hT
    (homOfLE fun y hy => by
      obtain ⟨y', hy', he⟩ := leOfHom iT hy
      exact j.left.isOpenEmbedding.injective he ▸ hy')
    (homOfLE fun y hy => by
      obtain ⟨y', hy', he⟩ := leOfHom iT hy
      exact j.left.isOpenEmbedding.injective he ▸ hy') ?_
  exact ((ConcreteCategory.congr_hom (M.val.presheaf.map_comp iT.op
    (homOfLE (j.left.image_preimage_le T)).op) s).trans
      (congrArg (M.val.presheaf.map (homOfLE (j.left.image_preimage_le T)).op) hs)).trans
    (ConcreteCategory.congr_hom (M.val.presheaf.map_comp iT'.op
      (homOfLE (j.left.image_preimage_le T)).op) 0).symm

/-- Restriction is invertible on the stalks where a map is. -/
theorem isIso_stalkAb_restrictDModules_map {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (f : M ⟶ N) {v : V.left}
    (h : IsIso ((stalkAb (differentialOperatorSheaf Y) (j.left v)).map f)) :
    IsIso ((stalkAb (differentialOperatorSheaf V) v).map ((restrictDModules j).map f)) :=
  isIso_map_of_isZero (restrictDModules j ⋙ stalkAb (differentialOperatorSheaf V) v) f
    (isZero_stalkAb_restrictDModules j _ (isZero_stalk_kernel_cokernel f h).1)
    (isZero_stalkAb_restrictDModules j _ (isZero_stalk_kernel_cokernel f h).2)

/-- **Restriction along an open immersion commutes with extension by zero.** -/
def restrictExtendByZeroIso {Z : Set Y.left} (hZ : IsLocallyClosed Z) {Z' : Set V.left}
    (hZ' : IsLocallyClosed Z') (h : Z' = j.left ⁻¹' Z) :
    zeroExtension (R := differentialOperatorSheaf Y) hZ ⋙ restrictDModules j ≅
      restrictDModules j ⋙ zeroExtension hZ' :=
  supportComparisonIso (H := zeroExtension hZ ⋙ restrictDModules j) (K := restrictDModules j)
    (P := sectionsSupportedInFunctor (coborderOpens hZ) ⋙ restrictDModules j) hZ'
    (fun _ _ hv => isZero_stalkAb_restrictDModules j _
      (isZero_stalkAb_extendByZero hZ _ fun hc => hv (h.symm.subset hc)))
    (Functor.whiskerRight (coborderProjection _ hZ) (restrictDModules j))
    (Functor.whiskerRight (supportedInclusion _ (coborderOpens hZ)) (restrictDModules j))
    (fun _ _ hv => isIso_stalkAb_restrictDModules_map j _
      (isIso_stalkAb_extendByZeroπ hZ _ (h.subset hv)))
    (fun M _ hv => isIso_stalkAb_restrictDModules_map j (sectionsSupportedInι M (coborderOpens hZ))
      (isIso_stalkAb_sectionsSupportedInι M (subset_coborder (h.subset hv))))

end Restriction

section Box

variable [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]

/-- An external product has zero stalk at a point where a factor has at its image. -/
theorem isZero_stalkAb_externalProduct_apply (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) {z : (X ⨯ Y).left}
    (h : IsZero ((stalkAb (differentialOperatorSheaf X) ((prod.fst : X ⨯ Y ⟶ X).left z)).obj M) ∨
      IsZero ((stalkAb (differentialOperatorSheaf Y) ((prod.snd : X ⨯ Y ⟶ Y).left z)).obj N)) :
    IsZero ((stalkAb (differentialOperatorSheaf (X ⨯ Y)) z).obj
      (((externalProduct X Y).obj M).obj N)) := by
  let := ((prod.fst : X ⨯ Y ⟶ X).left.stalkMap z).hom.toAlgebra
  let := ((prod.snd : X ⨯ Y ⟶ Y).left.stalkMap z).hom.toAlgebra
  obtain ⟨e, he, -⟩ := exists_boxStalkEquiv (M := M) (N := N) z
  refine @AddCommGrpCat.isZero_of_subsingleton _ ?_
  suffices Subsingleton (((X ⨯ Y).left.presheaf.stalk z
      ⊗[X.left.presheaf.stalk ((prod.fst : X ⨯ Y ⟶ X).left z)]
        stalkObj M.val ((prod.fst : X ⨯ Y ⟶ X).left z)) ⊗[(X ⨯ Y).left.presheaf.stalk z]
      ((X ⨯ Y).left.presheaf.stalk z
      ⊗[Y.left.presheaf.stalk ((prod.snd : X ⨯ Y ⟶ Y).left z)]
        stalkObj N.val ((prod.snd : X ⨯ Y ⟶ Y).left z))) from he.2.subsingleton
  refine subsingleton_of_forall_eq 0 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | add a b ha hb => rw [ha, hb, add_zero]
  | tmul a b =>
    rcases h with h | h
    · have : Subsingleton (stalkObj M.val ((prod.fst : X ⨯ Y ⟶ X).left z)) :=
        AddCommGrpCat.subsingleton_of_isZero h
      suffices a = 0 by rw [this, TensorProduct.zero_tmul]
      induction a using TensorProduct.induction_on with
      | zero => rfl
      | add c d hc hd => rw [hc, hd, add_zero]
      | tmul c d => rw [Subsingleton.elim d 0, TensorProduct.tmul_zero]
    · have : Subsingleton (stalkObj N.val ((prod.snd : X ⨯ Y ⟶ Y).left z)) :=
        AddCommGrpCat.subsingleton_of_isZero h
      suffices b = 0 by rw [this, TensorProduct.tmul_zero]
      induction b using TensorProduct.induction_on with
      | zero => rfl
      | add c d hc hd => rw [hc, hd, add_zero]
      | tmul c d => rw [Subsingleton.elim d 0, TensorProduct.tmul_zero]

/-- An external product of maps is invertible on the stalks where both maps are. -/
theorem isIso_stalkAb_externalProduct_map
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (f : M ⟶ M') (g : N ⟶ N')
    {z : (X ⨯ Y).left}
    (hf : IsIso ((stalkAb (differentialOperatorSheaf X) ((prod.fst : X ⨯ Y ⟶ X).left z)).map f))
    (hg : IsIso ((stalkAb (differentialOperatorSheaf Y) ((prod.snd : X ⨯ Y ⟶ Y).left z)).map g)) :
    IsIso ((stalkAb (differentialOperatorSheaf (X ⨯ Y)) z).map
      (((externalProduct X Y).map f).app N ≫ ((externalProduct X Y).obj M').map g)) := by
  have h₁ : IsIso ((stalkAb (differentialOperatorSheaf (X ⨯ Y)) z).map
      (((externalProduct X Y).map f).app N)) :=
    isIso_map_of_isZero ((externalProduct X Y).flip.obj N ⋙ stalkAb _ z) f
      (isZero_stalkAb_externalProduct_apply _ _ (.inl (isZero_stalk_kernel_cokernel f hf).1))
      (isZero_stalkAb_externalProduct_apply _ _ (.inl (isZero_stalk_kernel_cokernel f hf).2))
  have h₂ : IsIso ((stalkAb (differentialOperatorSheaf (X ⨯ Y)) z).map
      (((externalProduct X Y).obj M').map g)) :=
    isIso_map_of_isZero ((externalProduct X Y).obj M' ⋙ stalkAb _ z) g
      (isZero_stalkAb_externalProduct_apply _ _ (.inr (isZero_stalk_kernel_cokernel g hg).1))
      (isZero_stalkAb_externalProduct_apply _ _ (.inr (isZero_stalk_kernel_cokernel g hg).2))
  rw [Functor.map_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- The image of a pair of maps is invertible on the stalks where both maps are. -/
theorem isIso_stalkAb_externalProduct_map_uncurry
    {a b : SheafOfModules.{u} (differentialOperatorSheaf X) ×
      SheafOfModules.{u} (differentialOperatorSheaf Y)} {f : a ⟶ b} {z : (X ⨯ Y).left}
    (hf : IsIso ((stalkAb (differentialOperatorSheaf X) ((prod.fst : X ⨯ Y ⟶ X).left z)).map f.1))
    (hg : IsIso ((stalkAb (differentialOperatorSheaf Y) ((prod.snd : X ⨯ Y ⟶ Y).left z)).map f.2)) :
    IsIso ((stalkAb (differentialOperatorSheaf (X ⨯ Y)) z).map
      ((Functor.uncurry.obj (externalProduct X Y)).map f)) := by
  rw [Functor.uncurry_obj_map]
  exact isIso_stalkAb_externalProduct_map f.1 f.2 hf hg

/-- **The external product of extensions by zero is the extension by zero of the external
product**, naturally in both modules. -/
theorem nonempty_boxExtendByZeroIso {C : Set X.left} (hC : IsLocallyClosed C) {D : Set Y.left}
    (hD : IsLocallyClosed D) {Z : Set (X ⨯ Y).left} (hZ : IsLocallyClosed Z)
    (h : Z = (prod.fst : X ⨯ Y ⟶ X).left ⁻¹' C ∩ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' D) :
    Nonempty ((zeroExtension (R := differentialOperatorSheaf X) hC).prod
        (zeroExtension (R := differentialOperatorSheaf Y) hD) ⋙
      Functor.uncurry.obj (externalProduct X Y) ≅
        Functor.uncurry.obj (externalProduct X Y) ⋙ zeroExtension hZ) :=
  ⟨pairSupportIso (externalProduct X Y) hC hD hZ (prod.fst : X ⨯ Y ⟶ X).left
    (prod.snd : X ⨯ Y ⟶ Y).left h
    (fun M N _ => isZero_stalkAb_externalProduct_apply M N)
    (fun _ _ => isIso_stalkAb_externalProduct_map_uncurry)⟩

end Box

end SatakePackage.SatakeTheory

end
