/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Canon.Lemmas.Algebra.Homology.IteratedCone
import Canon.Lemmas.InfinityCat.NerveStrictSquare

/-!
# Short exact sequences of complexes as pushout squares

The objects of the derived infinity-category are fibrant complexes. A commutative square of them is
a pushout square if the cone of its first two maps is its last corner, up to homotopy. So a
functorial fibrant replacement takes short exact sequences of complexes to pushout squares.

See more: Lurie, *Higher algebra*, 1.3.5.

## Main results

* `InfinityCat.DerivedHo.isPushoutSquare_of_quasiIso`: squares of fibrant complexes.
* `InfinityCat.DerivedHo.exists_fibrantReplacement`: a localisation of complexes.
* `InfinityCat.DerivedHo.isPushoutSquare_replacement`: short exact sequences.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory EnrichedDGCategory ZeroObject CochainComplex CochainComplex.HomComplex
  CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.DerivedHo

open DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A]

section Data

variable {a b c d : ChainComplex A ℤ} (φ : reindexUp A a ⟶ reindexUp A b)
  (γ : reindexUp A a ⟶ reindexUp A c) (g : reindexUp A b ⟶ reindexUp A d)
  (f : reindexUp A c ⟶ reindexUp A d) (w : φ ≫ g = γ ≫ f)

/-- The data of a commutative square of complexes. -/
def strictData : SquareData ℤ a b c d where
  top := (Cochain.ofHom φ : Cochain _ _ 0)
  left := (Cochain.ofHom γ : Cochain _ _ 0)
  right := (Cochain.ofHom g : Cochain _ _ 0)
  bottom := (Cochain.ofHom f : Cochain _ _ 0)
  diag := (Cochain.ofHom (φ ≫ g) : Cochain _ _ 0)
  upperCell := 0
  lowerCell := 0
  d_top := δ_ofHom φ
  d_left := δ_ofHom γ
  d_right := δ_ofHom g
  d_bottom := δ_ofHom f
  d_diag := δ_ofHom _
  d_upperCell := by
    refine (map_zero _).trans (Eq.symm (sub_eq_zero.2 ?_))
    exact (Cochain.ofHom_comp φ g).symm
  d_lowerCell := by
    refine (map_zero _).trans (Eq.symm (sub_eq_zero.2 ?_))
    exact (Cochain.ofHom_comp γ f).symm.trans (congrArg _ w.symm)

variable {φ γ g f}

/-- **A commutative square of fibrant complexes** is a pushout if the cone of the first two maps is
the last complex. -/
theorem isPushoutSquare_of_quasiIso
    {z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶
      (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v})}
    (hz : (strictData φ γ g f w).IsValuesOf z)
    (h : QuasiIso (mappingCone.desc (biprod.lift φ (-γ)) 0 (biprod.desc g f) (by simp [w]))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have ha : IsFibrantComplex A a := hz.obj₀₀ ▸ obj_mem z 0 0
  have hb : IsFibrantComplex A b := hz.obj₁₀ ▸ obj_mem z 1 0
  have hc : IsFibrantComplex A c := hz.obj₀₁ ▸ obj_mem z 0 1
  have hd : IsFibrantComplex A d := hz.obj₁₁ ▸ obj_mem z 1 1
  obtain ⟨ψ, e, h₀, h₁, hψ, -, p₁, p₂, p₃, p₄, hpo⟩ := SquareData.exists_tail
    (P := {M | IsFibrantComplex A M}) ha hb hc (isFibrantComplex_spanCorner φ γ ha hb hc)
    (isUniversal_spanData φ γ) hz rfl rfl
  obtain ⟨q, hq, hqiso⟩ := exists_edgeMap e h₀ h₁
  obtain rfl := hψ.symm.trans hq
  refine hpo.2 (hqiso.2 ?_)
  rw [← isIso_quotient_comp_iff (upIso _).symm q (Iso.refl _)]
  simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
  let r : mappingCone (spanApex.edgesMap φ γ) ⟶ reindexUp A d := (upIso _).inv ≫ q
  have hg : spanApex.right φ γ ≫ r = g := by
    refine Cochain.ofHom_injective ?_
    rw [← Category.assoc, Cochain.ofHom_comp]
    exact p₁
  have hf : spanApex.bottom φ γ ≫ r = f := by
    refine Cochain.ofHom_injective ?_
    rw [← Category.assoc, Cochain.ofHom_comp]
    exact p₂
  have hu : (spanApex.upperCell φ γ).comp (Cochain.ofHom r) (add_zero (-1)) = 0 := by
    rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain]
    exact p₃
  have hl : (spanApex.lowerCell φ γ).comp (Cochain.ofHom r) (add_zero (-1)) = 0 := by
    rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain]
    exact p₄
  have hr : spanApex.fromCone φ γ ≫ r =
      mappingCone.desc (biprod.lift φ (-γ)) 0 (biprod.desc g f) (by simp [w]) := by
    refine Cochain.ofHom_injective ?_
    rw [mappingCone.ext_cochain_from_iff _ (-1) 0 (by lia), mappingCone.inl_desc]
    refine ⟨?_, ?_⟩
    · rw [Cochain.ofHom_comp, ← Cochain.comp_assoc_of_second_is_zero_cochain,
        spanApex.inl_fromCone, Cochain.sub_comp, hu, hl, sub_self]
    · rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, mappingCone.inr_desc,
        reassoc_of% (spanApex.inr_fromCone φ γ)]
      refine congrArg Cochain.ofHom (biprod.hom_ext' _ _ ?_ ?_) <;> simp [hg, hf]
  have := (isKInjective_cone (spanApex.edgesMap φ γ)
    (isKInjective_biprod (IsFibrantComplex.reindexUp ha) (IsFibrantComplex.reindexUp ha))
    (isKInjective_biprod (IsFibrantComplex.reindexUp ha)
      (isKInjective_biprod (IsFibrantComplex.reindexUp hb) (IsFibrantComplex.reindexUp hc)))).1
  have := (IsFibrantComplex.reindexUp hd).1
  have h₁ : QuasiIso (spanApex.fromCone φ γ) :=
    (spanApex.homotopyEquivCone φ γ).quasiIso_hom
  have h₂ : QuasiIso r := by
    rw [← hr] at h
    exact quasiIso_of_comp_left (spanApex.fromCone φ γ) r
  have h₃ := (CochainComplex.IsKInjective.quasiIso_iff r).1 h₂
  rwa [← HomotopyCategory.inverseImage_quotient_isomorphisms,
    MorphismProperty.inverseImage_iff, MorphismProperty.isomorphisms.iff] at h₃

end Data

section Strict

attribute [local instance 2000] Preorder.smallCategory

variable (S : Fin 2 × Fin 2 ⥤ (IsFibrantComplex A).FullSubcategory)

/-- A map of a commutative square of fibrant complexes. -/
abbrev squareSide {x y : Fin 2 × Fin 2} (h : x ≤ y) :
    reindexUp A (S.obj x).obj ⟶ reindexUp A (S.obj y).obj :=
  (ChainComplex.cochainComplexEquivalence A).functor.map (S.map (homOfLE h)).hom

/-- The maps of the square compose. -/
theorem squareSide_comp {x y z : Fin 2 × Fin 2} (h : x ≤ y) (h' : y ≤ z) :
    squareSide S h ≫ squareSide S h' = squareSide S (h.trans h') := by
  rw [← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, ← S.map_comp]
  rfl

/-- The data of a commutative square of fibrant complexes. -/
abbrev squareData : SquareData ℤ (S.obj (0, 0)).obj (S.obj (1, 0)).obj (S.obj (0, 1)).obj
    (S.obj (1, 1)).obj :=
  strictData (squareSide S (show (0, 0) ≤ (1, 0) by decide))
    (squareSide S (show (0, 0) ≤ (0, 1) by decide)) (squareSide S (show (1, 0) ≤ (1, 1) by decide))
    (squareSide S (show (0, 1) ≤ (1, 1) by decide))
    ((squareSide_comp S _ _).trans (squareSide_comp S _ _).symm)

/-- The image of the square has these data. -/
theorem isValuesOf_squareData : (squareData S).IsValuesOf
    (P := {M | IsFibrantComplex A M}) (CoherentNerve.squareNerveMap S ≫
      (derivedOfFibrant A : _ ⟶ (objectsIn ℤ {M | IsFibrantComplex A M} : SSet.{max u v}))) := by
  have h₀₁ : IsChain (n := 2) 0 1 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h₁₂ : IsChain (n := 2) 1 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h₀₂ : IsChain (n := 2) 0 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h₀₁₂ : IsChain (n := 2) 0 2 (fun _ : Fin 1 => (1 : Fin 3)) :=
    ⟨by decide, fun _ _ _ => le_rfl, fun _ => by decide, fun _ => by decide⟩
  have hdiag := squareSide_comp S (show (0, 0) ≤ (1, 0) by decide)
    (show (1, 0) ≤ (1, 1) by decide)
  constructor <;>
    refine triangle_ext (funext fun i => by fin_cases i <;> rfl)
      ((heq_of_eq (Simplex.rawValue_eq _ h₀₁)).trans (heq_of_eq (Simplex.rawValue_eq _ h₀₁).symm))
      ((heq_of_eq (Simplex.rawValue_eq _ h₁₂)).trans (heq_of_eq (Simplex.rawValue_eq _ h₁₂).symm))
      ((heq_of_eq (Simplex.rawValue_eq _ h₀₂)).trans
        (HEq.symm ((heq_of_eq (Simplex.rawValue_eq _ h₀₂)).trans (heq_of_eq ?_))))
      ((heq_of_eq (Simplex.rawValue_eq _ h₀₁₂)).trans
        (heq_of_eq (Simplex.rawValue_eq _ h₀₁₂).symm)) <;>
    exact congrArg Cochain.ofHom hdiag

end Strict

variable (A) in
/-- A functorial fibrant replacement of complexes gives a localisation at quasi-isomorphisms. -/
theorem exists_fibrantReplacement [IsGrothendieckAbelian.{w} A] :
    ∃ (R : CochainComplex A ℤ ⥤ (IsFibrantComplex A).FullSubcategory)
      (η : 𝟭 _ ⟶ R ⋙ (IsFibrantComplex A).ι ⋙ (ChainComplex.cochainComplexEquivalence A).functor),
      (∀ K, QuasiIso (η.app K)) ∧
        IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))
          (nerveMap R ≫ derivedOfFibrant A) := by
  let E := ChainComplex.cochainComplexEquivalence A
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  have hη' (M : ChainComplex A ℤ) : QuasiIso (η.app M) := (hη M).2
  let s := (IsFibrantComplex A).ι ⋙ E.functor
  let α : 𝟭 _ ⟶ (E.inverse ⋙ R) ⋙ s :=
    E.counitInv ≫ Functor.whiskerLeft E.inverse (Functor.whiskerRight η E.functor)
  have hα (K) : QuasiIso (α.app K) := by
    have : QuasiIso (E.functor.map (η.app (E.inverse.obj K))) :=
      (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 (hη' _)
    exact inferInstanceAs (QuasiIso (E.counitInv.app K ≫ E.functor.map (η.app (E.inverse.obj K))))
  let β₀ : 𝟭 (IsFibrantComplex A).FullSubcategory ⟶ (IsFibrantComplex A).ι ⋙ R :=
    { app := fun M => ObjectProperty.homMk (η.app M.obj)
      naturality := fun M N f => by ext : 1; exact η.naturality f.hom }
  let β : 𝟭 _ ⟶ s ⋙ E.inverse ⋙ R :=
    β₀ ≫ Functor.whiskerLeft (IsFibrantComplex A).ι (Functor.whiskerRight E.unit R)
  have hR {X Y : ChainComplex A ℤ} (f : X ⟶ Y) (_ : QuasiIso f) : QuasiIso (R.map f).hom := by
    have h : f ≫ η.app Y = η.app X ≫ (R.map f).hom := η.naturality f
    have : QuasiIso (η.app X ≫ (R.map f).hom) := h ▸ inferInstance
    exact quasiIso_of_comp_left (η.app X) _
  have := quasicategory_derivedInfinityCategory A
  refine ⟨E.inverse ⋙ R, α, hα, ?_⟩
  refine isLocalizationAt_nerveMap_comp_of_deformation (isLocalizationAt_derivedOfFibrant A)
    (E.inverse ⋙ R) s (fun X Y f hf => hR _ ?_) (fun X Y f hf => ?_) α hα β fun M => ?_
  · have : QuasiIso f := hf
    rw [← quasiIso_cochainComplexEquivalence_functor_map_iff, E.fun_inv_map]
    infer_instance
  · exact (quasiIso_cochainComplexEquivalence_functor_map_iff _).2 hf
  · have := hR (E.unit.app M.obj) inferInstance
    exact inferInstanceAs (QuasiIso (η.app M.obj ≫ (R.map (E.unit.app M.obj)).hom))

/-- After a functorial replacement a short exact sequence of complexes is one up to homotopy. -/
theorem quasiIso_desc_of_shortExact {M : CochainComplex A ℤ ⥤ CochainComplex A ℤ} {η : 𝟭 _ ⟶ M}
    (hη : ∀ K, QuasiIso (η.app K)) {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    {Z : CochainComplex A ℤ} (hZ : IsZero Z) (γ : S.X₁ ⟶ Z) (q : Z ⟶ S.X₃)
    (w : M.map S.f ≫ M.map S.g = M.map γ ≫ M.map q) :
    QuasiIso (mappingCone.desc (biprod.lift (M.map S.f) (-M.map γ)) 0
      (biprod.desc (M.map S.g) (M.map q)) (by simp [w])) := by
  have hγ : η.app S.X₁ ≫ M.map γ = 0 := by
    rw [← η.naturality, hZ.eq_of_tgt γ 0]
    exact zero_comp
  have hM : (M.obj Z).Acyclic := fun n =>
    (exactAt_iff_of_quasiIsoAt (η.app Z) n).1 (ShortComplex.exact_of_isZero_X₂ _
      ((HomologicalComplex.eval A (ComplexShape.up ℤ) n).map_isZero hZ))
  have : QuasiIso (biprod.inl : M.obj S.X₂ ⟶ M.obj S.X₂ ⊞ M.obj Z) := by
    have := quasiIso_biprod_fst (L := M.obj S.X₂) hM
    have : QuasiIso ((biprod.inl : M.obj S.X₂ ⟶ M.obj S.X₂ ⊞ M.obj Z) ≫ biprod.fst) := by
      rw [biprod.inl_fst]
      infer_instance
    exact quasiIso_of_comp_right _ biprod.fst
  let m := mappingCone.map S.f (biprod.lift (M.map S.f) (-M.map γ)) (η.app _)
    (η.app S.X₂ ≫ biprod.inl) (biprod.hom_ext _ _
      (by simpa using η.naturality S.f) (by simp [hγ]))
  have : QuasiIso m := mappingCone.quasiIso_map _ _ _
  have : QuasiIso (mappingCone.descShortComplex S) := mappingCone.quasiIso_descShortComplex hS
  refine quasiIso_of_comp_left m _ (hφφ' := ?_)
  have h : m ≫ mappingCone.desc (biprod.lift (M.map S.f) (-M.map γ)) 0
      (biprod.desc (M.map S.g) (M.map q)) (by simp [w]) =
        mappingCone.descShortComplex S ≫ η.app S.X₃ := by
    have hg : η.app S.X₂ ≫ M.map S.g = S.g ≫ η.app S.X₃ := (η.naturality S.g).symm
    ext n
    refine mappingCone.ext_from S.f (n + 1) n rfl ?_ ?_
    · simp [m, mappingCone.map, mappingCone.descShortComplex]
    · simp [m, mappingCone.map, mappingCone.descShortComplex, ← HomologicalComplex.comp_f, hg]
  rw [h]
  infer_instance

section Shapes

attribute [local instance 2000] Preorder.smallCategory

variable {R : CochainComplex A ℤ ⥤ (IsFibrantComplex A).FullSubcategory}
  {η : 𝟭 _ ⟶ R ⋙ (IsFibrantComplex A).ι ⋙ (ChainComplex.cochainComplexEquivalence A).functor}
  (hη : ∀ K, QuasiIso (η.app K)) (T : Fin 2 × Fin 2 ⥤ CochainComplex A ℤ)
  (hT : IsZero (T.obj (0, 1)))
  (h₀ : T.map (homOfLE (show (0, 0) ≤ (1, 0) by decide)) ≫
    T.map (homOfLE (show (1, 0) ≤ (1, 1) by decide)) = 0)
  (hS : (ShortComplex.mk _ _ h₀).ShortExact)

include hη hT hS in
/-- Short exact sequences of complexes give pushout squares of their replacements. -/
theorem isPushoutSquare_replacement :
    IsPushoutSquare ((unitSquareTriangle 0 1).map
        (CoherentNerve.squareNerveMap T ≫ nerveMap R ≫ derivedOfFibrant A))
      ((unitSquareTriangle 1 0).map
        (CoherentNerve.squareNerveMap T ≫ nerveMap R ≫ derivedOfFibrant A)) :=
  isPushoutSquare_of_quasiIso _ (isValuesOf_squareData (T ⋙ R))
    (quasiIso_desc_of_shortExact hη hS hT _ _
      ((squareSide_comp (T ⋙ R) _ _).trans (squareSide_comp (T ⋙ R) _ _).symm))

end Shapes

end InfinityCat.DerivedHo
