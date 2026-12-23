import Canon.Lemmas.ClassicalLanglands.DModule.ChartGeneration
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction

/-!
# Finite resolutions by free modules on a chart

On an affine open `U` a chart module whose sections have finite projective dimension has a finite
resolution, over `U` and on sections over `U`, by summands of finite sums of the free module on `U`.
On a chart with coordinates every coherent D-module has one.

## Main results

* `CategoryTheory.Functor.quasiIso_map_coneDesc`
* `ClassicalLanglands.exists_chartResolution`
* `ClassicalLanglands.exists_chartResolution_of_isCoherentDModule`
-/

universe w v u

noncomputable section

open CategoryTheory Limits Pretriangulated

namespace SatakePackage.CategoryTheory

namespace Functor

open CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- The map from the cone of `F ⟶ Z` through the first term of a short complex to the last
term. -/
def coneDesc (S : ShortComplex C) {F : CochainComplex C ℤ}
    (ε : F ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S.X₁) :
    mappingCone (ε ≫ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map S.f) ⟶
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S.X₃ :=
  mappingCone.map _ (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).f ε (𝟙 _)
      (Category.comp_id _) ≫
    mappingCone.descShortComplex (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0))

variable {D : Type*} [Category D] [Abelian D] (G : C ⥤ D) [G.Additive]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An additive functor takes the map from a cone to the last term of a short complex to that of
the image. -/
theorem map_descShortComplex (S : ShortComplex (CochainComplex C ℤ)) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.descShortComplex S) =
      (mappingCone.mapHomologicalComplexIso S.f G).hom ≫
        mappingCone.descShortComplex (S.map (G.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  refine (cancel_epi (mappingCone.mapHomologicalComplexIso S.f G).inv).1
    (Eq.trans ?_ ((mappingCone.mapHomologicalComplexIso S.f G).inv_hom_id_assoc _).symm)
  ext n
  refine (mappingCone.ext_from_iff _ (n + 1) n rfl _ _).2 ⟨?_, ?_⟩
  · simp [mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq S.f G n (n + 1) rfl, ← G.map_comp]
    exact (mappingCone.inl_v_descShortComplex_f
      (S.map (G.mapHomologicalComplex (ComplexShape.up ℤ))) _ _ _).symm
  · simp [mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq S.f G n (n + 1) rfl, ← G.map_comp]
    exact (mappingCone.inr_f_descShortComplex_f
      (S.map (G.mapHomologicalComplex (ComplexShape.up ℤ))) n).symm

/-- An additive functor takes a map of cones over quasi-isomorphisms, inverted by it, to a
quasi-isomorphism. -/
theorem quasiIso_map_mappingConeMap {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    (ha : QuasiIso ((G.mapHomologicalComplex _).map a))
    (hb : QuasiIso ((G.mapHomologicalComplex _).map b)) :
    QuasiIso ((G.mapHomologicalComplex _).map (mappingCone.map φ₁ φ₂ a b comm)) := by
  let := HasDerivedCategory.standard D
  let P := G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let Q' := HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ P
  have hiso {K L : CochainComplex C ℤ} (g : K ⟶ L) :
      IsIso (Q'.map g) ↔ QuasiIso ((G.mapHomologicalComplex _).map g) :=
    (NatIso.isIso_map_iff ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) DerivedCategory.Qh ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso D)) g).trans
      (show IsIso (DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) ↔ _
        from DerivedCategory.isIso_Q_map_iff_quasiIso _ _)
  let f := P.mapTriangle.map (mappingCone.trianglehMapOfHomotopy (Homotopy.ofEq comm))
  have h₁ : IsIso f.hom₁ := (hiso a).2 ha
  have h₂ : IsIso f.hom₂ := (hiso b).2 hb
  rw [mappingCone.map_eq_mapOfHomotopy, ← hiso]
  exact Pretriangulated.isIso₃_of_isIso₁₂ f
    (P.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished φ₁))
    (P.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished φ₂))
    h₁ h₂

/-- An additive functor takes the cone map to a quasi-isomorphism if it does so to `ε` and keeps
the short complex short exact. -/
theorem quasiIso_map_coneDesc (S : ShortComplex C) (hS : (S.map G).ShortExact)
    {F : CochainComplex C ℤ}
    (ε : F ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj S.X₁)
    (hε : QuasiIso ((G.mapHomologicalComplex _).map ε)) :
    QuasiIso ((G.mapHomologicalComplex _).map (coneDesc S ε)) := by
  let T := (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).map
    (G.mapHomologicalComplex (ComplexShape.up ℤ))
  have hT : T.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · refine ShortComplex.shortExact_of_iso
        (S.mapNatIso (F := G) (G := HomologicalComplex.single C (ComplexShape.up ℤ) 0 ⋙
          G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            HomologicalComplex.eval D (ComplexShape.up ℤ) 0)
          (NatIso.ofComponents (fun A => G.mapIso
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).symm)
            fun {A B} a => ?_)) hS
      refine (G.map_comp _ _).symm.trans ((congrArg G.map ?_).trans (G.map_comp _ _))
      rw [HomologicalComplex.single_map_f_self]
      simp
    · have hz : ∀ A : C, IsZero (G.obj (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj
          A).X n)) := fun A => G.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
      exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (hz _))
        ⟨fun _ _ _ => (hz S.X₁).eq_of_tgt _ _⟩ ⟨fun _ _ _ => (hz S.X₃).eq_of_src _ _⟩
  have hT' : QuasiIso (mappingCone.descShortComplex T) := mappingCone.quasiIso_descShortComplex hT
  have h₁ := quasiIso_map_mappingConeMap G
    (ε ≫ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map S.f)
    (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).f ε (𝟙 _)
    (Category.comp_id _) hε
    ((HomologicalComplex.mem_quasiIso_iff _).1
      (@MorphismProperty.of_isIso _ _ (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) _ _ _ _
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (𝟙 _))
        (@Functor.map_isIso _ _ _ _ _ _ (G.mapHomologicalComplex (ComplexShape.up ℤ)) (𝟙 _)
          (IsIso.id _))))
  have h₂ : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (mappingCone.descShortComplex (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)))) :=
    have := (HomologicalComplex.mem_quasiIso_iff _).1
      ((HomologicalComplex.quasiIso D (ComplexShape.up ℤ)).of_isIso
        (mappingCone.mapHomologicalComplexIso
          (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)).f G).hom)
    (map_descShortComplex G _).symm ▸ @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ this hT'
  exact ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _).symm ▸
    @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂

/-- An additive functor that inverts a map takes it, as a map of complexes, to a
quasi-isomorphism. -/
private theorem quasiIso_map_single (G : C ⥤ D) [G.Additive] {A M : C} (q : A ⟶ M)
    (h : IsIso (G.map q)) : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map q)) := by
  have : IsIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map q)) :=
    (NatIso.isIso_map_iff (HomologicalComplex.singleMapHomologicalComplex G
      (ComplexShape.up ℤ) 0) q).2
        (show IsIso ((HomologicalComplex.single D (ComplexShape.up ℤ) 0).map (G.map q)) from
          inferInstance)
  infer_instance

/-- **Finite resolutions by dimension shifting.** Let `R d` be a class of objects `M` which for
`d = 0` have a map from an object of the class `P`, inverted by two functors, and for `d + 1` an
epimorphism from such an object, exact for both, with kernel in `R d`. Then every object in `R d`
has a resolution of length `d` by `P`, for both functors. -/
private theorem exists_resolution_of_step {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {pC : Preadditive C} {pD : Preadditive D} {pE : Preadditive E} [HasZeroObject C]
    [CategoryWithHomology D] [CategoryWithHomology E] (aC : Abelian C) (aD : Abelian D)
    (aE : Abelian E) (hC : pC = aC.toPreadditive) (hD : pD = aD.toPreadditive)
    (hE : pE = aE.toPreadditive) (G : C ⥤ D) [G.Additive] (H : C ⥤ E) [H.Additive]
    {P : C → Prop} (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B) (hzero : ∀ {A : C}, IsZero A → P A)
    {R : ℕ → C → Prop}
    (h₀ : ∀ M, R 0 M → ∃ (A : C) (q : A ⟶ M), P A ∧ IsIso (G.map q) ∧ IsIso (H.map q))
    (hs : ∀ d M, R (d + 1) M → ∃ S : ShortComplex C, S.X₃ = M ∧ P S.X₂ ∧ R d S.X₁ ∧
      (S.map G).ShortExact ∧ (S.map H).ShortExact) (d : ℕ) :
    ∀ M, R d M → ∃ (K : CochainComplex C ℤ)
      (ε : K ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M),
      K.IsStrictlyGE (-(d : ℤ)) ∧ K.IsStrictlyLE 0 ∧ (∀ p, P (K.X p)) ∧
        QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map ε) ∧
        QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map ε) := by
  subst hC hD hE
  induction d with
  | zero =>
    intro M hM
    obtain ⟨A, q, hA, hG, hH⟩ := h₀ M hM
    refine ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A,
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map q,
      (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
      fun p => ?_, quasiIso_map_single G q hG, quasiIso_map_single H q hH⟩
    rcases eq_or_ne p 0 with rfl | hp
    · exact hiso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).symm hA
    · exact hzero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)
  | succ d ih =>
    intro M hM
    obtain ⟨S, rfl, hP, hR, hG, hH⟩ := hs d M hM
    obtain ⟨K, ε, hGE, hLE, hK, hr, hsec⟩ := ih _ hR
    let T := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj S.X₂
    let φ : K ⟶ T := ε ≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map S.f
    have hz : ∀ i : ℤ, IsZero (K.X (i + 1)) → IsZero (T.X i) →
        IsZero ((CochainComplex.mappingCone φ).X i) := fun i h₁ h₂ => by
      rw [IsZero.iff_id_eq_zero, ← CochainComplex.mappingCone.id_X φ i (i + 1) rfl,
        h₁.eq_of_tgt ((CochainComplex.mappingCone.fst φ).1.v i (i + 1) rfl) 0,
        h₂.eq_of_tgt ((CochainComplex.mappingCone.snd φ).v i i (add_zero i)) 0,
        zero_comp, zero_comp, add_zero]
    refine ⟨CochainComplex.mappingCone φ, coneDesc S ε,
      (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hz i
        (K.isZero_of_isStrictlyGE (-(d : ℤ)) _ (by omega))
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)),
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hz i
        (K.isZero_of_isStrictlyLE 0 _ (by omega))
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)),
      fun i => ?_, quasiIso_map_coneDesc _ S hG ε hr, quasiIso_map_coneDesc _ S hH ε hsec⟩
    have htot := CochainComplex.mappingCone.id_X φ i (i + 1) rfl
    rcases eq_or_ne i 0 with rfl | hi
    · rw [(K.isZero_of_isStrictlyLE 0 _ (by omega)).eq_of_tgt
        ((CochainComplex.mappingCone.fst φ).1.v (0 : ℤ) (0 + 1) rfl) 0, zero_comp, zero_add] at htot
      exact hiso ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S.X₂).symm ≪≫
        ⟨(CochainComplex.mappingCone.inr φ).f 0,
          (CochainComplex.mappingCone.snd φ).v 0 0 (add_zero 0),
          CochainComplex.mappingCone.inr_f_snd_v φ 0, htot⟩) hP
    · rw [(HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 S.X₂ i hi).eq_of_tgt
        ((CochainComplex.mappingCone.snd φ).v i i (add_zero i)) 0, zero_comp, add_zero] at htot
      exact hiso ⟨(CochainComplex.mappingCone.inl φ).v (i + 1) i (by omega),
        (CochainComplex.mappingCone.fst φ).1.v i (i + 1) rfl,
        CochainComplex.mappingCone.inl_v_fst_v φ (i + 1) i (by omega), htot⟩ (hK (i + 1))

/-- Quasi-isomorphisms in the image of a functor which has two spellings. -/
private theorem quasiIso_map_transfer {C : Type*} [Category* C] {z z' : HasZeroMorphisms C}
    {κ : Type*} {c c' : ComplexShape κ} {D D' : Type w} {iD : Category.{v} D}
    {iD' : Category.{v} D'} {Γ : D ⥤ @HomologicalComplex κ C _ z c}
    {Γ' : D' ⥤ @HomologicalComplex κ C _ z' c'} {A B : D} {A' B' : D'} {f : A ⟶ B} {f' : A' ⟶ B'}
    {h₁ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c (Γ.obj A) i}
    {h₂ : ∀ i, @HomologicalComplex.HasHomology C _ z κ c (Γ.obj B) i}
    {h₁' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' (Γ'.obj A') i}
    {h₂' : ∀ i, @HomologicalComplex.HasHomology C _ z' κ c' (Γ'.obj B') i}
    (h : @QuasiIso κ C _ z c _ _ (Γ.map f) h₁ h₂) (hz : z = z') (hc : c = c') (hD : D = D')
    (hi : HEq iD iD') (hΓ : HEq Γ Γ') (hA : HEq A A') (hB : HEq B B') (hf : HEq f f') :
    @QuasiIso κ C _ z' c' _ _ (Γ'.map f') h₁' h₂' := by
  subst hz hc hD
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hΓ
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hf
  exact h

end Functor

end SatakePackage.CategoryTheory

open AlgebraicGeometry DerivedGeometry LanglandsStatement Opposite SheafOfModules TopologicalSpace

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (U : X.left.Opens)

/-- Summands of finite sums of the free module on `U`. -/
def IsChartSummand (N : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∃ m, Nonempty (Retract N (sumFreeOn U m))

variable {U}

omit [CharZero k] in
/-- Summands of finite sums of the free module are closed under isomorphisms. -/
theorem IsChartSummand.of_iso {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (e : N ≅ N') (h : IsChartSummand U N) : IsChartSummand U N' := by
  obtain ⟨m, ⟨r⟩⟩ := h
  exact ⟨m, ⟨(Retract.ofIso e.symm).trans r⟩⟩

omit [CharZero k] in
/-- A zero module is a summand of the empty sum. -/
theorem isChartSummand_of_isZero {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsZero N) : IsChartSummand U N :=
  ⟨0, ⟨⟨0, 0, h.eq_of_src _ _⟩⟩⟩

omit [CharZero k] in
/-- The free sums are summands of themselves. -/
theorem isChartSummand_sumFreeOn (m : ℕ) :
    IsChartSummand U (sumFreeOn (X := X) U m) :=
  ⟨m, ⟨Retract.refl _⟩⟩

omit [CharZero k] in
/-- A module with zero stalks at the points of an open is zero there. -/
theorem isZero_restrictModules_of_stalkAb {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : ∀ x ∈ U, IsZero ((stalkAb (differentialOperatorSheaf X) x).obj N)) :
    IsZero ((restrictModules U (differentialOperatorSheaf X)).obj N) := by
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => ?_)
  let V : X.left.Opens := (openImage U).obj W.unop
  refine TopCat.Presheaf.section_ext ⟨N.val.presheaf, N.isSheaf⟩ V s 0 fun x hx => ?_
  have hxU : x ∈ U := by
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have := h x hxU
  exact congr(($((IsZero.iff_id_eq_zero _).1 this)) (TopCat.Presheaf.germ N.val.presheaf V x hx s))
    |>.trans (map_zero _).symm

variable [Smooth X.hom] (hU : IsAffineOpen U)
  {M F : SheafOfModules.{u} (differentialOperatorSheaf X)}

include hU in
omit [CharZero k] [Smooth X.hom] in
/-- A map onto on sections of modules localizing on `U` is an epimorphism there. -/
theorem epi_restrictModules_of_surjective (p : F ⟶ M)
    (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    (hp : Function.Surjective (sectionsMapLinear p U)) :
    Epi ((restrictModules U (differentialOperatorSheaf X)).map p) := by
  refine Preadditive.epi_of_isZero_cokernel _
    ((isZero_restrictModules_of_stalkAb fun x hx => ?_).of_iso
      (PreservesCokernel.iso (restrictModules U (differentialOperatorSheaf X)) p).symm)
  have := epi_stalkAb_of_surjective U hU hM hp hx
  exact (isZero_cokernel_of_epi ((stalkAb (differentialOperatorSheaf X) x).map p)).of_iso
    (PreservesCokernel.iso (stalkAb (differentialOperatorSheaf X) x) p)

include hU in
/-- A chart module with projective sections is a summand of a finite free sum, on `U`. -/
private theorem exists_chartSummand_map [IsNoetherianRing (differentialOperatorsOn X U)]
    (hM : IsChartModule U M) (hd : HasProjectiveDimensionLT ((sectionsAt U).obj M) 1) :
    ∃ (A : SheafOfModules.{u} (differentialOperatorSheaf X)) (q : A ⟶ M), IsChartSummand U A ∧
      IsIso ((restrictModules U (differentialOperatorSheaf X)).map q) ∧
        IsIso ((sectionsAt U).map q) := by
  have : Projective ((sectionsAt U).obj M) := projective_iff_hasProjectiveDimensionLT_one.2 hd
  obtain ⟨m, A, q, hA, hAl, hsurj, hinj⟩ := exists_summand_of_projective hU hM
  have : Epi ((restrictModules U (differentialOperatorSheaf X)).map q) :=
    epi_restrictModules_of_surjective hU q hM.1 hsurj
  have : Mono ((restrictModules U (differentialOperatorSheaf X)).map q) := by
    have := subsingleton_sections_kernel (U := U) q hinj
    exact Preadditive.mono_of_isZero_kernel _
      ((isZero_restrictModules_of_stalkAb fun x hx =>
        isZero_stalkAb_of_subsingleton hU (isLocalizingOn_kernel U hAl hM.1) hx).of_iso
        (PreservesKernel.iso (restrictModules U (differentialOperatorSheaf X)) q).symm)
  exact ⟨A, q, ⟨m, hA⟩, isIso_of_mono_of_epi _, (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero (sectionsMapLinear q U)).2 hinj, hsurj⟩⟩

include hU in
/-- A presentation of a chart module by a finite free sum lowers the projective dimension. -/
private theorem exists_chart_shortExact [IsNoetherianRing (differentialOperatorsOn X U)] {d : ℕ}
    (hM : IsChartModule U M) (hd : HasProjectiveDimensionLT ((sectionsAt U).obj M) (d + 1 + 1)) :
    ∃ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)), S.X₃ = M ∧
      IsChartSummand U S.X₂ ∧
        (IsChartModule U S.X₁ ∧ HasProjectiveDimensionLT ((sectionsAt U).obj S.X₁) (d + 1)) ∧
          (S.map (restrictModules U (differentialOperatorSheaf X))).ShortExact ∧
            (S.map (sectionsAt U)).ShortExact := by
  have : Module.Finite (differentialOperatorsOn X U) (sectionsModule X M U) := hM.2
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := differentialOperatorsOn X U)
    (M := sectionsModule X M U)
  let p := sumFreeDesc U s
  have hp : Function.Surjective (sectionsMapLinear p U) := surjective_sumFreeDesc U s hs
  have := finite_sections_sumFreeOn (X := X) U (m := m)
  have : _root_.IsNoetherian (differentialOperatorsOn X U)
      (sectionsModule X (sumFreeOn U m) U) := isNoetherian_of_isNoetherianRing_of_finite _ _
  let S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hSx : S.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
  have hK : IsChartModule U (kernel p) :=
    ⟨isLocalizingOn_kernel U (isLocalizingOn_sumFreeOn U hU) hM.1,
      Module.Finite.of_injective (sectionsMapLinear (kernel.ι p) U)
        (injective_sectionsMapLinear_kernel_ι p U)⟩
  have hS : (S.map (sectionsAt U)).ShortExact := ShortComplex.ShortExact.mk'
    (hSx.map_of_mono_of_preservesKernel (sectionsAt U) inferInstance inferInstance)
    ((ModuleCat.mono_iff_injective _).2 (injective_sectionsMapLinear_kernel_ι p U))
    ((ModuleCat.epi_iff_surjective _).2 hp)
  have := epi_restrictModules_of_surjective hU p hM.1 hp
  exact ⟨S, rfl, isChartSummand_sumFreeOn m,
    ⟨hK, (hS.hasProjectiveDimensionLT_X₃_iff d (projective_sectionsAt_sumFreeOn U)).1 hd⟩,
    ShortComplex.ShortExact.mk' (hSx.map (restrictModules U (differentialOperatorSheaf X)))
      (inferInstanceAs (Mono ((restrictModules U _).map (kernel.ι p)))) this, hS⟩

include hU in
/-- **Finite free resolutions on a chart.** A chart module whose sections have projective
dimension at most `d` has a resolution of length `d` over `U`, also on sections over `U`, by
summands of finite sums of the free module on `U`. -/
theorem exists_chartResolution [IsNoetherianRing (differentialOperatorsOn X U)] (d : ℕ) :
    ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsChartModule U M →
      HasProjectiveDimensionLT ((sectionsAt U).obj M) (d + 1) →
      ∃ (P : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
        (ε : P ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M),
        P.IsStrictlyGE (-(d : ℤ)) ∧ P.IsStrictlyLE 0 ∧ (∀ p, IsChartSummand U (P.X p)) ∧
          QuasiIso (((restrictModules U (differentialOperatorSheaf X)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map ε) ∧
          QuasiIso (((sectionsAt U).mapHomologicalComplex (ComplexShape.up ℤ)).map ε) := by
  intro M hM hd
  obtain ⟨K, ε, hGE, hLE, hK, hr, hsec⟩ := CategoryTheory.Functor.exists_resolution_of_step
    (pC := SheafOfModules.instPreadditive (differentialOperatorSheaf X)) inferInstance inferInstance
    inferInstance rfl rfl rfl (restrictModules U (differentialOperatorSheaf X)) (sectionsAt U)
    (P := IsChartSummand U) IsChartSummand.of_iso isChartSummand_of_isZero
    (R := fun d M => IsChartModule U M ∧ HasProjectiveDimensionLT ((sectionsAt U).obj M) (d + 1))
    (fun _ hM => exists_chartSummand_map hU hM.1 hM.2)
    (fun _ _ hM => exists_chart_shortExact hU hM.1 hM.2) d M ⟨hM, hd⟩
  exact ⟨K, ε, hGE, hLE, hK, CategoryTheory.Functor.quasiIso_map_transfer hr rfl rfl rfl HEq.rfl
      HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl, hsec⟩

/-- The image of a finitely generated module under an additive map semilinear along any map of the
rings is finitely generated. -/
private theorem finite_of_surjective_of_smul {R R' A B : Type*} [Semiring R] [Semiring R']
    [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R' B] (h : Module.Finite R A)
    (e : R → R') (f : A →+ B) (hf : Function.Surjective f) (hs : ∀ r a, f (r • a) = e r • f a) :
    Module.Finite R' B := by
  obtain ⟨s, hspan⟩ := h.1
  classical
  refine ⟨s.image f, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  have ha : a ∈ Submodule.span R (s : Set A) := hspan ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem f hx))
  | zero => exact (map_zero f).symm ▸ Submodule.zero_mem _
  | add x y _ _ hx hy =>
    exact (map_add f x y).symm ▸ Submodule.add_mem _ (hx trivial) (hy trivial)
  | smul r x _ hx => exact (hs r x).symm ▸ Submodule.smul_mem _ _ (hx trivial)

/-- The ring structure of an object of `RingCat` has two spellings. -/
private theorem hasProjectiveDimensionLT_instRing (R : RingCat.{u}) (M : @ModuleCat.{u} R R.ring)
    (n : ℕ) (h : @HasProjectiveDimensionLT (@ModuleCat.{u} R R.ring) _ _ M n) :
    @HasProjectiveDimensionLT
      (@ModuleCat.{u} R (RingCat.instRingObjForgetRingHomCarrier (R := R))) _ _ M n :=
  h

include hU in
/-- **On a chart with coordinates coherent modules have finite free resolutions.** -/
theorem exists_chartResolution_of_isCoherentDModule {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hM : IsCoherentDModule M) :
    ∃ (P : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
      (ε : P ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M),
      P.IsStrictlyGE (-((n + 1 : ℕ) : ℤ)) ∧ P.IsStrictlyLE 0 ∧ (∀ p, IsChartSummand U (P.X p)) ∧
        QuasiIso (((restrictModules U (differentialOperatorSheaf X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ε) ∧
        QuasiIso (((sectionsAt U).mapHomologicalComplex (ComplexShape.up ℤ)).map ε) := by
  have := smooth_sections (k := k) hU
  have := finiteType_sections (X := X) hU
  have := isNoetherianRing_sections (X := X) hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have : IsNoetherianRing (differentialOperatorsOn X U) :=
    isNoetherianRing_differentialOperatorsOn U hU c
  exact exists_chartResolution hU (n + 1) M (isChartModule_of_isCoherentDModule U hU hM)
    (hasProjectiveDimensionLT_instRing ((differentialOperatorSheaf X).obj.obj (op U)) _ _
      (@DifferentialFrame.hasProjectiveDimensionLT _ _ _ _ _ (differentialFrameOn X hU c) _ k _ _ _
        _ (isCoordinate_differentialFrameOn hU c) (fun Q _ => inferInstance)
        (fun Q _ => c.height_add_ringKrullDim_quotient_mvPolynomial Q) (dSections M U)
        (finite_of_surjective_of_smul (hM.finite hU) (fun P => P) (AddMonoidHom.id _)
          Function.surjective_id fun _ _ => rfl)))

end SatakePackage.ClassicalLanglands
