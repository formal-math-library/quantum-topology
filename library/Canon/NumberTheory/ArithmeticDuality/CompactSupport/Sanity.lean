import Canon.NumberTheory.ArithmeticDuality.CompactSupport
import Mathlib.RingTheory.Int.Basic

universe w' w v u

open CategoryTheory Limits Opposite Abelian

namespace CochainComplex

variable {K L : CochainComplex AddCommGrpCat.{w} ℤ} (φ : K ⟶ L)

/-- If the target of `φ` vanishes, `mappingCocone φ` has the homology of the source. -/
theorem mappingCocone_homology_of_isZero_tgt (hL : ∀ n, IsZero (L.X n)) (r : ℤ) :
    Nonempty ((mappingCocone φ).homology r ≅ K.homology r) := by
  have (p : ℤ) : IsIso ((mappingCocone.fst φ).f p) := by
    refine ⟨⟨(mappingCocone.inl φ).v p p (add_zero p), ?_, mappingCocone.inl_v_fst_f φ p⟩⟩
    have h := mappingCocone.id_X φ p (p + -1) rfl
    rwa [(hL _).eq_of_tgt ((mappingCocone.snd φ).v p (p + -1) rfl) 0, zero_comp,
      add_zero] at h
  have := HomologicalComplex.Hom.isIso_of_components (mappingCocone.fst φ)
  exact ⟨(HomologicalComplex.homologyFunctor _ _ r).mapIso (asIso (mappingCocone.fst φ))⟩

/-- If the source of `φ` vanishes, `H^r(mappingCocone φ) ≅ H^{r-1}(L)`. -/
theorem mappingCocone_homology_of_isZero_src (hK : ∀ n, IsZero (K.X n)) (r : ℤ) :
    Nonempty ((mappingCocone φ).homology r ≅ L.homology (r - 1)) := by
  have (p : ℤ) : IsIso ((mappingCone.inr φ).f p) := by
    refine ⟨⟨(mappingCone.snd φ).v p p (add_zero p), mappingCone.inr_f_snd_v φ p, ?_⟩⟩
    have h := mappingCone.id_X φ p (p + 1) rfl
    rwa [(hK _).eq_of_tgt ((mappingCone.fst φ).1.v p (p + 1) rfl) 0, zero_comp,
      zero_add] at h
  have := HomologicalComplex.Hom.isIso_of_components (mappingCone.inr φ)
  exact ⟨(ShiftSequence.shiftIso AddCommGrpCat.{w} (-1) r (r - 1) (by lia)).app
      (mappingCone φ) ≪≫
    (HomologicalComplex.homologyFunctor _ _ (r - 1)).mapIso (asIso (mappingCone.inr φ)).symm⟩

/-- If `K^n = 0` for `n < 0`, then `H^r(mappingCocone φ) ≅ H^{r-1}(L)` for `r < 0`. -/
theorem mappingCocone_homology_of_neg (hK : ∀ n < 0, IsZero (K.X n)) (r : ℤ) (hr : r < 0) :
    Nonempty ((mappingCocone φ).homology r ≅ L.homology (r - 1)) := by
  have hiso (p : ℤ) (hp : p + 1 < 0) : IsIso ((mappingCone.inr φ).f p) := by
    refine ⟨⟨(mappingCone.snd φ).v p p (add_zero p), mappingCone.inr_f_snd_v φ p, ?_⟩⟩
    have h := mappingCone.id_X φ p (p + 1) rfl
    rwa [(hK _ hp).eq_of_tgt ((mappingCone.fst φ).1.v p (p + 1) rfl) 0, zero_comp,
      zero_add] at h
  have hmono (p : ℤ) : Mono ((mappingCone.inr φ).f p) :=
    mono_of_mono_fac (mappingCone.inr_f_snd_v φ p)
  have h₁ := hiso ((ComplexShape.up ℤ).prev (r - 1)) (by rw [CochainComplex.prev]; lia)
  have h₂ := hiso (r - 1) (by lia)
  have : IsIso (HomologicalComplex.homologyMap (mappingCone.inr φ) (r - 1)) :=
    ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' _
      (by change Epi ((mappingCone.inr φ).f ((ComplexShape.up ℤ).prev (r - 1))); infer_instance)
      h₂ (hmono _)
  exact ⟨(ShiftSequence.shiftIso AddCommGrpCat.{w} (-1) r (r - 1) (by lia)).app
      (mappingCone φ) ≪≫ (asIso (HomologicalComplex.homologyMap (mappingCone.inr φ) (r - 1))).symm⟩

/-- `H^r(mappingCocone φ) = 0` when `K^r = 0` and `L^{r-1} = 0`. -/
theorem mappingCocone_homology_isZero (r : ℤ) (hK : IsZero (K.X r))
    (hL : IsZero (L.X (r - 1))) : IsZero ((mappingCocone φ).homology r) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ ((mappingCocone φ).sc r) ?_
  change IsZero ((mappingCone φ).X (r + -1))
  rw [mappingCone.isZero_X_iff]
  exact ⟨by rwa [show r + -1 + 1 = r by lia], by rwa [show r + -1 = r - 1 by lia]⟩

/-- `χ_c` of a complex whose `H¹, H², H³` vanish is `[H⁰]`. -/
theorem eulerPoincareCharacteristic_eq_card_zero (K : CochainComplex AddCommGrpCat.{w} ℤ)
    [Subsingleton (K.homology 1)] [Subsingleton (K.homology 2)]
    [Subsingleton (K.homology 3)] :
    K.eulerPoincareCharacteristic = Nat.card (K.homology 0) := by
  rw [eulerPoincareCharacteristic, Nat.card_of_subsingleton (0 : K.homology 1),
    Nat.card_of_subsingleton (0 : K.homology 2), Nat.card_of_subsingleton (0 : K.homology 3)]
  simp

/-- `χ_c` of a complex whose `H⁰, H², H³` vanish is `1 / [H¹]`. -/
theorem eulerPoincareCharacteristic_eq_inv_card_one (K : CochainComplex AddCommGrpCat.{w} ℤ)
    [Subsingleton (K.homology 0)] [Subsingleton (K.homology 2)]
    [Subsingleton (K.homology 3)] :
    K.eulerPoincareCharacteristic = 1 / Nat.card (K.homology 1) := by
  rw [eulerPoincareCharacteristic, Nat.card_of_subsingleton (0 : K.homology 0),
    Nat.card_of_subsingleton (0 : K.homology 2), Nat.card_of_subsingleton (0 : K.homology 3)]
  simp

end CochainComplex

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Supports

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- `U = T`: the support is empty and `H^r_Z(T, F) = 0` in every degree. -/
theorem cohomologyWithSupports_id_subsingleton (T : C) (F : Sheaf J AddCommGrpCat.{v})
    (r : ℕ) : Subsingleton (cohomologyWithSupports (𝟙 T) F r) := by
  have : Epi ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf J _).map (𝟙 T)) := by rw [Functor.map_id]; infer_instance
  have h1 : 𝟙 (supportSheaf (J := J) (𝟙 T)) = 0 := (isZero_cokernel_of_epi _).eq_of_src _ _
  have h (z : cohomologyWithSupports (𝟙 T) F r) : z = 0 := by
    rw [← Ext.mk₀_id_comp z, h1, Ext.mk₀_zero, Ext.zero_comp]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- Degree `0`: `H⁰_Z(T, F) ≅ Ker(Hom(ℤ_T, F) → Hom(ℤ[U], F))`, i.e. `Ker(F(T) → F(U))`. -/
theorem cohomologyWithSupports_zero {U T : C} (j : U ⟶ T) (F : Sheaf J AddCommGrpCat.{v}) :
    Nonempty (cohomologyWithSupports j F 0 ≃+ (Preadditive.leftComp F
      ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
        presheafToSheaf J _).map j)).ker) :=
  ⟨Ext.addEquiv₀.trans
    { toFun g := ⟨cokernel.π _ ≫ g, by simp [AddMonoidHom.mem_ker, Preadditive.leftComp]⟩
      invFun g := cokernel.desc _ g.1 (by simpa [Preadditive.leftComp] using g.2)
      left_inv g := (cancel_epi (cokernel.π _)).1 (cokernel.π_desc _ _ _)
      right_inv g := Subtype.ext (cokernel.π_desc _ _ _)
      map_add' a b := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _) }⟩

/-- `H⁰_Z(T, F) ≅ Ker(F(T) → F(U))` on sections, through `Hom(ℤ[X], F) ≃+ F(X)`
(sheafification, the free–forgetful adjunction and Yoneda), natural in `X`. -/
theorem cohomologyWithSupports_zero_addEquiv_ker {U T : C} (j : U ⟶ T)
    (F : Sheaf J AddCommGrpCat.{v}) :
    Nonempty (cohomologyWithSupports j F 0 ≃+ (F.obj.map j.op).hom.ker) := by
  obtain ⟨e₀⟩ := cohomologyWithSupports_zero j F
  let Φ := yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf J AddCommGrpCat.{v}
  let E (X : C) : (Φ.obj X ⟶ F) ≃ F.obj.obj (op X) :=
    ((sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _).trans
      (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans yonedaEquiv)
  have hE (X : C) (g : Φ.obj X ⟶ F) :
      E X g = (((sheafificationAdjunction J _).homEquiv _ _ g).app (op X)).hom
        (FreeAbelianGroup.of (𝟙 X)) := rfl
  have hadd (X : C) (f g : Φ.obj X ⟶ F) : E X (f + g) = E X f + E X g := by
    simp only [hE, Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add,
      NatTrans.app_add, AddCommGrpCat.hom_add]
    rfl
  have hnat (g : Φ.obj T ⟶ F) : E U (Φ.map j ≫ g) = (F.obj.map j.op).hom (E T g) := by
    simp only [E, Equiv.trans_apply, Φ, Functor.comp_map,
      Adjunction.homEquiv_naturality_left]
    rw [← yonedaEquiv_naturality]
    rfl
  let ET : (Φ.obj T ⟶ F) ≃+ F.obj.obj (op T) := { E T with map_add' := hadd T }
  have hzero (g : Φ.obj T ⟶ F) : Φ.map j ≫ g = 0 ↔ (F.obj.map j.op).hom (ET g) = 0 := by
    have h0 : E U 0 = 0 := map_zero ({ E U with map_add' := hadd U } : (Φ.obj U ⟶ F) ≃+ _)
    change _ ↔ (F.obj.map j.op).hom (E T g) = 0
    rw [← hnat, ← (E U).injective.eq_iff, h0]
  refine ⟨e₀.trans
    { toFun g := ⟨ET g.1, (hzero g.1).1 g.2⟩
      invFun x := ⟨ET.symm x.1, (hzero _).2 (by rw [ET.apply_symm_apply]; exact x.2)⟩
      left_inv g := Subtype.ext (ET.symm_apply_apply g.1)
      right_inv x := Subtype.ext (ET.apply_symm_apply x.1)
      map_add' a b := Subtype.ext (map_add ET a.1 b.1) }⟩

/-- Empty support: `χ_x = [0] / [0] = 1`. -/
theorem localEulerCharacteristic_id (T : C) (F : Sheaf J AddCommGrpCat.{v}) :
    localEulerCharacteristic (𝟙 T) F = 1 := by
  have := cohomologyWithSupports_id_subsingleton (J := J) T F 2
  have := cohomologyWithSupports_id_subsingleton (J := J) T F 3
  rw [localEulerCharacteristic, Nat.card_of_subsingleton (0 : cohomologyWithSupports (𝟙 T) F 2),
    Nat.card_of_subsingleton (0 : cohomologyWithSupports (𝟙 T) F 3)]
  norm_num

/-- `H³_x = 0` gives `χ_x = [H²_x]` (the ratio is `H²` over `H³`, not the reverse). -/
theorem localEulerCharacteristic_of_subsingleton {U T : C} (j : U ⟶ T)
    (F : Sheaf J AddCommGrpCat.{v}) [Subsingleton (cohomologyWithSupports j F 3)] :
    localEulerCharacteristic j F = Nat.card (cohomologyWithSupports j F 2) := by
  rw [localEulerCharacteristic, Nat.card_of_subsingleton (0 : cohomologyWithSupports j F 3)]
  simp

/-- The zero sheaf has `χ = 1`. -/
theorem eulerPoincareCharacteristic_of_isZero {F : Sheaf J AddCommGrpCat.{v}} (h : IsZero F) :
    F.eulerPoincareCharacteristic = 1 := by
  have := subsingleton_H_of_isZero h 0
  have := subsingleton_H_of_isZero h 1
  have := subsingleton_H_of_isZero h 2
  have := subsingleton_H_of_isZero h 3
  rw [eulerPoincareCharacteristic, Nat.card_of_subsingleton (0 : F.H 0),
    Nat.card_of_subsingleton (0 : F.H 1), Nat.card_of_subsingleton (0 : F.H 2),
    Nat.card_of_subsingleton (0 : F.H 3)]
  norm_num

/-- A sheaf with only `H⁰` has `χ = [H⁰]` (catches an inverted ratio or shifted degrees). -/
theorem eulerPoincareCharacteristic_eq_card_H0 (F : Sheaf J AddCommGrpCat.{v})
    [Subsingleton (F.H 1)] [Subsingleton (F.H 2)] [Subsingleton (F.H 3)] :
    F.eulerPoincareCharacteristic = Nat.card (F.H 0) := by
  rw [eulerPoincareCharacteristic, Nat.card_of_subsingleton (0 : F.H 1),
    Nat.card_of_subsingleton (0 : F.H 2), Nat.card_of_subsingleton (0 : F.H 3)]
  simp

end Supports

section CompactSupport

variable [HasSheafify J AddCommGrpCat.{w}] {F : Sheaf J AddCommGrpCat.{w}}
  (R : InjectiveResolution F)

/-- `Γ(T, I^•)` vanishes in negative degrees. -/
theorem sectionsComplex_isZero_X (T : C) (n : ℤ) (hn : n < 0) :
    IsZero ((sectionsComplex R T).X n) :=
  Functor.map_isZero (sheafToPresheaf J AddCommGrpCat.{w} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op T)) (R.cochainComplex.isZero_of_isStrictlyGE 0 n hn)

/-- `Hc^r(U, F) = 0` for `r < 0`. -/
theorem compactSupportCohomology_isZero_of_neg {T Z : C} (i : Z ⟶ T) (r : ℤ) (hr : r < 0) :
    IsZero (compactSupportCohomology R i r) :=
  CochainComplex.mappingCocone_homology_isZero _ r (sectionsComplex_isZero_X R T r hr)
    (sectionsComplex_isZero_X R Z _ (by lia))

/-- No places removed (`Γ(Z'', I^•) = 0`): `Hc^r(U, F) ≅ H^r(Γ(U, I^•)) = H^r(U, F)`. -/
theorem compactSupportCohomology_iso_of_isZero {T Z : C} (i : Z ⟶ T)
    (hZ : ∀ n, IsZero ((sectionsComplex R Z).X n)) (r : ℤ) :
    Nonempty (compactSupportCohomology R i r ≅ (sectionsComplex R T).homology r) :=
  CochainComplex.mappingCocone_homology_of_isZero_tgt _ hZ r

section Arch

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {T Z : C} (i : Z ⟶ T) {ι : Type} [Finite ι] {G : ι → Type} [∀ v, Group (G v)]
  (P : ∀ v, Rep.CompleteResolution ℤ (G v)) (M : ∀ v, Rep ℤ (G v))
  (Y : ι → CochainComplex AddCommGrpCat.{w} ℤ) (q : ∀ v, (P v).tateCochainComplex (M v) ⟶ Y v)
  [∀ v, QuasiIso (q v)] (w : sectionsComplex R T ⟶ ⨁ Y)

/-- If `Γ(U, I^•) = 0`, then `Hc^r ≅ H^{r-1}(Γ(Z'', I^•) ⊞ ⊕_v Y_v)`: the places enter in degree
`r - 1`. -/
theorem compactSupportComplexArch_homology_of_isZero
    (hT : ∀ n, IsZero ((sectionsComplex R T).X n)) (r : ℤ) :
    Nonempty ((compactSupportComplexArch R i P M Y q w).homology r ≅
      (sectionsComplex R Z ⊞ ⨁ Y).homology (r - 1)) :=
  CochainComplex.mappingCocone_homology_of_isZero_src _ hT r

/-- Negative degrees: `Hc^r ≅ ⊕_v Ĥ^{r-1}(G_v, M_v)` for `r < 0`, with `Ĥ^{r-1}(G_v, M_v)` the
`H^{r-1}` of the Tate complex `Hom_{G_v}(L_v, M_v)`, reached through the quasi-isomorphisms
`q_v`. -/
theorem compactSupportComplexArch_homology_of_neg (r : ℤ) (hr : r < 0) :
    Nonempty ((compactSupportComplexArch R i P M Y q w).homology r ≅
      ⨁ fun v => ((P v).tateCochainComplex (M v)).homology (r - 1)) := by
  obtain ⟨e⟩ := CochainComplex.mappingCocone_homology_of_neg (biprod.lift (restrictionMap R i) w)
    (fun n hn => sectionsComplex_isZero_X R T n hn) r hr
  have hZ : IsZero ((sectionsComplex R Z).homology (r - 1)) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ (sectionsComplex_isZero_X R Z _ (by lia))
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{w} (ComplexShape.up ℤ) (r - 1)
  have : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  let e' : H.obj (sectionsComplex R Z) ⊞ H.obj (⨁ Y) ≅ H.obj (⨁ Y) :=
    { hom := biprod.snd
      inv := biprod.inr
      hom_inv_id := biprod.hom_ext' _ _ (hZ.eq_of_src _ _) (by simp)
      inv_hom_id := by simp }
  exact ⟨e ≪≫ H.mapBiprod _ _ ≪≫ e' ≪≫ H.mapBiproduct _ ≪≫
    biproduct.mapIso fun v => (isoOfQuasiIsoAt (q v) (r - 1)).symm⟩

/-- No archimedean places (`ι` empty, `⊕_v Y_v = 0`): the complex has the homology of the flat
`Hc^•(U, F) = compactSupportComplex R i`. Fails if the restriction `u` is dropped. -/
theorem compactSupportComplexArch_homology_of_isEmpty [IsEmpty ι] (r : ℤ) :
    Nonempty ((compactSupportComplexArch R i P M Y q w).homology r ≅
      compactSupportCohomology R i r) := by
  have hA : IsZero (⨁ Y) :=
    (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun v => isEmptyElim v)
  let e : sectionsComplex R Z ⊞ (⨁ Y) ≅ sectionsComplex R Z :=
    { hom := biprod.fst
      inv := biprod.inl
      hom_inv_id := biprod.hom_ext' _ _ (by simp) (hA.eq_of_src _ _)
      inv_hom_id := by simp }
  have comm₁ : biprod.lift (restrictionMap R i) w ≫ e.hom = 𝟙 _ ≫ restrictionMap R i := by
    rw [Category.id_comp]
    exact biprod.lift_fst _ _
  have comm₂ : restrictionMap R i ≫ e.inv = 𝟙 _ ≫ biprod.lift (restrictionMap R i) w :=
    biprod.hom_ext _ _ (by
      rw [Category.id_comp, biprod.lift_fst, Category.assoc]
      exact (Category.comp_id _).symm.trans (congrArg _ biprod.inl_fst.symm) |>.symm)
      (hA.eq_of_tgt _ _)
  let c : CochainComplex.mappingCone (biprod.lift (restrictionMap R i) w) ≅
      CochainComplex.mappingCone (restrictionMap R i) :=
    { hom := CochainComplex.mappingCone.map _ _ (𝟙 _) e.hom comm₁
      inv := CochainComplex.mappingCone.map _ _ (𝟙 _) e.inv comm₂
      hom_inv_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simp only [Category.id_comp, Iso.hom_inv_id]
        exact CochainComplex.mappingCone.map_id _
      inv_hom_id := by
        rw [← CochainComplex.mappingCone.map_comp]
        simp only [Category.id_comp, Iso.inv_hom_id]
        exact CochainComplex.mappingCone.map_id _ }
  exact ⟨(HomologicalComplex.homologyFunctor _ _ r).mapIso
    ((CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso c)⟩

/-- Test (`U = X`, no real places: `⊕_v Y_v = 0` and `Γ(Z'', I^•) = 0`):
`Hc^r(U, F) ≅ H^r(Γ(U, I^•)) = H^r(U, F)`. -/
theorem compactSupportComplexArch_homology_of_isEmpty_of_isZero [IsEmpty ι]
    (hZ : ∀ n, IsZero ((sectionsComplex R Z).X n)) (r : ℤ) :
    Nonempty ((compactSupportComplexArch R i P M Y q w).homology r ≅
      (sectionsComplex R T).homology r) := by
  obtain ⟨e₁⟩ := compactSupportComplexArch_homology_of_isEmpty R i P M Y q w r
  obtain ⟨e₂⟩ := compactSupportCohomology_iso_of_isZero R i hZ r
  exact ⟨e₁ ≪≫ e₂⟩

/-- If `Γ(Z'', I^•) = 0` and `w` is an isomorphism, the complex is acyclic: `w` enters the
construction. -/
theorem compactSupportComplexArch_isZero_of_isIso [IsIso w]
    (hZ : ∀ n, IsZero ((sectionsComplex R Z).X n)) (r : ℤ) :
    IsZero ((compactSupportComplexArch R i P M Y q w).homology r) := by
  let φ := biprod.lift (restrictionMap R i) w
  have : IsIso φ := ⟨⟨biprod.snd ≫ inv w, by simp [φ], biprod.hom_ext _ _
    (HomologicalComplex.hom_ext _ _ fun n => (hZ n).eq_of_tgt _ _) (by simp [φ])⟩⟩
  have hz : IsZero ((HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone φ)) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
      (HomotopyCategory.mappingCone_triangleh_distinguished φ)).2
      (Functor.map_isIso (HomotopyCategory.quotient _ _) φ)
  have hz' : IsZero ((CochainComplex.mappingCone φ).homology (r - 1)) :=
    ((HomotopyCategory.homologyFunctor _ _ (r - 1)).map_isZero hz).of_iso
      ((HomotopyCategory.homologyFunctorFactors _ _ (r - 1)).app _).symm
  exact hz'.of_iso ((CochainComplex.ShiftSequence.shiftIso AddCommGrpCat.{w} (-1) r (r - 1)
    (by lia)).app (CochainComplex.mappingCone φ))

end Arch

end CompactSupport

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

section Proper

variable {Y U Z : Scheme.{u}} (π : Y ⟶ U) [IsProper π] (i : Z ⟶ U)
  [HasSheafify (fppfTopology.over Y) AddCommGrpCat.{u}]
  {F : Sheaf (fppfTopology.over Y) AddCommGrpCat.{u}} (R : InjectiveResolution F)

/-- `H^r_c(Y, F) = 0` for `r < 0`. -/
theorem compactSupportCohomologyOfProper_isZero_of_neg (r : ℤ) (hr : r < 0) :
    IsZero (compactSupportCohomologyOfProper π i R r) :=
  CategoryTheory.Sheaf.compactSupportCohomology_isZero_of_neg R _ r hr

/-- If `I^•` has no sections over `Y ×_U Z''`, then `H^r_c(Y, F) ≅ H^r(Γ(Y, I^•))`. -/
theorem compactSupportCohomologyOfProper_iso
    (hZ : ∀ n, IsZero ((Sheaf.sectionsComplex R (Over.mk (pullback.fst π i))).X n)) (r : ℤ) :
    Nonempty (compactSupportCohomologyOfProper π i R r ≅
      (Sheaf.sectionsComplex R (Over.mk (𝟙 Y))).homology r) :=
  Sheaf.compactSupportCohomology_iso_of_isZero R _ hZ r

end Proper

/-- The empty scheme has no closed points: `Div_∅ = 0`. -/
theorem weilDivisorSheaf_isZero_of_isEmpty (U : Scheme.{u}) [IsEmpty U]
    [HasSheafify (etaleTopology.over U) AddCommGrpCat.{u}] : IsZero (weilDivisorSheaf U) := by
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)}) AddCommGrpCat.{u} :=
    inferInstance
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)})
    (Sheaf (etaleTopology.over U) AddCommGrpCat.{u}) := Sheaf.instHasColimitsOfShape
  exact (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun b => (IsEmpty.false b.1).elim)

/-- A one-point scheme: `Div_U ≅ i_* i^* ℤ` for its (closed) point. -/
theorem weilDivisorSheaf_unique (U : Scheme.{u}) [Unique U]
    [HasSheafify (etaleTopology.over U) AddCommGrpCat.{u}] :
    Nonempty (weilDivisorSheaf U ≅
      ((Over.pullback (U.fromSpecResidueField default)).sheafPushforwardContinuous
        AddCommGrpCat.{u} (etaleTopology.over U) (etaleTopology.over _)).obj
        ((etaleTopology.overMapPullback AddCommGrpCat.{u} (U.fromSpecResidueField default)).obj
          ((constantSheaf (etaleTopology.over U) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift ℤ))))) := by
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)}) AddCommGrpCat.{u} :=
    inferInstance
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)})
    (Sheaf (etaleTopology.over U) AddCommGrpCat.{u}) := Sheaf.instHasColimitsOfShape
  have hcl : IsClosed ({default} : Set U) := by
    rw [show ({default} : Set U) = Set.univ from
      Set.eq_univ_of_forall fun x => Unique.uniq _ x]
    exact isClosed_univ
  let : Unique {v : U // IsClosed ({v} : Set U)} :=
    { default := ⟨default, hcl⟩, uniq := fun a => Subtype.ext (Unique.uniq _ _) }
  exact ⟨coproductUniqueIso _⟩

/-- A local ring `R`: `Div_{Spec R} ≅ i_{x*} ℤ` for the closed point `x` alone (the generic and
other non-closed points do not contribute). -/
theorem weilDivisorSheaf_spec_of_isLocalRing (R : Type u) [CommRing R] [IsLocalRing R]
    [HasSheafify (etaleTopology.over (Spec (CommRingCat.of R))) AddCommGrpCat.{u}] :
    Nonempty (weilDivisorSheaf (Spec (CommRingCat.of R)) ≅
      ((Over.pullback ((Spec (CommRingCat.of R)).fromSpecResidueField
          (IsLocalRing.closedPoint R))).sheafPushforwardContinuous AddCommGrpCat.{u}
        (etaleTopology.over _) (etaleTopology.over _)).obj
        ((etaleTopology.overMapPullback AddCommGrpCat.{u}
          ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R))).obj
          ((constantSheaf (etaleTopology.over _) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift ℤ))))) := by
  let U := Spec (CommRingCat.of R)
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)}) AddCommGrpCat.{u} :=
    inferInstance
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)})
    (Sheaf (etaleTopology.over U) AddCommGrpCat.{u}) := Sheaf.instHasColimitsOfShape
  have hcl : IsClosed ({IsLocalRing.closedPoint R} : Set U) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (IsLocalRing.closedPoint R)).2
      (by exact IsLocalRing.maximalIdeal.isMaximal R)
  let : Unique {v : U // IsClosed ({v} : Set U)} :=
    { default := ⟨IsLocalRing.closedPoint R, hcl⟩
      uniq := fun a => Subtype.ext (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := R) a.1).1 a.2))) }
  exact ⟨coproductUniqueIso _⟩

/-- The point `(p) ∈ Spec ℤ` of a prime number `p`. -/
theorem isPrime_span_prime (p : {p : ℕ // p.Prime}) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast p.2.ne_zero)).2 (Nat.prime_iff_prime_int.mp p.2)

/-- Test (`Spec ℤ`: ordinary divisors), in coproduct form:
`Div_{Spec ℤ} ≅ ∐_{p prime} i_{(p)*} ℤ`. Closed points are maximal ideals, i.e. the `(p)`. -/
theorem weilDivisorSheaf_spec_int
    [HasSheafify (etaleTopology.over (Spec (CommRingCat.of ℤ))) AddCommGrpCat.{0}] :
    haveI : HasColimitsOfShape (Discrete {p : ℕ // p.Prime}) AddCommGrpCat.{0} := inferInstance
    haveI : HasColimitsOfShape (Discrete {p : ℕ // p.Prime})
      (Sheaf (etaleTopology.over (Spec (CommRingCat.of ℤ))) AddCommGrpCat.{0}) :=
      Sheaf.instHasColimitsOfShape
    Nonempty (weilDivisorSheaf (Spec (CommRingCat.of ℤ)) ≅
      ∐ fun p : {p : ℕ // p.Prime} =>
        ((Over.pullback ((Spec (CommRingCat.of ℤ)).fromSpecResidueField
            ⟨Ideal.span {(p : ℤ)}, isPrime_span_prime p⟩)).sheafPushforwardContinuous
          AddCommGrpCat.{0} (etaleTopology.over _) (etaleTopology.over _)).obj
          ((etaleTopology.overMapPullback AddCommGrpCat.{0}
            ((Spec (CommRingCat.of ℤ)).fromSpecResidueField
              ⟨Ideal.span {(p : ℤ)}, isPrime_span_prime p⟩)).obj
            ((constantSheaf (etaleTopology.over _) AddCommGrpCat.{0}).obj
              (AddCommGrpCat.of (ULift ℤ))))) := by
  let U := Spec (CommRingCat.of ℤ)
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)}) AddCommGrpCat.{0} :=
    inferInstance
  have : HasColimitsOfShape (Discrete {v : U // IsClosed ({v} : Set U)})
    (Sheaf (etaleTopology.over U) AddCommGrpCat.{0}) := Sheaf.instHasColimitsOfShape
  let pt (p : {p : ℕ // p.Prime}) : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, isPrime_span_prime p⟩
  have hcl (p : {p : ℕ // p.Prime}) : IsClosed ({pt p} : Set U) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (pt p)).2
      (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp p.2).irreducible)
  let e : {p : ℕ // p.Prime} ≃ {v : U // IsClosed ({v} : Set U)} :=
    Equiv.ofBijective (fun p => ⟨pt p, hcl p⟩) ⟨fun p q h => by
      have h' : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} :=
        congrArg PrimeSpectrum.asIdeal (congrArg Subtype.val h)
      rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h'
      exact Subtype.ext (by simpa using h'), fun v => by
      have hmax : (v.1 : PrimeSpectrum ℤ).asIdeal.IsMaximal :=
        (PrimeSpectrum.isClosed_singleton_iff_isMaximal (R := ℤ) v.1).1 v.2
      obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (v.1 : PrimeSpectrum ℤ).asIdeal).principal
      have hg0 : g ≠ 0 := by
        rintro rfl
        exact Ring.ne_bot_of_isMaximal_of_not_isField hmax Int.not_isField
          (by simpa using hg)
      have hprime : Prime g := (Ideal.span_singleton_prime hg0).1 (by
        rw [← Ideal.submodule_span_eq, ← hg]; exact hmax.isPrime)
      refine ⟨⟨g.natAbs, Int.prime_iff_natAbs_prime.1 hprime⟩, Subtype.ext (PrimeSpectrum.ext ?_)⟩
      change Ideal.span {((g.natAbs : ℕ) : ℤ)} = _
      rw [hg, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton,
        Int.associated_iff_natAbs, Int.natAbs_natCast]⟩
  have : HasColimitsOfShape (Discrete {p : ℕ // p.Prime}) AddCommGrpCat.{0} := inferInstance
  have : HasColimitsOfShape (Discrete {p : ℕ // p.Prime})
    (Sheaf (etaleTopology.over U) AddCommGrpCat.{0}) := Sheaf.instHasColimitsOfShape
  exact ⟨(Sigma.reindex e _).symm⟩

end AlgebraicGeometry.Scheme
