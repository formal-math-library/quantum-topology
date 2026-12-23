import Canon.Lemmas.CategoryTheory.Triangulated.GluedPair
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The Mayer–Vietoris sequence of a glued pair

Let a triangulated category be glued from two parts whose restrictions have right adjoints. An
object maps to the sum of the extensions of its restrictions, and the cone of this map represents
the maps on the intersection. So the Čech difference goes on to a long exact sequence, with
connecting maps that are natural in both objects.

## Main results

* `CategoryTheory.Triangulated.GluedPair.exists_extension`: a map on the intersection as the
  difference of two splittings of an extension.
* `CategoryTheory.Triangulated.GluedPair.exists_representing`: the object that represents the maps
  on the intersection.
* `CategoryTheory.Triangulated.GluedPair.exists_connecting`: the sequence.
-/

noncomputable section

namespace CategoryTheory

open Category Limits Pretriangulated

namespace Functor

variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B] [HasShift C ℤ]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]

/-- The restriction of a shifted map is zero if it becomes zero in the extension. -/
theorem comp_shift_unit_eq_zero_iff {R : C ⥤ B} {J : B ⥤ C} [R.CommShift ℤ]
    [R.PreservesZeroMorphisms] (a : R ⊣ J) {W F : C} (g : W ⟶ F⟦(1 : ℤ)⟧) :
    g ≫ (a.unit.app F)⟦(1 : ℤ)⟧' = 0 ↔ R.map g = 0 := by
  let e : W ≅ (W⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ := (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).symm.app W
  obtain ⟨f, hf⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (e.inv ≫ g)
  obtain rfl : g = e.hom ≫ f⟦(1 : ℤ)⟧' := by rw [hf, e.hom_inv_id_assoc]
  rw [assoc, ← Functor.map_comp, Preadditive.IsIso.comp_left_eq_zero, R.map_comp,
    Preadditive.IsIso.comp_left_eq_zero, (shiftFunctor C (1 : ℤ)).map_eq_zero_iff,
    ← (a.homEquiv _ _).symm.injective.eq_iff, a.homEquiv_counit, a.homEquiv_counit, R.map_comp,
    assoc, a.left_triangle_components, comp_id, R.map_zero, zero_comp,
    ← Preadditive.IsIso.comp_right_eq_zero (R.map (f⟦(1 : ℤ)⟧' ))
      ((R.commShiftIso (1 : ℤ)).hom.app F), R.commShiftIso_hom_naturality,
    Preadditive.IsIso.comp_left_eq_zero, (shiftFunctor B (1 : ℤ)).map_eq_zero_iff]

/-- An exact functor splits the second map of a triangle whose first map it splits. -/
theorem isSplitEpi_map_of_retraction [HasZeroObject C] [Pretriangulated C] [HasZeroObject B]
    [Pretriangulated B] (R : C ⥤ B) [R.CommShift ℤ] [R.IsTriangulated] {X Y Z : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) (r : R.obj Y ⟶ R.obj X)
    (hr : R.map f ≫ r = 𝟙 _) : IsSplitEpi (R.map g) := by
  have hR := R.map_distinguished _ hT
  have : Mono (R.mapTriangle.obj (Triangle.mk f g h)).mor₁ :=
    have : IsSplitMono (R.map f) := ⟨⟨⟨r, hr⟩⟩⟩
    inferInstanceAs (Mono (R.map f))
  have : Epi (R.map g) := Triangle.epi₂ _ hR (Triangle.mor₃_eq_zero_of_mono₁ _ hR this)
  exact isSplitEpi_of_epi _

end Functor

namespace Triangulated.GluedPair

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  (P : GluedPair R₀ R₁ S₀ S₁) [S₀.Additive] [S₁.Additive]

/-- The difference is natural in the source. -/
theorem comp_difference {W' W F : C} (a : W' ⟶ W) (f : R₀.obj W ⟶ R₀.obj F)
    (g : R₁.obj W ⟶ R₁.obj F) : P.difference W' F (R₀.map a ≫ f, R₁.map a ≫ g) =
      S₀.map (R₀.map a) ≫ P.difference W F (f, g) := by
  rw [difference_apply, difference_apply, Preadditive.comp_sub, S₀.map_comp, S₁.map_comp, assoc,
    ← assoc (P.iso W').hom, ← P.natural, assoc]

section

variable [Preadditive C] [HasBinaryBiproducts C] {J₀ : C₀ ⥤ C} {J₁ : C₁ ⥤ C} (a₀ : R₀ ⊣ J₀)
  (a₁ : R₁ ⊣ J₁)

/-- The map of an object to the sum of the extensions of its restrictions. -/
def partsUnit (F : C) : F ⟶ J₀.obj (R₀.obj F) ⊞ J₁.obj (R₁.obj F) :=
  biprod.lift (a₀.unit.app F) (a₁.unit.app F)

/-- The difference on the intersection of the projections to the restrictions. -/
def partsDifference (F : C) :
    S₀.obj (R₀.obj (J₀.obj (R₀.obj F) ⊞ J₁.obj (R₁.obj F))) ⟶ S₁.obj (R₁.obj F) :=
  P.difference _ F ((a₀.homEquiv _ _).symm biprod.fst, (a₁.homEquiv _ _).symm biprod.snd)

theorem map_comp_partsDifference {W F : C} (f : R₀.obj W ⟶ R₀.obj F) (g : R₁.obj W ⟶ R₁.obj F) :
    S₀.map (R₀.map (biprod.lift (a₀.homEquiv _ _ f) (a₁.homEquiv _ _ g))) ≫
      P.partsDifference a₀ a₁ F = P.difference W F (f, g) := by
  rw [partsDifference, ← comp_difference, ← a₀.homEquiv_naturality_left_symm,
    ← a₁.homEquiv_naturality_left_symm, biprod.lift_fst, biprod.lift_snd, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

end

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [R₀.CommShift ℤ] [R₁.CommShift ℤ] [R₀.IsTriangulated] [R₁.IsTriangulated]

/-- **A map on the intersection twists the sum to an extension**, split on both parts with this
difference. -/
theorem exists_extension {W F : C} (h : S₀.obj (R₀.obj W) ⟶ S₁.obj (R₁.obj F)) :
    ∃ (E : C) (i : F ⟶ E) (q : E ⟶ W) (δ : W ⟶ F⟦(1 : ℤ)⟧), Triangle.mk i q δ ∈ distTriang C ∧
      ∃ (r₀ : R₀.obj E ⟶ R₀.obj F) (r₁ : R₁.obj E ⟶ R₁.obj F),
        R₀.map i ≫ r₀ = 𝟙 _ ∧ R₁.map i ≫ r₁ = 𝟙 _ ∧
          P.difference E F (r₀, r₁) = S₀.map (R₀.map q) ≫ h := by
  let a : F ⟶ F ⊞ W := biprod.inl
  let p : F ⊞ W ⟶ W := biprod.snd
  let r : F ⊞ W ⟶ F := biprod.fst
  have hap : a ≫ p = 0 := biprod.inl_snd
  let n : S₁.obj (R₁.obj (F ⊞ W)) ⟶ S₁.obj (R₁.obj (F ⊞ W)) :=
    S₁.map (R₁.map p) ≫ (P.iso W).inv ≫ h ≫ S₁.map (R₁.map a)
  have han : S₁.map (R₁.map a) ≫ n = 0 := by
    rw [← assoc, ← S₁.map_comp, ← R₁.map_comp, hap, R₁.map_zero, S₁.map_zero, zero_comp]
  have hnp : n ≫ S₁.map (R₁.map p) = 0 := by
    simp only [n, assoc, ← Functor.map_comp, hap, Functor.map_zero, comp_zero]
  have hnn : n ≫ n = 0 := by
    simp only [n, assoc]
    rw [show S₁.map (R₁.map a) ≫ S₁.map (R₁.map p) ≫ _ = (0 : _ ⟶ _) from han]
    simp
  let u : S₁.obj (R₁.obj (F ⊞ W)) ≅ S₁.obj (R₁.obj (F ⊞ W)) :=
    { hom := 𝟙 _ - n
      inv := 𝟙 _ + n
      hom_inv_id := by
        simp only [Preadditive.sub_comp, Preadditive.comp_add, id_comp, comp_id, hnn]
        abel
      inv_hom_id := by
        simp only [Preadditive.comp_sub, Preadditive.add_comp, id_comp, comp_id, hnn]
        abel }
  obtain ⟨E, α, β, hαβ⟩ := P.glue _ _ (P.iso (F ⊞ W) ≪≫ u)
  change S₀.map α.hom ≫ (P.iso (F ⊞ W)).hom ≫ u.hom = (P.iso E).hom ≫ S₁.map β.hom at hαβ
  have hαβ' : S₀.map α.inv ≫ (P.iso E).hom = (P.iso (F ⊞ W)).hom ≫ u.hom ≫ S₁.map β.inv := by
    rw [← cancel_epi (S₀.map α.hom), ← S₀.map_comp_assoc, α.hom_inv_id, S₀.map_id, id_comp,
      reassoc_of% hαβ, ← S₁.map_comp, β.hom_inv_id, S₁.map_id, comp_id]
  have ha : S₀.map (R₀.map a) ≫ (P.iso (F ⊞ W)).hom = (P.iso F).hom ≫ S₁.map (R₁.map a) :=
    P.natural a
  obtain ⟨i, hi₀, hi₁⟩ := P.lift (X := F) (Y := E) (R₀.map a ≫ α.inv) (R₁.map a ≫ β.inv) (by
    rw [S₀.map_comp, assoc, hαβ', reassoc_of% ha, S₁.map_comp]
    change (P.iso F).hom ≫ S₁.map (R₁.map a) ≫ (𝟙 _ - n) ≫ S₁.map β.inv = _
    rw [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% han, zero_comp, sub_zero, id_comp])
  have hp : S₀.map (R₀.map p) ≫ (P.iso W).hom = (P.iso (F ⊞ W)).hom ≫ S₁.map (R₁.map p) :=
    P.natural p
  have hr : S₀.map (R₀.map r) ≫ (P.iso F).hom = (P.iso (F ⊞ W)).hom ≫ S₁.map (R₁.map r) :=
    P.natural r
  obtain ⟨Q, q, δ, hT⟩ := distinguished_cocone_triangle i
  -- the cone is `W`: it is so on both parts
  obtain ⟨(γ₀ : R₀.obj Q ⟶ R₀.obj W), ⟨(t₀ : R₀.obj Q ⟶ R₀.obj E), ht₀⟩, hγ₀, hγ₀'⟩ :=
    exists_third_of_map_eq R₀ _ hT α hi₀
  obtain ⟨(γ₁ : R₁.obj Q ⟶ R₁.obj W), -, hγ₁, hγ₁'⟩ := exists_third_of_map_eq R₁ _ hT β hi₁
  replace hγ₀ : R₀.map q ≫ γ₀ = α.hom ≫ R₀.map p := hγ₀
  replace hγ₁ : R₁.map q ≫ γ₁ = β.hom ≫ R₁.map p := hγ₁
  obtain ⟨γ, rfl, rfl⟩ := P.lift (X := Q) (Y := W) γ₀ γ₁ (by
    have : IsSplitEpi (S₀.map (R₀.map q)) :=
      ⟨⟨⟨S₀.map t₀, (S₀.map_comp _ _).symm.trans ((congrArg S₀.map ht₀).trans (S₀.map_id _))⟩⟩⟩
    have hq : S₀.map (R₀.map q) ≫ (P.iso Q).hom = (P.iso E).hom ≫ S₁.map (R₁.map q) :=
      P.natural q
    rw [← cancel_epi (S₀.map (R₀.map q)), ← Functor.map_comp_assoc S₀, hγ₀, reassoc_of% hq,
      ← S₁.map_comp,
      hγ₁, S₀.map_comp, assoc, hp, S₁.map_comp, ← reassoc_of% hαβ]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    change _ = (𝟙 _ - n) ≫ _
    rw [Preadditive.sub_comp, hnp, id_comp, sub_zero])
  have := P.detect γ hγ₀' hγ₁'
  refine ⟨E, i, q ≫ γ, inv γ ≫ δ, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso γ).symm
      ((comp_id i).trans (id_comp i).symm)
      ((assoc _ _ _).trans ((congrArg (q ≫ ·) (IsIso.hom_inv_id γ)).trans
        ((comp_id q).trans (id_comp q).symm)))
      ((congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id F)).trans (comp_id _))),
    α.hom ≫ R₀.map r, β.hom ≫ R₁.map r, ?_, ?_, ?_⟩
  · rw [hi₀, assoc, α.inv_hom_id_assoc, ← R₀.map_comp, biprod.inl_fst, R₀.map_id]
  · rw [hi₁, assoc, β.inv_hom_id_assoc, ← R₁.map_comp, biprod.inl_fst, R₁.map_id]
  · rw [difference_apply, S₀.map_comp, S₁.map_comp, assoc, hr, ← reassoc_of% hαβ,
      ← Preadditive.comp_sub, ← Preadditive.comp_sub, R₀.map_comp, hγ₀, S₀.map_comp, assoc]
    refine congrArg (S₀.map α.hom ≫ ·) ?_
    change (P.iso (F ⊞ W)).hom ≫ (S₁.map (R₁.map r) - (𝟙 _ - n) ≫ S₁.map (R₁.map r)) = _
    have har : S₁.map (R₁.map a) ≫ S₁.map (R₁.map r) = 𝟙 _ := by
      rw [← S₁.map_comp, ← R₁.map_comp, biprod.inl_fst, R₁.map_id, S₁.map_id]
    rw [Preadditive.sub_comp, id_comp, sub_sub_cancel]
    simp only [n, assoc, har, comp_id]
    rw [← reassoc_of% hp, Iso.hom_inv_id_assoc]

/-- **The cone of the map to the parts represents the maps on the intersection.** -/
theorem exists_representing {J₀ : C₀ ⥤ C} {J₁ : C₁ ⥤ C} (a₀ : R₀ ⊣ J₀) (a₁ : R₁ ⊣ J₁) (F : C) :
    ∃ (Q : C) (b : J₀.obj (R₀.obj F) ⊞ J₁.obj (R₁.obj F) ⟶ Q) (δ : Q ⟶ F⟦(1 : ℤ)⟧)
      (c : S₀.obj (R₀.obj Q) ⟶ S₁.obj (R₁.obj F)),
      Triangle.mk (partsUnit a₀ a₁ F) b δ ∈ distTriang C ∧
        IsSplitEpi (R₀.map b) ∧ S₀.map (R₀.map b) ≫ c = P.partsDifference a₀ a₁ F ∧
          ∀ W : C, Function.Bijective fun x : W ⟶ Q => S₀.map (R₀.map x) ≫ c := by
  obtain ⟨Q, b, δ, hT⟩ := distinguished_cocone_triangle (partsUnit a₀ a₁ F)
  have ha : partsUnit a₀ a₁ F = biprod.lift (a₀.homEquiv _ _ (𝟙 _)) (a₁.homEquiv _ _ (𝟙 _)) := by
    rw [a₀.homEquiv_id, a₁.homEquiv_id]
    rfl
  -- a map to the sum is given by maps on the parts
  have hlift {W : C} (y : W ⟶ J₀.obj (R₀.obj F) ⊞ J₁.obj (R₁.obj F)) :
      ∃ f g, y = biprod.lift (a₀.homEquiv _ _ f) (a₁.homEquiv _ _ g) :=
    ⟨(a₀.homEquiv _ _).symm (y ≫ biprod.fst), (a₁.homEquiv _ _).symm (y ≫ biprod.snd), by
      ext <;> simp⟩
  have hcomp {W W' : C} (x : W' ⟶ W) (f : R₀.obj W ⟶ R₀.obj F) (g : R₁.obj W ⟶ R₁.obj F) :
      x ≫ biprod.lift (a₀.homEquiv _ _ f) (a₁.homEquiv _ _ g) =
        biprod.lift (a₀.homEquiv _ _ (R₀.map x ≫ f)) (a₁.homEquiv _ _ (R₁.map x ≫ g)) := by
    rw [a₀.homEquiv_naturality_left, a₁.homEquiv_naturality_left]
    ext <;> simp
  have hinj {W : C} {f f' : R₀.obj W ⟶ R₀.obj F} {g g' : R₁.obj W ⟶ R₁.obj F}
      (h : biprod.lift (a₀.homEquiv _ _ f) (a₁.homEquiv _ _ g) =
        biprod.lift (a₀.homEquiv _ _ f') (a₁.homEquiv _ _ g')) : f = f' ∧ g = g' := by
    have h₁ := congrArg (· ≫ biprod.fst) h
    have h₂ := congrArg (· ≫ biprod.snd) h
    simp only [biprod.lift_fst, biprod.lift_snd] at h₁ h₂
    exact ⟨(a₀.homEquiv _ _).injective h₁, (a₁.homEquiv _ _).injective h₂⟩
  have hr : R₀.map (partsUnit a₀ a₁ F) ≫ (a₀.homEquiv _ _).symm biprod.fst = 𝟙 _ := by
    rw [← a₀.homEquiv_naturality_left_symm, ha, biprod.lift_fst, Equiv.symm_apply_apply]
  have hb : IsSplitEpi (R₀.map b) := Functor.isSplitEpi_map_of_retraction R₀ hT _ hr
  obtain ⟨⟨s, hs⟩⟩ := hb.exists_splitEpi
  have hab : partsUnit a₀ a₁ F ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hzero : S₀.map (R₀.map (partsUnit a₀ a₁ F)) ≫ P.partsDifference a₀ a₁ F = 0 := by
    rw [ha, map_comp_partsDifference, ← R₀.map_id, ← R₁.map_id, difference_map]
  have hc : S₀.map (R₀.map b) ≫ S₀.map s ≫ P.partsDifference a₀ a₁ F =
      P.partsDifference a₀ a₁ F := by
    obtain ⟨(y : _ ⟶ R₀.obj F), hy⟩ := Triangle.coyoneda_exact₂ _ (R₀.map_distinguished _ hT)
      (𝟙 _ - R₀.map b ≫ s) (by
        change (𝟙 _ - R₀.map b ≫ s) ≫ R₀.map b = 0
        rw [Preadditive.sub_comp, assoc, hs, comp_id, id_comp, sub_self])
    replace hy : 𝟙 _ - R₀.map b ≫ s = y ≫ R₀.map (partsUnit a₀ a₁ F) := hy
    have h := congrArg (fun z => S₀.map z ≫ P.partsDifference a₀ a₁ F) hy
    simp only [Functor.map_comp, Functor.map_sub, Functor.map_id, Preadditive.sub_comp, assoc,
      id_comp] at h
    rw [hzero, comp_zero, sub_eq_zero] at h
    exact h.symm
  refine ⟨Q, b, δ, S₀.map s ≫ P.partsDifference a₀ a₁ F, hT, hb, hc, fun W => ⟨?_, fun h => ?_⟩⟩
  · -- a map without difference comes from the parts
    have key (x : W ⟶ Q) (hx : S₀.map (R₀.map x) ≫ S₀.map s ≫ P.partsDifference a₀ a₁ F = 0) :
        x = 0 := by
      have hδ : x ≫ δ = 0 := by
        obtain ⟨E, i, q, hE⟩ := distinguished_cocone_triangle₂ (x ≫ δ)
        obtain ⟨(e : E ⟶ _ ⊞ _), he₁, he₂⟩ :=
          complete_distinguished_triangle_morphism₂ _ _ hE hT (𝟙 F) x (by
          change (x ≫ δ) ≫ (𝟙 F)⟦(1 : ℤ)⟧' = x ≫ δ
          rw [Functor.map_id, comp_id])
        replace he₁ : i ≫ e = 𝟙 F ≫ partsUnit a₀ a₁ F := he₁
        replace he₂ : q ≫ x = e ≫ b := he₂
        obtain ⟨f, g, rfl⟩ := hlift e
        have hfg : P.difference E F (f, g) = 0 := by
          rw [← map_comp_partsDifference P a₀ a₁, ← hc, ← S₀.map_comp_assoc, ← R₀.map_comp, ← he₂,
            R₀.map_comp, S₀.map_comp, assoc, hx, comp_zero]
        obtain ⟨r, rfl, rfl⟩ := P.lift f g (by
          rwa [difference_apply, sub_eq_zero] at hfg)
        rw [hcomp, id_comp, ha] at he₁
        obtain ⟨h₀, h₁⟩ := hinj he₁
        have : IsIso (i ≫ r) := P.detect _ (by
          rw [R₀.map_comp, h₀]
          infer_instance) (by
          rw [R₁.map_comp, h₁]
          infer_instance)
        have : Mono (Triangle.mk i q (x ≫ δ)).mor₁ := mono_of_mono i r
        exact Triangle.mor₃_eq_zero_of_mono₁ _ hE this
      obtain ⟨(y : W ⟶ _ ⊞ _), (rfl : x = y ≫ b)⟩ := Triangle.coyoneda_exact₃ _ hT x hδ
      obtain ⟨f, g, rfl⟩ := hlift y
      rw [R₀.map_comp, S₀.map_comp, assoc, hc, map_comp_partsDifference, difference_apply,
        sub_eq_zero] at hx
      obtain ⟨r, rfl, rfl⟩ := P.lift f g hx
      rw [← comp_id (R₀.map r), ← comp_id (R₁.map r), ← hcomp, ← ha, assoc, hab, comp_zero]
    intro x y (hxy : S₀.map (R₀.map x) ≫ _ = S₀.map (R₀.map y) ≫ _)
    rw [← sub_eq_zero] at hxy ⊢
    exact key _ (by rw [R₀.map_sub, S₀.map_sub, Preadditive.sub_comp, hxy])
  · obtain ⟨E, i, q, ε, hE, r₀, r₁, hr₀, hr₁, h'⟩ := P.exists_extension h
    have hi : i ≫ biprod.lift (a₀.homEquiv _ _ r₀) (a₁.homEquiv _ _ r₁) =
        𝟙 F ≫ partsUnit a₀ a₁ F := by
      rw [hcomp, hr₀, hr₁, id_comp, ha]
    obtain ⟨(x : W ⟶ Q), hx, -⟩ := complete_distinguished_triangle_morphism _ _ hE hT (𝟙 F)
      (biprod.lift (a₀.homEquiv _ _ r₀) (a₁.homEquiv _ _ r₁)) hi
    replace hx : q ≫ x = biprod.lift (a₀.homEquiv _ _ r₀) (a₁.homEquiv _ _ r₁) ≫ b := hx
    have : IsSplitEpi (R₀.map q) := Functor.isSplitEpi_map_of_retraction R₀ hE r₀ hr₀
    refine ⟨x, (cancel_epi (S₀.map (R₀.map q))).1 ?_⟩
    change S₀.map (R₀.map q) ≫ S₀.map (R₀.map x) ≫ _ = _
    rw [← S₀.map_comp_assoc, ← R₀.map_comp, hx, R₀.map_comp, S₀.map_comp, assoc, hc,
      map_comp_partsDifference, h']

/-- **Mayer–Vietoris**: the connecting maps of a glued pair. -/
theorem exists_connecting [R₀.IsLeftAdjoint] [R₁.IsLeftAdjoint] :
    ∃ κ : ∀ W F : C, (S₀.obj (R₀.obj W) ⟶ S₁.obj (R₁.obj F)) →+ (W ⟶ F⟦(1 : ℤ)⟧),
      (∀ {W' W F : C} (w : W' ⟶ W) (h : S₀.obj (R₀.obj W) ⟶ S₁.obj (R₁.obj F)),
        κ W' F (S₀.map (R₀.map w) ≫ h) = w ≫ κ W F h) ∧
      (∀ {W F F' : C} (h : S₀.obj (R₀.obj W) ⟶ S₁.obj (R₁.obj F)) (f : F ⟶ F'),
        κ W F' (h ≫ S₁.map (R₁.map f)) = κ W F h ≫ f⟦(1 : ℤ)⟧' ) ∧
      ∀ W F : C, Function.Exact (P.difference W F) (κ W F) ∧
        Function.Exact (κ W F) fun g => (R₀.map g, R₁.map g) := by
  let a₀ := Adjunction.ofIsLeftAdjoint R₀
  let a₁ := Adjunction.ofIsLeftAdjoint R₁
  choose Q b δ c hT hb hc hbij using P.exists_representing a₀ a₁
  let x (W F : C) (h : S₀.obj (R₀.obj W) ⟶ S₁.obj (R₁.obj F)) : W ⟶ Q F :=
    (Equiv.ofBijective _ (hbij F W)).symm h
  have hx {W F : C} (h : S₀.obj (R₀.obj W) ⟶ S₁.obj (R₁.obj F)) :
      S₀.map (R₀.map (x W F h)) ≫ c F = h := (Equiv.ofBijective _ (hbij F W)).apply_symm_apply h
  have huniq {W F : C} {h : S₀.obj (R₀.obj W) ⟶ S₁.obj (R₁.obj F)} {y : W ⟶ Q F}
      (hy : S₀.map (R₀.map y) ≫ c F = h) : x W F h = y := (hbij F W).1 ((hx h).trans hy.symm)
  have hab (F : C) : partsUnit a₀ a₁ F ≫ b F = 0 := comp_distTriang_mor_zero₁₂ _ (hT F)
  have hbδ (F : C) : b F ≫ δ F = 0 := comp_distTriang_mor_zero₂₃ _ (hT F)
  have hparts {W F : C} (g : W ⟶ F⟦(1 : ℤ)⟧) :
      g ≫ (partsUnit a₀ a₁ F)⟦(1 : ℤ)⟧' = 0 ↔ R₀.map g = 0 ∧ R₁.map g = 0 := by
    rw [← Functor.comp_shift_unit_eq_zero_iff a₀, ← Functor.comp_shift_unit_eq_zero_iff a₁]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => ?_⟩
    · rw [← biprod.lift_fst (a₀.unit.app F) (a₁.unit.app F), Functor.map_comp]
      exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)
    · rw [← biprod.lift_snd (a₀.unit.app F) (a₁.unit.app F), Functor.map_comp]
      exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)
    · rw [partsUnit, biprod.lift_eq, Functor.map_add, Functor.map_comp, Functor.map_comp,
        Preadditive.comp_add, reassoc_of% h, reassoc_of% h', zero_comp, zero_comp, add_zero]
  refine ⟨fun W F => AddMonoidHom.mk' (fun h => x W F h ≫ δ F) fun h h' => ?_, fun w h => ?_,
    fun {W F F'} h f => ?_, fun W F => ⟨fun h => ⟨fun h' => ?_, ?_⟩, fun g => ⟨fun hg => ?_, ?_⟩⟩⟩
  · rw [huniq (y := x W F h + x W F h') (by
      rw [R₀.map_add, S₀.map_add, Preadditive.add_comp, hx, hx]), Preadditive.add_comp]
  · change x _ _ _ ≫ _ = w ≫ x _ _ _ ≫ _
    rw [huniq (y := w ≫ x _ _ h) (by rw [R₀.map_comp, S₀.map_comp, assoc, hx]), assoc]
  · -- a map of the objects extends to their cones
    let m := biprod.map (R₀.rightAdjoint.map (R₀.map f)) (R₁.rightAdjoint.map (R₁.map f))
    have hm : partsUnit a₀ a₁ F ≫ m = f ≫ partsUnit a₀ a₁ F' := by
      ext <;> simp [m, partsUnit]
    have hm' : S₀.map (R₀.map m) ≫ P.partsDifference a₀ a₁ F' =
        P.partsDifference a₀ a₁ F ≫ S₁.map (R₁.map f) := by
      rw [partsDifference, partsDifference, ← comp_difference, ← difference_comp,
        ← a₀.homEquiv_naturality_left_symm, ← a₁.homEquiv_naturality_left_symm,
        ← a₀.homEquiv_naturality_right_symm, ← a₁.homEquiv_naturality_right_symm,
        biprod.map_fst, biprod.map_snd]
    obtain ⟨(g : Q F ⟶ Q F'), hg, hg'⟩ :=
      complete_distinguished_triangle_morphism _ _ (hT F) (hT F') f m hm
    replace hg : b F ≫ g = m ≫ b F' := hg
    replace hg' : δ F ≫ f⟦(1 : ℤ)⟧' = g ≫ δ F' := hg'
    have hgc : S₀.map (R₀.map g) ≫ c F' = c F ≫ S₁.map (R₁.map f) := by
      have := hb F
      rw [← cancel_epi (S₀.map (R₀.map (b F))), ← S₀.map_comp_assoc, ← R₀.map_comp, hg, R₀.map_comp,
        S₀.map_comp, assoc, hc, hm', reassoc_of% hc]
    change x _ _ _ ≫ _ = (x _ _ _ ≫ _) ≫ _
    rw [huniq (y := x _ _ h ≫ g) (by rw [R₀.map_comp, S₀.map_comp, assoc, hgc, reassoc_of% hx]),
      assoc, assoc, hg']
  · obtain ⟨(y : W ⟶ _ ⊞ _), hy⟩ := Triangle.coyoneda_exact₃ _ (hT F) _ h'
    replace hy : x W F h = y ≫ b F := hy
    refine ⟨((a₀.homEquiv _ _).symm (y ≫ biprod.fst), (a₁.homEquiv _ _).symm (y ≫ biprod.snd)), ?_⟩
    rw [← hx h, hy, R₀.map_comp, S₀.map_comp, assoc, hc, partsDifference, ← comp_difference,
      a₀.homEquiv_naturality_left_symm, a₁.homEquiv_naturality_left_symm]
  · rintro ⟨⟨f, g⟩, rfl⟩
    change x _ _ _ ≫ _ = 0
    rw [huniq (y := biprod.lift (a₀.homEquiv _ _ f) (a₁.homEquiv _ _ g) ≫ b F) (by
      rw [R₀.map_comp, S₀.map_comp, assoc, hc, map_comp_partsDifference]), assoc, hbδ, comp_zero]
  · obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hg
    obtain ⟨(y : W ⟶ Q F), hy⟩ := Triangle.coyoneda_exact₁ _ (hT F) g ((hparts g).2 ⟨h₀, h₁⟩)
    exact ⟨S₀.map (R₀.map y) ≫ c F, (congrArg (· ≫ δ F) (huniq rfl)).trans hy.symm⟩
  · rintro ⟨h, rfl⟩
    refine Prod.ext_iff.2 ((hparts _).1 ?_)
    change (x W F h ≫ δ F) ≫ _ = 0
    rw [assoc, show δ F ≫ (partsUnit a₀ a₁ F)⟦(1 : ℤ)⟧' = 0 from
      comp_distTriang_mor_zero₃₁ _ (hT F), comp_zero]

end Triangulated.GluedPair

end CategoryTheory
