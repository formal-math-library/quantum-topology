/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.PartsFamilies
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreCup
import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Gysin maps of families of classes on complexes

A closed immersion of several codimensions has a family `Γ` of classes, one in each degree, in the
place of a fundamental class. Its Gysin map takes a family of classes of a complex, one in each
degree, to one of the direct image. The complexes on which this map is bijective form a triangulated
subcategory, so it is enough to know it on modules.

## Main definitions

* `SatakeTheory.gysinFamily`: the Gysin map.
* `SatakeTheory.gysinBijective`: the complexes on which it is bijective.

## Main results

* `SatakeTheory.isTriangulated_gysinBijective`
* `SatakeTheory.gysinBijective_single`: on modules it is the map of families of `Ext` classes.
-/

noncomputable section

universe w

open CategoryTheory Limits Pretriangulated ZeroObject

namespace SatakeTheory

section Sequence

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (X : D) {Y Z : D}

/-- Families of classes followed by a map. -/
def followMap (f : Y ⟶ Z) : (∀ n : ℤ, ShiftedHom X Y n) →+ ∀ n : ℤ, ShiftedHom X Z n :=
  AddMonoidHom.mk' (fun x n => x n ≫ f⟦n⟧' ) fun _ _ => funext fun _ => Preadditive.add_comp ..

/-- Families of classes followed by a class. -/
def followClass {m : ℤ} (h : ShiftedHom Y Z m) :
    (∀ n : ℤ, ShiftedHom X Y n) →+ ∀ n : ℤ, ShiftedHom X Z n :=
  AddMonoidHom.mk' (fun x n => (x (n - m)).comp h (by omega)) fun _ _ => funext fun _ =>
    ShiftedHom.add_comp _ _ _ _

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- The value in one degree of a family followed by a class. -/
theorem followClass_apply {m : ℤ} (h : ShiftedHom Y Z m) (x : ∀ n : ℤ, ShiftedHom X Y n) {l n : ℤ}
    (hl : m + l = n) : followClass X h x n = (x l).comp h hl := by
  obtain rfl : n - m = l := by omega
  rfl

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
/-- Following by an isomorphism is bijective on families of classes. -/
theorem bijective_followClass {m : ℤ} (h : ShiftedHom Y Z m) [IsIso (show Y ⟶ Z⟦m⟧ from h)] :
    Function.Bijective (followClass X h) := by
  have key : ∀ l n : ℤ, ∀ hl : m + l = n, Function.Bijective
      fun x : ShiftedHom X Y l => x.comp h hl := fun l n hl => by
    let e := asIso ((show Y ⟶ Z⟦m⟧ from h)⟦l⟧' ) ≪≫ (shiftFunctorAdd' D m l n hl).symm.app Z
    exact e.homToEquiv.bijective
  refine ⟨fun x x' hx => funext fun l => (key l _ rfl).1 ?_, fun y => ?_⟩
  · exact (followClass_apply X h x rfl).symm.trans ((congrFun hx _).trans
      (followClass_apply X h x' rfl))
  · choose x hx using fun l => (key l _ rfl).2 (y (m + l))
    refine ⟨x, funext fun n => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = m + l := ⟨n - m, by omega⟩
    exact (followClass_apply X h x rfl).trans (hx l)

omit [∀ n : ℤ, (shiftFunctor D n).Additive] in
theorem bijective_followMap (h : Y ⟶ Z) [IsIso h] : Function.Bijective (followMap X h) := by
  refine ⟨fun x x' hx => funext fun n => (cancel_mono (h⟦n⟧' )).1 (congrFun hx n), fun y =>
    ⟨fun n => y n ≫ inv (h⟦n⟧' ), funext fun n => ?_⟩⟩
  exact (Category.assoc _ _ _).trans ((congrArg (y n ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

variable [HasZeroObject D] [Pretriangulated D] {T : Triangle D} (hT : T ∈ distTriang D)

include hT

theorem exact_followMap :
    Function.Exact (followMap X T.mor₁) (followMap X T.mor₂) := by
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · have h : ∀ n, ∃ z : X ⟶ T.obj₁⟦n⟧, z ≫ T.mor₁⟦n⟧' = x n := fun n =>
      (ShortComplex.ab_exact_iff _).1 ((preadditiveCoyoneda.obj
        (Opposite.op X)).homologySequence_exact₂ T hT n) (x n) (congrFun hx n)
    choose z hz using h
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩
    funext n
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero, comp_zero]
    rfl

theorem exact_followMap_followClass :
    Function.Exact (followMap X T.mor₂) (followClass X (m := 1) T.mor₃) := by
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · have h : ∀ n, ∃ z : X ⟶ T.obj₂⟦n⟧, z ≫ T.mor₂⟦n⟧' = x n := fun n =>
      (ShortComplex.ab_exact_iff _).1 ((preadditiveCoyoneda.obj
        (Opposite.op X)).homologySequence_exact₃ T hT n (n + 1) rfl) (x n)
          ((preadditiveCoyoneda_homologySequenceδ_apply T n (n + 1) rfl (x n)).trans
            ((followClass_apply X (m := 1) T.mor₃ x (add_comm 1 n)).symm.trans (congrFun hx _)))
    choose z hz using h
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩
    funext n
    change ShiftedHom.comp (z (n - 1) ≫ T.mor₂⟦n - 1⟧' ) (T.mor₃ : ShiftedHom _ _ _) _ = 0
    simp only [ShiftedHom.comp, Category.assoc]
    rw [← Functor.map_comp_assoc, comp_distTriang_mor_zero₂₃ _ hT, Functor.map_zero, zero_comp,
      comp_zero]

theorem exact_followClass_followMap :
    Function.Exact (followClass X (m := 1) T.mor₃) (followMap X T.mor₁) := by
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · have h : ∀ n, ∃ z : X ⟶ T.obj₃⟦n⟧,
        ShiftedHom.comp z (T.mor₃ : ShiftedHom _ _ (1 : ℤ)) (add_comm 1 n) = x (n + 1) := fun n =>
      ((ShortComplex.ab_exact_iff _).1 ((preadditiveCoyoneda.obj
        (Opposite.op X)).homologySequence_exact₁ T hT n (n + 1) rfl) (x (n + 1))
          (congrFun hx _)).imp fun z hz =>
            (preadditiveCoyoneda_homologySequenceδ_apply T n (n + 1) rfl z).symm.trans hz
    choose z hz using h
    refine ⟨z, funext fun n => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    exact (followClass_apply X (m := 1) T.mor₃ z (add_comm 1 l)).trans (hz l)
  · rintro ⟨z, rfl⟩
    funext n
    change ShiftedHom.comp (z (n - 1)) (T.mor₃ : ShiftedHom _ _ _) _ ≫ T.mor₁⟦n⟧' = 0
    simp only [ShiftedHom.comp, Category.assoc]
    rw [← (shiftFunctorAdd' D 1 (n - 1) n (by omega)).inv.naturality, Functor.comp_map,
      ← Functor.map_comp_assoc, comp_distTriang_mor_zero₃₁ _ hT, Functor.map_zero, zero_comp,
      comp_zero]

end Sequence

section Gysin

variable {D₀ D : Type*} [Category* D₀] [Category* D] [HasShift D₀ ℤ] [HasShift D ℤ]
  [Preadditive D₀] [Preadditive D] [∀ n : ℤ, (shiftFunctor D₀ n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (J : D₀ ⥤ D) [J.CommShift ℤ] [J.Additive] {O : D} {O₀ : D₀}
  (s : Finset ℕ) (Γ : ∀ c : ℕ, ShiftedHom O (J.obj O₀) (c : ℤ))

/-- The Gysin map of a family `Γ` of classes with values in a direct image, on the families of
classes of a complex. -/
def gysinFamily (N : D₀) : (∀ n : ℤ, ShiftedHom O₀ N n) →+ ∀ n : ℤ, ShiftedHom O (J.obj N) n :=
  AddMonoidHom.mk' (fun x n => ∑ c ∈ s, (Γ c).comp ((x (n - c)).map J) (by omega)) fun x y => by
    funext n
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by
      rw [Pi.add_apply, ShiftedHom.map_add, ShiftedHom.comp_add]

omit [∀ n : ℤ, (shiftFunctor D₀ n).Additive] in
theorem gysinFamily_apply {N : D₀} (x : ∀ n : ℤ, ShiftedHom O₀ N n) (n : ℤ) (l : ℕ → ℤ)
    (hl : ∀ c, l c + c = n) :
    gysinFamily J s Γ N x n = ∑ c ∈ s, (Γ c).comp ((x (l c)).map J) (hl c) := by
  obtain rfl : l = fun c : ℕ => n - (c : ℤ) := funext fun c => by have := hl c; omega
  rfl

omit [∀ n : ℤ, (shiftFunctor D₀ n).Additive] in
theorem gysinFamily_followClass {N N' : D₀} {m : ℤ} (h : ShiftedHom N N' m)
    (x : ∀ n : ℤ, ShiftedHom O₀ N n) :
    gysinFamily J s Γ N' (followClass O₀ h x) =
      followClass O (h.map J) (gysinFamily J s Γ N x) := by
  funext n
  rw [gysinFamily_apply J s Γ _ n (fun c => n - c) (fun c => by omega),
    followClass_apply O (h.map J) _ (l := n - m) (by omega),
    gysinFamily_apply J s Γ x (n - m) (fun c => n - c - m) (fun c => by omega)]
  refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' (fun z : ShiftedHom O (J.obj N) (n - m) =>
    z.comp (h.map J) (show m + (n - m) = n by omega)) fun _ _ =>
      ShiftedHom.add_comp _ _ _ _) _ _).symm
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [followClass_apply O₀ h x (l := n - c - m) (by omega), ShiftedHom.map_comp]
  exact (ShiftedHom.comp_assoc _ _ _ _ _ (by omega)).symm

omit [∀ n : ℤ, (shiftFunctor D₀ n).Additive] in
theorem gysinFamily_followMap {N N' : D₀} (h : N ⟶ N') (x : ∀ n : ℤ, ShiftedHom O₀ N n) :
    gysinFamily J s Γ N' (followMap O₀ h x) = followMap O (J.map h) (gysinFamily J s Γ N x) := by
  funext n
  refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' (fun z : ShiftedHom O (J.obj N) n =>
    (z ≫ (J.map h)⟦n⟧' : ShiftedHom O (J.obj N') n)) fun _ _ => Preadditive.add_comp ..) _ _).symm
  refine Finset.sum_congr rfl fun c _ => ?_
  have h₁ : followMap O₀ h x (n - c) =
      (x (n - c)).comp (ShiftedHom.mk₀ (0 : ℤ) rfl h) (zero_add (n - c)) :=
    (ShiftedHom.comp_mk₀ _ 0 rfl h).symm
  rw [h₁, ShiftedHom.map_comp, ShiftedHom.map_mk₀]
  exact (ShiftedHom.comp_assoc _ _ _ _ _ (by omega)).symm.trans (ShiftedHom.comp_mk₀ _ 0 rfl _)

section Bijective

variable [HasZeroObject D₀] [Pretriangulated D₀] [HasZeroObject D] [Pretriangulated D]
  [J.IsTriangulated]

/-- The complexes on which the Gysin map of a family of classes is bijective. -/
def gysinBijective : ObjectProperty D₀ := fun N => Function.Bijective (gysinFamily J s Γ N)

instance isClosedUnderIsomorphisms_gysinBijective :
    (gysinBijective J s Γ).IsClosedUnderIsomorphisms := ⟨fun {N N'} e hN => by
  have h : ⇑(gysinFamily J s Γ N') ∘ ⇑(followMap O₀ e.hom) =
      ⇑(followMap O (J.map e.hom)) ∘ ⇑(gysinFamily J s Γ N) :=
    funext fun x => gysinFamily_followMap J s Γ e.hom x
  exact ((bijective_followMap O₀ e.hom).of_comp_iff _).1
    (h ▸ (bijective_followMap O (J.map e.hom)).comp hN)⟩

/-- They form a triangulated subcategory. -/
instance isTriangulated_gysinBijective : (gysinBijective J s Γ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun x y _ => funext fun n =>
      ((shiftFunctor D₀ n).map_isZero (isZero_zero D₀)).eq_of_tgt _ _, fun y => ⟨0, funext fun n =>
        ((shiftFunctor D n).map_isZero (J.map_isZero (isZero_zero D₀))).eq_of_tgt _ _⟩⟩
  isStableUnderShiftBy m := ⟨fun N hN => by
    let σ : ShiftedHom (N⟦m⟧) N m := 𝟙 (N⟦m⟧)
    have h : ⇑(gysinFamily J s Γ N) ∘ ⇑(followClass O₀ σ) =
        ⇑(followClass O (σ.map J)) ∘ ⇑(gysinFamily J s Γ (N⟦m⟧)) :=
      funext fun x => gysinFamily_followClass J s Γ σ x
    have : IsIso (show N⟦m⟧ ⟶ N⟦m⟧ from σ) := inferInstanceAs (IsIso (𝟙 (N⟦m⟧)))
    have : IsIso (show J.obj (N⟦m⟧) ⟶ (J.obj N)⟦m⟧ from σ.map J) :=
      inferInstanceAs (IsIso (J.map (𝟙 (N⟦m⟧)) ≫ (J.commShiftIso m).hom.app N))
    exact ((bijective_followClass O (σ.map J)).of_comp_iff' _).1
      (h ▸ hN.comp (bijective_followClass O₀ σ))⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ <| by
    have hT' := J.map_distinguished T hT
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (followClass O₀ (m := 1) T.mor₃) (followMap O₀ T.mor₁) (followMap O₀ T.mor₂)
      (followClass O₀ (m := 1) T.mor₃)
      (followClass O (m := 1) (J.mapTriangle.obj T).mor₃) (followMap O (J.mapTriangle.obj T).mor₁)
      (followMap O (J.mapTriangle.obj T).mor₂) (followClass O (m := 1) (J.mapTriangle.obj T).mor₃)
      (gysinFamily J s Γ T.obj₃) (gysinFamily J s Γ T.obj₁) (gysinFamily J s Γ T.obj₂)
      (gysinFamily J s Γ T.obj₃) (gysinFamily J s Γ T.obj₁)
      (AddMonoidHom.ext fun x => (gysinFamily_followClass J s Γ (m := 1) T.mor₃ x).symm)
      (AddMonoidHom.ext fun x => (gysinFamily_followMap J s Γ T.mor₁ x).symm)
      (AddMonoidHom.ext fun x => (gysinFamily_followMap J s Γ T.mor₂ x).symm)
      (AddMonoidHom.ext fun x => (gysinFamily_followClass J s Γ (m := 1) T.mor₃ x).symm)
      (exact_followClass_followMap O₀ hT) (exact_followMap O₀ hT)
      (exact_followMap_followClass O₀ hT)
      (exact_followClass_followMap O hT') (exact_followMap O hT')
      (exact_followMap_followClass O hT') h₃.2 h₁ h₃ h₁.1

end Bijective

end Gysin

section Module

open CategoryTheory.Abelian DerivedCategory LanglandsSatake

variable {C₀ : Type*} [Category* C₀] [Abelian C₀] [HasExt.{w} C₀] [HasDerivedCategory C₀]
  {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]
  (F : C₀ ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {O : C} {O₀ : C₀}
  {s : Finset ℕ} {Γ : ∀ c : ℕ, Ext.{w} O (F.obj O₀) c} (hs : ∀ c ∉ s, Γ c = 0) {M : C₀}

/-- A family over the integers that vanishes in negative degrees is one over the natural numbers. -/
theorem bijective_nat_of_neg {Z : ℤ → Type*} [∀ n, Zero (Z n)] (h : ∀ n < 0, ∀ z : Z n, z = 0) :
    Function.Bijective fun (x : ∀ n, Z n) (n : ℕ) => x n := by
  refine ⟨fun x y hxy => funext fun n => ?_, fun y => ⟨fun n => match n with
    | .ofNat n => y n
    | .negSucc _ => 0, rfl⟩⟩
  match n with
  | .ofNat n => exact congrFun hxy n
  | .negSucc n => exact (h _ (Int.negSucc_lt_zero n) _).trans (h _ (Int.negSucc_lt_zero n) _).symm

omit [HasExt.{w} C₀] in
/-- Classes with values in a direct image, as maps to the derived one, add up. -/
theorem derivedClass_sum {M : C} {N : C₀} {c : ℕ} {ι : Type*} (t : Finset ι)
    (e : ι → Ext.{w} M (F.obj N) c) :
    derivedClass F (∑ i ∈ t, e i) = ∑ i ∈ t, derivedClass F (e i) :=
  map_sum (AddMonoidHom.mk' (fun z : Ext.{w} M (F.obj N) c => derivedClass F z) fun z z' => by
    rw [derivedClass, Ext.add_hom, Preadditive.add_comp]
    rfl) _ _

include hs in
/-- The Gysin map of a family of classes on complexes is that on modules. -/
theorem gysinBijective_single
    (h : Function.Bijective fun x : ∀ n, Ext.{w} O₀ M n => gradedComp Γ (gradedMap F x)) :
    gysinBijective F.mapDerivedCategory s (fun c => derivedClass F (Γ c))
      ((singleFunctor C₀ 0).obj M) := by
  let J := F.mapDerivedCategory
  let R₀ : (∀ n : ℤ, ShiftedHom ((singleFunctor C₀ 0).obj O₀) ((singleFunctor C₀ 0).obj M) n) →
    ∀ n, Ext.{w} O₀ M n := fun x n => Ext.homEquiv.symm (x n)
  have hR₀ : Function.Bijective R₀ :=
    (Function.Bijective.piMap fun n : ℕ =>
      (Ext.homEquiv (X := O₀) (Y := M) (n := n)).symm.bijective).comp
        (bijective_nat_of_neg fun n hn z => shiftedHom_eq_zero_of_neg hn z)
  have hR : Function.Bijective fun (x : ∀ n : ℤ, ShiftedHom ((singleFunctor C 0).obj O)
      (J.obj ((singleFunctor C₀ 0).obj M)) n) (n : ℕ) => x n :=
    bijective_nat_of_neg fun n hn z =>
      (cancel_mono (((F.mapDerivedCategorySingleFunctor 0).app M).hom⟦n⟧' )).1
        ((shiftedHom_eq_zero_of_neg hn (P := O) (Q := F.obj M) _).trans zero_comp.symm)
  have hD : Function.Bijective fun (z : ∀ n, Ext.{w} O (F.obj M) n) (n : ℕ) =>
    derivedClass F (z n) := Function.Bijective.piMap fun n => bijective_derivedClass F O M n
  refine (hR.of_comp_iff' _).1 ?_
  convert hD.comp (h.comp hR₀) using 1
  funext x n
  change gysinFamily J s (fun c => derivedClass F (Γ c)) ((singleFunctor C₀ 0).obj M) x n =
    derivedClass F (gradedComp Γ (gradedMap F (R₀ x)) n)
  let T : ℕ → ShiftedHom ((singleFunctor C 0).obj O)
      (J.obj ((singleFunctor C₀ 0).obj M)) (n : ℤ) := fun c =>
    (derivedClass F (Γ c)).comp ((x (n - c)).map J) (by omega)
  have hsum : ∑ c ∈ s, T c = ∑ c ∈ Finset.range (n + 1), T c := by
    refine Finset.sum_congr_of_eq_on_inter (fun c _ hc => ?_) (fun c _ hc => ?_) fun _ _ _ => rfl
    · change ShiftedHom.comp _ _ _ = 0
      rw [shiftedHom_eq_zero_of_neg (by simp at hc; omega) (x (n - c)), ShiftedHom.map_zero,
        ShiftedHom.comp_zero]
    · change (derivedClass F (Γ c)).comp _ _ = 0
      rw [hs c hc, derivedClass, Ext.zero_hom, zero_comp, ShiftedHom.zero_comp]
  refine Eq.trans hsum ?_
  rw [gradedComp_eq, derivedClass_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcn : c + (n - c) = n := by have := Finset.mem_range.1 hc; omega
  rw [compIn, dif_pos hcn]
  refine Eq.trans ?_ (derivedClass_gysinClass F (Γ c) hcn (R₀ x (n - c))).symm
  have hx : (R₀ x (n - c)).hom = x ((n - c : ℕ) : ℤ) :=
    (Ext.homEquiv (X := O₀) (Y := M) (n := n - c)).apply_symm_apply _
  rw [hx]
  have hcast : ∀ (l l' : ℤ) (_ : l = l') (h₁ : l + c = n) (h₂ : l' + c = n),
      (derivedClass F (Γ c)).comp ((x l).map J) h₁ =
        (derivedClass F (Γ c)).comp ((x l').map J) h₂ := by
    rintro l _ rfl _ _
    rfl
  exact hcast _ _ (by omega) _ _

end Module

end SatakeTheory

end
