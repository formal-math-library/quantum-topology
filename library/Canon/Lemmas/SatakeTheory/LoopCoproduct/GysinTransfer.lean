/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.SatakeTheory.LoopCoproduct.GradedGysin

/-!
# Classes on a closed subset from classes on its source

Let `J` be the direct image of a closed immersion of any codimensions and `Γ` a family of classes
whose Gysin maps are bijective. A class `y` on a closed subset of the target that lies in the image
gives classes `w l` on its source, one in each degree. When `y` annihilates the Gysin classes of a
class, every `w l` annihilates the class, and `y` restricts to zero on a smaller closed subset when
every `w l` does.

## Main results

* `SatakeTheory.exists_classes_of_gysinFamily`
* `SatakeTheory.Annihilates.isClassCup_gysin`: the condition on Gysin classes, for a family of them.
-/

noncomputable section

universe w

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory

section

variable {D : Type*} [Category* D] [HasShift D ℤ] {X Y Z W : D} {a b c : ℤ}

/-- Following a composite by a map follows its second class. -/
theorem comp_follow (x : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (h : b + a = c) (f : Z ⟶ W) :
    (x.comp g h ≫ f⟦c⟧' : ShiftedHom X W c) = x.comp (g ≫ f⟦b⟧' ) h := by
  rw [← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl, ← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl]
  exact ShiftedHom.comp_assoc _ _ _ _ _ (by omega)

/-- A map between two classes may go with either of them. -/
theorem follow_comp (x : ShiftedHom X Y a) (f : Y ⟶ Z) (g : ShiftedHom Z W b) (h : b + a = c) :
    ShiftedHom.comp (x ≫ f⟦a⟧' ) g h = x.comp (f ≫ g) h := by
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]

end

variable {D₀ D : Type*} [Category* D₀] [Category* D] [HasShift D₀ ℤ] [HasShift D ℤ]
  [Preadditive D₀] [Preadditive D] [∀ n : ℤ, (shiftFunctor D₀ n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] (J : D₀ ⥤ D) [J.CommShift ℤ] [J.Additive] {O : D} {O₀ : D₀}
  (s : Finset ℕ) (Γ : ∀ c : ℕ, ShiftedHom O (J.obj O₀) (c : ℤ))
  {K₀ K₀' L : D₀} {K K' : D} {t₀ : O₀ ⟶ K₀} {t₀' : O₀ ⟶ K₀'} {ρ₀ : K₀ ⟶ K₀'} (h₀ : t₀ ≫ ρ₀ = t₀')
  {t : O ⟶ K} {t' : O ⟶ K'} {ρ : K ⟶ K'} (h : t ≫ ρ = t')

omit [∀ n : ℤ, (shiftFunctor D₀ n).Additive] in
include h₀ h in
/-- **Classes on a closed subset in the image of a closed immersion** are given by classes on its
source, which annihilate the classes whose Gysin classes they annihilate. -/
theorem exists_classes_of_gysinFamily (hK₀ : Function.Surjective (gysinFamily J s Γ K₀))
    (hext : ∀ n : ℤ, Function.Surjective fun g : ShiftedHom K (J.obj K₀) n => t ≫ g)
    (huniq : ∀ n : ℤ, Function.Injective fun g : ShiftedHom K (J.obj K₀') n => t ≫ g)
    (hext' : ∀ n : ℤ, Function.Surjective fun g : ShiftedHom K' (J.obj K₀') n => t' ≫ g)
    (e : K' ≅ J.obj L) (hL : Function.Surjective (gysinFamily J s Γ L))
    (hL' : ∀ n : ℤ, Function.Surjective fun g : ShiftedHom K₀' L n => t₀' ≫ g)
    (huniq' : Function.Injective fun g : ShiftedHom K' (J.obj L) (0 : ℤ) => t' ≫ g) {a : ℤ}
    (y : ShiftedHom O K a) : ∃ w : ∀ l : ℤ, ShiftedHom O₀ K₀ l,
      (∀ (M : D₀) (i : ℤ) (z : ShiftedHom O₀ M i), Function.Injective (gysinFamily J s Γ M) →
        (∃ g : ShiftedHom K₀ M i, t₀ ≫ g = z) →
        (∀ n : ℤ, Function.Injective fun g : ShiftedHom K (J.obj M) n => t ≫ g) →
        (∀ c ∈ s, IsClassCup t y ((Γ c).comp (z.map J) (add_comm i c)) 0 rfl) →
          ∀ l, IsClassCup t₀ (w l) z 0 rfl) ∧
      ((∀ l, w l ≫ ρ₀⟦l⟧' = 0) → y ≫ ρ⟦a⟧' = 0) := by
  classical
  choose r hr using fun c : ℕ => hext c (Γ c ≫ (J.map t₀)⟦(c : ℤ)⟧' )
  let x : ∀ n : ℤ, ShiftedHom O (J.obj K₀) n := fun n =>
    ∑ c ∈ s, if hc : (c : ℤ) + a = n then y.comp (r c) hc else 0
  have hx : ∀ c ∈ s, x (c + a) = y.comp (r c) rfl := fun c hc => by
    refine (Finset.sum_eq_single_of_mem c hc fun b _ hb => dif_neg fun h => hb (by omega)).trans
      (dif_pos rfl)
  obtain ⟨w, hw⟩ := hK₀ x
  refine ⟨w, fun M i z hM ⟨g, hg⟩ hu hz l => ?_, fun hw₀ => ?_⟩
  · have h1 : followClass O₀ g w = 0 := hM <| by
      rw [gysinFamily_followClass, hw, map_zero]
      funext n
      refine (map_sum (AddMonoidHom.mk' (fun v : ShiftedHom O (J.obj K₀) (n - i) =>
        v.comp (g.map J) (show i + (n - i) = n by omega)) fun _ _ => ShiftedHom.add_comp _ _ _ _)
          _ _).trans (Finset.sum_eq_zero fun c hc => ?_)
      rw [AddMonoidHom.mk'_apply]
      split_ifs with hn
      · obtain ⟨g', hg', hy⟩ := hz c hc
        obtain rfl : (r c).comp (g.map J) (add_comm i c) = g' := hu _ <| by
          dsimp only at hr ⊢
          rw [hg', ← hg]
          refine Eq.trans ?_ (congrArg (fun v => ShiftedHom.comp v (g.map J) (add_comm i (c : ℤ)))
            (hr c)) |>.trans ?_
          · simp only [ShiftedHom.comp, Category.assoc]
          · simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc]
        have hy' : ∀ (m : ℤ) (hm : c + i + a = m),
            y.comp ((r c).comp (g.map J) (add_comm i (c : ℤ))) hm = 0 := by
          rintro _ rfl
          exact hy
        rw [ShiftedHom.comp_assoc _ _ _ hn (add_comm i (c : ℤ)) (by omega)]
        exact hy' _ _
      · rw [ShiftedHom.zero_comp]
    refine ⟨g, hg, ?_⟩
    exact (followClass_apply O₀ g w rfl).symm.trans (congrFun h1 _)
  · have h1 : followMap O₀ ρ₀ w = 0 := funext hw₀
    choose r' hr' using fun c : ℕ => hext' c (Γ c ≫ (J.map t₀')⟦(c : ℤ)⟧' )
    have hrr : ∀ c, ρ ≫ r' c = r c ≫ (J.map ρ₀)⟦(c : ℤ)⟧' := fun c => huniq c <| by
      dsimp only at hr hr' ⊢
      rw [← Category.assoc, h, hr', ← Category.assoc, hr, Category.assoc, ← Functor.map_comp,
        ← Functor.map_comp, h₀]
    have hyr : ∀ c ∈ s, ShiftedHom.comp (y ≫ ρ⟦a⟧' ) (r' c) rfl = 0 := fun c hc => by
      have h2 := congrFun ((gysinFamily_followMap J s Γ ρ₀ w).symm.trans
        ((congrArg _ h1).trans (map_zero _))) (c + a)
      rw [hw] at h2
      change x (c + a) ≫ _ = 0 at h2
      rw [hx c hc, comp_follow] at h2
      rw [follow_comp, hrr]
      exact h2
    let δ : ∀ n : ℤ, ShiftedHom O (J.obj L) n := fun n =>
      if hn : n = 0 then ShiftedHom.mk₀ n hn (t' ≫ e.hom) else 0
    obtain ⟨τ, hτ⟩ := hL δ
    choose g hg using fun l : ℤ => hL' l (τ l)
    have he : ShiftedHom.mk₀ (0 : ℤ) rfl e.hom =
        ∑ c ∈ s, (r' c).comp ((g (0 - c)).map J) (by omega) := huniq' <| by
      have h2 := congrFun hτ 0
      refine (Category.assoc _ _ _).symm.trans (h2.symm.trans ?_)
      dsimp only at hg hr' ⊢
      rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hg]
      refine Eq.trans ?_ ((congrArg (fun v => ShiftedHom.comp v ((g (0 - c)).map J)
        (show 0 - (c : ℤ) + c = 0 by omega)) (hr' c)).symm.trans ?_)
      · simp only [ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, Category.assoc]
      · simp only [ShiftedHom.comp, Category.assoc]
    refine (cancel_mono (e.hom⟦a⟧' )).1 ?_
    rw [zero_comp, ← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl, he]
    refine (map_sum (AddMonoidHom.mk' (fun v : ShiftedHom K' (J.obj L) (0 : ℤ) =>
      ShiftedHom.comp (y ≫ ρ⟦a⟧' ) v (zero_add a))
        fun _ _ => ShiftedHom.comp_add _ _ _ _) _ _).trans
        (Finset.sum_eq_zero fun c hc => ?_)
    rw [AddMonoidHom.mk'_apply, ← ShiftedHom.comp_assoc _ _ _ rfl _ (by omega), hyr c hc,
      ShiftedHom.zero_comp]

section Module

open CategoryTheory.Abelian DerivedCategory LanglandsSatake

variable {C₀ : Type*} [Category* C₀] [Abelian C₀] [HasExt.{w} C₀] [HasDerivedCategory C₀]
  {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C]
  {j : C₀ ⥤ C} [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j] {O : C}
  {O₀ M : C₀} {Γ : ∀ c : ℕ, Ext.{w} O (j.obj O₀) c} {K : DerivedCategory C} {a i : ℕ}
  {t : (singleFunctor C 0).obj O ⟶ K} {y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)}
  {z : Ext.{w} O₀ M i}

/-- A class that annihilates the Gysin classes of `z` along a family annihilates each of them. -/
theorem Annihilates.isClassCup_gysin
    (h : Annihilates t y (gradedComp Γ (gradedMap j (gradedSingle z)))) (c : ℕ) :
    IsClassCup t y ((derivedClass j (Γ c)).comp (z.hom.map j.mapDerivedCategory)
      (add_comm (i : ℤ) c)) 0 rfl := by
  have key : ∀ (l m : ℤ) (hl : (i : ℤ) + c = l) (hm : l + a = m),
      IsClassCup t y ((derivedClass j (Γ c)).comp (z.hom.map j.mapDerivedCategory) hl) 0 hm := by
    intro l m hl hm
    obtain rfl : l = ((c + i : ℕ) : ℤ) := by push_cast; omega
    obtain rfl : m = ((c + i + a : ℕ) : ℤ) := by push_cast at hm ⊢; omega
    have h₁ := h (c + i)
    rw [gradedMap_gradedSingle, gradedComp_gradedSingle] at h₁
    have h₂ := h₁.comp (ShiftedHom.mk₀ (0 : ℤ) rfl
      ((j.mapDerivedCategorySingleFunctor 0).inv.app M)) (zero_add _) (zero_add _)
    rw [ShiftedHom.comp_mk₀, ShiftedHom.zero_comp] at h₂
    rw [← derivedClass_gysinClass j (Γ c) rfl z]
    exact h₂
  exact key _ _ _ rfl

end Module

end SatakeTheory

end
