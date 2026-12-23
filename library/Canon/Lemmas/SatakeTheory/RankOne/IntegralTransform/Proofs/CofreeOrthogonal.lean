import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Proofs.FreeResolution
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RestrictionFamilyExchange

/-!
# Maps between objects over shifts of an object without negative self-extensions

Let `f'` be comonadic between stable infinity-categories, its comonad split by the shift by minus
one, and let `x` have no non-zero maps to its negative shifts.  An object `b` over a shift of `x`
is a limit of cofree objects on objects receiving no maps from the higher shifts of `x`, so an
object over such a higher shift has only the zero map to `b`.

See more: Lurie, *Higher algebra*, Proposition 4.7.3.14 and Lemma 1.2.1.5.

## Main results

* `InfinityCat.subsingleton_hom_op`: orthogonality read in the opposite.
* `InfinityCat.IsSuspension.of_op`: suspensions of the opposite are loops.
* `InfinityCat.TwoCells.subsingleton_hom_of_comonadic`: no maps downwards.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityFoundations
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open SatakeTheory.RankOne _root_.InfinityCat

variable {C : SSet.{u}}

/-- Objects with at most one map have at most one in the opposite. -/
theorem subsingleton_hom_op [Quasicategory C] [Quasicategory C.op] {x y : C _⦋0⦌}
    (h : Subsingleton (hoObj x ⟶ hoObj y)) :
    Subsingleton (hoObj (opObjEquiv.symm y : C.op _⦋0⦌) ⟶ hoObj (opObjEquiv.symm x)) := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨e₁, rfl⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨e₂, rfl⟩ := TwoCells.exists_homMk_eq q
  obtain ⟨a, rfl⟩ := exists_opEdge_eq e₁
  obtain ⟨b, rfl⟩ := exists_opEdge_eq e₂
  exact (homMk_opEdge_eq_iff a b).2 (h.elim _ _)

/-- Objects with at most one map in the opposite have at most one. -/
theorem subsingleton_hom_of_op [Quasicategory C] [Quasicategory C.op] {x y : C _⦋0⦌}
    (h : Subsingleton (hoObj (opObjEquiv.symm y : C.op _⦋0⦌) ⟶ hoObj (opObjEquiv.symm x))) :
    Subsingleton (hoObj x ⟶ hoObj y) := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq q
  exact (homMk_opEdge_eq_iff a b).1 (h.elim _ _)

/-- **Suspensions in the opposite of a stable infinity-category are loops.** -/
theorem IsSuspension.of_op (hC : IsStableCategory C) {w y : C.op _⦋0⦌}
    (h : InfinityCat.IsSuspension C.op w y) :
    InfinityCat.IsSuspension C (opObjEquiv y) (opObjEquiv w) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred] at hF
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := hF
  have := hC.quasicategory
  obtain ⟨z, hz⟩ : ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, opSquare z = homOfVertex F :=
    ⟨opSquare (homOfVertex F) ≫ opFunctorCompOpFunctorIso.hom.app C, by
      ext d ⟨s, t⟩
      refine congrArg ((homOfVertex F).app d) (Prod.ext ?_ ?_) <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))⟩
  have hv : ∀ i j : Fin 2, opObjEquiv ((homOfVertex F).app _ (unitSquareVertex i j)) =
      z.app _ (unitSquareVertex j.rev i.rev) := fun i j => by
    rw [← hz, opSquare_app_vertex, Equiv.apply_symm_apply]
  replace h₀₁ : IsZeroVertex C.op ((homOfVertex F).app _ (unitSquareVertex 0 1)) := h₀₁
  replace h₁₀ : IsZeroVertex C.op ((homOfVertex F).app _ (unitSquareVertex 1 0)) := h₁₀
  rw [← hz] at h₀₁ hpo h₁₀
  have h₀ := isZeroVertex_opSquare.1 h₀₁
  have h₁ : IsZeroVertex C (z.app _ (unitSquareVertex 1 0)) := by
    rw [opSquare_app_vertex] at h₁₀
    exact (isZeroVertex_op_iff _).1 h₁₀
  have hsq := isSuspension_of_square z h₀ h₁
    ((hC.pullback_iff_pushout _ _ h₀).1 ((isPullbackSquare_iff_opSquare z).2 hpo))
  exact (hv 1 1).symm ▸ (hv 0 0).symm ▸ hsq

namespace TwoCells

open _root_.InfinityCat.TwoCells

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

/-- **No maps downwards.**  Over a comonadic functor between stable infinity-categories whose
comonad is split by the shift by minus one, objects over a shift of an object without negative
self-extensions have only zero maps to objects over lower shifts. -/
theorem subsingleton_hom_of_comonadic {C E : SSet.QCat.{u}} {f' : E ⟶ C} {g' : C ⟶ E}
    (adj₂ : Bicategory.Adjunction f' g') (hcons : IsConservative f'.hom)
    (htot : ∀ V : CosimplicialObjectIn E.obj, IsFSplit f'.hom V →
      HasPreservedTotalization f'.hom V)
    (hE : IsStableCategory E.obj)
    [Preadditive ((truncation 2).obj C.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive]
    (hsusp : ∀ n w, InfinityCat.IsSuspension E.obj n w →
      Nonempty (((HoCat.functor f').obj (Truncated.HomotopyCategory.mk n))⟦(1 : ℤ)⟧ ≅
        (HoCat.functor f').obj (Truncated.HomotopyCategory.mk w)))
    {M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory}
    (hM' : ∀ y, Nonempty (M'.obj y ≅ y⟦(-1 : ℤ)⟧))
    {ι' : M' ⟶ toHo.obj (g' ≫ f')} (w' : ∀ y, ι'.app y ≫ (toHo.map adj₂.counit).app y = 0)
    (hs' : ∀ y, Nonempty (ShortComplex.mk _ _ (w' y)).Splitting)
    (x : ((truncation 2).obj C.obj).HomotopyCategory)
    (hx : ∀ j : ℤ, j < 0 → ∀ θ : x ⟶ x⟦j⟧, θ = 0)
    (a b : ((truncation 2).obj E.obj).HomotopyCategory) {i i' : ℤ} (hii : i' < i)
    (ha : Nonempty ((HoCat.functor f').obj a ≅ x⟦i⟧))
    (hb : Nonempty ((HoCat.functor f').obj b ≅ x⟦i'⟧)) : Subsingleton (a ⟶ b) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory E.obj := E.property
  have : Quasicategory E.obj.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  let F := HoCat.functor f'
  let ho := homotopyAdjunction adj₂
  have add : ∀ (Z : ((truncation 2).obj C.obj).HomotopyCategory) (p q r : ℤ), p + q = r →
      Nonempty (Z⟦p⟧⟦q⟧ ≅ Z⟦r⟧) := fun Z p q r h =>
    ⟨((shiftFunctorAdd' _ p q r h).app Z).symm⟩
  -- the objects receiving nothing from the higher shifts
  let Y : Set (C.obj _⦋0⦌) := {y | ∀ j : ℤ, i ≤ j →
    Subsingleton (x⟦j⟧ ⟶ Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) y)}
  have hY : ∀ {p q : C.obj _⦋0⦌} (e : Edge p q), C.obj.IsInvertibleEdge e.edge →
      (p ∈ Y ↔ q ∈ Y) := by
    intro p q e he
    have := (SSet.isInvertibleEdge_iff_isIso_homMk e).1 he
    let c := asIso (Truncated.HomotopyCategory.homMk e.toTruncated)
    exact forall₂_congr fun j _ => ⟨fun h => c.homToEquiv.subsingleton_congr.1 h,
      fun h => c.homToEquiv.subsingleton_congr.2 h⟩
  have hbY : f'.hom.app _ b ∈ Y := by
    intro j hj
    obtain ⟨eb⟩ := hb
    obtain ⟨c⟩ := add x i' (-j) (i' - j) (by omega)
    obtain ⟨c₀⟩ := add x j (-j) 0 (by omega)
    refine ⟨fun p q => (cancel_mono eb.hom).1 ((shiftFunctor _ (-j)).map_injective
      ((cancel_mono c.hom).1 ((cancel_epi (c₀ ≪≫ (shiftFunctorZero _ ℤ).app x).inv).1 ?_)))⟩
    exact (hx (i' - j) (by omega) _).trans (hx (i' - j) (by omega) _).symm
  have hT : ∀ z ∈ Y, (g'.hom ≫ f'.hom).app _ z ∈ Y := by
    intro z hz j hj
    obtain ⟨S⟩ := hs' (Truncated.HomotopyCategory.mk z)
    obtain ⟨e⟩ := hM' (Truncated.HomotopyCategory.mk z)
    obtain ⟨c⟩ := add (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) z) (-1) 1 0
      (by omega)
    obtain ⟨c'⟩ := add x j 1 (j + 1) rfl
    have h₁ : Subsingleton (x⟦j⟧ ⟶ M'.obj (Truncated.HomotopyCategory.mk z)) :=
      ⟨fun p q => (cancel_mono e.hom).1
      ((shiftFunctor _ (1 : ℤ)).map_injective ((cancel_epi c'.inv).1
        ((cancel_mono (c ≪≫ (shiftFunctorZero _ ℤ).app _).hom).1
          ((hz (j + 1) (by omega)).elim _ _))))⟩
    refine ⟨fun p q => ?_⟩
    have hid : S.r ≫ ι'.app (Truncated.HomotopyCategory.mk z) + (toHo.map adj₂.counit).app
      (Truncated.HomotopyCategory.mk z) ≫ S.s =
        𝟙 ((toHo.obj (g' ≫ f')).obj (Truncated.HomotopyCategory.mk z)) := S.id
    have key : ∀ r : x⟦j⟧ ⟶ (toHo.obj (g' ≫ f')).obj (Truncated.HomotopyCategory.mk z),
        r = (r ≫ S.r) ≫ ι'.app (Truncated.HomotopyCategory.mk z) + (r ≫
          (toHo.map adj₂.counit).app (Truncated.HomotopyCategory.mk z)) ≫ S.s := fun r => by
      simp only [Category.assoc, ← Preadditive.comp_add, hid, Category.comp_id]
    refine (key p).trans (Eq.trans ?_ (key q).symm)
    exact congrArg₂ (fun s t => s ≫ ι'.app (Truncated.HomotopyCategory.mk z) + t ≫ S.s)
      (h₁.elim _ _) ((hz j hj).elim _ _)
  -- the resolution of the target
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory f' g').2 ⟨adj₂⟩
  obtain ⟨K, c, hc, -, hterm⟩ := adj.exists_limit_of_cofree hcons htot b
  -- the objects over the higher shifts
  let N : Set (E.obj.op _⦋0⦌) := {n | ∃ j : ℤ, i ≤ j ∧
    Nonempty (F.obj (Truncated.HomotopyCategory.mk (opObjEquiv n)) ≅ x⟦j⟧)}
  have hN : ∀ n ∈ N, ∀ w, InfinityCat.IsSuspension E.obj.op w n → w ∈ N := by
    rintro n ⟨j, hj, ⟨e⟩⟩ w hw
    obtain ⟨s⟩ := hsusp _ _ (hw.of_op hE)
    obtain ⟨c⟩ := add x j 1 (j + 1) rfl
    exact ⟨j + 1, by omega, ⟨s.symm ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e ≪≫ c⟩⟩
  refine subsingleton_hom_of_op (subsingleton_hom_of_isColimitCocone (isStableCategory_op hE) hN
    (fun y => exists_isSuspension_to (isStableCategory_op hE) y) hc (fun v n hn => ?_)
    (y := opObjEquiv.symm a) ⟨i, le_rfl, ha⟩)
  obtain ⟨z, hz, hmem⟩ := hterm v
  obtain ⟨n, rfl⟩ := opObjEquiv.symm.surjective n
  obtain ⟨j, hj, ⟨e⟩⟩ := hn
  rw [← opObjEquiv.symm_apply_apply ((ι₀ ≫ c).app _ v), hz]
  refine subsingleton_hom_op ((ho.homEquiv (Truncated.HomotopyCategory.mk n)
    (Truncated.HomotopyCategory.mk z)).subsingleton_congr.1 ?_)
  obtain ⟨S⟩ := hs' (Truncated.HomotopyCategory.mk z)
  have hd : S.s ≫ (toHo.map adj₂.counit).app (Truncated.HomotopyCategory.mk z) = 𝟙 _ := S.s_g
  refine ⟨fun p q => (cancel_epi e.inv).1 ?_⟩
  have h := (hmem Y hY hT hbY j hj).elim ((e.inv ≫ p) ≫ S.s) ((e.inv ≫ q) ≫ S.s)
  replace h := congrArg (· ≫ (toHo.map adj₂.counit).app (Truncated.HomotopyCategory.mk z)) h
  have key : ∀ r : x⟦j⟧ ⟶ Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) z,
      (r ≫ S.s) ≫ (toHo.map adj₂.counit).app (Truncated.HomotopyCategory.mk z) = r := fun r =>
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hd).trans (Category.comp_id r))
  exact (key (e.inv ≫ p)).symm.trans (h.trans (key (e.inv ≫ q)))

end TwoCells

end SatakeTheory.RankOne.InfinityCat

end
