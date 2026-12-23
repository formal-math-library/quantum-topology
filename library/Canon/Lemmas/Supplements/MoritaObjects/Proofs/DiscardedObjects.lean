import Canon.HigherCat.EnMonoidal
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Rows
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.Supplements.MoritaObjects.LastDirectionSlices
import Canon.TangleGeneral.Free.Proofs.Completion.Contractible

/-!
# Discarding the objects in the last direction

A 3-uple simplicial space with one object and one 1-morphism is the double delooping of a braided
category.  Its objects in the last direction are those of the category.  When only the degenerate
ones are kept, the category becomes the full subcategory on its unit, and its delooping becomes a
monoid in each of the three directions: the endomorphisms of the unit.

## Main definition

* `Supplements.discardObjects`

## Main results

* `Supplements.isIteratedMonoid_discardObjects`
* `Supplements.isFullyFaithful_discardObjectsι`
* `Supplements.surjective_mapπ₀_discardObjectsι`
* `Supplements.isWeakEquivalence_discardObjects_map_of_isFullyFaithful`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion CartesianMonoidalCategory

namespace Supplements

variable {Y : NUpleSimplicialSpace.{u} 3}

/-- The 3-uple simplicial space without its objects in the last direction. -/
noncomputable def discardObjects : NUpleSimplicialSpace.{u} 3 ⥤ NUpleSimplicialSpace.{u} 3 :=
  splitThird ⋙ restrictObjects 2 ⋙ joinThird

/-- The projection to the given space. -/
noncomputable def discardObjectsι : discardObjects.{u} ⟶ 𝟭 _ :=
  Functor.whiskerLeft splitThird (Functor.whiskerRight (restrictObjectsι 2) joinThird) ≫
    splitJoinThird.hom

section

variable (kY : ∀ k, SSet.KanComplex (Y.obj k))

include kY

theorem kanComplex_discardObjects_obj (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((discardObjects.obj Y).obj k) :=
  kanComplex_restrictObjects_obj_obj (splitThird.obj Y) (fun _ _ => kY _) _ _

theorem isNUpleSegal_discardObjects (hY : IsNUpleSegal Y) : IsNUpleSegal (discardObjects.obj Y) :=
  isNUpleSegal_joinThird
    (fun κ => isSegalSpace_restrictObjects_comp_evaluation _ κ (kY _)
      (isSegalSpace_splitThird_comp hY κ))
    fun a i κ => isSegalSpace_slice_restrictObjects_obj _ (op a) i κ (kY _)
      (isSegalSpace_slice_splitThird_obj hY a i κ) (isSegalSpace_slice_splitThird_obj hY ⦋0⦌ i κ)

/-- The objects are discarded up to equivalence where the degeneracy map is one. -/
theorem isWeakEquivalence_discardObjectsι_app_app (k : Fin 3 → SimplexCategory)
    (h : IsWeakEquivalence (((splitThird.obj Y).obj (op ⦋0⦌)).map
      (toZero ((initFunctor 2).obj k)).op)) :
    IsWeakEquivalence ((discardObjectsι.app Y).app (op k)) :=
  (isWeakEquivalence_restrictObjectsι_app_app_app (splitThird.obj Y) (fun _ _ => kY _) (op (k 2))
    (op ((initFunctor 2).obj k)) h).comp (isWeakEquivalence_of_isIso
      ((splitJoinThird.hom.app Y).app (op k)))

end

/-- A map of weakly contractible spaces is a weak equivalence. -/
theorem isWeakEquivalence_of_toUnit {A B : SSet.{u}} (f : A ⟶ B) (hA : IsWeakEquivalence (toUnit A))
    (hB : IsWeakEquivalence (toUnit B)) : IsWeakEquivalence f :=
  hB.of_comp_right ((toUnit_unique (toUnit A) (f ≫ toUnit B)).subst hA)

/-- The restriction of the objects of a simplicial object with a weakly contractible first space of
objects has weakly contractible spaces of objects. -/
theorem isWeakEquivalence_toUnit_restrictObjects {n : ℕ}
    {S : SimplicialObject (NUpleSimplicialSpace.{u} n)}
    (kS : ∀ a κ, SSet.KanComplex ((S.obj a).obj κ))
    (h₀ : IsWeakEquivalence (toUnit ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))))
    (κ : Fin n → SimplexCategory) :
    IsWeakEquivalence (toUnit ((((restrictObjects n).obj S).obj (op ⦋0⦌)).obj (op κ))) := by
  refine (isWeakEquivalence_toUnit_iff (isEssentiallyConstant_restrictObjects_obj_zero S κ)).1
    ((isWeakEquivalence_toUnit_iff (isWeakEquivalence_restrictObjectsι_app_app_app S kS (op ⦋0⦌)
      (op (zeroIndex n)) ?_)).2 h₀)
  rw [toZero_zeroIndex]
  exact isWeakEquivalence_of_isIso _

/-- A map of simplicial objects with Segal spaces as rows and weakly contractible first spaces of
objects that is fully faithful in every row becomes a levelwise weak equivalence when the objects
are restricted. -/
theorem isWeakEquivalence_restrictObjects_map_of_isFullyFaithful {n : ℕ}
    {V S : SimplicialObject (NUpleSimplicialSpace.{u} n)} {σ : V ⟶ S}
    (hV : ∀ κ : Fin n → SimplexCategory, IsSegalSpace (V ⋙ (evaluation _ _).obj (op κ)))
    (hS : ∀ κ : Fin n → SimplexCategory, IsSegalSpace (S ⋙ (evaluation _ _).obj (op κ)))
    (hV₀ : IsWeakEquivalence (toUnit ((V.obj (op ⦋0⦌)).obj (op (zeroIndex n)))))
    (hS₀ : IsWeakEquivalence (toUnit ((S.obj (op ⦋0⦌)).obj (op (zeroIndex n)))))
    (h : ∀ κ, IsFullyFaithful (Functor.whiskerRight σ ((evaluation _ _).obj κ)))
    (a : SimplexCategory) (κ : Fin n → SimplexCategory) :
    IsWeakEquivalence ((((restrictObjects n).map σ).app (op a)).app (op κ)) := by
  have k : ∀ {W : SimplicialObject (NUpleSimplicialSpace.{u} n)},
      (∀ κ : Fin n → SimplexCategory, IsSegalSpace (W ⋙ (evaluation _ _).obj (op κ))) →
        ∀ a κ, SSet.KanComplex ((W.obj a).obj κ) := fun hW a κ => by
    induction a using Opposite.rec with
    | _ a =>
      induction a using SimplexCategory.rec with
      | _ m => exact (hW κ.unop).1 m
  have h₀ : IsWeakEquivalence ((((restrictObjects n).map σ).app (op ⦋0⦌)).app (op κ)) :=
    isWeakEquivalence_of_toUnit _ (isWeakEquivalence_toUnit_restrictObjects (k hV) hV₀ κ)
      (isWeakEquivalence_toUnit_restrictObjects (k hS) hS₀ κ)
  induction a using SimplexCategory.rec with
  | _ m =>
    exact isWeakEquivalence_app_of_isSegalSpace
      (isSegalSpace_restrictObjects_comp_evaluation V κ (k hV _ _) (hV κ))
      (isSegalSpace_restrictObjects_comp_evaluation S κ (k hS _ _) (hS κ))
      (Functor.whiskerRight ((restrictObjects n).map σ) ((evaluation _ _).obj (op κ))) h₀
      ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
        (isWeakEquivalence_tensorHom h₀ h₀)).1
          (isFullyFaithful_restrictObjects_map (k hV) (k hS) (h (op κ)))).2 m

/-- Levels with a `0` are contractible. -/
theorem isWeakEquivalence_toUnit_discardObjects (hY : IsKMonoidal 2 0 Y) {i : Fin 3}
    {k : Fin 3 → SimplexCategory} (hk : k i = ⦋0⦌) :
    IsWeakEquivalence (toUnit ((discardObjects.obj Y).obj (op k))) := by
  have kY : ∀ k, SSet.KanComplex (Y.obj k) := fun k => hY.1.2.1 k.unop
  have hc : ∀ {k : Fin 3 → SimplexCategory} (i : Fin 3), (i : ℕ) < 2 → k i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (Y.obj (op k))) := fun {k} i hi hk =>
    TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero hY.1.1 hY.2 (by omega) k hi hk
  have h₀ : IsWeakEquivalence (toUnit (((splitThird.obj Y).obj (op ⦋0⦌)).obj (op (zeroIndex 2)))) :=
    hc (k := appendEntry.obj (⦋0⦌, zeroIndex 2)) 0 (by simp) rfl
  induction i using Fin.lastCases with
  | last =>
    suffices h : ∀ a, a = ⦋0⦌ → IsWeakEquivalence (toUnit ((((restrictObjects 2).obj
        (splitThird.obj Y)).obj (op a)).obj (op ((initFunctor 2).obj k)))) from h _ hk
    rintro _ rfl
    exact isWeakEquivalence_toUnit_restrictObjects (fun _ _ => kY _) h₀ _
  | cast i =>
    have hi : appendEntry.obj (⦋0⦌, (initFunctor 2).obj k) i.castSucc = ⦋0⦌ := by
      have : (initFunctor 2).obj (appendEntry.obj (⦋0⦌, (initFunctor 2).obj k)) i = ⦋0⦌ := by
        rw [initFunctor_obj_appendEntry]
        exact hk
      exact this
    exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_discardObjectsι_app_app kY k
      (isWeakEquivalence_of_toUnit _ h₀ (hc i.castSucc i.isLt hi)))).2 (hc i.castSucc i.isLt hk)

/-- A 3-uple simplicial space with one object and one 1-morphism becomes a monoid in each of its
three directions when the objects of the last one are discarded. -/
theorem isIteratedMonoid_discardObjects (hY : IsKMonoidal 2 0 Y) :
    IsIteratedMonoid 3 (k := 0) (discardObjects.obj Y) := by
  have kY : ∀ k, SSet.KanComplex (Y.obj k) := fun k => hY.1.2.1 k.unop
  exact ⟨fun a => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩,
    fun _ => kanComplex_discardObjects_obj kY _, fun i => i.elim0⟩,
    fun i x hx => isWeakEquivalence_toUnit_discardObjects hY hx,
    fun i x => isNUpleSegal_discardObjects kY hY.1.1.1 _ x⟩

/-- The levels of a Segal space are connected when the level `0` is weakly contractible and the
level `1` is connected. -/
theorem subsingleton_π₀_of_isSegalSpace {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    (h₀ : IsWeakEquivalence (toUnit (Z _⦋0⦌))) (h₁ : Subsingleton (SSet.π₀ (Z _⦋1⦌))) :
    ∀ m : ℕ, Subsingleton (SSet.π₀ (Z _⦋m⦌))
  | 0 => ⟨fun a b => h₀.bijective_mapπ₀.1 (by
      obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
      rfl)⟩
  | m + 1 => by
    have := subsingleton_π₀_of_isSegalSpace hZ h₀ h₁ m
    have := hZ.1 m
    have := hZ.1 1
    have := hZ.1 0
    have h := (hZ.2 m 1).isWeakEquivalence_lift.comp
      (isWeakEquivalence_lift_hoPullback_fst_snd h₀ _ _)
    refine ⟨fun a b => h.bijective_mapπ₀.1 ?_⟩
    generalize SSet.mapπ₀ _ a = a
    generalize SSet.mapπ₀ _ b = b
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    exact π₀_mk_prod_eq (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- In the double delooping of a braided category whose space of objects is connected, the spaces of
grids of objects are connected too. -/
theorem subsingleton_π₀_splitThird (h : Subsingleton (SSet.π₀ (Y.obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))))
    (hY : IsKMonoidal 2 0 Y) (κ : Fin 2 → SimplexCategory) :
    Subsingleton (SSet.π₀ (((splitThird.obj Y).obj (op ⦋0⦌)).obj (op κ))) := by
  have hc : ∀ {κ : Fin 2 → SimplexCategory} (i : Fin 2), κ i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (((splitThird.obj Y).obj (op ⦋0⦌)).obj (op κ))) := fun {κ} i hi =>
    TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero hY.1.1 hY.2 (by omega) _
      (i := i.castSucc) i.isLt ((congrFun (initFunctor_obj_appendEntry ⦋0⦌ κ) i).trans hi)
  have h₁ : ∀ m : ℕ, Subsingleton (SSet.π₀ (((splitThird.obj Y).obj (op ⦋0⦌)).obj
      (op ((sliceFunctor 0 fun _ => ⦋1⦌).obj ⦋m⦌)))) := by
    refine subsingleton_π₀_of_isSegalSpace
      (isSegalSpace_slice_splitThird_obj hY.1.1.1 ⦋0⦌ 0 fun _ => ⦋1⦌) (hc 0 rfl) ?_
    have e : appendEntry.obj (⦋0⦌, (sliceFunctor (0 : Fin 2) fun _ => ⦋1⦌).obj ⦋1⦌) =
        ![⦋1⦌, ⦋1⦌, ⦋0⦌] := funext fun j => match j with | 0 => rfl | 1 => rfl | 2 => rfl
    exact (congrArg (fun k => Subsingleton (SSet.π₀ (Y.obj (op k)))) e).mpr h
  have h₂ : ∀ m : ℕ, Subsingleton (SSet.π₀ (((splitThird.obj Y).obj (op ⦋0⦌)).obj
      (op ((sliceFunctor 1 κ).obj ⦋m⦌)))) := by
    refine subsingleton_π₀_of_isSegalSpace
      (isSegalSpace_slice_splitThird_obj hY.1.1.1 ⦋0⦌ 1 κ) (hc 1 rfl) ?_
    have e : (sliceFunctor (1 : Fin 2) κ).obj ⦋1⦌ = (sliceFunctor 0 fun _ => ⦋1⦌).obj (κ 0) :=
      funext fun j => match j with | 0 => rfl | 1 => rfl
    exact (congrArg (fun κ => Subsingleton (SSet.π₀ (((splitThird.obj Y).obj (op ⦋0⦌)).obj
      (op κ)))) e).mpr (h₁ (κ 0).len)
  have e : (sliceFunctor (1 : Fin 2) κ).obj (κ 1) = κ :=
    funext fun j => match j with | 0 => rfl | 1 => rfl
  exact (congrArg (fun κ => Subsingleton (SSet.π₀ (((splitThird.obj Y).obj (op ⦋0⦌)).obj
    (op κ)))) e).mp (h₂ (κ 1).len)

/-- Then the objects that are kept meet every path component of the given ones. -/
theorem surjective_mapπ₀_discardObjectsι
    (h : Subsingleton (SSet.π₀ (Y.obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])))) (hY : IsKMonoidal 2 0 Y)
    (κ : Fin 2 → SimplexCategory) : Function.Surjective (SSet.mapπ₀
      (((splitThird.map (discardObjectsι.app Y)).app (op ⦋0⦌)).app (op κ))) := by
  obtain ⟨c, -⟩ := (isWeakEquivalence_toUnit_discardObjects hY (i := Fin.last 2)
    (k := appendEntry.obj (⦋0⦌, κ)) rfl).bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  exact fun d => ⟨c, (subsingleton_π₀_splitThird h hY κ).elim _ _⟩

/-- Fully faithful rows stay such along isomorphisms. -/
theorem isFullyFaithful_whiskerRight_comp {n : ℕ}
    {V V' S' S : SimplicialObject (NUpleSimplicialSpace.{u} n)} (a : V ≅ V') {b : V' ⟶ S'}
    (c : S' ≅ S) {κ : (Fin n → SimplexCategory)ᵒᵖ}
    (h : IsFullyFaithful (Functor.whiskerRight b ((evaluation _ _).obj κ))) :
    IsFullyFaithful (Functor.whiskerRight (a.hom ≫ b ≫ c.hom) ((evaluation _ _).obj κ)) := by
  have hi : ∀ {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') [IsIso φ], IsFullyFaithful φ :=
    fun φ _ => isFullyFaithful_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_of_isIso _)
  rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp]
  exact ((hi _).comp_iff.2 h).comp_iff.2 (hi _)

/-- The projection is fully faithful in the last direction. -/
theorem isFullyFaithful_discardObjectsι (kY : ∀ k, SSet.KanComplex (Y.obj k))
    (κ : (Fin 2 → SimplexCategory)ᵒᵖ) : IsFullyFaithful
      (Functor.whiskerRight (splitThird.map (discardObjectsι.app Y)) ((evaluation _ _).obj κ)) := by
  have e : splitThird.map (discardObjectsι.app Y) =
      (joinSplitThird.app ((restrictObjects 2).obj (splitThird.obj Y))).hom ≫
        (restrictObjectsι 2).app (splitThird.obj Y) ≫
          ((joinSplitThird.app (splitThird.obj Y)).symm ≪≫
            splitThird.mapIso (splitJoinThird.app Y)).hom :=
    (splitThird.map_comp _ _).trans ((congrArg (· ≫ splitThird.map (splitJoinThird.hom.app Y))
      (NatIso.naturality_2 joinSplitThird ((restrictObjectsι 2).app (splitThird.obj Y))).symm).trans
        ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))))
  exact (congrArg (fun f => IsFullyFaithful (Functor.whiskerRight f _)) e).mpr
    (isFullyFaithful_whiskerRight_comp _ _ (isFullyFaithful_restrictObjectsι _ (fun _ _ => kY _) κ))

/-- Levelwise weak equivalences stay such. -/
theorem isWeakEquivalence_discardObjects_map {Z : NUpleSimplicialSpace.{u} 3} (f : Y ⟶ Z)
    (kY : ∀ k, SSet.KanComplex (Y.obj k)) (kZ : ∀ k, SSet.KanComplex (Z.obj k))
    (hf : ∀ k, IsWeakEquivalence (f.app k)) (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((discardObjects.map f).app k) :=
  isWeakEquivalence_restrictObjects_map_app_app (splitThird.map f) (fun _ _ => kY _)
    (fun _ _ => kZ _) (fun _ _ => hf _) _ _

/-- The objects of an iterated monoid are discarded already, up to equivalence. -/
theorem isWeakEquivalence_discardObjectsι_app (hY : IsIteratedMonoid 3 (k := 0) Y)
    (k : (Fin 3 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((discardObjectsι.app Y).app k) :=
  isWeakEquivalence_discardObjectsι_app_app (fun _ => IsNUpleSegal.kanComplex_obj hY.2.2 0 _) _
    (isWeakEquivalence_of_toUnit _ (hY.2.1 (Fin.last 2) _ rfl) (hY.2.1 (Fin.last 2) _ rfl))

/-- A map that is fully faithful in the last direction becomes a levelwise weak equivalence when the
objects are discarded. -/
theorem isWeakEquivalence_discardObjects_map_of_isFullyFaithful {Z : NUpleSimplicialSpace.{u} 3}
    {f : Y ⟶ Z} (hY : IsNUpleSegal Y) (hZ : IsNUpleSegal Z)
    (hY₀ : IsWeakEquivalence (toUnit (Y.obj (op (zeroIndex 3)))))
    (hZ₀ : IsWeakEquivalence (toUnit (Z.obj (op (zeroIndex 3)))))
    (hf : ∀ κ, IsFullyFaithful (Functor.whiskerRight (splitThird.map f) ((evaluation _ _).obj κ)))
    (k : (Fin 3 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((discardObjects.map f).app k) := by
  have e : zeroIndex 3 = appendEntry.obj (⦋0⦌, zeroIndex 2) :=
    funext fun j => match j with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [e] at hY₀ hZ₀
  exact isWeakEquivalence_restrictObjects_map_of_isFullyFaithful
    (isSegalSpace_splitThird_comp hY) (isSegalSpace_splitThird_comp hZ) hY₀ hZ₀ hf _ _

end Supplements
