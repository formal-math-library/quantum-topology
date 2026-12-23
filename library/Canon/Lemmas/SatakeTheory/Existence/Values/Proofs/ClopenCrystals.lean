import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.StrataKernel
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PureCrystals

/-!
# Maps into crystals supported on an open and closed locus

Let a prestack in groupoids cover a locus of another one that is cut out together with its
complement.  Maps into a crystal supported on the locus are then the maps of the pullbacks to the
cover, since there are no maps between crystals on the locus and on its complement.

## Main results

* `SatakeTheory.bijective_mor₁_comp`, `SatakeTheory.bijective_comp_mor₁`: maps from and to the first
  morphism of a triangle.
* `SatakeTheory.Tori.AcyclicOver.subsingleton_hom_of_cutOut`: maps between complementary loci.
* `SatakeTheory.CoversLocus.bijective_hoPullback_map_of_clopen`: maps into crystals on the locus.
-/

universe u

open CategoryTheory Limits Pretriangulated Opposite DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsTheory LanglandsStatement
open LanglandsTheory.Kashiwara (CutOut deRhamSet zeroCrystals
  mem_zeroCrystals_of_forall_homologyVanishes)
open SatakeTheory.Tori (AcyclicOver)

noncomputable section

namespace SatakeTheory

section

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}
  (hT : T ∈ distTriang C) {M : C}

include hT

/-- Morphisms from the second vertex of a triangle are those from the first one when there are none
from the third one and its inverse shift. -/
theorem bijective_mor₁_comp (h₀ : Subsingleton (T.obj₃ ⟶ M))
    (h₁ : Subsingleton (T.obj₃⟦(-1 : ℤ)⟧ ⟶ M)) :
    Function.Bijective fun f : T.obj₂ ⟶ M => T.mor₁ ≫ f := by
  refine ⟨fun f g h => sub_eq_zero.1 ?_, fun f => ?_⟩
  · obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ T hT (f - g)
      ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 h))
    rw [hc, h₀.elim c 0, comp_zero]
  · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f (h₁.elim _ _)
    exact ⟨g, hg.symm⟩

/-- Morphisms to the second vertex of a triangle are those to the first one when there are none to
the third one and its inverse shift. -/
theorem bijective_comp_mor₁ (h₀ : Subsingleton (M ⟶ T.obj₃))
    (h₁ : Subsingleton (M ⟶ T.obj₃⟦(-1 : ℤ)⟧)) :
    Function.Bijective fun f : M ⟶ T.obj₁ => f ≫ T.mor₁ := by
  refine ⟨fun f g h => sub_eq_zero.1 ?_, fun f => ?_⟩
  · obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - g)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 h))
    exact hc.trans ((congrArg (· ≫ T.invRotate.mor₁) (h₁.elim c 0)).trans zero_comp)
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f (h₀.elim _ _)
    exact ⟨g, hg.symm⟩

end

variable {k : Type u} [Field k] [CharZero k]

section

variable {U : Prestack k} {W : ClassicalPrestack k} {t : U ⟶ W.deRham} {S O : Set W.obj}

/-- The inverse shift of a sheaf without homology over a set of points has none over it. -/
theorem Tori.AcyclicOver.negShift
    (hS : ∀ a b, SSet.Edge a b → a ∈ deRhamSet W S → b ∈ deRhamSet W S) {A : SheafHomotopy U}
    (hA : AcyclicOver t S A) : AcyclicOver t S (A⟦(-1 : ℤ)⟧ : SheafHomotopy U) := by
  have hS' := subprestack.preimage_closed hS t
  obtain ⟨i⟩ := (isExactFunctor_sheafHomotopyMap (subprestackMap U hS')).nonempty_negShiftIso A
  have h₀ : IsZero ((sheafHomotopyMap (subprestackMap U hS')).obj A) :=
    (isZero_restrict_iff hS' A).2 hA
  exact (isZero_restrict_iff hS' _).1
    (((shiftFunctor (SheafHomotopy _) (-1 : ℤ)).map_isZero h₀).of_iso i)

/-- There are no morphisms from a sheaf supported on a cut-out locus to one that vanishes there. -/
theorem Tori.AcyclicOver.subsingleton_hom_of_cutOut (h : CutOut W S O) {A B : qcohHo.obj (op U)}
    (hA : AcyclicOver t O A) (hB : AcyclicOver t S B) : Subsingleton (A ⟶ B) :=
  ⟨fun _ _ => (hA.bijective_map h B).1 ((hB.isZero_restrictTo h).eq_of_tgt _ _)⟩

end

/-- **Maps into a crystal supported on an open and closed locus** are the maps of the pullbacks to a
cover of the locus. -/
theorem CoversLocus.bijective_hoPullback_map_of_clopen {E P : ClassicalPrestack k}
    {D : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S O : Set P.obj} (hD : CoversLocus D S)
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (D.map : (a ⟶ b) → _))
    (hS : CutOut P S O) (hO : CutOut P O S) {M : HoCrystals P} (hM : M.as.as ∈ zeroCrystals P O)
    (J : HoCrystals P) : Function.Bijective ((hoPullback D).map : (J ⟶ M) → _) := by
  have hC := isStableCategory_qcoh P.deRham
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := fun m => additive_shiftFunctor_hoFunctor hC m
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨T, hT, rfl, h₁, h₃, -, -⟩ :=
    hS.exists_triangle (𝟙 P.deRham) (suspensionShiftIso hC) (fun _ => Iff.rfl) J
  have h₃' := Tori.AcyclicOver.negShift hS.deRhamSet_closed h₃
  have hz {L : Set P.obj} {F : HoCrystals P} (hF : F.as.as ∈ zeroCrystals P L) :
      AcyclicOver (𝟙 P.deRham) L F := fun y hy n => homologyVanishes_of_mem_zeroCrystals hF hy n
  have hν := hD.isIso_hoPullback_map hS hff (ν := T.mor₁) fun N hN =>
    bijective_comp_mor₁ hT ((hz hN).subsingleton_hom_of_cutOut hS h₃)
      ((hz hN).subsingleton_hom_of_cutOut hS h₃')
  have hb := bijective_mor₁_comp hT (AcyclicOver.subsingleton_hom_of_cutOut hO h₃ (hz hM))
    (AcyclicOver.subsingleton_hom_of_cutOut hO h₃' (hz hM))
  have hN : T.obj₁.as.as ∈ zeroCrystals P O :=
    mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n => h₁ y hy n
  have hc : ((hoPullback D).map ∘ fun f : T.obj₂ ⟶ M => T.mor₁ ≫ f) =
      (fun f => (hoPullback D).map T.mor₁ ≫ f) ∘ (hoPullback D).map :=
    funext fun f => (hoPullback D).map_comp T.mor₁ f
  refine (Function.Bijective.of_comp_iff' ((isIso_iff_coyoneda_map_bijective _).1 hν _) _).1 ?_
  exact hc ▸ (hD.bijective_hoPullback_map hff hS hN).comp hb

end SatakeTheory

end
