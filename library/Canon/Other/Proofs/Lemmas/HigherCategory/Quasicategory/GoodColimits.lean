import Canon.Other.Proofs.HigherCategory.Quasicategory.Good
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ContractibleIndex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SegalColimits

/-!
# Sifted colimits in a good symmetric monoidal quasicategory

In a good symmetric monoidal quasicategory every map of the diagram of quasicategories preserves
the colimits of small sifted diagrams: projections always do, tensor products by goodness, and
over a weakly contractible index every diagram in the value at `⟨0⟩` is constant up to
equivalence.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.IsGood.preservesColimitOf_map`
* `Canon.SymmetricMonoidalQuasicategory.IsGood.isColimitCocone_map`
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

universe u

namespace SSet

/-- Lifting a simplicial set to a higher universe in two steps is lifting it in one. -/
def uliftUliftIso (K : SSet.{0}) :
    uliftFunctor.{u + 1, 0}.obj K ≅ uliftFunctor.{u + 1, u}.obj (uliftFunctor.{u, 0}.obj K) :=
  NatIso.ofComponents fun _ ↦
    { hom := ↾fun x ↦ ⟨⟨x.down⟩⟩
      inv := ↾fun x ↦ ⟨x.down.down⟩ }

end SSet

namespace Canon.SymmetricMonoidalQuasicategory.IsGood

open SSet

variable {C : SymmetricMonoidalQuasicategory.{u + 1}}

/-- The tensor product preserves the colimits of a small sifted diagram. -/
theorem preservesColimitOf_tensor (hC : C.IsGood) {K : SSet.{u}} (hK : IsSifted_o K)
    (d : uliftFunctor.{u + 1}.obj K ⟶ C.diagram.obj (SegalGamma.mk 2)) :
    PreservesColimitOf C.tensor d := fun k z hk hc ↦ by
  obtain ⟨H, hH, hc'⟩ := hc.exists_homotopy
  subst hk
  rw [← hH]
  exact (isColimitCylinder_comp_iff H C.tensor).2 (hC.preservesColimit K hK _ _ hc')

/-- Small sifted diagrams in every value have colimits. -/
theorem exists_isColimitCocone_level (hC : C.IsGood) {m : ℕ} {K : SSet.{0}}
    (hK : IsSifted_o (uliftFunctor.{u, 0}.obj K))
    (F : uliftFunctor.{u + 1, 0}.obj K ⟶ C.diagram.obj (SegalGamma.mk m)) :
    ∃ η : (coconeSpace_o F) _⦋0⦌, IsColimitCocone_o η := by
  have := C.isQuasicategory
  refine C.exists_isColimitCocone_of_proj F fun i ↦ ?_
  have e := uliftUliftIso.{u} K
  obtain ⟨η, hη⟩ := hC.hasColimit _ hK (e.inv ≫ F ≫ C.projMap i)
  obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
  rw [← hH] at hη
  have hk := (IsColimitCylinder.precomp_iff_rightAnodyne H.h₁ e.hom
    (rightAnodyne.of_isIso _)).2 ((isColimitCylinder_iff H).2 hη)
  obtain ⟨H', -, h'⟩ := hk.exists_homotopy
  have h₀ : ι₀ ≫ e.hom ▷ Δ[1] ≫ H.h = F ≫ C.projMap i := by
    rw [ι₀_comp_assoc, H.h₀, e.hom_inv_id_assoc]
  exact h₀ ▸ ⟨_, h'⟩

variable (hC : C.IsGood) {K : SSet.{0}} (hK : IsSifted_o (uliftFunctor.{u, 0}.obj K))
  (hK' : IsWeakEquivalence (terminal.from K))

include hC hK hK'

/-- The maps to `⟨1⟩` preserve the colimits of small sifted diagrams. -/
theorem preservesColimitOf_map_one : ∀ {m : ℕ} (f : SegalGamma.mk m ⟶ SegalGamma.mk 1)
    (d : uliftFunctor.{u + 1, 0}.obj K ⟶ C.diagram.obj (SegalGamma.mk m)),
    PreservesColimitOf (C.diagram.map f) d := by
  have := C.isQuasicategory
  intro m
  induction m with
  | zero =>
    intro f d
    obtain ⟨v⟩ := hK.1
    let x := d.app (op ⦋0⦌) ⟨v.down⟩
    have hd : AreEquivalentMaps (const x) d := C.areEquivalentMaps_of_proj fun i ↦ i.elim0
    refine PreservesColimitOf.congr_diagram ?_ hd
    exact PreservesColimitOf.of_isColimitCylinder (k := const x) (comp_const _ _)
      (isColimitCylinder_const_of_isWeakEquivalence hK' x)
      (by rw [const_comp]; exact isColimitCylinder_const_of_isWeakEquivalence hK' _)
  | succ m ih =>
    intro g d
    let fL : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk m := ⟨Fin.lastCases none some⟩
    let g' : SegalGamma.mk m ⟶ SegalGamma.mk 1 := ⟨fun i ↦ g.toFun i.castSucc⟩
    have hfL : ∀ i, C.diagram.map fL ≫ C.projMap i = C.projMap i.castSucc := fun i ↦ by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, fL, (Fin.castSucc_lt_last i).ne']
      | cast j => simp [CategoryStruct.comp, SegalGamma.proj, fL]
    have hforget : PreservesColimitOf (C.diagram.map fL ≫ C.diagram.map g') d :=
      (C.preservesColimitOf_of_proj fun i ↦ hfL i ▸ C.preservesColimitOf_proj d _).comp
        (ih g' (d ≫ C.diagram.map fL))
    rcases hg : g.toFun (Fin.last m) with _ | v
    · rw [show g = fL ≫ g' by
        refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
        induction j using Fin.lastCases with
        | last => simp [CategoryStruct.comp, fL, hg]
        | cast j => simp [CategoryStruct.comp, fL, g'], Functor.map_comp]
      exact hforget
    let h : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk 2 :=
      ⟨Fin.lastCases (some 1) fun i ↦ (g.toFun i.castSucc).map fun _ ↦ 0⟩
    have h₀ : C.diagram.map h ≫ C.projMap 0 = C.diagram.map fL ≫ C.diagram.map g' := by
      rw [projMap, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h, fL]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, fL, g', hj, Fin.fin_one_eq_zero]
    have h₁ : C.diagram.map h ≫ C.projMap 1 = C.projMap (Fin.last m) := by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, hj, (Fin.castSucc_lt_last j).ne]
    rw [show g = h ≫ (⟨fun _ ↦ some 0⟩ : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) by
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, h, hg, Fin.fin_one_eq_zero v]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, h, hj, Fin.fin_one_eq_zero], Functor.map_comp]
    refine PreservesColimitOf.comp (C.preservesColimitOf_of_proj fun i ↦ ?_) ?_
    · fin_cases i
      · exact h₀ ▸ hforget
      · exact h₁ ▸ C.preservesColimitOf_proj d _
    · have e := uliftUliftIso.{u} K
      rw [← e.hom_inv_id_assoc (d ≫ C.diagram.map h)]
      exact PreservesColimitOf.precomp_iso (hC.preservesColimitOf_tensor hK _) e.hom

/-- Every map of finite pointed sets preserves the colimits of small sifted diagrams. -/
theorem preservesColimitOf_map {X Y : SegalGamma} (f : X ⟶ Y)
    (d : uliftFunctor.{u + 1, 0}.obj K ⟶ C.diagram.obj X) :
    PreservesColimitOf (C.diagram.map f) d := by
  have := C.isQuasicategory
  obtain ⟨m, rfl⟩ : ∃ m, X = SegalGamma.mk m := ⟨X.card, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, Y = SegalGamma.mk k := ⟨Y.card, rfl⟩
  refine C.preservesColimitOf_of_proj fun i ↦ ?_
  rw [projMap, ← Functor.map_comp]
  exact preservesColimitOf_map_one hC hK hK' _ _

/-- Every map of finite pointed sets sends the colimit cocones of small sifted diagrams to colimit
cocones. -/
theorem isColimitCocone_map {X Y : SegalGamma} (f : X ⟶ Y)
    (d : uliftFunctor.{u + 1, 0}.obj K ⟶ C.diagram.obj X) {η : (coconeSpace_o d) _⦋0⦌}
    (hη : IsColimitCocone_o η) :
    IsColimitCocone_o ((coconeSpace_o.map d (C.diagram.map f)).app _ η) :=
  have := C.isQuasicategory
  (preservesColimitOf_map hC hK hK' f d).isColimitCocone_map hη

end Canon.SymmetricMonoidalQuasicategory.IsGood
