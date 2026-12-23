import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Point
import Canon.StatementNotions.WebsterWilliamson.Charts.GlobalSections

/-!
# The global sections of a sheaf as maps from the regular sheaf

The regular sheaf has a global section over the algebraic closure that is universal: a global
section of a sheaf is the image of it under exactly one map. The geometric Frobenius automorphism is
the translation of the values of the regular sheaf.

## Main definitions and results

* `WebsterWilliamson.regularSection`: the universal global section.
* `WebsterWilliamson.bijective_map_regularSection`: its universal property.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack geometricSections

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- A constant function on a chart with values in the group ring of the Weil group. -/
abbrev constantFunction (p : Chart S F) (x : ℤ →₀ ℤ_[ℓ]) :
    (regularSheaf S F ℓ).obj.obj (.op p) :=
  (LocallyConstant.const _ x : LocallyConstant (p.locus ∅) (ℤ →₀ ℤ_[ℓ]))

theorem map_constantFunction {p q : Chart S F} (f : p ⟶ q) (n : ℤ) (r : ℤ_[ℓ]) :
    (regularSheaf S F ℓ).obj.map f.op (constantFunction q (.single n r)) =
      constantFunction p (.single (n + f.power) r) :=
  LocallyConstant.ext fun _ ↦ IsPoint.regularAut_zpow_single f.power n r _

variable (S F ℓ) in
/-- The universal global section over the algebraic closure. -/
def regularSection : geometricSections (regularSheaf S F ℓ) :=
  ⟨fun p ↦ constantFunction p (.single 0 1), fun p q f hf ↦ by
    rw [map_constantFunction, hf, add_zero]⟩

theorem weilAction_regularSection (n : ℤ) (p : Chart S F) :
    (weilAction n (regularSection S F ℓ)).1 p = constantFunction p (.single n 1) :=
  (map_constantFunction (p.toConj n) 0 1).trans (by rw [zero_add]; rfl)

/-- The translation of the values is the geometric Frobenius automorphism. -/
theorem map_valueEnd_regularSection :
    geometricSections.map (valueEnd F (regularAut ℓ) ∅) (regularSection S F ℓ) =
      weilAction 1 (regularSection S F ℓ) :=
  Subtype.ext <| funext fun p ↦ Eq.trans (LocallyConstant.ext fun _ ↦
    (IsPoint.regularAut_zpow_single 1 0 1 _).trans (by rw [zero_add]; rfl))
      (weilAction_regularSection 1 p).symm

/-- The maps from the regular sheaf are the global sections over the algebraic closure. -/
theorem bijective_map_regularSection (E : WeilSheaf S F ℤ_[ℓ]) : Function.Bijective
    fun f : regularSheaf S F ℓ ⟶ E ↦ geometricSections.map f (regularSection S F ℓ) := by
  refine ⟨fun f g h ↦ (bijective_constantHom _ _ E).1 (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_))), fun s ↦ ?_⟩
  · have key (f : regularSheaf S F ℓ ⟶ E) : f.hom.app p (constantFunction p.unop (.single n 1)) =
        (weilAction n (geometricSections.map f (regularSection S F ℓ))).1 p.unop := by
      rw [← map_weilAction, ← weilAction_regularSection]
      rfl
    exact (key f).trans ((congrArg (fun s ↦ (weilAction n s).1 p.unop) h).trans (key g).symm)
  · let b (p : Chart S F) (n : ℤ) := (weilAction n s).1 p
    have hb {p q : Chart S F} (f : p ⟶ q) (n : ℤ) : b p (n + f.power) = E.obj.map f.op (b q n) := by
      rw [add_comm]
      exact congr($(weilAction_add s f.power n).1 p).trans (weilAction_apply _ f rfl)
    let a : constantPresheaf S F _ (regularAut ℓ) ⟶ E.obj :=
      { app p := ModuleCat.ofHom (Finsupp.linearCombination ℤ_[ℓ] (b p.unop))
        naturality p q f := ModuleCat.hom_ext (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <|
          (congrArg (Finsupp.linearCombination ℤ_[ℓ] (b q.unop))
            (IsPoint.regularAut_zpow_single f.unop.power n 1 _)).trans <| by
          rw [Finsupp.linearCombination_single, one_smul, hb]
          exact congrArg (E.obj.map f) ((Finsupp.linearCombination_single ..).trans
            (one_smul _ _)).symm) }
    obtain ⟨f, hf⟩ := (bijective_constantHom _ _ E).2 a
    refine ⟨f, Subtype.ext (funext fun p ↦ congr(($hf).app (.op p) (Finsupp.single 0 1)).trans ?_)⟩
    exact (Finsupp.linearCombination_single ..).trans ((one_smul _ _).trans
      congr($(weilAction_zero s).1 p))

end WebsterWilliamson
