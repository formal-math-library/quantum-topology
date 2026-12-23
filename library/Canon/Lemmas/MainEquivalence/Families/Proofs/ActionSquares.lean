import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadSquares

/-!
# Squares of values are squares of actions

Let the objects over operators of Hecke actions without Hecke colours, with labels, be read as
tuples of sheaves on spaces with points.  Then the actions of base colours on modules are maps from
tensor products of sheaves.  If these maps are compatible with a map of base colours and modules
over a map of labels, then so are the actions.

## Main results

* `SatakeTheory.MainEquivalence.OpTo.IsValue.comp_eq`: squares of values are squares of operations.
* `SatakeTheory.MainEquivalence.BasePair.comp_eq_of_value`: they are squares of actions.
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

section Operations

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {E : Type u'} [Category.{v'} E]
  {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P} {G : A ⥤ Colours hP} [G.Monoidal] {a b : E}
  {x x' y y' z z' : A} {f : OpTo G a x} {g : OpTo G a y} {h : OpTo G a z} {s : x ⊗ y ⟶ z}
  {f' : OpTo G b x'} {g' : OpTo G b y'} {h' : OpTo G b z'} {s' : x' ⊗ y' ⟶ z'}

/-- A square of values is a square of operations. -/
theorem OpTo.IsValue.comp_eq (hs : IsValue f g h s) (hs' : IsValue f' g' h' s') (p : a ⟶ b)
    {α : x ⟶ x'} {β : y ⟶ y'} {γ : z ⟶ z'} (hα : f'.comp p = f.map α) (hβ : g'.comp p = g.map β)
    (h₀ : s ≫ γ = (α ⊗ₘ β) ≫ s') : h'.comp p = h.map γ := by
  have h₁ := hs'.comp p
  rw [hα, hβ] at h₁
  exact h₁.map.2.symm.trans ((congrArg (OpTo.map _) h₀.symm).trans (hs.comp_map γ).2)

end Operations

open BaseSlots (relabelObjects)
open CommonSlots (changeLabels)
open BundleRead

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G P Z I}

/-- **Squares of values are squares of actions.** -/
theorem BasePair.comp_eq_of_value {r s t r' s' t' : ℕ} {φ : Fin t → Fin t'}
    {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t} {y : 𝒴} {C : sheafColours (G.space t)} {M : ℳ s}
    (x : BasePair T e l y C M) {e' : Fin (r' + 1) → Fin t'} {l' : Fin s' → Fin t'} {y' : 𝒴}
    {C' : sheafColours (G.space t')} {M' : ℳ s'} (x' : BasePair T e' l' y' C' M')
    (p : (relabelObjects P φ).obj x.object ⟶ x'.object) {α : (G.pullSheaves φ).obj C ⟶ C'}
    (hα : OpTo.comp ((T.read t').map p) x'.colour = OpTo.map (T.relabel φ x.colour) α)
    {β : (G.pullSheaves φ).obj ((G.pullSheaves l).obj ((I s).obj M)) ⟶
      (G.pullSheaves l').obj ((I s').obj M')}
    (hβ : OpTo.comp ((T.read t').map p) x'.moduleOp = OpTo.map (T.relabel φ x.moduleOp) β)
    {N : ℳ t} {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a) {N' : ℳ t'}
    {a' : y' ⟶ (T.module t').obj N'} (ha' : P.IsHomLift (pairAction false e' l') a')
    {f : (T.module t).obj N ⟶ (T.module t').obj N'} (hf : P.IsHomLift (changeLabels φ).1 f)
    (hp : p.base ≫ BaseSlots.pairToValue =
      (BaseSlots.relabel φ).map BaseSlots.pairToValue ≫ BaseSlots.changeLabels φ)
    (h : μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (x.value ha) ≫ sheafHom hf =
      (α ⊗ₘ β) ≫ x'.value ha') : a ≫ f = p.total ≫ a' := by
  have hv := (T.isValue_relabel φ (x.isValue ha)).comp_eq (x'.isValue ha') ((T.read t').map p) hα hβ
    ((Category.assoc _ _ _).trans h)
  have e₁ : T.ofModule (p ≫ x'.action ha') =
      T.ofModule ((relabelObjects P φ).map (x.action ha) ≫ labelled hf) := by
    refine Eq.trans ?_ (hv.trans ((congrArg (OpTo.map · _) (T.relabel_ofModule φ
      (x.action ha))).trans (ofModule_comp_labelled _ hf).symm))
    exact (congrArg (· ≫ _) ((T.read t').map_comp p _)).trans (Category.assoc _ _ _)
  exact (congrArg (·.total) ((T.existsUnique_ofModule (p ≫ x'.action ha').base
    (T.positions_ofModule _)).unique ⟨rfl, rfl⟩ ⟨hp.symm, e₁.symm⟩)).symm

end SatakeTheory.MainEquivalence

end
