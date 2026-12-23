import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadValues

/-!
# Squares of actions of base colours

Let the objects over operators of Hecke actions without Hecke colours, with labels, be read as
tuples of sheaves on spaces with points.  A map from a base colour beside a module to another such
pair is a map of the colours and a map of the modules over maps of labels, and the actions are
compatible with it if their values are.

## Main results

* `SatakeTheory.MainEquivalence.BundleRead.ofHom_comp_labelled`: maps to modules at other labels.
* `SatakeTheory.MainEquivalence.BasePair.value_pair_square`: squares of actions.
* `SatakeTheory.MainEquivalence.BasePair.value_colour_square`: squares of actions on one module.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  InfinityCat InfinityCat.Operators LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

open BaseSlots (relabelObjects)
open CommonSlots (changeLabels)
open BundleRead

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G P Z I} {l m n : ℕ}

/-- Pullbacks of sheaves along maps of labels with the same composite. -/
theorem PointedSpaces.pullSheaves_square (G : PointedSpaces X) {m' : ℕ} {q : Fin l → Fin m}
    {φ : Fin m → Fin n} {q' : Fin l → Fin m'} {φ' : Fin m' → Fin n} (h : ∀ i, φ (q i) = φ' (q' i))
    (B : sheafColours (G.space l)) : (G.pullSheaves φ).obj ((G.pullSheaves q).obj B) =
      (G.pullSheaves φ').obj ((G.pullSheaves q').obj B) :=
  (G.pullSheaves_comp h B).symm.trans (G.pullSheaves_comp (fun _ => rfl) B)

private theorem eq_of_isHomLift {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {r s : D}
    {f g : r ⟶ s} {a b : C} {θ θ' : a ⟶ b} (hf : p.IsHomLift f θ) (hg : p.IsHomLift g θ')
    (h : θ = θ') : f = g := by
  subst h
  exact (IsHomLift.fac p f θ).trans (IsHomLift.fac p g θ).symm

/-- Maps with labels are equal if they are so without labels. -/
theorem BaseSlots.hom_ext_total {a b : BaseChange (BaseSlots.forget.{u} (Fin n)) P} {f g : a ⟶ b}
    (h : f.total = g.total) : f = g :=
  BaseChange.Hom.ext (ObjectProperty.hom_ext _ (Subtype.ext
    (eq_of_isHomLift f.isHomLift g.isHomLift h))) h

/-- **Maps to modules at other labels**, followed by a map of modules over a map of labels. -/
theorem BundleRead.ofHom_comp_labelled {q : Fin l → Fin m} {φ : Fin m → Fin n} {ω : Fin l → Fin n}
    (hω : ∀ i, φ (q i) = ω i) {M : ℳ l} {N : ℳ m} {f : (T.module l).obj M ⟶ (T.module m).obj N}
    (hf : P.IsHomLift (changeLabels q).1 f) {x : BaseChange (BaseSlots.forget.{u} (Fin n)) P}
    (h : x ⟶ (relabelObjects P φ).obj ((relabelObjects P q).obj ((T.point l).obj M)))
    (e : (relabelObjects P φ).obj ((relabelObjects P q).obj ((T.point l).obj M)) =
      (relabelObjects P ω).obj ((T.point l).obj M)) :
    T.ofHom φ (h ≫ (relabelObjects P φ).map (labelled hf)) = (T.ofHom ω (h ≫ eqToHom e)).map
      (eqToHom (G.pullSheaves_comp hω ((I l).obj M)) ≫ (G.pullSheaves φ).map (sheafHom hf)) := by
  have h₁ := (T.relabel_ofHom hω (𝟙 ((relabelObjects P q).obj ((T.point l).obj M))) e).trans
    (congrArg (fun p => OpTo.map (T.ofHom ω (p ≫ eqToHom e)) _) ((relabelObjects P φ).map_id _))
  have h₂ : T.ofHom φ ((relabelObjects P φ).map (labelled hf)) =
      OpTo.map (T.relabel φ (T.ofHom q (𝟙 _))) ((G.pullSheaves φ).map (sheafHom hf)) :=
    (T.relabel_ofModule φ (labelled hf)).symm.trans ((congrArg (T.relabel φ)
      (ofModule_labelled hf).symm).trans (T.relabel_map φ _ _))
  rw [T.ofHom_comp, h₂, h₁, OpTo.map_comp, ← OpTo.comp_map, ← OpTo.comp_map, ← T.ofHom_comp,
    ← Category.assoc, Category.comp_id]

namespace BasePair

variable {r s t r' s' t' : ℕ} {φ : Fin t → Fin t'} {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t}
  {y : 𝒴} {C : sheafColours (G.space t)} {M : ℳ s} (x : BasePair T e l y C M)
  {e' : Fin (r' + 1) → Fin t'} {l' : Fin s' → Fin t'} {y' : 𝒴} {C' : sheafColours (G.space t')}
  {M' : ℳ s'} (x' : BasePair T e' l' y' C' M')

/-- Maps of pairs, on the modules. -/
theorem comp_moduleOp (p : (relabelObjects P φ).obj x.object ⟶ x'.object) {q : Fin s → Fin s'}
    (hq : ∀ i, φ (l i) = l' (q i)) {f : (T.module s).obj M ⟶ (T.module s').obj M'}
    (hf : P.IsHomLift (changeLabels q).1 f) (h : p.total ≫ x'.module = x.module ≫ f) :
    x'.moduleOp.comp ((T.read t').map p) = (T.relabel φ x.moduleOp).map
      (eqToHom (G.pullSheaves_square hq ((I s).obj M)) ≫ (G.pullSheaves l').map (sheafHom hf)) := by
  let g : x.object ⟶ (relabelObjects P l).obj ((T.point s).obj M) :=
    ⟨BaseSlots.pairToModule, x.module, x.isStronglyCocartesian_module.toIsHomLift⟩
  have e₀ : (relabelObjects P φ).obj ((relabelObjects P l).obj ((T.point s).obj M)) =
      (relabelObjects P fun i => l' (q i)).obj ((T.point s).obj M) :=
    congrArg (fun ω => (relabelObjects P ω).obj ((T.point s).obj M)) (funext hq)
  have h₁ := T.relabel_ofHom hq g e₀
  have h₂ := T.ofHom_comp_labelled (φ := l') (fun _ => rfl) hf
    ((relabelObjects P φ).map g ≫ eqToHom e₀) rfl
  have h₃ : p ≫ (⟨BaseSlots.pairToModule, x'.module, x'.isStronglyCocartesian_module.toIsHomLift⟩ :
      x'.object ⟶ (relabelObjects P l').obj ((T.point s').obj M')) =
        ((relabelObjects P φ).map g ≫ eqToHom e₀) ≫ (relabelObjects P l').map (labelled hf) := by
    have h₄ : (eqToHom e₀).total = 𝟙 ((T.module s).obj M) :=
      (eqToHom_map (BaseChange.toTotal (BaseSlots.forget.{u} (Fin t')) P) e₀).trans
        (eqToHom_refl _ rfl)
    exact BaseSlots.hom_ext_total (h.trans (congrArg (· ≫ f) ((congrArg (x.module ≫ ·) h₄).trans
      (Category.comp_id _)).symm))
  rw [h₁, ← OpTo.map_comp, eqToHom_trans_assoc]
  refine (T.ofHom_comp p _).symm.trans ((congrArg (T.ofHom l') h₃).trans (h₂.trans ?_))
  exact congrArg (fun u => OpTo.map (T.ofHom _ u) _) (Category.comp_id _)

/-- Maps of pairs that keep the module. -/
theorem comp_moduleOp_of_eq {l' : Fin s → Fin t'} (x' : BasePair T e' l' y' C' M)
    (p : (relabelObjects P φ).obj x.object ⟶ x'.object) (hq : ∀ i, φ (l i) = l' i)
    (h : p.total ≫ x'.module = x.module) :
    x'.moduleOp.comp ((T.read t').map p) =
      (T.relabel φ x.moduleOp).map (eqToHom (G.pullSheaves_comp hq ((I s).obj M)).symm) := by
  let g : x.object ⟶ (relabelObjects P l).obj ((T.point s).obj M) :=
    ⟨BaseSlots.pairToModule, x.module, x.isStronglyCocartesian_module.toIsHomLift⟩
  have e₀ : (relabelObjects P φ).obj ((relabelObjects P l).obj ((T.point s).obj M)) =
      (relabelObjects P l').obj ((T.point s).obj M) :=
    congrArg (fun ω => (relabelObjects P ω).obj ((T.point s).obj M)) (funext hq)
  have h₁ := T.relabel_ofHom hq g e₀
  have h₃ : p ≫ (⟨BaseSlots.pairToModule, x'.module, x'.isStronglyCocartesian_module.toIsHomLift⟩ :
      x'.object ⟶ (relabelObjects P l').obj ((T.point s).obj M)) =
        (relabelObjects P φ).map g ≫ eqToHom e₀ := by
    have h₄ : (eqToHom e₀).total = 𝟙 ((T.module s).obj M) :=
      (eqToHom_map (BaseChange.toTotal (BaseSlots.forget.{u} (Fin t')) P) e₀).trans
        (eqToHom_refl _ rfl)
    exact BaseSlots.hom_ext_total (h.trans ((congrArg (x.module ≫ ·) h₄).trans
      (Category.comp_id _)).symm)
  rw [h₁, ← OpTo.map_comp, eqToHom_trans, eqToHom_refl, OpTo.map_id]
  exact (T.ofHom_comp p _).symm.trans (congrArg (T.ofHom l') h₃)

variable {N : ℳ t} {N' : ℳ t'} (p : (relabelObjects P φ).obj x.object ⟶ x'.object)
  {α : (G.pullSheaves φ).obj C ⟶ C'}
  (hα : OpTo.comp ((T.read t').map p) x'.colour = OpTo.map (T.relabel φ x.colour) α)
  {a : y ⟶ (T.module t).obj N} (ha : P.IsHomLift (pairAction false e l) a)
  {a' : y' ⟶ (T.module t').obj N'} (ha' : P.IsHomLift (pairAction false e' l') a')
  {f : (T.module t).obj N ⟶ (T.module t').obj N'} (hf : P.IsHomLift (changeLabels φ).1 f)
  (h : a ≫ f = p.total ≫ a')

include hα h

/-- **Squares of actions**: a map of the colours, and a map of the modules. -/
theorem value_pair_square {q : Fin s → Fin s'} (hq : ∀ i, φ (l i) = l' (q i))
    {f₀ : (T.module s).obj M ⟶ (T.module s').obj M'} (hf₀ : P.IsHomLift (changeLabels q).1 f₀)
    (h₀ : p.total ≫ x'.module = x.module ≫ f₀) :
    μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (x.value ha) ≫ sheafHom hf =
      (α ⊗ₘ (eqToHom (G.pullSheaves_square hq ((I s).obj M)) ≫
        (G.pullSheaves l').map (sheafHom hf₀))) ≫ x'.value ha' :=
  x.value_square x' p hα (x.comp_moduleOp x' p hq hf₀ h₀) ha ha' hf h

omit h hα in
/-- **Squares of actions on one module**: a map of the colours. -/
theorem value_colour_square {l' : Fin s → Fin t'} (x' : BasePair T e' l' y' C' M)
    (p : (relabelObjects P φ).obj x.object ⟶ x'.object)
    (hα : OpTo.comp ((T.read t').map p) x'.colour = OpTo.map (T.relabel φ x.colour) α)
    (hq : ∀ i, φ (l i) = l' i) (h₀ : p.total ≫ x'.module = x.module)
    {a' : y' ⟶ (T.module t').obj N'} (ha' : P.IsHomLift (pairAction false e' l') a')
    (h : a ≫ f = p.total ≫ a') :
    μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (x.value ha) ≫ sheafHom hf =
      (α ⊗ₘ eqToHom (G.pullSheaves_comp hq ((I s).obj M)).symm) ≫ x'.value ha' :=
  x.value_square x' p hα (x.comp_moduleOp_of_eq x' p hq h₀) ha ha' hf h

end BasePair

end SatakeTheory.MainEquivalence

end
