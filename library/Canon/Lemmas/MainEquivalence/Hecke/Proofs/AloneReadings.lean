import Canon.Lemmas.MainEquivalence.Families.Proofs.KeptInputs
import Canon.Lemmas.MainEquivalence.Hecke.AloneLifts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.AloneComparisons

/-!
# Readings of colours alone at colours that are kept

An arrow of colours without a module is a strongly cocartesian arrow, followed by one that keeps the
colours.  So its readings at a colour that it keeps are isomorphisms if those of both kinds are.

## Main results

* `SatakeTheory.ColoursAlone.isIso_read`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.HeckeSteps (IsKeptColour)
open SatakeTheory.MainEquivalence

namespace SatakeTheory

variable {k : Type u} [Field k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}

/-- **Arrows of colours alone are read as isomorphisms** at the colours that they keep. -/
theorem ColoursAlone.isIso_read (R : ImagedReadings hlift hfac (P' ⋙ PlainOperator.toHecke))
    (z : ColoursAlone P P' c) (hc : IsColouring P P' c)
    (h₁ : ∀ {S T : PlainOperator.{u + 1}} {g : S ⟶ T} {j : Fin T.points.index.card}
      (_ : IsKeptColour g j) {x y : 𝒴} {φ : x ⟶ y} (_ : P'.IsStronglyCocartesian g φ) (hx hy)
      (e : (P' ⋙ PlainOperator.toHecke).IsHomLift (PlainOperator.toHecke.map g) φ),
      IsIso ((R.read (operationAt (PlainOperator.toHecke.map g) (Fin.castAdd _ j))).map
        (⟨RootTuple.operation _, φ, e⟩ :
          (⟨_, x, hx⟩ : BaseChange _ (P' ⋙ PlainOperator.toHecke)) ⟶ ⟨_, y, hy⟩)))
    (h₂ : ∀ {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {T : PlainOperator.{u + 1}}
      {j : Fin T.points.index.card} (w : ρ ⟶ Operation.identity T.operator (Fin.castAdd _ j))
      {x y : 𝒴} {φ : x ⟶ y} (_ : IsIso (c.map φ)) (hx hy)
      (e : (P' ⋙ PlainOperator.toHecke).IsHomLift ((RootTuple.operator ρ).map
        (𝟙 (RootTuple.single w))) φ),
      IsIso ((R.read ρ).map (⟨𝟙 _, φ, e⟩ :
        (⟨RootTuple.single w, x, hx⟩ : BaseChange _ (P' ⋙ PlainOperator.toHecke)) ⟶ ⟨_, y, hy⟩)))
    {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {A B : BaseChange PlainOperator.colours P}
    (a : A ⟶ B) (ha : P.IsStronglyCocartesian (PlainOperator.colours.map a.base) a.total)
    {i : Fin A.base.points.index.card} {j : Fin B.base.points.index.card}
    (hj : IsKeptColour a.base j) (v : ρ ⟶ Operation.identity A.base.operator (Fin.castAdd _ i))
    (w : ρ ⟶ Operation.identity B.base.operator (Fin.castAdd _ j))
    (f : RootTuple.single v ⟶ RootTuple.single w)
    (e : (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke).IsHomLift
      ((RootTuple.operator ρ).map f) a) :
    IsIso (((z.readings R).read ρ).map (⟨f, a, e⟩ :
      (⟨RootTuple.single v, A, rfl⟩ : BaseChange _ _) ⟶ ⟨RootTuple.single w, B, rfl⟩)) := by
  obtain ⟨W, φ, e', hφ, he₁, he₂, hc⟩ := z.exists_lift hc a ha
  have hg : (RootTuple.operator ρ).map f = PlainOperator.toHecke.map a.base :=
    (IsHomLift.fac (BaseChange.toBase PlainOperator.colours P ⋙ PlainOperator.toHecke)
      ((RootTuple.operator ρ).map f) a).trans ((Category.id_comp _).trans (Category.comp_id _))
  have hz (C : BaseChange PlainOperator.colours P) :
      (P' ⋙ PlainOperator.toHecke).obj (z.alone.obj C) = C.base.operator :=
    have := z.isHomLift_map (𝟙 C)
    congrArg PlainOperator.toHecke.obj (IsHomLift.domain_eq P' (𝟙 C.base) (z.alone.map (𝟙 C)))
  have hW : (P' ⋙ PlainOperator.toHecke).obj W = B.base.operator :=
    congrArg PlainOperator.toHecke.obj (IsHomLift.domain_eq P' (𝟙 B.base) e')
  have l₁ := isHomLift_comp_functor PlainOperator.toHecke hφ.toIsHomLift
  have l₂ : (P' ⋙ PlainOperator.toHecke).IsHomLift ((RootTuple.operator ρ).map
      (𝟙 (RootTuple.single w))) e' := by
    have := isHomLift_comp_functor PlainOperator.toHecke he₁
    rw [CategoryTheory.Functor.map_id] at this ⊢
    exact this
  obtain ⟨a₀, ha₀, -⟩ := id hj
  have i₁ := R.isIso_read_single f hg ⟨_, (HeckeActionOperad.positionsMap_eq_castAdd
    (PlainOperator.toHecke.map a.base) _ j).2 ⟨a₀, rfl, (ha₀ a₀).2 rfl⟩⟩ (hz A) hW l₁
      (h₁ hj hφ (hz A) hW l₁)
  exact R.map_comp_map (h := hz A) (h' := hW) (h'' := hz B) (hg.symm ▸ l₁) l₂ (Category.comp_id f)
    hc (z.isHomLift_toHecke e) ▸ IsIso.comp_isIso' i₁ (h₂ w he₂ hW (hz B) l₂)

end SatakeTheory
