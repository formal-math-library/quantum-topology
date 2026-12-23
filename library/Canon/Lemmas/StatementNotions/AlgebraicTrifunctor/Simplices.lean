/-
Comparisons of composites and of identities on all simplices.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Descent

/-!
# Comparisons of composites and of identities on all simplices

A diagram of bicategories over labelled simplices has strings of arrows as its objects. Comparisons
of the arrows, composites and identities of these strings with those of strings in another
tricategory extend from the small simplices to all of them.

* `StatementNotions.AlgebraicTrifunctor.exists_edges`: the arrows.
* `StatementNotions.AlgebraicTrifunctor.exists_compositeCells`: the composites.
* `StatementNotions.AlgebraicTrifunctor.exists_identityCells`: the identities.
-/

universe w v u x w' v' u' x' w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite CobordismLurie
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor

open HomomorphismStrings (face₃ comp_face₃)
open SegalTricategory (comp_assoc preWhisker_heq preWhisker_preWhisker)
open Trifunctor (restrict restrict_comp_restrict tensor tensor_restrict identity comp_identity)

/-- A transformation out of a composite has restrictions. -/
theorem exists_preWhisker {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂}
    [Bicategory.{w₂, v₂} B] {C : Type u₃} [Bicategory.{w₃, v₃} C] {E : Type u₄}
    [Bicategory.{w₄, v₄} E] {K : A ⥤ᵖ B} {P : B ⥤ᵖ C} {G : C ⥤ᵖ E} {P' : B ⥤ᵖ E} {P₁ : A ⥤ᵖ C}
    {P₁' : A ⥤ᵖ E} (hP : K.comp P = P₁) (hP' : K.comp P' = P₁') (p : P.comp G ⟶ P')
    (hp : ∀ b, Bicategory.IsEquivalence (p.app b)) :
    ∃ p₁ : P₁.comp G ⟶ P₁', p.preWhisker K ≍ p₁ ∧ ∀ a, Bicategory.IsEquivalence (p₁.app a) := by
  subst hP hP'
  suffices ∀ {X : A ⥤ᵖ E} (_ : K.comp (P.comp G) = X), ∃ p₁ : X ⟶ K.comp P',
      p.preWhisker K ≍ p₁ ∧ ∀ a, Bicategory.IsEquivalence (p₁.app a) from this (comp_assoc _ _ _)
  rintro _ rfl
  exact ⟨_, .rfl, fun _ => hp _⟩

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)}
  {D : (LabelledSimplex S.Obj)ᵒᵖ ⥤ Bicat.{w₁, v₁, u₁}}
  {E : ∀ (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (_ : i ≤ j),
    D.obj (op s) ⥤ᵖ S.Hom (s.vert i) (s.vert j)}
  (hE : ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j),
    (restrict D s θ).comp (E ⟨m, s.vert ∘ θ⟩ ij) = E s (θ.monotone ij))
  {E' : ∀ (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (_ : i ≤ j),
    D.obj (op s) ⥤ᵖ T.Hom (obj (s.vert i)) (obj (s.vert j))}
  (hE' : ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j),
    (restrict D s θ).comp (E' ⟨m, s.vert ∘ θ⟩ ij) = E' s (θ.monotone ij))

/-- Two vertices of a simplex. -/
def face₂ {n : ℕ} {i j : Fin (n + 1)} (ij : i ≤ j) : Fin 2 →o Fin (n + 1) :=
  ⟨![i, j], Fin.monotone_iff_le_succ.2 fun p => match p with | 0 => ij⟩

theorem comp_face₂ {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} (ij : i ≤ j) :
    θ.comp (face₂ ij) = face₂ (θ.monotone ij) :=
  OrderHom.ext _ _ (funext fun x => match x with | 0 | 1 => rfl)

include hE hE'

/-- Comparisons of the arrows on the edges extend to all simplices. -/
theorem exists_edges {h₀₁ : (0 : Fin 2) ≤ 1}
    (p₀ : ∀ v : Fin 2 → S.Obj, (E ⟨1, v⟩ h₀₁).comp (F (v 0) (v 1)) ⟶ E' ⟨1, v⟩ h₀₁)
    (h₀ : ∀ v τ, Bicategory.IsEquivalence ((p₀ v).app τ)) :
    ∃ p : ∀ (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j),
        (E s ij).comp (F (s.vert i) (s.vert j)) ⟶ E' s ij,
      (∀ (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j) τ,
        Bicategory.IsEquivalence ((p s ij).app τ)) ∧
      ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j : Fin (m + 1)}
        (ij : i ≤ j), (p ⟨m, s.vert ∘ θ⟩ ij).preWhisker (restrict D s θ) ≍ p s (θ.monotone ij) := by
  have h (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j) :=
    exists_preWhisker (K := restrict D s (face₂ ij)) (P₁ := E s ij) (P₁' := E' s ij)
      (hE s (face₂ ij) h₀₁) (hE' s (face₂ ij) h₀₁) (p₀ (s.vert ∘ face₂ ij)) (h₀ _)
  choose p h₁ h₂ using @h
  refine ⟨p, h₂, fun s m θ i j ij => ?_⟩
  have key {φ φ' : Fin 2 →o Fin (s.len + 1)} (e : φ = φ') :
      (p₀ (s.vert ∘ φ)).preWhisker (restrict D s φ) ≍
        (p₀ (s.vert ∘ φ')).preWhisker (restrict D s φ') := by
    rw [e]
  have hr := restrict_comp_restrict D s θ (face₂ ij)
  refine (preWhisker_heq ((comp_assoc _ _ _).trans (congrArg (fun X => X.comp (F _ _))
    (hE ⟨m, s.vert ∘ θ⟩ (face₂ ij) h₀₁))).symm
    (hE' ⟨m, s.vert ∘ θ⟩ (face₂ ij) h₀₁).symm (h₁ ⟨m, s.vert ∘ θ⟩ ij).symm _).trans ?_
  refine (preWhisker_preWhisker _ _ _).trans ?_
  rw [hr]
  exact (key (comp_face₂ θ ij)).trans (h₁ s (θ.monotone ij))

variable {p : ∀ (s : LabelledSimplex S.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j),
    (E s ij).comp (F (s.vert i) (s.vert j)) ⟶ E' s ij}
  (hp : ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j),
    (p ⟨m, s.vert ∘ θ⟩ ij).preWhisker (restrict D s θ) ≍ p s (θ.monotone ij))

include hp

/-- Comparison cells on the triangles extend to all simplices. -/
theorem exists_compositeCells {c : ∀ (s : LabelledSimplex S.Obj) {i j k : Fin (s.len + 1)}
      (ij : i ≤ j) (jk : j ≤ k), tensor (E s ij) (E s jk) ⟶ E s (ij.trans jk)}
    (hc : ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k),
      (c ⟨m, s.vert ∘ θ⟩ ij jk).preWhisker (restrict D s θ) ≍ c s (θ.monotone ij) (θ.monotone jk))
    {c' : ∀ (s : LabelledSimplex S.Obj) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
      tensor (E' s ij) (E' s jk) ⟶ E' s (ij.trans jk)}
    (hc' : ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k),
      (c' ⟨m, s.vert ∘ θ⟩ ij jk).preWhisker (restrict D s θ) ≍
        c' s (θ.monotone ij) (θ.monotone jk))
    {χ : CompComparison F} {h₀₁ : (0 : Fin 3) ≤ 1} {h₁₂ : (1 : Fin 3) ≤ 2}
    {ξ₀ : ∀ (v : Fin 3 → S.Obj) τ, CompositeCell (χ (v 0) (v 1) (v 2)) (c ⟨2, v⟩ h₀₁ h₁₂)
      (c' ⟨2, v⟩ h₀₁ h₁₂) (p ⟨2, v⟩ h₀₁) (p ⟨2, v⟩ h₁₂) (p ⟨2, v⟩ (h₀₁.trans h₁₂)) τ}
    (h₀ : ∀ v, CompositeNatural (ξ₀ v)) :
    ∃ ξ : ∀ (s : LabelledSimplex S.Obj) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) τ,
        CompositeCell (χ (s.vert i) (s.vert j) (s.vert k)) (c s ij jk) (c' s ij jk) (p s ij)
          (p s jk) (p s (ij.trans jk)) τ,
      (∀ (s : LabelledSimplex S.Obj) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
        CompositeNatural (ξ s ij jk)) ∧
      ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) (τ : D.obj (op s)),
        ξ ⟨m, s.vert ∘ θ⟩ ij jk ((restrict D s θ).obj τ) ≍
          ξ s (θ.monotone ij) (θ.monotone jk) τ := by
  have h (s : LabelledSimplex S.Obj) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :=
    exists_pullComposite (K := restrict D s (face₃ ij jk)) (P₁ := E s ij) (Q₁ := E s jk)
      (R₁ := E s (ij.trans jk)) (P₁' := E' s ij) (Q₁' := E' s jk) (R₁' := E' s (ij.trans jk))
      (hE s (face₃ ij jk) h₀₁) (hE s (face₃ ij jk) h₁₂) (hE s (face₃ ij jk) (h₀₁.trans h₁₂))
      (hE' s (face₃ ij jk) h₀₁) (hE' s (face₃ ij jk) h₁₂) (hE' s (face₃ ij jk) (h₀₁.trans h₁₂))
      (hc s (face₃ ij jk) h₀₁ h₁₂) (hc' s (face₃ ij jk) h₀₁ h₁₂) (hp s (face₃ ij jk) h₀₁)
      (hp s (face₃ ij jk) h₁₂) (hp s (face₃ ij jk) (h₀₁.trans h₁₂)) (h₀ (s.vert ∘ face₃ ij jk))
  choose ξ h₁ h₂ using @h
  refine ⟨ξ, h₁, fun s m θ i j k ij jk τ => (h₂ ⟨m, s.vert ∘ θ⟩ ij jk _).symm.trans (.trans ?_
    (h₂ s (θ.monotone ij) (θ.monotone jk) τ))⟩
  have key {φ φ' : Fin 3 →o Fin (s.len + 1)} (e : φ = φ') :
      ξ₀ (s.vert ∘ φ) ((restrict D s φ).obj τ) ≍ ξ₀ (s.vert ∘ φ') ((restrict D s φ').obj τ) := by
    rw [e]
  exact (congr_arg_heq (ξ₀ (s.vert ∘ θ.comp (face₃ ij jk))) (congrArg (fun R => R.obj τ)
    (restrict_comp_restrict D s θ (face₃ ij jk)))).trans (key (comp_face₃ θ ij jk))

/-- Comparison cells of identities on the points extend to all simplices. -/
theorem exists_identityCells {e : ∀ (s : LabelledSimplex S.Obj) (i : Fin (s.len + 1)),
      identity (D.obj (op s)) (s.vert i) ⟶ E s (le_refl i)}
    (he : ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      (i : Fin (m + 1)), (e ⟨m, s.vert ∘ θ⟩ i).preWhisker (restrict D s θ) ≍ e s (θ i))
    {e' : ∀ (s : LabelledSimplex S.Obj) (i : Fin (s.len + 1)),
      identity (D.obj (op s)) (obj (s.vert i)) ⟶ E' s (le_refl i)}
    (he' : ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      (i : Fin (m + 1)), (e' ⟨m, s.vert ∘ θ⟩ i).preWhisker (restrict D s θ) ≍ e' s (θ i))
    {ι : UnitComparison F}
    {κ₀ : ∀ (v : Fin 1 → S.Obj) τ, IdentityCell (ι (v 0)) (e ⟨0, v⟩ 0) (e' ⟨0, v⟩ 0)
      (p ⟨0, v⟩ (le_refl 0)) τ}
    (h₀ : ∀ v, IdentityNatural (κ₀ v)) :
    ∃ κ : ∀ (s : LabelledSimplex S.Obj) (i : Fin (s.len + 1)) τ,
        IdentityCell (ι (s.vert i)) (e s i) (e' s i) (p s (le_refl i)) τ,
      (∀ (s : LabelledSimplex S.Obj) (i : Fin (s.len + 1)), IdentityNatural (κ s i)) ∧
      ∀ (s : LabelledSimplex S.Obj) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
        (i : Fin (m + 1)) (τ : D.obj (op s)),
        κ ⟨m, s.vert ∘ θ⟩ i ((restrict D s θ).obj τ) ≍ κ s (θ i) τ := by
  have h (s : LabelledSimplex S.Obj) (i : Fin (s.len + 1)) :=
    exists_pullIdentity (K := restrict D s (OrderHom.const (Fin 1) i)) (I₁ := E s (le_refl i))
      (I₁' := E' s (le_refl i)) (hE s (OrderHom.const (Fin 1) i) (le_refl 0))
      (hE' s (OrderHom.const (Fin 1) i) (le_refl 0)) (he s (OrderHom.const (Fin 1) i) 0)
      (he' s (OrderHom.const (Fin 1) i) 0) (hp s (OrderHom.const (Fin 1) i) (le_refl 0))
      (h₀ (s.vert ∘ OrderHom.const (Fin 1) i))
  choose κ h₁ h₂ using h
  exact ⟨κ, h₁, fun s m θ i τ => (h₂ ⟨m, s.vert ∘ θ⟩ i _).symm.trans (.trans
    (congr_arg_heq (κ₀ (s.vert ∘ OrderHom.const (Fin 1) (θ i))) (congrArg (fun R => R.obj τ)
      (restrict_comp_restrict D s θ (OrderHom.const (Fin 1) i)))) (h₂ s (θ i) τ))⟩

end StatementNotions.AlgebraicTrifunctor
