import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadLabels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedSheaves
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.Actions

/-!
# Modules with symmetric labels as sheaves with an action

Let objects over operators of Hecke actions be read as sheaves on spaces with points.  A module on
which the permutations of its labels act is a sheaf with an action of the permutations, and so of
each group that maps to them.

## Main definitions

* `SatakeTheory.MainEquivalence.BundleRead.actedSheaf`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
  InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence.BundleRead

open CommonSlots (changeLabels)

private theorem inv_eq_of_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {a b : C}
    {s₂ : a ⟶ b} [IsIso s₂] {c d : D} {s₁ : F.obj b ⟶ d} [IsIso s₁] {s₃ : c ⟶ d} [IsIso s₃]
    (e : c = F.obj a) (h : s₃ = eqToHom e ≫ F.map s₂ ≫ s₁) (e' : F.obj a = c) :
    inv s₃ = inv s₁ ≫ F.map (inv s₂) ≫ eqToHom e' := by
  subst e
  rw [IsIso.inv_eq_of_hom_inv_id]
  simp [h]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G P Z I} {n : ℕ} {H : Type*}
  [Group H] (π : H →* Equiv.Perm (Fin n))

/-- Equal maps of modules give equal maps of sheaves. -/
theorem sheafHom_congr {m : ℕ} {M : ℳ m} {N : ℳ n} {φ : Fin m → Fin n}
    {f f' : (T.module m).obj M ⟶ (T.module n).obj N} (h : f = f')
    (hf : P.IsHomLift (changeLabels φ).1 f) (hf' : P.IsHomLift (changeLabels φ).1 f') :
    sheafHom hf = sheafHom hf' := by
  subst h
  rfl

omit [CharZero k] in
/-- The permutations of the points. -/
theorem relabel_mul (σ τ : H) : G.relabel (π σ) ≫ G.relabel (π τ) = G.relabel (π (σ * τ)) := by
  rw [map_mul]
  exact (G.relabel_comp (π τ) (π σ)).symm

variable (Y : Deck.ActedOver P fun σ : Equiv.Perm (Fin n) => (changeLabels.{u} ⇑σ⁻¹).1)

variable {L : ℳ n} (j : Y.obj ≅ (T.module n).obj L)
  (hj : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) j.hom)

include hj in
/-- The action as maps over the permutations of the labels. -/
theorem isStronglyCocartesian_move (σ : Equiv.Perm (Fin n)) :
    P.IsStronglyCocartesian (changeLabels ⇑σ).1 (j.inv ≫ (Y.move σ⁻¹).hom ≫ j.hom) := by
  have h₁ := Y.isHomLift_move σ⁻¹
  rw [inv_inv] at h₁
  have h₂ : P.IsHomLift (changeLabels ⇑σ).1 (j.inv ≫ (Y.move σ⁻¹).hom ≫ j.hom) :=
    (h₁.comp_right_id hj).comp_left_id (IsHomLift.lift_id_inv P (moduleObject.{u + 1} n) j)
  exact @Functor.IsStronglyCocartesian.of_iso _ _ _ _ P _ _ _ _ _ (j.symm ≪≫ Y.move σ⁻¹ ≪≫ j) h₂

/-- **Modules with symmetric labels** are read as sheaves with an action. -/
def actedSheaf : ActedSheaf (relabel_mul (G := G) π) where
  obj := (I n).obj L
  move σ := (@asIso _ _ _ _ _ (isIso_sheafHom (isStronglyCocartesian_move Y j hj (π σ)))).symm
  move_mul σ τ := by
    have h₁ := isStronglyCocartesian_move Y j hj (π σ)
    have h₂ := isStronglyCocartesian_move Y j hj (π τ)
    have h₃ := isStronglyCocartesian_move Y j hj (π (σ * τ))
    have e : j.inv ≫ (Y.move (π (σ * τ))⁻¹).hom ≫ j.hom =
        (j.inv ≫ (Y.move (π τ)⁻¹).hom ≫ j.hom) ≫ j.inv ≫ (Y.move (π σ)⁻¹).hom ≫ j.hom := by
      rw [map_mul, mul_inv_rev, Y.move_mul]
      simp
    have h₄ : P.IsHomLift (changeLabels ⇑(π (σ * τ))).1
        ((j.inv ≫ (Y.move (π τ)⁻¹).hom ≫ j.hom) ≫ j.inv ≫ (Y.move (π σ)⁻¹).hom ≫ j.hom) :=
      e ▸ h₃.toIsHomLift
    have hπ (i : Fin n) : π σ (π τ i) = π (σ * τ) i := (DFunLike.congr_fun (map_mul π σ τ) i).symm
    have := isIso_sheafHom h₁
    have := isIso_sheafHom h₂
    have := isIso_sheafHom h₃
    exact inv_eq_of_eq (F := G.pullSheaves (π σ)) (G.pullSheaves_comp hπ ((I n).obj L))
      ((sheafHom_congr e _ h₄).trans (sheafHom_comp hπ h₂.toIsHomLift h₁.toIsHomLift h₄)) _

end SatakeTheory.MainEquivalence.BundleRead
