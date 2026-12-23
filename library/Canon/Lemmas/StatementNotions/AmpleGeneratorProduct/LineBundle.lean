import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TensorTrivialPullback
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Line bundles on a stack and isomorphisms

## Main results

* `StatementNotions.isLineBundle_of_iso`: modules isomorphic to a line bundle.
* `StatementNotions.isLineBundle_foldr_tensor`: tensor products of lists of line bundles.
* `StatementNotions.nonempty_tensor_const_iso`: a line bundle times the structure sheaf.
* `StatementNotions.nonempty_iso_of_field`: line bundles on the spectrum of a field.
-/

universe u v w

open CategoryTheory AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L M : StackModule π}

/-- A module isomorphic to a line bundle is one. -/
theorem isLineBundle_of_iso (e : L ≅ M) (hM : M.IsLineBundle) : L.IsLineBundle :=
  ⟨fun y => (hM.isLocallyFree y).of_iso (isoApp e y).symm⟩

/-- A tensor product of a list of line bundles is a line bundle. -/
theorem isLineBundle_foldr_tensor (l : List (StackModule π)) (hl : ∀ L ∈ l, L.IsLineBundle) :
    (l.foldr tensor (const π (structureModule B))).IsLineBundle := by
  induction l with
  | nil => exact isLineBundle_const π (isLocallyFreeOfRank_one_structureModule B)
  | cons L l h =>
    rw [List.foldr_cons]
    exact (hl L (by simp)).tensor (h fun M hM => hl M (by simp [hM]))

/-- A line bundle times the structure sheaf. -/
theorem nonempty_tensor_const_iso (hL : L.IsLineBundle) :
    Nonempty (L.tensor (const π (structureModule B)) ≅ L) := by
  have hO := isLineBundle_const π (isLocallyFreeOfRank_one_structureModule B)
  refine ((hL.tensor hO).class_eq_iff hL).1 ?_
  rw [IsLineBundle.class_eq_mul (hL.tensor hO) hL hO (Iso.refl _)]
  exact mul_eq_left.2 (constClass_structureModule π)

section Field

variable {k : Type u} [Field k]

/-- Line bundles on the spectrum of a field are isomorphic. -/
theorem nonempty_iso_of_field {M N : (Spec (CommRingCat.of k)).Modules}
    (hM : IsLocallyFreeOfRank 1 M) (hN : IsLocallyFreeOfRank 1 N) : Nonempty (M ≅ N) := by
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  refine (Scheme.LineClass.mk_eq_mk_iff (hL := isInvertible_of_rank_one hM)
    (hM := isInvertible_of_rank_one hN)).1 ?_
  rw [Scheme.LineClass.eq_one_of_subsingleton (Scheme.LineClass.mk M _),
    Scheme.LineClass.eq_one_of_subsingleton (Scheme.LineClass.mk N _)]

open Limits in
/-- The zero module is no line bundle. -/
theorem not_isLocallyFreeOfRank_one_of_isZero {M : (Spec (CommRingCat.of k)).Modules}
    (hM : IsZero M) : ¬ IsLocallyFreeOfRank 1 M := fun h => by
  obtain ⟨e⟩ := nonempty_iso_of_field h (isLocallyFreeOfRank_one_structureModule _)
  have h₁ := congr(($(e.inv_hom_id)).app ⊤ (1 : Γ(Spec (CommRingCat.of k), ⊤)))
  rw [hM.eq_of_src e.hom 0, comp_zero] at h₁
  exact one_ne_zero (α := Γ(Spec (CommRingCat.of k), ⊤)) h₁.symm

open Limits ZeroObject in
/-- A product with the zero module is zero. -/
theorem isZero_zero_tensorObj {X : Scheme.{u}} (M : X.Modules) : IsZero (tensorObj 0 M) :=
  (IsZero.iff_id_eq_zero _).2 <| tensorObj_hom_ext fun U m n => by
    have hm : m = 0 := congrArg (fun φ : (0 : X.Modules) ⟶ 0 => φ.app U m)
      ((isZero_zero _).eq_of_src (𝟙 _) 0)
    have hn : tmul (0 : Γ((0 : X.Modules), U)) n = 0 :=
      (congrArg (tmulLinear _ M U) (TensorProduct.zero_tmul _ n)).trans (map_zero _)
    rw [hm, hn, map_zero, map_zero]

end Field

end StatementNotions
