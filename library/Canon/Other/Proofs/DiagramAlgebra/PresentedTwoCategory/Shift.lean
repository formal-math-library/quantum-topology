import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Horizontal
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Shifts in a presented graded 2-category

Shifting is a self-equivalence of each category of 1-arrows.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

/-- A 2-arrow read in an equal degree. -/
def castDegree {lam : X} {x y : List L} {m n : Γ} (h : m = n) :
    S.TwoHom lam x y m →ₗ[k] S.TwoHom lam x y n :=
  Submodule.mapQ _ _ (Submodule.inclusion (by rw [h])) fun _ ha => ha

@[simp] lemma castDegree_mk {lam : X} {x y : List L} {m n : Γ} (h : m = n)
    (a : S.quiver.homogeneousDiagrams k lam x y m) :
    castDegree (S := S) h (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨a.1, h ▸ a.2⟩ :=
  rfl

namespace ShiftedPath

variable {lam mu nu : X}

lemma ext' {M N : S.ShiftedPath lam mu} (h : M.path = N.path) (h' : M.shift = N.shift) : M = N := by
  cases M; cases N
  cases h; cases h'
  rfl

lemma mk_comp_eqToHom {M N M' N' : S.ShiftedPath lam mu} (hM : M = M') (hN : N = N')
    {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam M'.path N'.path (M'.shift - N'.shift)) (h : a = b)
        :
    homMk (M := M) (N := N) a ha ≫ eqToHom hN = eqToHom hM ≫ homMk b hb := by
  cases hM; cases hN; cases h
  simp

variable (n : Γ)

/-- The functor that shifts the grading of every 1-arrow by `n`: it sends a shift `t` to `t + n`
and does not change diagrams.

-/
def shiftFunctor : S.ShiftedPath lam mu ⥤ S.ShiftedPath lam mu where
  obj M := M.shiftBy n
  map f := castDegree (by simp [shiftBy]) f
  map_id M := rfl
  map_comp f g := by
    induction f using Submodule.Quotient.induction_on with
    | H a =>
      induction g using Submodule.Quotient.induction_on with
      | H b => rfl

instance : (shiftFunctor (S := S) (lam := lam) (mu := mu) n).Additive where
  map_add {_ _ f g} := map_add (castDegree (S := S) _) f g

variable {n}

lemma shiftBy_shiftBy (m : Γ) {l : Γ} (h : m + n = l) (M : S.ShiftedPath lam mu) :
    (M.shiftBy m).shiftBy n = M.shiftBy l :=
  ext' rfl (by simp [shiftBy, ← h, add_assoc])

lemma shiftBy_zero (M : S.ShiftedPath lam mu) : M.shiftBy 0 = M :=
  ext' rfl (by simp [shiftBy])

lemma shiftFunctor_obj_obj (m n l : Γ) (h : m + n = l) (M : S.ShiftedPath lam mu) :
    (shiftFunctor n).obj ((shiftFunctor m).obj M) = (shiftFunctor l).obj M :=
  shiftBy_shiftBy m h M

lemma shiftFunctor_zero_obj (M : S.ShiftedPath lam mu) : (shiftFunctor 0).obj M = M :=
  shiftBy_zero M

lemma shiftFunctor_map_map (m n l : Γ) (h : m + n = l) {M N : S.ShiftedPath lam mu} (f : M ⟶ N) :
    (shiftFunctor n).map ((shiftFunctor m).map f) ≫ eqToHom (shiftFunctor_obj_obj m n l h N) =
      eqToHom (shiftFunctor_obj_obj m n l h M) ≫ (shiftFunctor l).map f := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    exact mk_comp_eqToHom (M := (M.shiftBy m).shiftBy n) (N := (N.shiftBy m).shiftBy n)
      (M' := M.shiftBy l) (N' := N.shiftBy l) (a := a.1) (b := a.1)
      (shiftBy_shiftBy m h M) (shiftBy_shiftBy m h N)
      (by simp [shiftBy]) (by simp [shiftBy]) rfl

lemma shiftFunctor_zero_map {M N : S.ShiftedPath lam mu} (f : M ⟶ N) :
    (shiftFunctor 0).map f ≫ eqToHom (shiftFunctor_zero_obj N) =
      eqToHom (shiftFunctor_zero_obj M) ≫ f := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    exact mk_comp_eqToHom (M := M.shiftBy 0) (N := N.shiftBy 0) (M' := M) (N' := N)
      (a := a.1) (b := a.1) (shiftBy_zero M) (shiftBy_zero N)
      (by simp [shiftBy]) a.2 rfl

/-- Shifting by `m` and then by `n` is shifting by their sum. -/
def shiftFunctorCompIso (m n l : Γ) (h : m + n = l) :
    shiftFunctor (S := S) (lam := lam) (mu := mu) m ⋙ shiftFunctor n ≅ shiftFunctor l :=
  NatIso.ofComponents (fun M => eqToIso (shiftFunctor_obj_obj m n l h M))
    fun f => shiftFunctor_map_map m n l h f

/-- Shifting by zero is the identity. -/
def shiftFunctorZeroIso : shiftFunctor (S := S) (lam := lam) (mu := mu) 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => eqToIso (shiftFunctor_zero_obj M))
    fun f => shiftFunctor_zero_map f

end ShiftedPath

end TwoPresentation

end Canon
