import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.IdempotentCompletion
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Shift
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Mat
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The additive idempotent completion of a presented linear 2-category

Formal direct sums and direct summands are adjoined to each category of 1-arrows. Horizontal
composition and shifts extend to the completion.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

variable {lam mu nu : X}

instance : Limits.HasBinaryBiproducts (Completion S lam mu) :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

namespace ShiftedPath

variable {F F' : S.ShiftedPath mu nu} {G G' : S.ShiftedPath lam mu}

lemma hcompHom_add_left (f f' : F ⟶ F') (g : G ⟶ G') :
    hcompHom (f + f') g = hcompHom f g + hcompHom f' g :=
  LinearMap.map_add₂ (horizontal (S := S) _ _) f f' g

lemma hcompHom_add_right (f : F ⟶ F') (g g' : G ⟶ G') :
    hcompHom f (g + g') = hcompHom f g + hcompHom f g' :=
  map_add (horizontal (S := S) _ _ f) g g'

@[simp] lemma hcompHom_zero_left (g : G ⟶ G') : hcompHom (0 : F ⟶ F') g = 0 :=
  LinearMap.map_zero₂ (horizontal (S := S) _ _) g

@[simp] lemma hcompHom_zero_right (f : F ⟶ F') : hcompHom f (0 : G ⟶ G') = 0 :=
  map_zero (horizontal (S := S) _ _ f)

lemma hcompHom_sum_sum {α β : Type*} (s : Finset α) (t : Finset β) (f : α → (F ⟶ F'))
    (g : β → (G ⟶ G')) :
    hcompHom (∑ a ∈ s, f a) (∑ b ∈ t, g b) = ∑ a ∈ s, ∑ b ∈ t, hcompHom (f a) (g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hcompHom_add_left, ih]
    congr 1
    clear ih ha
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, hcompHom_add_right, ih]

end ShiftedPath

/-- Horizontal composition of formal direct sums. -/
def hcompMat (M : Mat_ (S.ShiftedPath mu nu)) (N : Mat_ (S.ShiftedPath lam mu)) :
    Mat_ (S.ShiftedPath lam nu) :=
  { ι := M.ι × N.ι, X := fun p => (M.X p.1).hcomp (N.X p.2) }

/-- Horizontal composition of matrices of 2-arrows. -/
def hcompMatHom {M M' : Mat_ (S.ShiftedPath mu nu)} {N N' : Mat_ (S.ShiftedPath lam mu)}
    (f : M ⟶ M') (g : N ⟶ N') : hcompMat M N ⟶ hcompMat M' N' :=
  fun p q => ShiftedPath.hcompHom (f p.1 q.1) (g p.2 q.2)

set_option backward.isDefEq.respectTransparency false in
lemma hcompMatHom_id (M : Mat_ (S.ShiftedPath mu nu)) (N : Mat_ (S.ShiftedPath lam mu)) :
    hcompMatHom (𝟙 M) (𝟙 N) = 𝟙 (hcompMat M N) := by
  classical
  ext ⟨a, b⟩ ⟨a', b'⟩
  show ShiftedPath.hcompHom ((𝟙 M : M ⟶ M) a a') ((𝟙 N : N ⟶ N) b b') = _
  by_cases ha : a = a'
  · subst ha
    by_cases hb : b = b'
    · subst hb
      simp [hcompMat]
    · simp [hb, hcompMat]
  · simp [ha, hcompMat]

lemma hcompMatHom_comp {M M' M'' : Mat_ (S.ShiftedPath mu nu)}
    {N N' N'' : Mat_ (S.ShiftedPath lam mu)} (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N')
    (g' : N' ⟶ N'') :
    hcompMatHom (f ≫ f') (g ≫ g') = hcompMatHom f g ≫ hcompMatHom f' g' := by
  ext ⟨a, b⟩ ⟨a'', b''⟩
  show ShiftedPath.hcompHom ((f ≫ f') a a'') ((g ≫ g') b b'') = _
  rw [Mat_.comp_apply, Mat_.comp_apply, ShiftedPath.hcompHom_sum_sum]
  refine Eq.trans ?_ (Eq.trans (Fintype.sum_prod_type _).symm
    (Mat_.comp_apply (hcompMatHom f g) (hcompMatHom f' g') (a, b) (a'', b'')).symm)
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    ShiftedPath.hcompHom_comp _ _ _ _

lemma hcompMatHom_add_left {M M' : Mat_ (S.ShiftedPath mu nu)} {N N' : Mat_ (S.ShiftedPath lam mu)}
    (f f' : M ⟶ M') (g : N ⟶ N') :
    hcompMatHom (f + f') g = hcompMatHom f g + hcompMatHom f' g := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  exact ShiftedPath.hcompHom_add_left (f a a') (f' a a') (g b b')

lemma hcompMatHom_add_right {M M' : Mat_ (S.ShiftedPath mu nu)} {N N' : Mat_ (S.ShiftedPath lam mu)}
    (f : M ⟶ M') (g g' : N ⟶ N') :
    hcompMatHom f (g + g') = hcompMatHom f g + hcompMatHom f g' := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  exact ShiftedPath.hcompHom_add_right (f a a') (g b b') (g' b b')

namespace Completion

/-- Horizontal composition of 1-arrows of the completion.



-/
def hcomp (F : Completion S mu nu) (G : Completion S lam mu) : Completion S lam nu :=
  ⟨hcompMat F.X G.X, hcompMatHom F.p G.p, by rw [← hcompMatHom_comp, F.idem, G.idem]⟩

/-- Horizontal composition of 2-arrows of the completion. -/
def hcompMap {F F' : Completion S mu nu} {G G' : Completion S lam mu} (f : F ⟶ F') (g : G ⟶ G') :
    hcomp F G ⟶ hcomp F' G' :=
  ⟨hcompMatHom f.f g.f, by
    show hcompMatHom F.p G.p ≫ hcompMatHom f.f g.f ≫ hcompMatHom F'.p G'.p = _
    rw [← hcompMatHom_comp, ← hcompMatHom_comp, f.comm, g.comm]⟩

lemma hcompMap_id (F : Completion S mu nu) (G : Completion S lam mu) :
    hcompMap (𝟙 F) (𝟙 G) = 𝟙 (hcomp F G) :=
  rfl

lemma hcompMap_comp {F F' F'' : Completion S mu nu} {G G' G'' : Completion S lam mu}
    (f : F ⟶ F') (f' : F' ⟶ F'') (g : G ⟶ G') (g' : G' ⟶ G'') :
    hcompMap (f ≫ f') (g ≫ g') = hcompMap f g ≫ hcompMap f' g' :=
  Karoubi.hom_ext _ _ (hcompMatHom_comp f.f f'.f g.f g'.f)

lemma hcompMap_add_left {F F' : Completion S mu nu} {G G' : Completion S lam mu}
    (f f' : F ⟶ F') (g : G ⟶ G') : hcompMap (f + f') g = hcompMap f g + hcompMap f' g :=
  Karoubi.hom_ext _ _ (hcompMatHom_add_left f.f f'.f g.f)

lemma hcompMap_add_right {F F' : Completion S mu nu} {G G' : Completion S lam mu}
    (f : F ⟶ F') (g g' : G ⟶ G') : hcompMap f (g + g') = hcompMap f g + hcompMap f g' :=
  Karoubi.hom_ext _ _ (hcompMatHom_add_right f.f g.f g'.f)

/-- Composition with a fixed 1-arrow on the left. -/
def leftComposition (F : Completion S mu nu) : Completion S lam mu ⥤ Completion S lam nu where
  obj G := hcomp F G
  map g := hcompMap (𝟙 F) g
  map_id G := hcompMap_id F G
  map_comp g g' := by rw [← hcompMap_comp, Category.id_comp]

/-- Composition with a fixed 1-arrow on the right. -/
def rightComposition (G : Completion S lam mu) : Completion S mu nu ⥤ Completion S lam nu where
  obj F := hcomp F G
  map f := hcompMap f (𝟙 G)
  map_id F := hcompMap_id F G
  map_comp f f' := by rw [← hcompMap_comp, Category.id_comp]

instance (F : Completion S mu nu) :
    (leftComposition (S := S) (lam := lam) F).Additive where
  map_add {_ _ g g'} := hcompMap_add_right (𝟙 F) g g'

instance (G : Completion S lam mu) :
    (rightComposition (S := S) (nu := nu) G).Additive where
  map_add {_ _ f f'} := hcompMap_add_left f f' (𝟙 G)

end Completion

namespace ShiftedPath

/-- The shift by `n` as a self-equivalence, with inverse the shift by `-n`. -/
def shiftEquivalence (n : Γ) : S.ShiftedPath lam mu ≌ S.ShiftedPath lam mu :=
  CategoryTheory.Equivalence.mk (shiftFunctor n) (shiftFunctor (-n))
    ((shiftFunctorCompIso n (-n) 0 (add_neg_cancel n) ≪≫ shiftFunctorZeroIso).symm)
    (shiftFunctorCompIso (-n) n 0 (neg_add_cancel n) ≪≫ shiftFunctorZeroIso)

instance (n : Γ) : (shiftEquivalence (S := S) (lam := lam) (mu := mu) n).functor.Additive :=
  inferInstanceAs (shiftFunctor (S := S) (lam := lam) (mu := mu) n).Additive

end ShiftedPath

/-- The shift of the grading by `n` as a self-equivalence of the completion. -/
def Completion.shiftEquivalence (n : Γ) : Completion S lam mu ≌ Completion S lam mu :=
  (ShiftedPath.shiftEquivalence n).mapKaroubiMat

instance (n : Γ) :
    (Completion.shiftEquivalence (S := S) (lam := lam) (mu := mu) n).functor.Additive :=
  inferInstanceAs
    (ShiftedPath.shiftEquivalence (S := S) (lam := lam) (mu := mu) n).mapKaroubiMat.functor.Additive

/-- The 1-arrow with its grading shifted by `n`.


-/
abbrev Completion.shiftBy (n : Γ) (F : Completion S lam mu) : Completion S lam mu :=
  (Completion.shiftEquivalence n).functor.obj F

end TwoPresentation

end Canon
