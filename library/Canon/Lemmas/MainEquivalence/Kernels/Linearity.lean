import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Linearity of functors with kernels

Let `a : X ⥤ H` and `b : Y ⥤ H` be monoidal functors and `K` an object of `H`.  To `x` belongs the
object `y` with a universal arrow from `a x ⊗ K` to `b y`.  With pullbacks of sheaves as functors
this is pullback, tensor product with the kernel `K` and pushforward.  It commutes with tensor
products with objects that have the same image in `H`, when the projection formula holds.

## Main results

* `CategoryTheory.KernelFunctor.nonempty_tensorLeft_iso`: tensor products.
-/

noncomputable section

namespace CategoryTheory.KernelFunctor

open MonoidalCategory Functor.LaxMonoidal Functor.IsUniversalArrowTo

variable {X Y H : Type*} [Category* X] [Category* Y] [Category* H] [MonoidalCategory X]
  [MonoidalCategory Y] [MonoidalCategory H] {a : X ⥤ H} [a.Monoidal] {b : Y ⥤ H} [b.Monoidal]
  {K : H} {Φ : X ⥤ Y} {M : X} {N : Y}

/-- **Functors with kernels are linear.** -/
theorem nonempty_tensorLeft_iso (e : a.obj M ≅ b.obj N) {η : a ⋙ tensorRight K ⟶ Φ ⋙ b}
    (hη : ∀ A, b.IsUniversalArrowTo (η.app A))
    (hη' : ∀ A, b.IsUniversalArrowTo (b.obj N ◁ η.app A ≫ μ b N (Φ.obj A))) :
    Nonempty (tensorLeft M ⋙ Φ ≅ Φ ⋙ tensorLeft N) := by
  let t : tensorLeft (a.obj M) ⋙ tensorRight K ≅ tensorRight K ⋙ tensorLeft (a.obj M) :=
    NatIso.ofComponents fun A => α_ _ A K
  let s : tensorLeft M ⋙ a ⋙ tensorRight K ≅ (a ⋙ tensorRight K) ⋙ tensorLeft (b.obj N) :=
    Functor.isoWhiskerRight (Functor.Monoidal.commTensorLeft a M).symm (tensorRight K) ≪≫
      Functor.isoWhiskerLeft a t ≪≫
        Functor.isoWhiskerLeft (a ⋙ tensorRight K) ((tensoringLeft H).mapIso e)
  obtain ⟨r, -⟩ := exists_natIso s (J := tensorLeft M ⋙ Φ) (J' := Φ ⋙ tensorLeft N)
    (η := (Functor.whiskerLeft (tensorLeft M) η : _ ⟶ (tensorLeft M ⋙ Φ) ⋙ b)) (fun A => hη _)
    (η' := (Functor.whiskerRight η (tensorLeft (b.obj N)) ≫
      Functor.whiskerLeft Φ (Functor.Monoidal.commTensorLeft b N).hom :
        _ ⟶ (Φ ⋙ tensorLeft N) ⋙ b)) hη'
  exact ⟨r⟩

end CategoryTheory.KernelFunctor

end
