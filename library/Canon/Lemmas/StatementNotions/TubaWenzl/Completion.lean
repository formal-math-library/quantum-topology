/-
Generic parameters have a power category.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelRegular
import Canon.Lemmas.KazhdanWenzl.BCD.Completion.PowerModel
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Layers
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Closing
import Canon.Lemmas.StatementNotions.TubaWenzl.CornerSemisimple
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericParameters

/-!
# Categories with generic parameters

* `StatementNotions.IsGeneric.hasPowerCategory_of_span`: a small category of tangles with a
  nondegenerate trace and generic parameters has a semisimple completion.
-/

namespace StatementNotions

open CategoryTheory MonoidalCategory TubaWenzl KazhdanWenzl

universe v u

section

variable {D : Type} [SmallCategory D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] {P : Param ℂ} {x : D}
  {p : ExactPairing x x} {T : Tower P fun n => End (lpow x n)}

/-- A small braided category whose objects are the powers of one object, whose morphisms are
combinations of tangles and whose trace is nondegenerate, with generic parameters, has a
semisimple completion. -/
theorem IsGeneric.hasPowerCategory_of_span (hP : IsGeneric P) (hT : T.IsPowerTower p 1)
    (hnd : T.IsNondegenerate) (hspan : ∀ n m, Submodule.span ℂ {f | IsTangleValue p n m f} = ⊤)
    (hx : ∀ Y : D, ∃ n, Nonempty (Y ≅ lpow x n))
    (hcomp : ∀ {a b : D} (f : a ⟶ b), f ≠ 0 → ∃ g : b ⟶ a, f ≫ g ≠ 0) :
    HasPowerCategory.{v, u} P := by
  have hgen := hT.genHom_surjective_of_span one_ne_zero fun n => hspan n n
  have hfin := hT.finite_hom_of_span one_ne_zero hspan
  obtain ⟨K⟩ := Tower.exists_cornerRule (T.isGenerated_of_surjective hgen) hnd
    (hP.isRegular_univ.walkRule two_ne_zero)
  refine exists_completion_powerTower ℂ hT hnd hgen hx
    (fun m m' h => Tower.IsPowerTower.eq_zero_of_span (hspan m m') h) (fun a b => ?_)
    (fun a f => ?_) hcomp
  · obtain ⟨n, ⟨e⟩⟩ := hx a
    obtain ⟨m, ⟨e'⟩⟩ := hx b
    have := hfin n m
    exact Module.Finite.equiv (Linear.homCongr ℂ e e').symm
  · obtain ⟨n, ⟨e⟩⟩ := hx a
    have : Module.Finite ℂ (End (lpow x n)) := hfin n n
    have := isSemisimpleRing_of_cornerRule K n
    obtain ⟨b, hb⟩ := TensorCat.exists_mul_mul_eq_of_isSemisimpleRing
      (R := End (lpow x n)) (e.inv ≫ f ≫ e.hom)
    refine ⟨e.hom ≫ b ≫ e.inv, ?_⟩
    have h := congrArg (fun t : lpow x n ⟶ lpow x n => e.hom ≫ t ≫ e.inv) hb
    simpa [End.mul_def] using h

end

end StatementNotions
