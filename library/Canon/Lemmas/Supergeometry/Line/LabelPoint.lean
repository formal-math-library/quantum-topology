import Canon.Lemmas.Supergeometry.Line.IntervalMaps
import Canon.Lemmas.Supergeometry.Line.LabelTheory

/-!
# Points and the twist of a set of labels

The twist of a set of `n` labels gives a point an algebra with a basis of `n` orthogonal
idempotents, and the field theory of a label takes the value one or zero at each of them.

## Main results

* `Supermanifold.exists_idempotents`
* `Supermanifold.LineBordism.value_delta_constLabels`
* `Supermanifold.connectedSpace_line`
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace Supermanifold

open ModuleSheaf LineBordism FiniteCovering

variable {F : Type} [Finite F]

/-- The function that is one on the labelling with the constant label `j` and zero elsewhere. -/
theorem LineBordism.value_delta_constLabels {S : Supermanifold.{0}} {Y₀ Y₁ : LineObject S}
    {B : LineBordism Y₀ Y₁} (h : ∀ s, Nonempty (B.CoreAt s)) (i j : F) :
    value le_rfl (B.constLabels i ⊤) (delta (B.constLabels j ⊤)) = truthValue S ⊤ (i = j) := by
  refine value_delta _ le_rfl (B.constLabels i ⊤) fun s => ⟨fun e => ?_, fun e => ?_⟩
  · exact congrFun (congrArg Subtype.val e) (h s).some
  · subst e
    rfl

/-- If the core of an object is connected over every parameter, then the algebra of the object for
the twist of a set of `n` labels has a basis of `n` orthogonal idempotents. -/
theorem exists_idempotents {S : Supermanifold.{0}} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X] {n : ℕ} (a : Fin n ≃ F)
    (A : LineObject.Over I X S) (h : ∀ s, ConnectedSpace (A.1.refl.CoreAt s)) :
    ∃ e : Fin n → ((labelTwist F I X).obj (Over.refl A)).sections ⊤, IsFrame _ e ∧
      ∀ i j, ((labelTwist F I X).glue (.reflLeft (Over.refl A))).app ⊤ (e i) (e j) =
        if i = j then e i else 0 := by
  have x : ∀ s, A.1.refl.CoreAt s := fun s => (h s).toNonempty.some
  refine ⟨fun i => delta (A.1.refl.constLabels (a i) ⊤), isFrame_delta fun t =>
    ⟨fun i j hij => a.injective (congrFun (congrArg Subtype.val hij) (x t)), fun l => ?_⟩,
    fun i j => ?_⟩
  · have : ConnectedSpace ((Over.refl A).toLineBordism.CoreAt t.1) := h t
    obtain ⟨i, hi⟩ := a.surjective (l.1 (x t))
    exact ⟨i, Subtype.ext (funext fun y => hi.trans (l.2.apply_eq_of_preconnectedSpace _ _))⟩
  · by_cases hij : i = j
    · subst hij
      refine Eq.trans ?_ (if_pos rfl).symm
      exact mul_delta (r₂ := (isGluing_reflLeft A.1.refl).onSecond)
        (r₁ := (isGluing_reflLeft A.1.refl).onFirst)
        (fun s l l' hl => congrArg Prod.fst hl) (A.1.refl.constLabels (a i) ⊤)
    · refine Eq.trans ?_ (if_neg hij).symm
      exact mul_delta_eq_zero fun t l h₂ h₁ => hij (a.injective
        ((congrFun (congrArg Subtype.val h₂) (x t)).symm.trans
          (congrFun (congrArg Subtype.val h₁) (x t))))

/-- The core of the line is a single point over every parameter. -/
theorem connectedSpace_line {p : ℕ} (q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) (s : W) :
    ConnectedSpace ((line q W).refl.CoreAt s) := by
  have e (x : (line q W).refl.CoreAt s) : initialLast p x.1.1.1 = (s.1, 0) :=
    Prod.ext (congrArg Subtype.val ((proj_productLine (q := q) x.1.1).symm.trans x.2))
      (range_incl_line.subset ((core_refl (line q W)).subset x.1.2))
  have : Subsingleton ((line q W).refl.CoreAt s) := ⟨fun x y => Subtype.ext
    (Subtype.ext (Subtype.ext ((initialLast p).injective ((e x).trans (e y).symm))))⟩
  obtain ⟨x, hx, hs⟩ := exists_zero (q := q) s
  have : Nonempty ((line q W).refl.CoreAt s) :=
    ⟨⟨⟨x, (core_refl (line q W)).superset hx⟩, (proj_productLine (q := q) x).trans hs⟩⟩
  infer_instance

end Supermanifold

end
