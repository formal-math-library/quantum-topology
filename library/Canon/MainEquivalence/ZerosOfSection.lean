import Canon.Lemmas.ClassicalLanglands.GraphsIdeal
import Canon.MainEquivalence.LinePush

/-!
# The zeros of a section of a line

A section of a line on `X × S` has the zeros `x i : S ⟶ X`, counted with multiplicities, if the
ideal that it generates is the product of the ideals of their graphs. The order of the zeros does
not matter, and they are kept by changes of `S`.

## Main definition

* `MainEquivalence.SectionOfLine.HasZeros`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands

namespace MainEquivalence

variable {k : Type u} [CommRing k]

variable (k) in
/-- The ideal of zero on the affine line. -/
def lineZero : (lineMonoid k).left.IdealSheafData :=
  .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso (.of (AddMonoidAlgebra k ℕ))).inv (.single 1 1)})

namespace SectionOfLine

variable {X S S' : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) (X ⊗ S)}
  {ι : Type*} [Fintype ι] {s : SectionOfLine L} {x : ι → (S ⟶ X)}

variable (s x) in
/-- The section `s` has the zeros `x`, counted with multiplicities: on the frames of the line the
function of `s` generates the product of the ideals of their graphs. -/
def HasZeros : Prop :=
  (graphsIdeal x).comap L.proj.left = (lineZero k).comap s.toFun.left

/-- The order of the zeros does not matter. -/
theorem HasZeros.comp_equiv (h : s.HasZeros x) (e : ι ≃ ι) : s.HasZeros (x ∘ e) := by
  refine Eq.trans (congrArg (fun I : Scheme.IdealSheafData _ => I.comap L.proj.left) ?_) h
  exact e.prod_comp fun i => (Limits.pullback.lift (x i).left (𝟙 S.left) (by simp)).ker

/-- Changes of the base keep the zeros. -/
theorem HasZeros.pullback [IsSeparated X.hom] (h : s.HasZeros x) (a : S' ⟶ S) :
    (s.pullback (X ◁ a)).HasZeros fun i => a ≫ x i := by
  have e : (X ◁ a).left = testMap a := rfl
  have h' := congrArg (fun I => I.comap (L.pullbackFst (X ◁ a)).left) h
  simp only [← Scheme.IdealSheafData.comap_comp, ← Over.comp_left] at h'
  rw [L.pullbackFst_proj, Over.comp_left, Scheme.IdealSheafData.comap_comp] at h'
  rw [HasZeros, ← comap_graphsIdeal, ← e]
  exact h'

end SectionOfLine

end MainEquivalence

end
