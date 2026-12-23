import Canon.Lemmas.FurtherNotions.StableMap.LineCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Graph

/-!
# Charts of the projective line at a rational point

The complement of a rational point of the projective line is an affine line, and so is that of
another one.  The coordinates of both charts are inverse to each other.

## Main definitions and results

* `SatakeTheory.Transforms.lineValue`: points of the affine line.
* `SatakeTheory.Transforms.exists_charts_projectiveLine`: the charts.
-/

noncomputable section

universe u

open CategoryTheory Opposite MvPolynomial FurtherNotions.StableMap
open AlgebraicGeometry AlgebraicGeometry.projectiveLine

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k]

/-- The point of the affine line with a given coordinate. -/
abbrev lineValue {B : CommAlgCat.{u} k} (t : B) : (algSpec (.of k)).obj (op B) ⟶ affineLine k :=
  (algSpec (.of k)).map (CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => t)).op

/-- **Charts of the projective line** around a rational point and on its complement. -/
theorem exists_charts_projectiveLine (b : Over.mk (𝟙 (Spec (.of k))) ⟶ projectiveLine k) :
    ∃ j j' : affineLine k ⟶ projectiveLine k, IsOpenImmersion j.left ∧ IsOpenImmersion j'.left ∧
      Set.range j.left = (Set.range b.left)ᶜ ∧
      (∀ B : CommAlgCat.{u} k, lineValue (0 : B) ≫ j' = Over.mkIdTerminal.from _ ≫ b) ∧
      ∀ (B : CommAlgCat.{u} k) (t t' : B), t * t' = 1 → lineValue t ≫ j = lineValue t' ≫ j' := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_opensRange_chart k).ge (Set.mem_univ (b.left (default : Spec (.of k)))))
  obtain ⟨c, hc⟩ := exists_eq_eval k b.left (Over.w b) hi
  have hj (l : Fin 2) : (chart k l ≫ shearMap c i) ≫ (projectiveLine k).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))) := by
    rw [Category.assoc, shearMap_hom, chart_hom]
  let j (l : Fin 2) : affineLine k ⟶ projectiveLine k :=
    Over.homMk (chart k l ≫ shearMap c i) (hj l)
  have hjl (l : Fin 2) : IsOpenImmersion (j l).left :=
    inferInstanceAs (IsOpenImmersion (chart k l ≫ shearMap c i))
  refine ⟨j (i + 1), j i, hjl _, hjl _, ?_, fun B => ?_, fun B t t' h => ?_⟩
  · rw [hc]
    exact range_chart_shearMap c i
  · refine Over.OverMorphism.ext ?_
    have h0 : (Over.mkIdTerminal.from ((algSpec (.of k)).obj (op B))).left =
        Spec.map (CommRingCat.ofHom (algebraMap k B)) :=
      (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from _))
    refine Eq.trans ?_ (congrArg (· ≫ b.left) h0).symm
    change linePoint k (0 : B) ≫ chart k i ≫ shearMap c i =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) ≫ b.left
    rw [chart_shearMap, hc, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map f ≫ chart k i) (CommRingCat.hom_ext
      (MvPolynomial.ringHom_ext (fun r => by simp) fun l => by simp))
  · refine Over.OverMorphism.ext ?_
    change linePoint k t ≫ chart k (i + 1) ≫ shearMap c i =
      linePoint k t' ≫ chart k i ≫ shearMap c i
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ shearMap c i) ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact (linePoint_chart_eq k ((mul_comm t' t).trans h)).symm
    · exact linePoint_chart_eq k h

end SatakeTheory.Transforms

end
