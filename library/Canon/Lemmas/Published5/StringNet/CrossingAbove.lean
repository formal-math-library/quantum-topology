import Canon.Lemmas.Published5.StringNet.CrossingGraph
import Canon.Published5.StringNet.Identity

/-!
# The strand above a loop around the annulus

Above the loop a strand that is crossed by a loop around the annulus is the strand alone.

## Main results

* `Published5.StringNet.identityGraph_agreeOutside_crossingGraph`: the graphs agree there.
-/

open CategoryTheory MonoidalCategory TensorCat Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]

/-- **Above the loop there is only the strand.** -/
theorem identityGraph_agreeOutside_crossingGraph (Y : DrinfeldCenter C) (X : C) :
    (identityGraph (onePoint ((DrinfeldCenter.forget C).obj Y))).AgreeOutside
      (crossingGraph Y X).toGraphData {y | y.2 ∈ Icc (-1 : ℝ) (1 / 2)} := by
  set P := (DrinfeldCenter.forget C).obj Y
  have hin : ∀ x y : ℝ, proj ⟨x, y⟩ ∈ {x : Cylinder | x.2 ∈ Icc (-1 : ℝ) (1 / 2)} ↔
      y ∈ Icc (-1 : ℝ) (1 / 2) := fun x y => Iff.rfl
  have h0 : ∀ t, (vertical 2 (-1) (0, P)).1 t = proj ⟨0, 2 - 3 * t⟩ := fun t => by
    change proj _ = _
    congr 1
    apply Complex.ext
    · simp [AffineMap.lineMap_apply]
    · simp [AffineMap.lineMap_apply]
      ring
  refine ⟨occursOutside_of_affine ?_ ?_, occursOutside_of_affine ?_ ?_⟩
  · intro e a b ha hab hb hn
    match e with
    | ⟨0, _⟩ =>
      have hb' : (vertical 2 (-1) (0, P)).1 b ∉ _ := hn b ⟨hab.le, le_rfl⟩
      rw [h0] at hb'
      have hb' : b < 1 / 2 := by
        by_contra h
        exact hb' ((hin _ _).2 ⟨by linarith, by linarith⟩)
      refine ⟨(0 : Fin 3), 0, 2, by norm_num, by linarith, by linarith, rfl, fun t ht => ?_⟩
      refine Eq.trans ?_ (h0 t).symm
      change proj ⟨0, 2 - 3 / 2 * (0 + 2 * t)⟩ = _
      congr 2
      ring
  · intro v hv
    match v with
    | ⟨0, _⟩ =>
      refine ⟨(0 : Fin 3), ?_, rfl, Limits.zero_comp, ?_⟩
      · refine Eq.trans ?_ (h0 0).symm
        change proj ⟨0, 2⟩ = _
        congr 2
        ring
      · intro i a hi
        match i with
        | 0 =>
          obtain rfl : ((0 : Fin 1), true) = a := Option.some.inj hi
          refine ⟨((0 : Fin 3), true), rfl, 2, by norm_num, fun t ht _ => ?_⟩
          refine Eq.trans ?_ (h0 t).symm
          change proj ⟨0, 2 - 3 / 2 * (2 * t)⟩ = _
          congr 2
          ring
        | i + 1 => exact nomatch (show (none : Option (Fin 1 × Bool)) = some a from hi)
    | ⟨1, _⟩ =>
      refine absurd ?_ (show (vertical 2 (-1) (0, P)).1 1 ∉ _ from hv)
      rw [h0]
      exact (hin _ _).2 (by norm_num)
  · intro e a b ha hab hb hn
    fin_cases e
    · refine ⟨(0 : Fin 1), 0, 1 / 2, by norm_num, by linarith, by linarith, rfl, fun t ht => ?_⟩
      refine (h0 _).trans ?_
      change _ = proj ⟨0, 2 - 3 / 2 * t⟩
      congr 2
      ring
    · exact absurd ((hin 0 (1 / 2 - 3 / 2 * a)).2 ⟨by linarith, by linarith⟩)
        (hn a ⟨le_rfl, hab.le⟩)
    · exact absurd ((hin _ _).2 (by norm_num)) (hn a ⟨le_rfl, hab.le⟩)
  · intro v hv
    fin_cases v
    · refine ⟨(0 : Fin 2), ?_, rfl, Limits.zero_comp, ?_⟩
      · refine (h0 _).trans ?_
        change _ = proj ⟨0, 2⟩
        congr 2
        ring
      · intro i a hi
        match i with
        | 0 =>
          obtain rfl : ((0 : Fin 3), true) = a := Option.some.inj hi
          refine ⟨((0 : Fin 1), true), rfl, 1 / 2, by norm_num, fun t ht _ => ?_⟩
          refine (h0 (1 / 2 * t)).trans ?_
          change _ = proj ⟨0, 2 - 3 / 2 * t⟩
          congr 2
          ring
        | i + 1 => exact nomatch (show (none : Option (Fin 3 × Bool)) = some a from hi)
    · exact absurd ((hin _ _).2 (by norm_num)) hv
    · exact absurd ((hin _ _).2 (by norm_num)) hv

end Published5.StringNet
