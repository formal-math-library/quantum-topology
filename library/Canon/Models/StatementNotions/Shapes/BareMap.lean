/-
The map of a bare born annulus.
-/
import Canon.Models.StatementNotions.Shapes.Carried
import Canon.Models.StatementNotions.Shapes.LayerDiagrams

/-!
# The bare annulus

A bare annulus with short straight ends is carried to the one along its arc, so all of them give
one map, whatever the length of the ends.

## Main definitions and results

* `Lasagna.Shape.endWidth`: how short the ends have to be.
* `Lasagna.Theory.bareMap`: the map of a bare annulus.
* `Lasagna.Theory.totalMap_eq_bareMap`: every bare layer with short ends gives it.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)
  (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

namespace Shape

/-- The length below which straight ends are short for an annulus born in this cable. -/
def endWidth : ℝ := (exists_straightening k i T).choose

/-- Short ends are shorter than a quarter. -/
theorem endWidth_spec : 0 < endWidth T k i ∧ endWidth T k i ≤ 1 / 4 :=
  ⟨(exists_straightening k i T).choose_spec.1, (exists_straightening k i T).choose_spec.2.1⟩

/-- **The layer of a bare annulus.** -/
theorem exists_bareLayer {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)),
      (∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
      D.surface.HasShape T (bareShape k i ε (1 / 2)) :=
  exists_bornLayer T k i (by norm_num) hε hε' le_rfl (by norm_num) (constPath k)
    (fun _ => contDiff_const) id (fun _ => ⟨rfl, rfl⟩) surjective_id (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ h e => Strand.point_injective h e)
    fun a ha _ _ _ hs => bornArc_ne_point k i a ha hs

/-- Half of the width is short. -/
theorem half_endWidth_mem : endWidth T k i / 2 ∈ Ioo 0 (endWidth T k i) := by
  have := (endWidth_spec T k i).1
  constructor <;> linarith

end Shape

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **The map of a bare annulus** born along the `i`-th component of a cable. -/
def Theory.bareMap (A : Theory.{v} R N) :
    (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T (addPair k i)) d :=
  A.totalMap (Shape.exists_bareLayer T k i (Shape.half_endWidth_mem T k i).1
    ((Shape.half_endWidth_mem T k i).2.trans_le (Shape.endWidth_spec T k i).2)).choose

variable {T k i}

/-- **Every bare layer with short ends** gives the map of the bare annulus. -/
theorem Theory.totalMap_eq_bareMap (A : Theory.{v} R N) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (Shape.endWidth T k i))
    (D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)))
    (hb : ∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : D.surface.HasShape T (Shape.bareShape k i ε (1 / 2))) :
    A.totalMap D = A.bareMap T k i := by
  obtain ⟨hb₀, hS₀⟩ := (Shape.exists_bareLayer T k i (Shape.half_endWidth_mem T k i).1
    ((Shape.half_endWidth_mem T k i).2.trans_le (Shape.endWidth_spec T k i).2)).choose_spec
  obtain ⟨f, hfo, hfball, hfsph, hfhalf, hfc, hff, hfn⟩ :=
    (Shape.exists_straightening k i T).choose_spec.2.2 ε hε
  obtain ⟨f₀, hfo₀, hfball₀, hfsph₀, hfhalf₀, hfc₀, hff₀, hfn₀⟩ :=
    (Shape.exists_straightening k i T).choose_spec.2.2 _ (Shape.half_endWidth_mem T k i)
  have hd : ∀ g : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, MDifferentiable (𝓡 4) (𝓡 4) g :=
    fun g => g.mdifferentiable (by simp)
  have hinv : ∀ p, f₀ p = p → f₀.symm p = p := fun p h => by
    conv_lhs => rw [← h]
    exact f₀.symm_apply_apply p
  have key : ∀ v, tangentMap (𝓡 4) (𝓡 4) (f₀.symm.trans f) (tangentMap (𝓡 4) (𝓡 4) f₀ v) =
      tangentMap (𝓡 4) (𝓡 4) f v := fun v => by
    rw [← comp_apply (f := tangentMap (𝓡 4) (𝓡 4) (f₀.symm.trans f)),
      ← tangentMap_comp (hd _) (hd _),
      show ⇑(f₀.symm.trans f) ∘ ⇑f₀ = ⇑f from funext fun x => by simp]
  refine A.totalMap_eq_of_carried _ D (f₀.symm.trans f)
    (hfo.comp (hfo₀.of_inverse f₀.apply_symm_apply (hd _) (hd _)) (hd _) (hd _)) ?_
    (fun p hp => ?_) (fun p hp => ?_) ?_ ?_ ?_
  · show (f ∘ f₀.symm) '' closedBall 0 1 = _
    conv_lhs => rw [image_comp, ← hfball₀, ← image_comp f₀.symm f₀,
      show ⇑f₀.symm ∘ ⇑f₀ = id from funext f₀.symm_apply_apply, image_id]
    exact hfball
  · show f (f₀.symm p) = p
    rw [hinv p (hfsph₀ p hp), hfsph p hp]
  · show f (f₀.symm _) = _
    have hp' : (1 / 2 : ℝ) • p ∈ closedBall (0 : E4) (1 / 2) := by
      rw [mem_closedBall_zero_iff] at hp ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    rw [hb₀, hb, hinv _ (hfhalf₀ _ hp'), hfhalf _ hp']
  · rw [hS₀.carrier_eq, hS.carrier_eq, ← hfc₀, ← hfc, image_image]
    exact image_congr fun x _ => congrArg f (f₀.symm_apply_apply x)
  · rw [hS₀.frames_eq, hS.frames_eq, ← hff₀, ← hff, image_image]
    exact image_congr fun v _ => Prod.ext (key v.1) (key v.2)
  · rw [hS₀.normal_eq, hS.normal_eq, ← hfn₀, ← hfn, image_image]
    exact image_congr fun v _ => key v

end Lasagna

end
