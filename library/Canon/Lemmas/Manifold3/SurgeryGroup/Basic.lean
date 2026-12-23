/-
Homotopies from squares.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Homotopies from squares

* `Path.Homotopic.of_square_const`: two paths with the same end points that are the bottom and the
  top side of a continuous map of the square whose left and right sides are constant are homotopic.
* `Path.Homotopic.trans_of_square`: for a continuous map of the square, the bottom side followed by
  the right side is homotopic to the left side followed by the top side.
-/

open scoped Topology
open Set unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- Two paths with the same end points that are the bottom and the top side of a continuous map
of the square whose left and right sides are constant are homotopic. -/
theorem Homotopic.of_square_const {a b : X} {p q : Path a b} (G : C(I × I, X))
    (h0 : ∀ t, G (t, 0) = p t) (h1 : ∀ t, G (t, 1) = q t) (ha : ∀ r, G (0, r) = a)
    (hb : ∀ r, G (1, r) = b) : p.Homotopic q :=
  ⟨{ toFun := fun x => G (x.2, x.1)
     continuous_toFun := G.continuous.comp (continuous_snd.prodMk continuous_fst)
     map_zero_left := fun t => h0 t
     map_one_left := fun t => h1 t
     prop' := fun r t ht => by
       rcases ht with rfl | rfl
       · show G (0, r) = p 0
         rw [ha, p.source]
       · show G (1, r) = p 1
         rw [hb, p.target] }⟩

/-- For a continuous map of the square, the bottom side followed by the right side is homotopic
to the left side followed by the top side. -/
theorem Homotopic.trans_of_square (G : C(I × I, X)) {a b c d : X} (bot : Path a b)
    (right : Path b d) (left : Path a c) (top : Path c d) (hbot : ∀ s, bot s = G (s, 0))
    (hright : ∀ r, right r = G (1, r)) (hleft : ∀ r, left r = G (0, r))
    (htop : ∀ s, top s = G (s, 1)) : (bot.trans right).Homotopic (left.trans top) := by
  have := unitInterval.simplyConnectedSpace_prod
  let P₁ : Path ((0 : I), (0 : I)) (1, 1) :=
    ((straightPath 0 1).prod (Path.refl (0 : I))).trans
      ((Path.refl (1 : I)).prod (straightPath 0 1))
  let P₂ : Path ((0 : I), (0 : I)) (1, 1) :=
    ((Path.refl (0 : I)).prod (straightPath 0 1)).trans
      ((straightPath 0 1).prod (Path.refl (1 : I)))
  have hP : P₁.Homotopic P₂ := SimplyConnectedSpace.paths_homotopic _ _
  refine Path.Homotopic.of_forall_eq (p' := P₁.map G.continuous) (q' := P₂.map G.continuous)
    (fun t => ?_) (fun t => ?_) (hP.map G)
  · show (bot.trans right) t = G (P₁ t)
    simp only [P₁, Path.trans_apply]
    split_ifs with ht
    · rw [hbot]
      show _ = G (straightPath 0 1 _, 0)
      rw [straightPath_apply, Icc.convexComb_zero_one]
    · rw [hright]
      show _ = G (1, straightPath 0 1 _)
      rw [straightPath_apply, Icc.convexComb_zero_one]
  · show (left.trans top) t = G (P₂ t)
    simp only [P₂, Path.trans_apply]
    split_ifs with ht
    · rw [hleft]
      show _ = G (0, straightPath 0 1 _)
      rw [straightPath_apply, Icc.convexComb_zero_one]
    · rw [htop]
      show _ = G (straightPath 0 1 _, 1)
      rw [straightPath_apply, Icc.convexComb_zero_one]

end Path
