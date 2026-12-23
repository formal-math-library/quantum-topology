/-
Arcs of parabolas in the plane.
-/
import Canon.Lemmas.Bordism.Higher.Cap
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Published5.GraphFamily
import Canon.Lemmas.Published5.Parabola
import Canon.Tangle.Higher.Framing

/-!
# The cup and the cap as arcs of parabolas

The cup and the cap are pieces of parabolas `t = a v² + c` in the plane, and so of embedded lines.

## Main definitions

* `Published5.planeCap`: the cap as a subset of the plane.
* `Published5.capPoint`: its vertex.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

/-- The plane `ℝ^1 × ℝ^1`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))

variable {a c : ℝ} {S U : Set Plane}

theorem isSmoothEmbedding_arcPoint (a c : ℝ) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Plane) ∞ (FramedFunction.arcPoint a c) :=
  isSmoothEmbedding_of_section FramedFunction.contDiff_arcPoint fun _ =>
    FramedFunction.arcProj_arcPoint

theorem mem_range_arcPoint_iff {v : Plane} : v ∈ range (FramedFunction.arcPoint a c) ↔
    v (Sum.inr 0) = a * v (Sum.inl 0) ^ 2 + c := by
  rw [← FramedFunction.arcPoint_arcProj_iff]
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨x, rfl⟩
  rw [FramedFunction.arcProj_arcPoint]

theorem mem_range_of_mem_arc (hU : IsOpen U)
    (hS : S = {v | v (Sum.inr 0) = a * v (Sum.inl 0) ^ 2 + c} ∩ U) (b : Plane) (hb : b ∈ S) :
    b ∈ range (FramedFunction.arcPoint a c) ∧
      ∀ᶠ u in 𝓝 b, u ∈ S ↔ u ∈ range (FramedFunction.arcPoint a c) := by
  subst hS
  refine ⟨mem_range_arcPoint_iff.2 hb.1, ?_⟩
  filter_upwards [hU.mem_nhds hb.2] with u hu
  rw [mem_range_arcPoint_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hu⟩⟩

theorem isOpen_lt_one : IsOpen ({v | v (Sum.inr 0) < 1} : Set Plane) :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr 0 : Fin 1 ⊕ Fin (0 + 1))).continuous
    continuous_const

theorem fibre_cup (s : ExtSimplex 0) : fibre PBordSimplex.cup.M s =
    {v | v (Sum.inr 0) = 2 * v (Sum.inl 0) ^ 2 + 1 / 2} ∩ {v | v (Sum.inr 0) < 1} := by
  ext v
  change v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ _ ↔ _
  rw [add_comm (1 / 2 : ℝ)]
  rfl

theorem isOpen_zero_lt : IsOpen ({v | 0 < v (Sum.inr 0)} : Set Plane) := isOpen_lt continuous_const
  (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr 0 : Fin 1 ⊕ Fin (0 + 1))).continuous

/-- The cap as a subset of the plane: the points `(v, t)` with `t = 3/2 - v^2` and `0 < t`. -/
def planeCap : Set Plane := {v | v (Sum.inr 0) = 3 / 2 - v (Sum.inl 0) ^ 2 ∧ 0 < v (Sum.inr 0)}

theorem planeCap_eq : planeCap =
    {v | v (Sum.inr 0) = -1 * v (Sum.inl 0) ^ 2 + 3 / 2} ∩ {v | 0 < v (Sum.inr 0)} := by
  ext v
  change v (Sum.inr 0) = 3 / 2 - v (Sum.inl 0) ^ 2 ∧ _ ↔ _
  rw [show (3 / 2 : ℝ) - v (Sum.inl 0) ^ 2 = -1 * v (Sum.inl 0) ^ 2 + 3 / 2 by ring]
  rfl

/-- The vertex of the cap. -/
def capPoint : Plane := FramedFunction.arcPoint (-1) (3 / 2) 0

theorem capPoint_mem : capPoint ∈ planeCap := by
  rw [planeCap_eq]
  refine ⟨mem_range_arcPoint_iff.1 (mem_range_self _), ?_⟩
  change 0 < FramedFunction.arcPoint (-1) (3 / 2) 0 (Sum.inr 0)
  rw [FramedFunction.arcPoint_inr]
  change (0 : ℝ) < -1 * 0 ^ 2 + 3 / 2
  norm_num

end Published5
