import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.VertFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Phases and relabellings of frames

A frame can be multiplied by phases on the edges, inverse on the two readings of an edge, and
relabelled by a symmetry of its graph. The cells change accordingly.

## Main definitions

* `SmallIndexSubfactors.RowFrame.twist`, `SmallIndexSubfactors.VertFrame.twist`.
* `SmallIndexSubfactors.GradedShape.Symmetry`, `SmallIndexSubfactors.RowFrame.relabel`,
  `SmallIndexSubfactors.VertFrame.relabel`.

## Main results

* `SmallIndexSubfactors.VertFrame.cell_twist`, `SmallIndexSubfactors.VertFrame.cell_relabel`.
* `SmallIndexSubfactors.VertFrame.exists_vert_base_eq`: the first step.
-/

noncomputable section

open scoped ComplexConjugate

namespace SmallIndexSubfactors

open LambdaLattice

/-- A permutation of the vertices that keeps adjacency, depth, weight and base. -/
structure GradedShape.Symmetry (G : GradedShape) where
  /-- The permutation. -/
  perm : G.V ≃ G.V
  adj_iff : ∀ a b, G.adj (perm a) (perm b) ↔ G.adj a b
  depth_eq : ∀ a, G.depth (perm a) = G.depth a
  weight_eq : ∀ a, G.weight (perm a) = G.weight a
  base_eq : perm G.base = G.base

/-- A symmetry keeps the levels of a vertex. -/
theorem GradedShape.Symmetry.at_iff {G : GradedShape} (σ : G.Symmetry) {a : G.V} {j : ℕ} :
    G.At (σ.perm a) j ↔ G.At a j := by
  rw [GradedShape.At, GradedShape.At, σ.depth_eq]

/-- A symmetry keeps the normalisations. -/
theorem GradedShape.Symmetry.foldRatio_eq {G : GradedShape} (σ : G.Symmetry) (d : ℝ) (a b : G.V) :
    G.foldRatio d (σ.perm a) (σ.perm b) = G.foldRatio d a b := by
  rw [GradedShape.foldRatio, GradedShape.foldRatio, σ.weight_eq, σ.weight_eq]

/-- The conjugate of a phase times the phase. -/
theorem conj_coe_circle_mul (z : Circle) : conj (z : ℂ) * (z : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

namespace RowFrame

variable {i : ℕ} {G : GradedShape}

/-- A frame multiplied by phases on the edges. -/
def twist (F : RowFrame L i G) (θ : G.V → G.V → Circle) (hθ : ∀ a b, θ b a = (θ a b)⁻¹) :
    RowFrame L i G where
  proj := F.proj
  hop a b j := (θ a b : ℂ) • F.hop a b j
  proj_base := F.proj_base
  proj_mem := F.proj_mem
  isStarProjection_proj := F.isStarProjection_proj
  proj_succ_succ := F.proj_succ_succ
  sandwich := F.sandwich
  ortho := F.ortho
  tr_proj := F.tr_proj
  hop_mem a b j hab ha := StarSubalgebra.smul_mem _ (F.hop_mem a b j hab ha) _
  star_hop_mul_hop a b j hab ha := by
    rw [star_smul, smul_mul_smul_comm, F.star_hop_mul_hop a b j hab ha, Complex.star_def,
      conj_coe_circle_mul, one_smul]
  proj_mul_hop a b j hab ha := by rw [mul_smul_comm, F.proj_mul_hop a b j hab ha]
  sum_hop a j ha := by
    rw [← F.sum_hop a j ha]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, mul_comm (θ a b : ℂ),
      conj_coe_circle_mul, one_smul]
  hop_down a b j hab ha := by
    rw [F.hop_down a b j hab ha, hθ a b, Circle.coe_inv_eq_conj, star_smul, smul_mul_assoc,
      smul_comm, Complex.star_def]

/-- A frame relabelled by a symmetry of its graph. -/
def relabel (F : RowFrame L i G) (σ : G.Symmetry) : RowFrame L i G where
  proj a := F.proj (σ.perm a)
  hop a b := F.hop (σ.perm a) (σ.perm b)
  proj_base := by rw [σ.base_eq, F.proj_base]
  proj_mem _ j ha := F.proj_mem _ j (σ.at_iff.2 ha)
  isStarProjection_proj _ j ha := F.isStarProjection_proj _ j (σ.at_iff.2 ha)
  proj_succ_succ _ j ha := F.proj_succ_succ _ j (σ.at_iff.2 ha)
  sandwich _ j ha := F.sandwich _ j (σ.at_iff.2 ha)
  ortho _ _ j hab ha hb := F.ortho _ _ j (σ.perm.injective.ne hab) (σ.at_iff.2 ha) (σ.at_iff.2 hb)
  tr_proj a j ha := by rw [F.tr_proj _ j (σ.at_iff.2 ha), σ.weight_eq]
  hop_mem _ _ j hab ha := F.hop_mem _ _ j ((σ.adj_iff _ _).2 hab) (σ.at_iff.2 ha)
  star_hop_mul_hop _ _ j hab ha :=
    F.star_hop_mul_hop _ _ j ((σ.adj_iff _ _).2 hab) (σ.at_iff.2 ha)
  proj_mul_hop _ _ j hab ha := F.proj_mul_hop _ _ j ((σ.adj_iff _ _).2 hab) (σ.at_iff.2 ha)
  sum_hop a j ha := by
    rw [← F.sum_hop (σ.perm a) j (σ.at_iff.2 ha),
      ← Equiv.sum_comp σ.perm (fun b => if G.adj (σ.perm a) b then
        F.hop (σ.perm a) b j * star (F.hop (σ.perm a) b j) else 0)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [σ.adj_iff]
  hop_down a b j hab ha := by
    rw [F.hop_down _ _ j ((σ.adj_iff a b).2 hab) (σ.at_iff.2 ha), σ.foldRatio_eq]

end RowFrame

namespace VertFrame

variable {G H : GradedShape} {F : RowFrame L 0 G} {E : RowFrame L 1 H} {V : VertShape G H}

/-- A vertical frame multiplied by phases, over the twisted rows. -/
def twist (U : VertFrame F E V) (θ : G.V → G.V → Circle) (hθ : ∀ a b, θ b a = (θ a b)⁻¹)
    (φ : H.V → H.V → Circle) (hφ : ∀ a b, φ b a = (φ a b)⁻¹) (χ : G.V → H.V → Circle) :
    VertFrame (F.twist θ hθ) (E.twist φ hφ) V where
  vert a c j := (χ a c : ℂ) • U.vert a c j
  vert_mem a c j hac hc := StarSubalgebra.smul_mem _ (U.vert_mem a c j hac hc) _
  star_vert_mul_vert a c j hac hc := by
    rw [star_smul, smul_mul_smul_comm, U.star_vert_mul_vert a c j hac hc, Complex.star_def,
      conj_coe_circle_mul, one_smul]
    rfl
  proj_mul_vert a c j hac hc := by
    rw [mul_smul_comm]
    exact congrArg _ (U.proj_mul_vert a c j hac hc)
  sum_vert c j hc := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (U.sum_vert c j hc)
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, mul_comm (χ a c : ℂ),
      conj_coe_circle_mul, one_smul]
  vert_succ_succ a c j hac hc := by
    rw [U.vert_succ_succ a c j hac hc, smul_mul_assoc]

/-- The cells of a twisted frame. -/
theorem cell_twist (U : VertFrame F E V) (θ : G.V → G.V → Circle)
    (hθ : ∀ a b, θ b a = (θ a b)⁻¹) (φ : H.V → H.V → Circle) (hφ : ∀ a b, φ b a = (φ a b)⁻¹)
    (χ : G.V → H.V → Circle) (a b : G.V) (c d : H.V) :
    (U.twist θ hθ φ hφ χ).cell a b c d =
      (((χ a c)⁻¹ * (θ a b)⁻¹ * φ c d * χ b d : Circle) : ℂ) * U.cell a b c d := by
  simp only [cell, cellAt, twist, RowFrame.twist]
  split_ifs
  · simp only [star_smul, star_mul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul,
      smul_eq_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
    ring
  · rw [mul_zero]

/-- A vertical frame relabelled by symmetries of the two graphs. -/
def relabel (U : VertFrame F E V) (σ : G.Symmetry) (ρ : H.Symmetry)
    (hV : ∀ a c, V.vadj (σ.perm a) (ρ.perm c) ↔ V.vadj a c) :
    VertFrame (F.relabel σ) (E.relabel ρ) V where
  vert a c := U.vert (σ.perm a) (ρ.perm c)
  vert_mem _ _ j hac hc := U.vert_mem _ _ j ((hV _ _).2 hac) (ρ.at_iff.2 hc)
  star_vert_mul_vert _ _ j hac hc :=
    U.star_vert_mul_vert _ _ j ((hV _ _).2 hac) (ρ.at_iff.2 hc)
  proj_mul_vert _ _ j hac hc := U.proj_mul_vert _ _ j ((hV _ _).2 hac) (ρ.at_iff.2 hc)
  sum_vert c j hc := by
    refine Eq.trans ?_ (U.sum_vert (ρ.perm c) j (ρ.at_iff.2 hc))
    rw [← Equiv.sum_comp σ.perm (fun a => if V.vadj a (ρ.perm c) then
      U.vert a (ρ.perm c) j * star (U.vert a (ρ.perm c) j) else 0)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hV]
  vert_succ_succ _ _ j hac hc := U.vert_succ_succ _ _ j ((hV _ _).2 hac) (ρ.at_iff.2 hc)

/-- The cells of a relabelled frame. -/
theorem cell_relabel (U : VertFrame F E V) (σ : G.Symmetry) (ρ : H.Symmetry)
    (hV : ∀ a c, V.vadj (σ.perm a) (ρ.perm c) ↔ V.vadj a c) (a b : G.V) (c d : H.V) :
    (U.relabel σ ρ hV).cell a b c d =
      U.cell (σ.perm a) (σ.perm b) (ρ.perm c) (ρ.perm d) := by
  simp only [cell, cellAt, relabel, RowFrame.relabel, VertShape.IsSquare, σ.adj_iff, ρ.adj_iff,
    hV, ρ.depth_eq]

/-- **The first step.** A vertical edge out of the base of the row `1` is a phase times an edge
out of the base of the row `0`. -/
theorem exists_vert_base_eq (U : VertFrame F E V) {a : G.V} (ha : V.vadj a H.base) :
    G.adj G.base a ∧ ∃ t : Circle, U.vert a H.base 0 = (t : ℂ) • F.hop G.base a 0 := by
  have h0 := GradedShape.at_base (G := H)
  have ha1 := V.at_succ ha h0
  have hz := F.corner_eq GradedShape.at_base ha1 (U.vert_mem a H.base 0 ha h0)
    (by rw [F.proj_base, one_mul]) (U.vert_mul_proj ha h0)
  have hvv := U.star_vert_mul_vert a H.base 0 ha h0
  have hp := F.tr_proj_ne_zero ha1
  by_cases hadj : G.adj G.base a
  · rw [if_pos hadj] at hz
    refine ⟨hadj, ?_⟩
    set t := L.tr (star (F.hop G.base a 0) * U.vert a H.base 0) / L.tr (F.proj a (0 + 1))
    have h1 : conj t * t * L.tr (F.proj a (0 + 1)) = L.tr (F.proj a (0 + 1)) := by
      conv_rhs => rw [← hvv, hz, star_smul, smul_mul_smul_comm,
        F.star_hop_mul_hop G.base a 0 hadj GradedShape.at_base, map_smul, smul_eq_mul,
        Complex.star_def]
    have h2 : Complex.normSq t = 1 := by
      have := mul_right_cancel₀ hp (h1.trans (one_mul _).symm)
      rw [← Complex.normSq_eq_conj_mul_self] at this
      exact_mod_cast this
    exact ⟨⟨t, mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_def, h2, Real.sqrt_one])⟩, hz⟩
  · rw [if_neg hadj] at hz
    rw [hz, star_zero, zero_mul] at hvv
    exact absurd (by rw [← hvv, map_zero]) hp

end VertFrame

end SmallIndexSubfactors

end
