/-
The induction over a hierarchy of patterned pieces.
-/
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# Decomposable pieces

A piece is decomposable when it is realised or can be cut, satisfying the condition of gluing,
into decomposable pieces.  If realisations of the children of every such cut glue to one of the
parent, every decomposable piece is realised.  A realisation of a piece without faces gives a
faithful representation whose image acts properly discontinuously and freely.

## Main results

* `Manifold3.Pattern.Decomposes.nonempty_realisation`: the induction.
* `Manifold3.Pattern.Realisation.exists_representation`: the representation.
-/

open Hyperbolic

noncomputable section

namespace Manifold3.Pattern

/-- A piece which is realised, or is cut into decomposable pieces in a way that can be glued. -/
inductive Decomposes : ∀ (G : Type) [Group G] (F : Type) [MulAction G F],
    SimpleGraph F → (F → F → F → SignType) → Prop
  /-- A realised piece. -/
  | base {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F}
      {σ : F → F → F → SignType} (h : Nonempty (Realisation G D σ)) : Decomposes G F D σ
  /-- A cut piece. -/
  | cut {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F}
      {σ : F → F → F → SignType} (hD : CoxeterExtension.IsInvariant G D) {V K N : Type}
      [MulAction G V] [MulAction G K] [MulAction G N] (𝒯 : TreeOfPieces G D σ V K N)
      (h𝒯 : 𝒯.IsAtoroidal hD)
      (h : ∀ x, Decomposes (MulAction.stabilizer G x) (𝒯.Child x) (𝒯.childGraph x)
        (𝒯.childSign x)) :
      Decomposes G F D σ

/-- The gluing step of the induction: realisations of the children of an atoroidal tree of pieces
glue to a realisation of the parent. -/
def GluingStep : Prop :=
  ∀ (G : Type) [Group G] (F : Type) [MulAction G F] (D : SimpleGraph F)
    (σ : F → F → F → SignType) (hD : CoxeterExtension.IsInvariant G D) (V K N : Type)
    [MulAction G V] [MulAction G K] [MulAction G N] (𝒯 : TreeOfPieces G D σ V K N),
    𝒯.IsAtoroidal hD →
      (∀ x, Nonempty (Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))) →
      Nonempty (Realisation G D σ)

/-- **The induction.**  Given the gluing step, decomposable pieces are realised. -/
theorem Decomposes.nonempty_realisation (hstep : GluingStep) {G : Type} [Group G] {F : Type}
    [MulAction G F] {D : SimpleGraph F} {σ : F → F → F → SignType} (h : Decomposes G F D σ) :
    Nonempty (Realisation G D σ) := by
  induction h with
  | base h => exact h
  | cut hD 𝒯 h𝒯 _ ih => exact hstep _ _ _ _ hD _ _ _ 𝒯 h𝒯 ih

/-- A realisation of a torsion-free piece gives a faithful orientation-preserving representation
with free, properly discontinuous image. -/
theorem Realisation.exists_representation {G : Type} [Group G] {F : Type} [MulAction G F]
    {D : SimpleGraph F} {σ : F → F → F → SignType} (R : Realisation G D σ)
    (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1) :
    ∃ ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace), Function.Injective ρ ∧
      ρ.range ≤ orientationPreserving ∧
      (∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ ρ.range ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite) ∧
      ∀ g ∈ ρ.range, ∀ q : UpperHalfSpace, g q = q → g = 1 := by
  refine ⟨R.φ, R.injective, R.orientation, fun c r => ?_, ?_⟩
  · refine ((R.finite_dist c (2 * r)).image R.φ).subset ?_
    rintro _ ⟨⟨g, rfl⟩, y, ⟨z, hz, rfl⟩, hy⟩
    refine ⟨g, ?_, rfl⟩
    show dist (R.φ g c) c ≤ 2 * r
    rw [Metric.mem_closedBall] at hz hy
    have := (R.φ g).isometry.dist_eq c z
    linarith [dist_triangle (R.φ g c) (R.φ g z) c, dist_comm c z]
  · rintro _ ⟨g, rfl⟩ q hq
    have hiter : ∀ n : ℕ, R.φ (g ^ n) q = q := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, map_mul, IsometryEquiv.mul_apply, hq]
        exact ih
    obtain ⟨m, -, n, -, hmn, heq⟩ :=
      (Set.infinite_univ (α := ℕ)).exists_lt_map_eq_of_mapsTo (f := fun n => g ^ n)
        (fun n _ => show g ^ n ∈ {g | dist (R.φ g q) q ≤ 0} by
          simp only [Set.mem_ofPred_eq, hiter, dist_self, le_refl]) (R.finite_dist q 0)
    have h1 : g ^ (n - m) = 1 := by
      rw [pow_sub g hmn.le, mul_inv_eq_one]
      exact heq.symm
    rw [htf g (n - m) (by omega) h1, map_one]

end Manifold3.Pattern
