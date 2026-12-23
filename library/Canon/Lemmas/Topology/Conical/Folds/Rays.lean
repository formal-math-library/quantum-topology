import Canon.Lemmas.Topology.Conical.Folds.Speed

/-!
# The basic of an open mapping cylinder at a wall

The rays of an open mapping cylinder `T` at a wall are the points of a compact space `Λ`.  So they
parametrise `T`, off the wall and near it, by `E × (0, η) × Λ`.  With the points of the wall as
cone-locus this is a parametrisation by an open part of the basic `E × C(Λ)`.

## Main definitions

* `Topology.Fold.IsRays`: the points of `Λ` are the rays of the mapping cylinder.
* `Topology.Fold.wallBasic`: the parametrisation by the basic.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology.Fold

variable {n : ℕ} {V V' T Λ J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The points of `Λ` are the rays of an open mapping cylinder at a wall: those with the labels of
the charts `C`, and one in `X₀` for every side of the wall.  The map `κ` gives the points of the
rays. -/
structure IsRays [TopologicalSpace T] [TopologicalSpace Λ] {X₀ : Set V'} {X₁ : Set V} (i₀ : X₀ → T)
    (i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T) (s₀ : Set ℤˣ)
    (c₀ : EuclideanSpace ℝ (Fin n) × ℝ → V') (C : J → Chart (EuclideanSpace ℝ (Fin n)) V)
    (Q : J → Set ℤˣ) (S : J → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ) (δ η : ℝ)
    (κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ → T) (lab : ∀ j, labels (C j).sides (Q j) δ → Λ)
    (ver : s₀ → Λ) : Prop where
  isOpenEmbedding : IsOpenEmbedding κ
  isOpenEmbedding_lab : ∀ j, IsOpenEmbedding (lab j)
  union_eq : (⋃ j, range (lab j)) ∪ range ver = univ
  lab_eq : ∀ j l w, ∃ h, κ (w, lab j l) = i₁ ⟨ray (C j) (Q j) (S j) (stretch η w, l), h⟩
  ver_eq : ∀ σ w, ∃ h, κ (w, ver σ) = i₀ ⟨c₀ ((stretch η w).1, (σ.1 : ℤ) * (stretch η w).2), h⟩
  mem_nhds : ∀ σ (R : ℝ), {x | x = ver σ ∨ ∃ j l, lab j l = x ∧ ∃ ε ∈ Q j, R < (ε : ℤ) * l.1 ∧
    ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin n)) (C j).sides δ,
      0 < (ε : ℤ) * z.2 → 0 < (σ.1 : ℤ) * (C j).height z} ∈ 𝓝 (ver σ)

/-- The parametrisation by the basic `E × C(Λ)`: the point of `γ` on the cone-locus, and the points
of `κ` on the rays. -/
def wallBasic (η : ℝ) (γ : EuclideanSpace ℝ (Fin n) → T)
    (κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ → T) (z : EuclideanSpace ℝ (Fin n) × OpenCone Λ) : T :=
  Quotient.lift (Sum.elim (fun _ => γ z.1) fun p =>
    if p.1 = 0 then γ z.1 else κ (unstretch η (z.1, p.1), p.2)) (fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · rcases a with _ | a <;> rcases b with _ | b <;> simp_all) z.2

variable {η : ℝ} {γ : EuclideanSpace ℝ (Fin n) → T}
  {κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ → T}

theorem wallBasic_apex (u : EuclideanSpace ℝ (Fin n)) :
    wallBasic η γ κ (u, OpenCone.apex) = γ u :=
  rfl

theorem wallBasic_mk (u : EuclideanSpace ℝ (Fin n)) {c : ℝ≥0} (hc : 0 < c) (x : Λ) :
    wallBasic η γ κ (u, OpenCone.mk c x) = κ (unstretch η (u, c), x) :=
  if_neg hc.ne'

end Topology.Fold

end
