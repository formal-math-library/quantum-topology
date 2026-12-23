/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FactorizationHomology.FramedManifold

/-!
# The framings of a framed manifold

A continuous family of invertible matrices changes a framing of a manifold into another one.

## Main definitions

* `FactorizationHomology.FramedManifold.reframe M A`: the manifold `M` with its framing changed by
  the family `A`.

## Main results

* `FactorizationHomology.FramedManifold.mem_reframe_iff`, `support_reframe`: its triples and points.
-/

open HigherBord Topology

noncomputable section

namespace FactorizationHomology.FramedManifold

variable {n : ℕ} (M : FramedManifold n) (A : C(M.support, GLn n))

/-- The manifold `M`, where the coordinates of a tangent vector at `p` are changed by `A p`. -/
def reframe : FramedManifold n where
  graph := Set.range fun g : M.graph => (g.1.1, g.1.2.1,
    (A ⟨g.1.1, g.1.2.1, g.1.2.2, g.2⟩ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) g.1.2.2)
  isFramingGraph := by
    obtain ⟨r, S, φ, hS, hφ, hG⟩ := M.isFramingGraph
    have hp (y : S) (u : tangentSpace S (y : (Fin r → ℝ) × (Fin n → ℝ))) :
        (toInf r n y, toInf r n u, φ y u) ∈ M.graph := hG ▸ ⟨y, u, rfl⟩
    let a : C(S, GLn n) := A.comp ⟨fun y => ⟨toInf r n y, _, _, hp y 0⟩,
      ((continuous_toInf r n).comp continuous_subtype_val).subtype_mk _⟩
    let e : S × (Fin n → ℝ) ≃ₜ S × (Fin n → ℝ) :=
      { toFun := fun z => (z.1, (a z.1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z.2)
        invFun := fun z => (z.1, (((a z.1)⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z.2)
        left_inv := fun z => Prod.ext rfl (congrArg (fun L => L z.2) (a z.1).inv_mul)
        right_inv := fun z => Prod.ext rfl (congrArg (fun L => L z.2) (a z.1).mul_inv)
        continuous_toFun := continuous_fst.prodMk ((Units.continuous_val.comp
          (a.continuous.comp continuous_fst)).clm_apply continuous_snd)
        continuous_invFun := continuous_fst.prodMk ((Units.continuous_val.comp
          (a.continuous.comp continuous_fst).inv).clm_apply continuous_snd) }
    refine ⟨r, S, fun y => (φ y).trans (ContinuousLinearEquiv.ofUnit (a y)).toLinearEquiv, hS,
      e.isHomeomorph.comp hφ, Set.ext fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨y, u, rfl⟩ := hG ▸ hg
      exact ⟨y, u, rfl⟩
    · rintro ⟨y, u, rfl⟩
      exact ⟨⟨_, hp y u⟩, rfl⟩

/-- The triples of the new framing. -/
theorem mem_reframe_iff {p u : Inf n} {w : Fin n → ℝ} : (p, u, w) ∈ (M.reframe A).graph ↔
    ∃ (v : Fin n → ℝ) (h : (p, u, v) ∈ M.graph),
      (A ⟨p, u, v, h⟩ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = w := by
  constructor
  · rintro ⟨⟨⟨p, u, v⟩, h⟩, ⟨⟩⟩
    exact ⟨v, h, rfl⟩
  · rintro ⟨v, h, rfl⟩
    exact ⟨⟨_, h⟩, rfl⟩

/-- The points stay the same. -/
theorem support_reframe : (M.reframe A).support = M.support :=
  Set.ext fun _ => ⟨fun ⟨_, _, h⟩ => let ⟨_, h, _⟩ := (M.mem_reframe_iff A).1 h; ⟨_, _, h⟩,
    fun ⟨_, _, h⟩ => ⟨_, _, (M.mem_reframe_iff A).2 ⟨_, h, rfl⟩⟩⟩

end FactorizationHomology.FramedManifold

end
