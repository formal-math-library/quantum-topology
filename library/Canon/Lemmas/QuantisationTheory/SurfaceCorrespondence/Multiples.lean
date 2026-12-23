/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Canon.Lemmas.KTheory.PointScalarClasses

/-!
# Pull-back followed by push-forward keeps multiples

Pull-back, exterior products and extension by zero are additive, so along any connected surface,
for any group, twisting, degree and orientation, a multiple of a class is pushed forward to that
multiple of its value.

## Main results

* `QuantisationTheory.SurfaceCorrespondence.isTubePush_zsmul`: multiples go to multiples.
-/

noncomputable section

open Topology KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace QuantisationTheory.SurfaceCorrespondence

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ} [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {T : PowerSystem τ d}
  {O : NormalSpinors G g p m d}

/-- The class in the sections with a unit of a multiple. -/
theorem val_zsmul {i : ℕ} (a : T.CirclesK i) (k : ℤ) :
    (k • a).val = k • a.val :=
  AddSubgroup.coe_zsmul _ _ _

/-- A multiple of a class is pushed forward to that multiple of its value. -/
theorem isTubePush_zsmul {x : T.CirclesK p} {y : T.CirclesK (m + 1)} (h : IsTubePush T O x y)
    (k : ℤ) : IsTubePush T O (k • x) (k • y) := by
  obtain ⟨Q₀, i₀, i₀', σ₀, c₀, Q', i₁, i₁', τ', ν', y', Q, i₂, i₂', σ, ν, c, π, j, hj, z, hc₀,
    hν', hν, he, ⟨μ, z', hμ, hz⟩, hthom⟩ := h
  have hx : inPull (g := g) (p := p) (m := m) T (k • x).val =
      k • inPull (g := g) (p := p) (m := m) T x.val :=
    (congrArg _ (val_zsmul x k)).trans
      (map_zsmul _ k _)
  refine ⟨Q₀, i₀, i₀', σ₀, c₀, Q', i₁, i₁', τ', ν', k • y', Q, i₂, i₂', σ, ν, k • c, π, j, hj,
    k • z, hc₀, ?_, ?_, he, ⟨μ, k • z', hμ.zsmul_fst k,
      (map_zsmul _ k z').trans (congrArg (fun e => k • e) hz)⟩, ?_⟩
  · exact Eq.subst (motive := fun e => ν'.IsProduct e c₀ (k • y'))
      (val_zsmul y k).symm (hν'.zsmul_fst k)
  · exact Eq.subst (motive := fun e => ν.IsProduct e c₀ (k • c)) hx.symm (hν.zsmul_fst k)
  · exact Eq.subst (motive := fun e => τ'.IsThomImage (circlesId G d (m + 1)) O.target e (k • z))
      (map_zsmul _ k y').symm (Pairing.IsProduct.zsmul_fst hthom k)

end QuantisationTheory.SurfaceCorrespondence

end
