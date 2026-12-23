/-
A collar of the boundary of the model in which a thickened surface is positive.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# A collar of the boundary of the model

A surface with a collar in the boundary of `Trisection.model k` is thickened by the plane with a
collar of this boundary, which is chosen so that the thickened surface is positive.

## Main result

* `Trisection.exists_modelCollar`
-/

open Set Function Topology HandleCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]

/-- The coordinates of the plane as a product: the second one reversed. -/
def splitPlane : (S × E2) ≃ₘ⟮(𝓡 2).prod (𝓡 2), ((𝓡 2).prod 𝓘(ℝ)).prod 𝓘(ℝ)⟯ ((S × ℝ) × ℝ) where
  toFun a := ((a.1, a.2 0), -a.2 1)
  invFun b := (b.1.1, !₂[b.1.2, -b.2])
  left_inv a := Prod.ext rfl (PiLp.ext fun i => by fin_cases i <;> simp)
  right_inv b := by simp
  contMDiff_toFun :=
    (contMDiff_fst.prodMk ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_snd)).prodMk
        ((-EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, -p.2] : E2) :=
      contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
    exact contMDiff_fst.fst.prodMk
      (h.contMDiff.comp (contMDiff_fst.snd.prodMk_space contMDiff_snd))

variable [IsManifold (𝓡 2) ∞ S] [PreconnectedSpace S]

/-- **A collar of the boundary of the model** in which a surface with a collar in this boundary,
thickened by the plane, is positive. -/
theorem exists_modelCollar (oS : Manifold.Orientation (𝓡 2) S) {k : ℕ}
    {C : S × ℝ → (PieceSplitting.boundary k).carrier}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) :
    ∃ L : (PieceSplitting.boundary k).carrier × ℝ → E4,
      IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ L ∧ Injective L ∧
      (∀ y t, L (y, t) ∈ model k ↔ t ≤ 0) ∧ frontier (model k) ⊆ range (fun y => L (y, 0)) ∧
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞
        (fun a : S × E2 => L (C (a.1, a.2 0), -a.2 1)) ∧
      (oS.prod (Manifold.Orientation.euclidean 2)).Preserves (Manifold.Orientation.euclidean 4)
        fun a => L (C (a.1, a.2 0), -a.2 1) := by
  have hl {L : (PieceSplitting.boundary k).carrier × ℝ → E4}
      (h : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ L) :
      IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞
        fun a : S × E2 => L (C (a.1, a.2 0), -a.2 1) := fun a =>
    IsLocalDiffeomorphAt.comp (𝓡 4) E4
      (IsLocalDiffeomorphAt.comp ((𝓡 3).prod 𝓘(ℝ)) _ (splitPlane.isLocalDiffeomorph a)
        ((hC _).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _))) (h _)
  obtain ⟨L, h1, h2, h3, h4⟩ := PieceSplitting.exists_collar k
  obtain h | h := Manifold.Orientation.forall_preservesAt_or_forall_neg
    (oS.prod (Manifold.Orientation.euclidean 2)) (Manifold.Orientation.euclidean 4) (n := ∞)
    (by simp) isPreconnected_univ fun a _ => hl h1 a
  · refine ⟨L, h1, h2, h4, ?_, hl h1, fun a => h a (mem_univ a)⟩
    rw [← PieceSplitting.range_incl]
    exact (congrArg range (funext h3)).ge
  · let ρ := (Submodule.span ℝ {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.reflection
    have hρ (q : E4) : ρ q = !₂[q 0, q 1, q 2, -q 3] := by
      change (Submodule.span ℝ {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.reflection q = _
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      ext i
      fin_cases i <;> simp [EuclideanSpace.inner_single_left]
      ring
    have hm (q : E4) : ρ q ∈ model k ↔ q ∈ model k := by
      rw [hρ]
      simp [model]
    have hr := Manifold.Orientation.euclidean_reverses_reflection
      (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (by simp)
    have h7 : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (ρ ∘ L) := fun a =>
      IsLocalDiffeomorphAt.comp (𝓡 4) E4 (h1 a) <|
        ρ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _
    refine ⟨ρ ∘ L, h7, ρ.injective.comp h2, fun y t => (hm _).trans (h4 y t), fun q hq => ?_,
      hl h7, fun a => ?_⟩
    · have h5 : ρ ⁻¹' model k = model k := Set.ext hm
      have h6 : ρ q ∈ frontier (model k) := (ρ.toHomeomorph.preimage_frontier (model k)).ge
        (by rwa [show ⇑ρ.toHomeomorph ⁻¹' model k = model k from h5])
      rw [← PieceSplitting.range_incl] at h6
      obtain ⟨y, hy⟩ := h6
      refine ⟨y, (congrArg ρ ((h3 y).trans hy)).trans ?_⟩
      exact Submodule.reflection_reflection _ q
    · exact (hr _).of_neg_right.comp (h a (mem_univ a)) ρ.differentiableAt.mdifferentiableAt
        ((hl h1 a).mdifferentiableAt (by simp))

end Trisection
