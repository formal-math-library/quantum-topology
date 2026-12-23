/-
The direction of a holomorphic curve at its boundary, in adapted coordinates.
-/
import Canon.Lemmas.SkeinCount.Bands.Reparam
import Canon.Lemmas.SkeinCount.Stability.BoundaryHit
import Canon.Lemmas.SkeinCount.Tangency.NormalDirection

/-!
# The direction of a curve at its boundary

In adapted coordinates the Lagrangian is real, so at the boundary of a holomorphic curve `v` the
imaginary parts of the coordinates grow in the direction of `J` times the tangent of the boundary.
This holds after a reparametrisation `ψ` of the curve, up to a positive factor.

## Main statement

* `SkeinsOnBranes.NodalMap.exists_pos_im_mfderiv_eq`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ} {u v : NodalMap E X} {ψ : u.carrier → v.carrier} {q : u.carrier}
  {w : EuclideanSpace ℝ (Fin 2)}

/-- **The imaginary direction of a curve at its boundary.**  Along a vector that points inward the
imaginary parts of the coordinates of a holomorphic curve are, up to a positive factor, those of `J`
times the direction `y` of its boundary. -/
theorem NodalMap.exists_pos_im_mfderiv_eq (h : B.IsAdaptedChart s U Φ)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hmap : MapsTo v.toFun ((𝓡∂ 2).boundary v.carrier) (range (B.map s)))
    (hhol : v.IsHolomorphicOn J ((𝓡∂ 2).boundary v.carrier))
    (hψ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ q)
    (hp : u.orientation.PreservesAt v.orientation ψ q)
    (hψq : ψ q ∈ (𝓡∂ 2).boundary v.carrier) (hU : v.toFun (ψ q) ∈ U) (hw : 0 < w 0) :
    ∃ (m : M) (y : F) (r : ℝ), B.map s m = v.toFun (ψ q) ∧ 0 < r ∧
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
          (mfderiv IM 𝓘(ℝ, E) (B.map s) m y) : Fin 3 → ℂ) =
        (show E →L[ℝ] (Fin 3 → ℂ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (v.toFun (ψ q)))
          (v.partialDeriv (ψ q) 1) ∧
      ∀ i, ((mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (Φ ∘ v.toFun ∘ ψ) q w : Fin 3 → ℂ) i).im =
        r * ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
          (J _ (mfderiv IM 𝓘(ℝ, E) (B.map s) m y)) : Fin 3 → ℂ) i).im := by
  obtain ⟨m, hm⟩ := hmap hψq
  obtain ⟨y, hy⟩ := v.partialDeriv_one_mem_range B hmap hψq hm
  have hmU : B.map s m ∈ U := hm ▸ hU
  let dψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ q
  let dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun (ψ q)
  let D : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
  let di : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m
  have hD (x : X) (hx : B.map s m = x) (e : E) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x e : Fin 3 → ℂ) = D e := by
    subst hx
    rfl
  let Jm : E →L[ℝ] E := J (B.map s m)
  have hJ (x : X) (hx : B.map s m = x) (e : E) : (J x e : E) = Jm e := by
    subst hx
    rfl
  refine ⟨m, y, dψ w 0, hm, mfderiv_apply_zero_pos hψ hp hψq hw, ?_, fun i => ?_⟩
  · exact (congrArg D hy).trans (hD _ hm _).symm
  -- the derivative along the vector
  have h1 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (Φ ∘ v.toFun ∘ ψ) q w : Fin 3 → ℂ) =
      D (dv (dψ w)) := by
    have hv := v.contMDiff_toFun.contMDiffAt (x := ψ q) |>.mdifferentiableAt (by simp)
    rw [mfderiv_comp q (h.isPointChart.mdifferentiableAt hU) (hv.comp q hψ), mfderiv_comp q hv hψ]
    exact hD _ hm _
  have h2 : dψ w = dψ w 0 • EuclideanSpace.single 0 1 + dψ w 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h3 : dv (EuclideanSpace.single 0 1) = Jm (di y) :=
    (hhol _ hψq).trans ((hJ _ hm _).trans (congrArg Jm hy.symm))
  have h4 : dv (EuclideanSpace.single 1 1) = di y := hy.symm
  have h5 : D (dv (dψ w)) = dψ w 0 • D (Jm (di y)) + dψ w 1 • D (di y) := by
    conv_lhs => rw [h2, map_add, map_smul, map_smul, h3, h4, map_add, map_smul, map_smul]
  have h6 : (D (di y) i).im = 0 :=
    (congrArg (fun z : Fin 3 → ℂ => (z i).im) (h.mfderiv_map_eq_realIncl hmU y)).trans
      (realIncl_im _ i)
  refine (congrArg (fun z : Fin 3 → ℂ => (z i).im) (h1.trans h5)).trans ?_
  show (dψ w 0 • D (Jm (di y)) i + dψ w 1 • D (di y) i).im = dψ w 0 * (D (Jm (di y)) i).im
  simp [h6]

end SkeinsOnBranes
