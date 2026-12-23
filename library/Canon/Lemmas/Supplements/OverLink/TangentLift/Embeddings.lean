/-
Smooth embeddings are determined by their maps of points.
-/
import Canon.Lemmas.FactorizationHomology.CubeAtPoint
import Canon.Lemmas.Supplements.OverLink.TangentLift.Smooth

/-!
# Smooth embeddings and their derivatives

A morphism of smooth manifolds is a smooth open embedding: its derivative is determined by its map
of points.

## Main results

* `Supplements.TangentLift.hasDerivative_unique`, `Man.hom_ext`
-/

open CategoryTheory Topology FactorizationHomology
open scoped ContDiff

noncomputable section

namespace Supplements.TangentLift

variable {n : ℕ}

/-- At every point of a piece there is a smooth chart that reaches all tangent vectors. -/
theorem exists_chart {P : Piece n} (p : P.pts) :
    ∃ (r : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (g : U → P.pts)
      (y : U), IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ (∀ y, P.incl (g y) = toInf r n (f y)) ∧ g y = p ∧
        ∀ w, ∃ v, (P.incl p, toInf r n (fderiv ℝ f y v), w) ∈ P.graph := by
  rcases P with k | M
  · refine ⟨1, Cube n, fun y => (fun _ => (p.1 : ℝ), y), fun y => (p.1, y), p.2,
      RectMap.isOpen_cube n, (contDiff_const.prodMk contDiff_id).contDiffOn, fun _ => rfl, rfl,
      fun w => ⟨w, p, w, ?_⟩⟩
    have h : HasFDerivAt (fun y : Fin n → ℝ => ((fun _ : Fin 1 => (p.1 : ℝ)), y))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin n → ℝ))) p.2.1 :=
      (hasFDerivAt_const _ p.2.1).prodMk (hasFDerivAt_id p.2.1)
    rw [h.fderiv]
    rfl
  · obtain ⟨e, rfl⟩ := M.exists_emb1_cube_map_eq p
    obtain ⟨r, f, hf, h⟩ := (isEmb1_inl_iff.1 e.2).2.2 0
    refine ⟨r, Cube n, f, fun y => e.map (0, y), ⟨0, fun i => by simp⟩, RectMap.isOpen_cube n, hf,
      fun y => (h y).1, rfl, fun w => ?_⟩
    let A : GLn n := e.1.2 ((0, ⟨0, fun i => by simp⟩), 1)
    have hw := (h ⟨0, fun i => by simp⟩).2 (A.2 w)
    rw [show A.1 (A.2 w) = w from DFunLike.congr_fun A.mul_inv w] at hw
    exact ⟨A.2 w, hw⟩

/-- The coordinates of a tangent vector are unique. -/
theorem coord_unique {P : Piece n} {y u : Inf n} {v v' : Fin n → ℝ} (h : (y, u, v) ∈ P.graph)
    (h' : (y, u, v') ∈ P.graph) : v = v' := by
  rcases P with k | M
  · obtain ⟨p, w, h⟩ := h
    obtain ⟨p', w', h'⟩ := h'
    simp only [Prod.mk.injEq] at h h'
    rw [h.2.2, h'.2.2]
    exact congrArg Prod.snd (h.2.1.symm.trans h'.2.1)
  · exact M.coord_eq_of_mem h h'

/-- The derivative of a map to `ℝ^∞ × ℝ^n` does not depend on the number of coordinates. -/
theorem toInf_fderiv_eq {U : Set (Fin n → ℝ)} (hU : IsOpen U) {s t : ℕ}
    {f₁ : (Fin n → ℝ) → (Fin s → ℝ) × (Fin n → ℝ)} {f₂ : (Fin n → ℝ) → (Fin t → ℝ) × (Fin n → ℝ)}
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (h₂ : ContDiffOn ℝ ∞ f₂ U)
    (h : ∀ y ∈ U, toInf s n (f₁ y) = toInf t n (f₂ y)) {y : Fin n → ℝ} (hy : y ∈ U)
    (v : Fin n → ℝ) : toInf s n (fderiv ℝ f₁ y v) = toInf t n (fderiv ℝ f₂ y v) := by
  have hd₁ := ((h₁.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hd₂ := ((h₂.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have he : (fun z => padCLM s (max s t) n (f₁ z)) =ᶠ[𝓝 y]
      fun z => padCLM t (max s t) n (f₂ z) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    refine toInf_injective _ _ ?_
    rw [toInf_padCLM (le_max_left s t), toInf_padCLM (le_max_right s t), h z hz]
  have hd := ((padCLM s (max s t) n).hasFDerivAt.comp y hd₁).unique
    (((padCLM t (max s t) n).hasFDerivAt.comp y hd₂).congr_of_eventuallyEq he)
  rw [← toInf_padCLM (le_max_left s t), ← toInf_padCLM (le_max_right s t)]
  exact congrArg (toInf _ n) (DFunLike.congr_fun hd v)

/-- A smooth map has only one derivative. -/
theorem hasDerivative_unique {P Q : Piece n} {j : P.pts → Q.pts} {A B : P.pts → GLn n}
    (hA : HasDerivative P Q j A) (hB : HasDerivative P Q j B) : A = B := by
  funext p
  obtain ⟨r, U, f, g, y, hU, hf, hg, rfl, hw⟩ := exists_chart p
  obtain ⟨s, f₁, hf₁, h₁⟩ := hA r U f g hU hf hg
  obtain ⟨t, f₂, hf₂, h₂⟩ := hB r U f g hU hf hg
  refine Units.ext (ContinuousLinearMap.ext fun w => ?_)
  obtain ⟨v, hv⟩ := hw w
  refine coord_unique ((h₁ y).2 v w hv) ?_
  rw [toInf_fderiv_eq hU hf₁ hf₂ (fun z hz => (h₁ ⟨z, hz⟩).1.symm.trans (h₂ ⟨z, hz⟩).1) y.2]
  exact (h₂ y).2 v w hv

/-- A smooth open embedding is determined by its map of points. -/
theorem Man.hom_ext {P Q : Man n} {f g : P ⟶ Q} (h : Bun.Hom.map f.1 = Bun.Hom.map g.1) : f = g :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext (congrFun (hasDerivative_unique f.2.2
    (h ▸ g.2.2)))))

end Supplements.TangentLift

end
