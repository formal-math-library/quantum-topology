/-
The pieces of a presentation of a Seifert manifold over the sphere.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold3.DehnFillingHausdorff
import Canon.Published3.Seifert.Presentation

/-!
# The pieces of a presentation of a Seifert manifold

## Main results

* `Published3.SeifertPresentation.exists_eq`: the bundle and the solid tori cover the manifold.
* `Published3.SeifertPresentation.tube_mem_range_bundle_iff`, `…eq_of_tube_eq`: they meet in the
  boundary tori only.
* `Published3.SeifertPresentation.t2Space`, `…compactSpace`: the manifold is a compact Hausdorff
  space.
* `Published3.isDehnFillingGluing_comp`, `Published3.hasLocalSign_reflect`: the pieces of the
  manifold with the opposite orientation.
-/

open scoped Manifold
open Manifold3 Topology Metric

namespace Published3

/-- Gluing maps of a Dehn filling stay gluing maps when the filled space and the solid tori are
reparametrised, as long as the boundary tori are kept. -/
theorem isDehnFillingGluing_comp {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N]
    [TopologicalSpace M] {j : N → M} {g : ι → closedBall (0 : ℂ) 1 × Circle → M}
    {T : ι → Set N} {c c' : ι → Circle → N} (h : IsDehnFillingGluing j g T c) (e : N ≃ₜ N)
    (k : ι → closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (he : ∀ i, e '' T i = T i) (hk : ∀ i x, ‖((k i x).1 : ℂ)‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1)
    (hc : ∀ i u, g i (k i (solidTorusMeridian u)) = j (e (c' i u))) :
    IsDehnFillingGluing (j ∘ e) (fun i => g i ∘ k i) T c' := by
  obtain ⟨hj, hg, hd, hcov, hint, hbd, -⟩ := h
  have hT : ∀ i, (j ∘ e) '' T i = j '' T i := fun i => by rw [Set.image_comp, he]
  have hrj : Set.range (j ∘ e) = Set.range j := e.surjective.range_comp j
  have hrg : ∀ i, Set.range (g i ∘ k i) = Set.range (g i) := fun i => (k i).surjective.range_comp _
  refine ⟨hj.comp e.isClosedEmbedding, fun i => (hg i).comp (k i).isClosedEmbedding, ?_, ?_, ?_, ?_,
    hc⟩
  · simpa only [hrg] using hd
  · simpa only [hrg, hrj] using hcov
  · simpa only [hrg, hrj, hT] using hint
  · intro i
    rw [hT, ← hbd i]
    refine (Set.image_comp (g i) (k i) _).trans (congrArg _ ?_)
    ext x
    refine ⟨?_, fun hx => ⟨(k i).symm x, ?_, (k i).apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hk i y).2 hy
    · exact (hk i _).1 (by rwa [(k i).apply_symm_apply])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

/-- The reflection of `ℝ³` in the last coordinate, which has negative determinant. -/
private theorem exists_reflection_last :
    ∃ R : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ y, R y 0 = y 0 ∧ R y 1 = y 1 ∧ R y 2 = -y 2) ∧
        LinearMap.det R.toLinearEquiv.toLinearMap < 0 := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  have hu : u ≠ 0 := fun h => by simpa [u] using congrArg (fun v => v 2) h
  refine ⟨((ℝ ∙ u)ᗮ.reflection).toContinuousLinearEquiv, fun y => ?_, ?_⟩
  · have h : (((ℝ ∙ u)ᗮ.reflection).toContinuousLinearEquiv y) = y - (2 * y 2) • u := by
      have h' : (ℝ ∙ u)ᗮ.reflection y = y - (2 * y 2) • u := by
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
        simp [u, EuclideanSpace.inner_single_left]
        module
      exact h'
    rw [h]
    refine ⟨?_, ?_, ?_⟩ <;> simp [u]
    ring
  · exact lt_of_eq_of_lt (SphereDegree.det_reflection_orthogonal_singleton hu) (by norm_num)

/-- A map of `ℝ³` that preserves orientation preserves it also after a reflection of `ℝ³`, for the
opposite orientation of the manifold. -/
theorem hasLocalSign_reflect {f g : EuclideanSpace ℝ (Fin 3) → M} {y : EuclideanSpace ℝ (Fin 3)}
    (t : ℝ) (hg : ∀ z, g z = f !₂[z 0, z 1, t - z 2])
    (h : o.HasLocalSign f !₂[y 0, y 1, t - y 2] 1) : (-o).HasLocalSign g y 1 := by
  obtain ⟨R, hR, hdet⟩ := exists_reflection_last
  let v : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, t]
  have hR' : ∀ z, R z + v = !₂[z 0, z 1, t - z 2] := fun z => by
    ext i
    fin_cases i
    · exact (add_zero _).trans (hR z).1
    · exact (add_zero _).trans (hR z).2.1
    · exact (congrArg (· + t) (hR z).2.2).trans (neg_add_eq_sub _ _)
  have h1 : (-o).HasLocalSign f (R y + v) (-1) := by
    rw [hR']
    obtain ⟨A, hA | hA, hop⟩ := h
    · exact ⟨A, Or.inr ⟨rfl, hA.2.trans (neg_neg (show _root_.Orientation ℝ
        (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from
          o.toFun (f _))).symm⟩, hop⟩
    · exact absurd hA.1 (by norm_num)
  have h2 := Manifold.Orientation.HasLocalSign.comp_linear_add (o := -o) (f := f) (y := y)
    (s := -1) R v (Or.inr ⟨rfl, hdet⟩) h1
  rw [show g = fun w => f (R w + v) from funext fun w => by rw [hg, hR']]
  simpa using h2

namespace SeifertPresentation

variable {n : ℕ} {α β : Fin (n + 2) → ℤ} (P : SeifertPresentation o α β)

/-- The circle bundle is embedded. -/
theorem bundle_injective : Function.Injective P.bundle := P.isDehnFillingGluing.1.injective

/-- The solid tori are embedded. -/
theorem tube_injective (i : Fin (n + 2)) : Function.Injective (P.tube i) :=
  (P.isDehnFillingGluing.2.1 i).injective

/-- Every point lies in the bundle or in one of the solid tori. -/
theorem exists_eq (x : M) : (∃ y, P.bundle y = x) ∨ ∃ i y, P.tube i y = x := by
  have h : x ∈ Set.range P.bundle ∪ ⋃ i, Set.range (P.tube i) :=
    P.isDehnFillingGluing.2.2.2.1 ▸ Set.mem_univ x
  simpa using h

/-- A point of a solid torus lies in the bundle exactly when it is on the boundary. -/
theorem tube_mem_range_bundle_iff (i : Fin (n + 2)) (x : closedBall (0 : ℂ) 1 × Circle) :
    P.tube i x ∈ Set.range P.bundle ↔ ‖(x.1 : ℂ)‖ = 1 := by
  obtain ⟨-, -, -, -, hint, hbd, -⟩ := P.isDehnFillingGluing
  have h : P.tube i x ∈ Set.range P.bundle ∩ Set.range (P.tube i) ↔
      P.tube i x ∈ P.tube i '' {x | ‖(x.1 : ℂ)‖ = 1} := by rw [hint, hbd]
  rw [(P.tube_injective i).mem_set_image] at h
  exact ⟨fun h' => h.1 ⟨h', x, rfl⟩, fun h' => (h.2 h').1⟩

/-- The solid tori are disjoint. -/
theorem eq_of_tube_eq {i j : Fin (n + 2)} {x y : closedBall (0 : ℂ) 1 × Circle}
    (h : P.tube i x = P.tube j y) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (P.isDehnFillingGluing.2.2.1 i j hij) ⟨x, rfl⟩ ⟨y, h.symm⟩

/-- A rotation of the boundary torus of a solid torus with the weights `b_i` and `-β_i` rotates the
fibres of the circle bundle. -/
theorem zpow_mul_zpow_rotate (θ u w : Circle) (i : Fin (n + 2)) :
    (θ ^ P.b i * u) ^ β i * (θ ^ (-β i) * w) ^ P.b i = u ^ β i * w ^ P.b i ∧
      (θ ^ P.b i * u) ^ α i * (θ ^ (-β i) * w) ^ P.a i = θ * (u ^ α i * w ^ P.a i) := by
  constructor <;> simp only [mul_zpow, ← zpow_mul]
  · rw [mul_mul_mul_comm, ← zpow_add, show P.b i * β i + -β i * P.b i = 0 by ring, zpow_zero,
      one_mul]
  · rw [mul_mul_mul_comm, ← zpow_add,
      show P.b i * α i + -β i * P.a i = 1 by linarith [P.det_eq_one i], zpow_one]

include P in
/-- The manifold is a Hausdorff space. -/
theorem t2Space : T2Space M := P.isDehnFillingGluing.t2Space

include P in
/-- The manifold is compact. -/
theorem compactSpace : CompactSpace M := by
  have : CompactSpace (holedAnnulus n) := isCompact_iff_compactSpace.1
    (((isCompact_closedBall (0 : ℂ) _).diff isOpen_ball).diff (isOpen_iUnion fun _ => isOpen_ball))
  refine ⟨?_⟩
  rw [← P.isDehnFillingGluing.2.2.2.1]
  exact (isCompact_range P.isDehnFillingGluing.1.continuous).union
    (isCompact_iUnion fun i => isCompact_range (P.isDehnFillingGluing.2.1 i).continuous)

end SeifertPresentation

end Published3
