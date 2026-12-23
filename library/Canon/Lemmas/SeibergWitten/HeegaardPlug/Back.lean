/-
The lines of a three-manifold with a Heegaard plug outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart

/-!
# The lines outside the plug

* `SeibergWitten.HeegaardPlug.Plug.exists_back`: these lines are coordinates.
-/

open Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T}

/-- The lines of the ellipsoid avoid the middle of the box except at the times at which they run
through it. -/
theorem Plug.line_mem_source (P : Plug o ι a b c μ β) (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) {q : ℂ × ℝ} (h1 : 5 / 2 - T < q.2) (h2 : q.2 < T + 1 / 2)
    (h : q.2 ≤ 5 / 2 → 1 / 2 < ‖q.1‖) : E.line (1 / 2 + s * q.1, q.2) ∈ P.outer.source := by
  rw [P.outer_source]
  rintro ⟨r, hr, hrq⟩
  have hr' : r ∈ cylinder 1 0 3 := ⟨closedBall_subset_closedBall (by norm_num) hr.1,
    by linarith [hr.2.1], by linarith [hr.2.2]⟩
  rw [hβ.apply r (hβ.cylinder_subset hs hs1 hr')] at hrq
  obtain rfl := E.eq_of_scale_eq hs hrq
    (abs_lt.2 ⟨by linarith [hr.2.2], by linarith [hr.2.1]⟩)
  linarith [h hr.2.2, mem_closedBall_zero_iff.1 hr.1]

/-- The lines outside the plug are coordinates. -/
theorem Plug.exists_back (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) (P : Plug o ι a b c μ β) : ∃ back : OpenPartialHomeomorph (ℂ × ℝ) M,
      IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) back ∧
      back.source = {q | q.2 ∈ Ioo (1 / 2) (T + 1 / 2) ∧ (q.2 ≤ 5 / 2 → 1 < ‖q.1‖)} ∧
      ∀ q ∈ back.source, back q = P.outer (E.line (1 / 2 + s * q.1, q.2)) := by
  set U : Set (ℂ × ℝ) := {q | q.2 ∈ Ioo (1 / 2) (T + 1 / 2) ∧ (q.2 ≤ 5 / 2 → 1 < ‖q.1‖)}
  have hU : IsOpen U := by
    have h : U = {q | q.2 ∈ Ioo (1 / 2) (T + 1 / 2)} ∩ ({q | 5 / 2 < q.2} ∪ {q | 1 < ‖q.1‖}) := by
      ext q
      simp only [U, mem_ofPred_eq, mem_inter_iff, mem_union, ← not_le, imp_iff_not_or]
    rw [h]
    exact (isOpen_Ioo.preimage continuous_snd).inter ((isOpen_lt continuous_const
      continuous_snd).union (isOpen_lt continuous_const continuous_fst.norm))
  have hout (q : ℂ × ℝ) (hq : q ∈ U) : E.line (1 / 2 + s * q.1, q.2) ∈ P.outer.source :=
    P.line_mem_source hs hs1 hβ (by linarith [hq.1.1]) hq.1.2 fun h => by linarith [hq.2 h]
  obtain ⟨back, h1, h2, h3⟩ := exists_isSmoothChart (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (I' := 𝓡 3)
    (f := fun q : ℂ × ℝ => P.outer (E.line (1 / 2 + s * q.1, q.2))) hU
    (fun p hp q hq h => E.eq_of_scale_eq hs (P.outer.injOn (hout p hp) (hout q hq) h) (abs_lt.2
      ⟨by linarith [hp.1.2, hq.1.1], by linarith [hp.1.1, hq.1.2]⟩)) fun q hq => by
        have h := (E.isLocalDiffeomorphAt_scale hs q).comp (𝓡 3) M
          (P.isSmoothChart_outer.isLocalDiffeomorphAt (hout q hq))
        rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact ⟨back, h1, h2, fun q _ => congrFun h3 q⟩

end SeibergWitten.HeegaardPlug
