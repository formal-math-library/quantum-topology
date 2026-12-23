/-
Arcs in the closed annulus that can be moved into a short arc of a boundary circle do not go
around the annulus.
-/
import Canon.Lemmas.Skein.PuncturedBigon.Model
import Mathlib.Topology.Homotopy.Lifting

/-!
# Arcs that can be moved into the boundary do not go around the annulus

Let `K` be a continuous family of paths in the closed annulus `circle × [0, 1]`, all with the
same end points, whose last member lies in the arc of the boundary circle `circle × {0}` with the
angles in `[lo, hi]`, an arc shorter than the whole circle.  If an angle is chosen continuously
along the first member of the family and starts in `[lo, hi]`, then it ends in `[lo, hi]`: the
first member does not go around the annulus.  The proof lifts the directions of the paths along
the covering map `Circle.exp`.

## Main statements

* `Skein.PuncturedBigonModel.angle_one_mem_Icc`: the statement above.
* `Skein.PuncturedBigonModel.arc_one_mem_Icc`: its special case for the arcs of the curve of
  `Canon.Lemmas.Skein.PuncturedBigon.Model`.
-/

open Set Real unitInterval Surface.CutExamples

noncomputable section

namespace Skein.PuncturedBigonModel

/-- A continuous real function on the unit interval whose values are angles of points of an arc
`exp '' [lo, hi]` of the circle shorter than the whole circle, and which starts in `[lo, hi]`,
stays in `[lo, hi]`. -/
theorem mem_Icc_of_exp_mem {lo hi : ℝ} (h : hi < lo + 2 * π) {Γ : I → ℝ} (hΓ : Continuous Γ)
    (hmem : ∀ t, Circle.exp (Γ t) ∈ Circle.exp '' Icc lo hi) (h0 : Γ 0 ∈ Icc lo hi) (t : I) :
    Γ t ∈ Icc lo hi := by
  have hpi := Real.pi_pos
  have hclopen : IsClopen (Γ ⁻¹' Icc lo hi) := by
    refine ⟨isClosed_Icc.preimage hΓ, ?_⟩
    have e : Γ ⁻¹' Icc lo hi = Γ ⁻¹' Ioo (hi - 2 * π) (lo + 2 * π) := by
      ext s
      constructor
      · intro hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · intro hs
        obtain ⟨x, hx, hxe⟩ := hmem s
        have hxs : x = Γ s :=
          eq_of_exp_eq hxe (abs_lt.2 ⟨by linarith [hx.1, hs.2], by linarith [hx.2, hs.1]⟩)
        change Γ s ∈ Icc lo hi
        rw [← hxs]
        exact hx
    rw [e]
    exact isOpen_Ioo.preimage hΓ
  have huniv := hclopen.eq_univ ⟨0, h0⟩
  exact (eq_univ_iff_forall.1 huniv) t

/-- Let `K` be a continuous family of paths in the closed annulus with fixed end points whose
last member lies in the arc of the circle `circle × {0}` with the angles in `[lo, hi]`, where
`hi < lo + 2 π`.  If `θ` is a continuous choice of an angle along the first member of the family
and `θ 0` lies in `[lo, hi]`, then `θ 1` lies in `[lo, hi]`. -/
theorem angle_one_mem_Icc {K : I × I → Annulus} (hK : Continuous K)
    (hend : ∀ u, K (u, 0) = K (0, 0) ∧ K (u, 1) = K (0, 1)) {lo hi : ℝ} (h : hi < lo + 2 * π)
    (h1 : ∀ t, K (1, t) ∈ annulusPt '' Icc lo hi) {θ : I → ℝ} (hθ : Continuous θ)
    (hθK : ∀ t, annulusDir (K (0, t)) = Circle.exp (θ t)) (h0 : θ 0 ∈ Icc lo hi) :
    θ 1 ∈ Icc lo hi := by
  have cov := Circle.isCoveringMap_exp
  let γ₀ : C(I, Circle) :=
    ⟨fun t => annulusDir (K (0, t)), continuous_annulusDir.comp (hK.comp (by fun_prop))⟩
  let γ₁ : C(I, Circle) :=
    ⟨fun t => annulusDir (K (1, t)), continuous_annulusDir.comp (hK.comp (by fun_prop))⟩
  have hrel : γ₀.HomotopicRel γ₁ {0, 1} :=
    ⟨{ toFun := fun q => annulusDir (K q)
       continuous_toFun := continuous_annulusDir.comp hK
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl
       prop' := by
        rintro u t (rfl | rfl)
        · exact congrArg annulusDir (hend u).1
        · exact congrArg annulusDir (hend u).2 }⟩
  have h₀ : γ₀ 0 = Circle.exp (θ 0) := hθK 0
  have h₁ : γ₁ 0 = Circle.exp (θ 0) := by
    change annulusDir (K (1, 0)) = _
    rw [(hend 1).1]
    exact hθK 0
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel (θ 0) h₀ h₁
  have e₀ : (⟨θ, hθ⟩ : C(I, ℝ)) = cov.liftPath γ₀ (θ 0) h₀ := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (hθK t).symm, rfl⟩
  have hΓ : ∀ t, cov.liftPath γ₁ (θ 0) h₁ t ∈ Icc lo hi := by
    refine mem_Icc_of_exp_mem h (cov.liftPath γ₁ (θ 0) h₁).continuous (fun t => ?_)
      (by rw [cov.liftPath_zero]; exact h0)
    have hl : Circle.exp (cov.liftPath γ₁ (θ 0) h₁ t) = annulusDir (K (1, t)) :=
      congrFun (cov.liftPath_lifts γ₁ (θ 0) h₁) t
    obtain ⟨x, hx, hxe⟩ := h1 t
    exact ⟨x, hx, by rw [hl, ← hxe, annulusDir_annulusPt]⟩
  have e1 : θ 1 = cov.liftPath γ₁ (θ 0) h₁ 1 := by
    rw [← key, ← e₀]
    rfl
  rw [e1]
  exact hΓ 1

/-- Shifting both angles of an arc of the curve by `2 π` does not change the arc. -/
theorem arc_add_two_pi (θ₀ θ₁ : ℝ) : arc (θ₀ + 2 * π) (θ₁ + 2 * π) = arc θ₀ θ₁ := by
  funext t
  unfold arc
  have e : θ₀ + 2 * π + t * (θ₁ + 2 * π - (θ₀ + 2 * π)) = θ₀ + t * (θ₁ - θ₀) + 2 * π := by ring
  rw [e]
  exact periodic_graphPt _

/-- If the arc of the curve from the angle `θ₀` to the angle `θ₁` can be moved, through paths
with its end points, into the arc of the circle `circle × {0}` with the angles in `[lo, hi]`,
where `hi < lo + 2 π`, and `θ₀` lies in `[lo, hi]`, then `θ₁` lies in `[lo, hi]`. -/
theorem arc_one_mem_Icc {θ₀ θ₁ lo hi : ℝ} (h : hi < lo + 2 * π) {K : I × I → Annulus}
    (hK : Continuous K) (h0 : ∀ t, K (0, t) = arc θ₀ θ₁ t)
    (hend : ∀ u, K (u, 0) = arc θ₀ θ₁ 0 ∧ K (u, 1) = arc θ₀ θ₁ 1)
    (h1 : ∀ t, K (1, t) ∈ annulusPt '' Icc lo hi) (hθ₀ : θ₀ ∈ Icc lo hi) : θ₁ ∈ Icc lo hi := by
  have key := angle_one_mem_Icc hK
    (fun u => ⟨(hend u).1.trans (h0 0).symm, (hend u).2.trans (h0 1).symm⟩) h h1
    (θ := fun t => θ₀ + t * (θ₁ - θ₀)) (by fun_prop)
    (fun t => by rw [h0 t]; exact annulusDir_annulusOf _ _) (by simpa using hθ₀)
  simpa using key

end Skein.PuncturedBigonModel
