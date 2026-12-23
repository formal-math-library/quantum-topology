import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles

/-!
# Extensions from the boxes of the handles

The charts about the handles have smooth inverses, there are finitely many of them, and functions
on the boxes that agree along each filled suture and vanish off compact parts extend by zero to
smooth functions of the whole manifold.

## Main results

* `Canon.Sutured.IsHandleChart.contMDiffOn_invFunOn`
* `Canon.Sutured.exists_boxExtension`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {e : N → ℂ × ℝ → M}
  {τ : N → ℝ → ℝ}

/-- The inverse of a chart about a handle is smooth on its image. -/
theorem IsHandleChart.contMDiffOn_invFunOn {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}
    (h : IsHandleChart ι γ P Q x e τ) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (invFunOn e handleBox) (e '' handleBox) := by
  rintro _ ⟨p, hp, rfl⟩
  exact (map_nhds_and_contMDiffAt_invFunOn (isOpen_ball.prod isOpen_Ioo) h.contMDiffOn h.injOn hp
    (h.bijective p hp)).2.contMDiffWithinAt

variable [IsManifold (𝓡 3) ∞ N] [T2Space M]

/-- Functions on the boxes, the same along each filled suture and vanishing off compact parts,
extend by zero to a smooth function. -/
theorem exists_boxExtension {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    {a : N → ℂ × ℝ → V} {K : N → Set (ℂ × ℝ)}
    (ha : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, a y = a x ∧ K y = K x)
    (hs : ∀ x ∈ P.filled, ContDiffOn ℝ ∞ (a x) handleBox)
    (hK : ∀ x ∈ P.filled, IsCompact (K x) ∧ K x ⊆ handleBox)
    (h0 : ∀ x ∈ P.filled, ∀ p ∈ handleBox, p ∉ K x → a x p = 0) :
    ∃ A : M → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ A ∧
      (∀ x ∈ P.filled, ∀ p ∈ handleBox, A (e x p) = a x p) ∧
      (∀ m, (∀ x ∈ P.filled, m ∉ e x '' K x) → A m = 0) ∧
      IsClosed (⋃ x ∈ P.filled, e x '' K x) := by
  classical
  set A : M → V := fun m => if h : ∃ x ∈ P.filled, m ∈ e x '' handleBox then
    a h.choose (invFunOn (e h.choose) handleBox m) else 0
  have hA : ∀ x ∈ P.filled, ∀ p ∈ handleBox, A (e x p) = a x p := fun x hx p hp => by
    have h : ∃ y ∈ P.filled, e x p ∈ e y '' handleBox := ⟨x, hx, mem_image_of_mem _ hp⟩
    obtain ⟨hy, hxy⟩ := h.choose_spec
    have hmem : h.choose ∈ connectedComponentIn P.filled x := by
      by_contra hn
      exact disjoint_left.1 (hdisj x hx _ hy hn) (mem_image_of_mem _ hp) hxy
    simp only [A, dif_pos h, hconst x hx _ hmem, (ha x hx _ hmem).1,
      (hch x hx).injOn.leftInvOn_invFunOn hp]
  have hfin : (connectedComponentIn P.filled '' P.filled).Finite := by
    refine P.finite_sutures_components.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, P.filled_subset hx, Piece.connectedComponentIn_filled hx⟩
  have : Nonempty N := P.isConnected.nonempty.to_type
  choose! r hr using fun D (hD : D ∈ connectedComponentIn P.filled '' P.filled) => hD
  have hC : (⋃ x ∈ P.filled, e x '' K x) =
      ⋃ D ∈ connectedComponentIn P.filled '' P.filled, e (r D) '' K (r D) := by
    refine Subset.antisymm (iUnion₂_subset fun x hx => ?_) (iUnion₂_subset fun D hD =>
      subset_iUnion₂ (s := fun x (_ : x ∈ P.filled) => e x '' K x) (r D) (hr D hD).1)
    obtain ⟨hyf, hy⟩ := hr _ (mem_image_of_mem (connectedComponentIn P.filled) hx)
    have hyx : r (connectedComponentIn P.filled x) ∈ connectedComponentIn P.filled x :=
      hy.subset (mem_connectedComponentIn hyf)
    refine Subset.trans (le_of_eq ?_) (subset_iUnion₂ _ (mem_image_of_mem _ hx))
    rw [hconst x hx _ hyx, (ha x hx _ hyx).2]
  have hCc : IsClosed (⋃ x ∈ P.filled, e x '' K x) := by
    rw [hC]
    exact hfin.isClosed_biUnion fun D hD => ((hK _ (hr D hD).1).1.image_of_continuousOn
      ((hch _ (hr D hD).1).continuousOn.mono (hK _ (hr D hD).1).2)).isClosed
  have hzero : ∀ m, (∀ x ∈ P.filled, m ∉ e x '' K x) → A m = 0 := fun m hm => by
    by_cases h : ∃ x ∈ P.filled, m ∈ e x '' handleBox
    · obtain ⟨x, hx, p, hp, rfl⟩ := h
      rw [hA x hx p hp, h0 x hx p hp fun hpK => hm x hx (mem_image_of_mem _ hpK)]
    · simp only [A, dif_neg h]
  refine ⟨A, fun m => ?_, hA, hzero, hCc⟩
  by_cases h : m ∈ ⋃ x ∈ P.filled, e x '' K x
  · obtain ⟨x, hx, p, hp, rfl⟩ := mem_iUnion₂.1 h
    have hB := (hch x hx).isOpen_image (isOpen_ball.prod isOpen_Ioo) Subset.rfl
    have hm : e x p ∈ e x '' handleBox := mem_image_of_mem _ ((hK x hx).2 hp)
    refine ContMDiffAt.congr_of_eventuallyEq (f := a x ∘ invFunOn (e x) handleBox) ?_ ?_
    · exact ((hs x hx).contMDiffOn.comp (hch x hx).contMDiffOn_invFunOn fun y hy =>
        invFunOn_mem hy).contMDiffAt (hB.mem_nhds hm)
    · filter_upwards [hB.mem_nhds hm] with y hy
      obtain ⟨q, hq, rfl⟩ := hy
      rw [comp_apply, (hch x hx).injOn.leftInvOn_invFunOn hq, hA x hx q hq]
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hCc.isOpen_compl.mem_nhds h] with y hy
    exact hzero y fun x hx hyx => hy (mem_iUnion₂.2 ⟨x, hx, hyx⟩)

end Canon.Sutured

end
