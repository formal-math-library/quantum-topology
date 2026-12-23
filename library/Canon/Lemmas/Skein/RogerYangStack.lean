/-
Generalized framed links under height changes and disjoint union.
-/
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Skein.TangleStack

/-!
# Layers of generalized framed links

A generalized framed link moved by an increasing change of heights is one, and so is the union
of two disjoint ones.  Hence two links can be stacked.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.RogerYang

open TangleStack

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ} {c' : Fin n' → ℝ × ℝ → Sbar × ℝ}
  {a' : Fin m' → ℝ × ℝ → Sbar × ℝ}

/-- A change of heights with positive derivative carries a parametrised generalized framed link
to one. -/
theorem IsLinkParam.prodMap_id (hc : IsLinkParam V c a) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    IsLinkParam V (fun i => Prod.map id h ∘ c i) (fun j => Prod.map id h ∘ a j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  have hinj : Function.Injective (Prod.map (id : Sbar → Sbar) h) :=
    Function.injective_id.prodMap (Height.injective_of_deriv_pos hd)
  refine ⟨isBandFamily_push h1 hh hd, ?_,
    fun j => (Height.contMDiff_prodMap_id hh).comp_contMDiffOn (h3 j), fun j p hp => ?_,
    fun j j' p hp p' hp' heq => h5 j j' p hp p' hp' (hinj heq), fun j p hp => h6 j p hp,
    fun j t ht s hs => h7 j t ht s hs,
    fun j t ht => (strictMono_of_deriv_pos hd).comp_strictMonoOn (h8 j t ht), ?_⟩
  · rw [TangleStack.bandSet_comp]
    rintro _ ⟨p, hp, rfl⟩
    exact h2 p hp
  · exact injective_mfderivWithin_push hp (((h3 j).mdifferentiableOn (by simp)) p hp)
      (h4 j p hp) (hh.differentiable (by simp) _) (hd _).ne'
  · rw [TangleStack.bandSet_comp, arcBandSet_comp]
    exact (disjoint_image_iff hinj).2 h9

/-- Two parametrised generalized framed links with disjoint sets of points form, side by side, a
parametrised generalized framed link. -/
theorem IsLinkParam.append (hc : IsLinkParam V c a) (hc' : IsLinkParam V c' a')
    (hd : Disjoint (bandSystemSet c a) (bandSystemSet c' a')) :
    IsLinkParam V (Fin.append c c') (Fin.append a a') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ := hc'
  have d12 : Disjoint (bandSet c) (arcBandSet a') := hd.mono subset_union_left subset_union_right
  have d21 : Disjoint (arcBandSet a) (bandSet c') := hd.mono subset_union_right subset_union_left
  have d22 : Disjoint (arcBandSet a) (arcBandSet a') :=
    hd.mono subset_union_right subset_union_right
  refine ⟨isBandFamily_append h1 h1' (hd.mono subset_union_left subset_union_left), ?_,
    fun j => ?_, fun j => ?_, fun j j' p hp p' hp' heq => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · rw [TangleStack.bandSet_append]
    exact fun p hp => hp.elim (h2 p) (h2' p)
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h3 j
    | right j => rw [Fin.append_right]; exact h3' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h4 j
    | right j => rw [Fin.append_right]; exact h4' j
  · induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [Fin.append_left, Fin.append_left] at heq
        obtain ⟨rfl, h⟩ := h5 j j' p hp p' hp' heq
        exact ⟨rfl, h⟩
      | right j' =>
        rw [Fin.append_left, Fin.append_right] at heq
        exact absurd heq fun h => disjoint_left.1 d22 (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
          (mem_iUnion.2 ⟨j', p', hp', h.symm⟩)
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [Fin.append_right, Fin.append_left] at heq
        exact absurd heq fun h => disjoint_left.1 d22 (mem_iUnion.2 ⟨j', p', hp', rfl⟩)
          (mem_iUnion.2 ⟨j, p, hp, h⟩)
      | right j' =>
        rw [Fin.append_right, Fin.append_right] at heq
        obtain ⟨rfl, h⟩ := h5' j j' p hp p' hp' heq
        exact ⟨rfl, h⟩
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h6 j
    | right j => rw [Fin.append_right]; exact h6' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h7 j
    | right j => rw [Fin.append_right]; exact h7' j
  · induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact h8 j
    | right j => rw [Fin.append_right]; exact h8' j
  · rw [TangleStack.bandSet_append, arcBandSet_append]
    exact (h9.union_right d12).union_left (d21.symm.union_right h9')

/-- The empty family of bands parametrises a generalized framed link. -/
theorem isLinkParam_empty :
    IsLinkParam V (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Sbar × ℝ)) := by
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ)) = ∅ := by
    ext x
    simp [bandSet]
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, ?_, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩ <;> simp [hb]

/-- Two parametrised links pushed to the positive and to the negative heights form a parametrised
link. -/
theorem IsLinkParam.stack (hc : IsLinkParam V c a) (hc' : IsLinkParam V c' a') :
    IsLinkParam V
      (Fin.append (fun i => Prod.map id Height.up ∘ c i) (fun i => Prod.map id Height.down ∘ c' i))
      (Fin.append (fun j => Prod.map id Height.up ∘ a j)
        (fun j => Prod.map id Height.down ∘ a' j)) := by
  refine (hc.prodMap_id Height.contDiff_up Height.deriv_up_pos).append
    (hc'.prodMap_id Height.contDiff_down Height.deriv_down_pos) ?_
  rw [bandSystemSet_comp, bandSystemSet_comp]
  exact Height.disjoint_image_up_down _ _

end Skein.RogerYang
