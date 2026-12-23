/-
Rules for functions with bounded derivatives on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient

/-!
# Functions with bounded derivatives

Sums, products and derivatives of functions on `ℝ × Y` whose derivatives of all orders along a frame
are bounded by a weight.

## Main results

* `SeibergWitten.VortexSurface.HasPathBound.bilin`: products.
* `SeibergWitten.VortexSurface.hasPathBound_sum_pathDeriv`: linear combinations of derivatives.
-/

open Manifold Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [CompactSpace Y]
  {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {w w' : ℝ → ℝ} {S : Set (ℝ × Y)} {f : ℝ → Y → F}
  {g : ℝ → Y → G}

/-- The part of the ambient space over a set. -/
def Ambient.over {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Ambient e V)
    (S : Set (ℝ × Y)) : Set (ℝ × V) :=
  {q | q.2 ∈ range A.emb ∧ (q.1, A.retract q.2) ∈ S}

include he in
/-- Bounded derivatives on the product and in the ambient space. -/
theorem Ambient.hasPathBound_iff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Ambient e V) (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hw : ∀ t, 0 ≤ w t) : HasPathBound e w f S ↔ ∀ N, DerivBoundOn N (fun q => w q.1)
      (fun q : ℝ × V => f q.1 (A.retract q.2)) (A.over S) := by
  refine ⟨fun h N => A.derivBoundOn_comp he hf h hw (isCompact_range A.contMDiff_emb.continuous)
    (range_subset_iff.2 A.emb_mem) N, fun h => ?_⟩
  refine A.hasPathBound he (isOpen_univ.prod A.isOpen_dom) subset_rfl (A.contDiffOn_comp hf)
    (fun p _ => ⟨trivial, A.emb_mem _⟩) hw (fun N => (h N).mono_set ?_)
      fun p _ => by simp [A.retract_emb]
  exact image_subset_iff.2 fun p hp => ⟨⟨_, rfl⟩, by simpa [A.retract_emb] using hp⟩

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- This part is in the domain of the retraction. -/
theorem Ambient.over_subset {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : Ambient e V) : A.over S ⊆ univ ×ˢ A.dom := by
  rintro q ⟨⟨y, hy⟩, -⟩
  exact ⟨trivial, hy ▸ A.emb_mem y⟩

include he in
/-- An ambient space, if there are points at all. -/
theorem exists_ambient' [T2Space Y] (hS : S.Nonempty) :
    ∃ m : ℕ, Nonempty (Ambient e (EuclideanSpace ℝ (Fin m))) :=
  have : Nonempty Y := ⟨hS.some.2⟩
  exists_ambient he

namespace HasPathBound

variable [T2Space Y]

include he in
/-- Products of functions with bounded derivatives. -/
theorem bilin (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) ∞ fun p : ℝ × Y => g p.1 p.2)
    (B : F →L[ℝ] G →L[ℝ] H) (hw : ∀ t, 0 ≤ w t) (hw' : ∀ t, 0 ≤ w' t) (h : HasPathBound e w f S)
    (h' : HasPathBound e w' g S) :
    HasPathBound e (fun t => w t * w' t) (fun t y => B (f t y) (g t y)) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact fun l => ⟨0, by simp⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient' he hS
  refine (A.hasPathBound_iff he (B.isBoundedBilinearMap.contDiff.comp_contMDiff
    (hf.prodMk_space hg)) fun t => mul_nonneg (hw t) (hw' t)).2 fun N => ?_
  exact DerivBoundOn.bilinear (isOpen_univ.prod A.isOpen_dom) A.over_subset B (A.contDiffOn_comp hf)
    (A.contDiffOn_comp hg) (fun _ _ => hw _) (fun _ _ => hw' _)
      ((A.hasPathBound_iff he hf hw).1 h N) ((A.hasPathBound_iff he hg hw').1 h' N)

include he in
/-- Linear images of functions with bounded derivatives. -/
theorem clm (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2)
    (L : F →L[ℝ] G) (hw : ∀ t, 0 ≤ w t) (h : HasPathBound e w f S) :
    HasPathBound e w (fun t y => L (f t y)) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact fun l => ⟨0, by simp⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient' he hS
  exact (A.hasPathBound_iff he (L.contDiff.comp_contMDiff hf) hw).2 fun N =>
    DerivBoundOn.clm (isOpen_univ.prod A.isOpen_dom) A.over_subset L (A.contDiffOn_comp hf)
      ((A.hasPathBound_iff he hf hw).1 h N)

include he in
/-- Sums of functions with bounded derivatives. -/
theorem add {g : ℝ → Y → F}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => g p.1 p.2)
    (hw : ∀ t, 0 ≤ w t) (h : HasPathBound e w f S) (h' : HasPathBound e w g S) :
    HasPathBound e w (fun t y => f t y + g t y) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact fun l => ⟨0, by simp⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient' he hS
  exact (A.hasPathBound_iff he (hf.add hg) hw).2 fun N =>
    DerivBoundOn.add (isOpen_univ.prod A.isOpen_dom) A.over_subset (A.contDiffOn_comp hf)
      (A.contDiffOn_comp hg) ((A.hasPathBound_iff he hf hw).1 h N)
      ((A.hasPathBound_iff he hg hw).1 h' N)

include he in
/-- Smooth functions on the three-manifold have bounded derivatives. -/
theorem const {c : Y → F} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ c) :
    HasPathBound e (fun _ => 1) (fun _ => c) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact fun l => ⟨0, by simp⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient' he hS
  refine (A.hasPathBound_iff he (f := fun _ => c) (hc.comp contMDiff_snd)
    fun _ => zero_le_one).2 fun N => ?_
  exact (DerivBoundOn.comp_snd A.isOpen_dom (contMDiffOn_iff_contDiffOn.1
    (hc.comp_contMDiffOn A.contMDiffOn_retract)) (isCompact_range A.contMDiff_emb.continuous)
      (range_subset_iff.2 A.emb_mem)).mono_set fun q hq => ⟨trivial, hq.1⟩

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- Derivatives of functions with bounded derivatives. -/
theorem pathDeriv (h : HasPathBound e w f S) (k : Fin 4) :
    HasPathBound e w (fun t y => pathDeriv e f t y (unit k)) S := fun l => by
  simpa only [pathDerivs_append, pathDerivs] using h (l ++ [k])

end HasPathBound

variable [T2Space Y]

include he in
/-- Linear combinations of the derivatives are smooth with bounded derivatives. -/
theorem hasPathBound_sum_pathDeriv
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2) (hw : ∀ t, 0 ≤ w t)
    (h : HasPathBound e w f S) (L : Fin 4 → F →L[ℝ] G) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) ∞
      (fun p : ℝ × Y => ∑ k, L k (pathDeriv e f p.1 p.2 (unit k))) ∧
        HasPathBound e w (fun t y => ∑ k, L k (pathDeriv e f t y (unit k))) S := by
  have h1 (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, G) ∞
      fun p : ℝ × Y => L k (pathDeriv e f p.1 p.2 (unit k)) :=
    (L k).contDiff.comp_contMDiff (contMDiff_pathDeriv he hf (unit k))
  have h2 (k : Fin 4) : HasPathBound e w (fun t y => L k (pathDeriv e f t y (unit k))) S :=
    .clm he (contMDiff_pathDeriv he hf (unit k)) (L k) hw (h.pathDeriv k)
  refine ⟨contMDiff_finsetSum fun k _ => h1 k, ?_⟩
  simp only [Fin.sum_univ_four]
  exact .add he ((h1 0).add (h1 1) |>.add (h1 2)) (h1 3) hw (.add he ((h1 0).add (h1 1)) (h1 2) hw
    (.add he (h1 0) (h1 1) hw (h2 0) (h2 1)) (h2 2)) (h2 3)

end SeibergWitten.VortexSurface
