import Canon.Lemmas.Port.Notions.Manifold.PL.Basic

/-!
# Lemmas on piecewise-linear maps

Pasting of piecewise-affine maps, elementary examples, and the behaviour of piecewise-linear
maps in charts.
-/

open Set Topology
open scoped Manifold

namespace Port

section Affine

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {s : Set E}

/-- A continuous map which on every point of a set agrees with one of finitely many affine maps
is piecewise linear there. -/
theorem isPiecewiseAffineOn_of_selection (hf : ContinuousOn f s) (A : Set (E →ᴬ[ℝ] F))
    (hA : A.Finite) (h : ∀ y ∈ s, ∃ g ∈ A, f y = g y) : IsPiecewiseAffineOn f s :=
  ⟨hf, fun _ _ ↦ ⟨s, self_mem_nhdsWithin, A, hA, h⟩⟩

theorem IsPiecewiseAffineOn.prodMk {g : E → G} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun x ↦ (f x, g x)) s := by
  refine ⟨hf.1.prodMk hg.1, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, image2 (fun a b ↦ a.prod b) A B,
    hA.image2 _ hB, fun y hy ↦ ?_⟩
  obtain ⟨a, ha, hya⟩ := hUA y hy.1
  obtain ⟨b, hb, hyb⟩ := hVB y hy.2
  exact ⟨a.prod b, mem_image2_of_mem ha hb, by simp [hya, hyb]⟩

/-- An affine map commutes with combinations of total weight one over a finite set. -/
theorem affine_map_finsetSum {ι : Type*} (f : E →ᴬ[ℝ] F) (s : Finset ι) {w : ι → ℝ}
    (hw : ∑ i ∈ s, w i = 1) (p : ι → E) :
    f (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i • f (p i) := by
  have h : ∀ x, f x = f.contLinear x + f 0 := fun x ↦ congrFun f.decomp x
  simp only [h (∑ i ∈ s, w i • p i), h (p _), map_sum, map_smul, smul_add,
    Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul]

end Affine

end Port
