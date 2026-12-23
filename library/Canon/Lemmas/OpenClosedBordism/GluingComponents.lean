/-
Which points of cylinders and gluings are joined, and free boundary of gluings.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.Glue
import Canon.Bordism.OpenClosed.Relabel
import Canon.Lemmas.OpenClosedBordism.Corner

/-!
# Components and free boundary of gluings

A cylinder read through a diffeomorphism joins `x` to the image of `x` and to no point of another
component, so cylinders read through diffeomorphisms which permute the components differently are
not equivalent.  A gluing along the empty one-manifold joins no incoming to an outgoing point,
and a free boundary point off the seam stays free after gluing.

## Main results

* `OpenClosedBordism.Equiv.joined_iff`: equivalent cobordisms join the same points of their ends.
* `OpenClosedBordism.not_equiv_ofDiffeo_of_not_joined`.
* `OpenClosedBordism.not_joined_glue_empty`.
* `OpenClosedBordism.glueInl_mem_freeBoundary`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace OpenClosedBordism

variable {X Y Z : CompactOrientedCurve}

/-- Equivalent cobordisms join the same points of their two ends. -/
theorem Equiv.joined_iff {W W' : OpenClosedBordism X Y} (h : W.Equiv W') (x : X.carrier)
    (y : Y.carrier) :
    Joined (W.inEnd x) (W.outEnd y) ↔ Joined (W'.inEnd x) (W'.outEnd y) := by
  obtain ⟨ψ, -, hi, ho⟩ := h
  rw [← hi x, ← ho y]
  refine ⟨fun j => ⟨j.somePath.map ψ.continuous⟩, fun j => ?_⟩
  have j' : Joined (ψ.symm (ψ (W.inEnd x))) (ψ.symm (ψ (W.outEnd y))) :=
    ⟨j.somePath.map ψ.symm.continuous⟩
  rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at j'

/-- The cylinder read through `f` joins the incoming `x` to the outgoing `y` exactly when `x` and
the preimage of `y` are joined in the one-manifold. -/
theorem joined_ofDiffeo_iff (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f) (x : X.carrier) (y : Y.carrier) :
    Joined ((ofDiffeo f hf).inEnd x) ((ofDiffeo f hf).outEnd y) ↔ Joined x (f.symm y) := by
  show Joined ((cylinder X).inEnd x) ((cylinder X).outEnd (f.symm y)) ↔ _
  have hin : (cylinder X).inEnd x = ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), x) :=
    Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp))) rfl
  have hout : (cylinder X).outEnd (f.symm y) = ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), f.symm y) :=
    Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp))) rfl
  rw [hin, hout]
  have : PathConnectedSpace (Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact ⟨fun j => ⟨j.somePath.map continuous_snd⟩,
    fun j => ⟨(PathConnectedSpace.somePath _ _).prod j.somePath⟩⟩

/-- Cylinders read through two diffeomorphisms are not equivalent when some point goes to points
of different components. -/
theorem not_equiv_ofDiffeo_of_not_joined {f g : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier}
    (hf : X.orientation.Preserves Y.orientation f) (hg : X.orientation.Preserves Y.orientation g)
    {x : X.carrier} (h : ¬ Joined (f x) (g x)) :
    ¬ (OpenClosedBordism.ofDiffeo f hf).Equiv (OpenClosedBordism.ofDiffeo g hg) := fun he => by
  have hj : Joined x (g.symm (f x)) := (joined_ofDiffeo_iff g hg x (f x)).1
    ((he.joined_iff x (f x)).1 ((joined_ofDiffeo_iff f hf x (f x)).2
      (by rw [f.symm_apply_apply])))
  have j' : Joined (g x) (g (g.symm (f x))) := ⟨hj.somePath.map g.continuous⟩
  rw [g.apply_symm_apply] at j'
  exact h j'.symm

/-- A gluing along the empty one-manifold joins no incoming point to an outgoing one. -/
theorem not_joined_glue_empty (W₁ : OpenClosedBordism X CompactOrientedCurve.empty)
    (W₂ : OpenClosedBordism CompactOrientedCurve.empty Y) (x : X.carrier) (y : Y.carrier) :
    ¬ Joined ((glue W₁ W₂).inEnd x) ((glue W₁ W₂).outEnd y) := by
  intro j
  rw [← (isGluing_glue W₁ W₂).2.1 x, ← (isGluing_glue W₁ W₂).2.2 y] at j
  have hd : Disjoint (range (glueInl W₁ W₂)) (range (glueInr W₁ W₂)) :=
    disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
      isEmptyElim ((glueInl_eq_glueInr_iff W₁ W₂ a b).1 (ha.trans hb.symm)).choose
  have hc : IsCompl (range (glueInl W₁ W₂)) (range (glueInr W₁ W₂)) :=
    ⟨hd, codisjoint_iff.2 (range_glueInl_union W₁ W₂)⟩
  have hl : Continuous (glueInl W₁ W₂) := GluedSpace.continuous_inl
  have hr : Continuous (glueInr W₁ W₂) := GluedSpace.continuous_inr
  have ho : IsOpen (range (glueInl W₁ W₂)) := by
    rw [← hc.symm.compl_eq]
    exact (isCompact_range hr).isClosed.isOpen_compl
  have h := (isPreconnected_range j.somePath.continuous).subset_isClopen
    ⟨(isCompact_range hl).isClosed, ho⟩ ⟨_, ⟨0, j.somePath.source⟩, ⟨_, rfl⟩⟩
    ⟨1, j.somePath.target⟩
  exact disjoint_left.1 hd h ⟨_, rfl⟩

/-- A free boundary point which is no outgoing point stays free after gluing at that end. -/
theorem glueInl_mem_freeBoundary (W₁ : OpenClosedBordism X Y) (W₂ : OpenClosedBordism Y Z)
    {w : W₁.carrier} (hw : w ∈ W₁.freeBoundary) (hne : ∀ y, w ≠ W₁.outEnd y) :
    glueInl W₁ W₂ w ∈ (glue W₁ W₂).freeBoundary := by
  have hseam : w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
    rw [image_zero_eq_range]
    exact fun ⟨y, hy⟩ => hne y (hy.symm.trans (W₁.outCollar_zero y))
  refine ⟨((isLocalDiffeomorphAt_glueInl W₁ W₂ w hseam).isBoundaryPoint_iff (by simp)).1 hw.1, ?_⟩
  rintro (⟨x, hx, e⟩ | ⟨z, -, e⟩)
  · rw [← (isGluing_glue W₁ W₂).2.1 x] at e
    exact hw.2 (Or.inl ⟨x, hx, injective_glueInl W₁ W₂ e⟩)
  · rw [← (isGluing_glue W₁ W₂).2.2 z] at e
    obtain ⟨y, hy, -⟩ := (glueInl_eq_glueInr_iff W₁ W₂ w _).1 e.symm
    exact hne y (hy.trans (W₁.outCollar_zero y))

/-- An equivalence carries free boundary to free boundary. -/
theorem Equiv.freeBoundary_nonempty {W W' : OpenClosedBordism X Y} (h : W.Equiv W')
    (hne : W.freeBoundary.Nonempty) : W'.freeBoundary.Nonempty := by
  obtain ⟨ψ, -, hi, ho⟩ := h
  obtain ⟨w, hw, hw'⟩ := hne
  refine ⟨ψ w, ((ψ.isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)).1 hw, ?_⟩
  rintro (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
  · exact hw' (Or.inl ⟨x, hx, ψ.injective ((hi x).trans e)⟩)
  · exact hw' (Or.inr ⟨y, hy, ψ.injective ((ho y).trans e)⟩)

end OpenClosedBordism

end
