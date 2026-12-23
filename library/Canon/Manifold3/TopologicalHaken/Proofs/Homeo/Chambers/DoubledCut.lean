/-
The preimage of a cut of a manifold in its double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The doubled cut

A collared set of a space whose collar keeps the seam has a preimage in the double that is
collared too, the collar being copied into each copy; the flip keeps it with the heights.

## Main definitions

* `LowDimensionalTopology.Doubling.toCopy`: a point put into the copy of another.
* `LowDimensionalTopology.Doubling.doubledCut`: the collared preimage.

## Main results

* `LowDimensionalTopology.Doubling.flip_doubledCollar`: the flip keeps the collar and its heights.
-/

noncomputable section

open Set Topology Function

namespace LowDimensionalTopology.Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M)

open Classical in
/-- The point `x` in the copy of the point `y`, in the first if `y` is on the seam. -/
def toCopy (y : M) (x : X) : M :=
  if D.copy false (D.fold y) = y then D.copy false x else D.copy true x

/-- The fold takes it back. -/
@[simp]
theorem fold_toCopy (y : M) (x : X) : D.fold (D.toCopy y x) = x := by
  unfold toCopy
  split_ifs <;> exact D.fold_copy _ _

/-- It is the copy of a point in that copy, off the seam. -/
theorem toCopy_copy {b : Bool} {x₀ x : X} (h : x₀ ∈ D.seam → x ∈ D.seam) :
    D.toCopy (D.copy b x₀) x = D.copy b x := by
  unfold toCopy
  rw [D.fold_copy]
  cases b
  · rw [if_pos rfl]
  · split_ifs with hb
    · exact (D.copy_eq_iff x).2 (h ((D.copy_eq_iff x₀).1 hb))
    · rfl

/-- A point put into its own copy is itself. -/
theorem toCopy_fold (y : M) : D.toCopy y (D.fold y) = y := by
  obtain ⟨b, x, rfl⟩ := D.exists_copy y
  rw [D.fold_copy, D.toCopy_copy id]

/-- Twice is once. -/
theorem toCopy_toCopy {y : M} {x x' : X} (h : D.fold y ∈ D.seam → x ∈ D.seam)
    (h' : x ∈ D.seam → x' ∈ D.seam) : D.toCopy (D.toCopy y x) x' = D.toCopy y x' := by
  obtain ⟨b, z, rfl⟩ := D.exists_copy y
  rw [D.fold_copy] at h
  rw [D.toCopy_copy h, D.toCopy_copy h', D.toCopy_copy (h' ∘ h)]

/-- The flip changes the copy. -/
theorem flip_toCopy {y : M} {x : X} (h : D.fold y ∈ D.seam → x ∈ D.seam) :
    D.flip (D.toCopy y x) = D.toCopy (D.flip y) x := by
  obtain ⟨b, z, rfl⟩ := D.exists_copy y
  rw [D.fold_copy] at h
  rw [D.flip_copy, D.toCopy_copy h, D.toCopy_copy h, D.flip_copy]

/-- Putting points into copies is continuous where it keeps the seam. -/
theorem continuous_toCopy [T2Space M] {Z : Type*} [TopologicalSpace Z] {f : Z → M} {g : Z → X}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, D.fold (f z) ∈ D.seam → g z ∈ D.seam) :
    Continuous fun z => D.toCopy (f z) (g z) := by
  have hA : ∀ b, IsClosed {z | D.copy b (D.fold (f z)) = f z} := fun b =>
    isClosed_eq (((D.copy b).continuous.comp D.fold.continuous).comp hf) hf
  have hcov : {z | D.copy false (D.fold (f z)) = f z} ∪ {z | D.copy true (D.fold (f z)) = f z} =
      univ := eq_univ_of_forall fun z => by
    obtain ⟨b, x, hx⟩ := D.exists_copy (f z)
    cases b
    · exact .inl (by rw [mem_ofPred_eq, ← hx, D.fold_copy])
    · exact .inr (by rw [mem_ofPred_eq, ← hx, D.fold_copy])
  have hon : ∀ b, ContinuousOn (fun z => D.toCopy (f z) (g z))
      {z | D.copy b (D.fold (f z)) = f z} := fun b => by
    refine ((D.copy b).continuous.comp hg).continuousOn.congr fun z hz => ?_
    have hz' : D.copy b (D.fold (f z)) = f z := hz
    show D.toCopy (f z) (g z) = D.copy b (g z)
    conv_lhs => rw [← hz']
    exact D.toCopy_copy (h z)
  have := (hon false).union_of_isClosed (hon true) (hA false) (hA true)
  rwa [hcov, continuousOn_univ] at this

variable (C : Canon.TwoSidedCut X)

/-- The preimage of the set in the double. -/
abbrev doubledSurface : Set M := D.fold ⁻¹' C.surface

/-- The collar of the preimage. -/
def doubledCollar (z : D.doubledSurface C × ℝ) : M :=
  D.toCopy z.1 (C.collar (⟨D.fold z.1, z.1.2⟩, z.2))

/-- The flip keeps the preimage. -/
theorem flip_mem_doubledSurface_iff {y : M} :
    D.flip y ∈ D.doubledSurface C ↔ y ∈ D.doubledSurface C := by
  rw [mem_preimage, mem_preimage, D.fold_flip]

variable {C} (hC : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam)
include hC

/-- The collar of the preimage is an open embedding. -/
theorem isOpenEmbedding_doubledCollar [T2Space M] : IsOpenEmbedding (D.doubledCollar C) := by
  let U : Set M := D.fold ⁻¹' range C.collar
  have hmem : ∀ z, D.doubledCollar C z ∈ U := fun z =>
    ⟨_, (D.fold_toCopy _ _).symm⟩
  have hcollar : Continuous (D.doubledCollar C) := by
    refine D.continuous_toCopy (continuous_subtype_val.comp continuous_fst) ?_
      fun z => (hC ⟨D.fold z.1, z.1.2⟩ z.2).2
    exact C.isOpenEmbedding.continuous.comp
      (((D.fold.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd)
  let k : U → C.surface × ℝ := fun u => C.coord ⟨D.fold u, u.2⟩
  have hk : Continuous k :=
    C.continuous_coord.comp ((D.fold.continuous.comp continuous_subtype_val).subtype_mk _)
  have hkc : ∀ u : U, C.collar (k u) = D.fold u := fun u => C.collar_coord _
  have hks : ∀ u : U, D.fold u ∈ D.seam → ((k u).1 : X) ∈ D.seam := fun u hu =>
    (hC (k u).1 (k u).2).1 (by rw [Prod.mk.eta, hkc]; exact hu)
  let e : D.doubledSurface C × ℝ ≃ₜ U :=
    { toFun := fun z => ⟨D.doubledCollar C z, hmem z⟩
      invFun := fun u => (⟨D.toCopy u (k u).1, by
        show D.fold _ ∈ C.surface
        rw [D.fold_toCopy]
        exact (k u).1.2⟩, (k u).2)
      left_inv := fun z => by
        have hz : k ⟨D.doubledCollar C z, hmem z⟩ = (⟨D.fold z.1, z.1.2⟩, z.2) :=
          C.isOpenEmbedding.injective ((hkc _).trans (D.fold_toCopy _ _))
        refine Prod.ext (Subtype.ext ?_) (show (k ⟨D.doubledCollar C z, hmem z⟩).2 = z.2 by rw [hz])
        show D.toCopy (D.doubledCollar C z) (k ⟨D.doubledCollar C z, hmem z⟩).1 = _
        rw [hz, doubledCollar, D.toCopy_toCopy (hC ⟨D.fold z.1, z.1.2⟩ z.2).2
          (hC ⟨D.fold z.1, z.1.2⟩ z.2).1, D.toCopy_fold]
      right_inv := fun u => by
        refine Subtype.ext ?_
        show D.toCopy (D.toCopy u (k u).1)
          (C.collar (⟨D.fold (D.toCopy u (k u).1), _⟩, (k u).2)) = _
        have h : (⟨D.fold (D.toCopy u (k u).1), by rw [D.fold_toCopy]; exact (k u).1.2⟩ :
            C.surface) = (k u).1 := Subtype.ext (D.fold_toCopy _ _)
        rw [h, Prod.mk.eta, hkc, D.toCopy_toCopy (hks u) (fun hu => ?_), D.toCopy_fold]
        rw [← hkc]
        exact (hC _ _).2 hu
      continuous_toFun := hcollar.subtype_mk _
      continuous_invFun := ((D.continuous_toCopy continuous_subtype_val
        (continuous_subtype_val.comp (continuous_fst.comp hk)) hks).subtype_mk fun u => by
          show D.fold _ ∈ C.surface
          rw [D.fold_toCopy]
          exact (k u).1.2).prodMk
          (continuous_snd.comp hk) }
  exact (C.isOpenEmbedding.isOpen_range.preimage D.fold.continuous).isOpenEmbedding_subtypeVal.comp
    e.isOpenEmbedding

/-- The preimage as a collared set. -/
abbrev doubledCut [T2Space M] : Canon.TwoSidedCut M where
  surface := D.doubledSurface C
  collar := D.doubledCollar C
  isCompact := by
    have h : D.doubledSurface C = D.copy false '' C.surface ∪ D.copy true '' C.surface := by
      ext y
      obtain ⟨b, x, rfl⟩ := D.exists_copy y
      rw [mem_preimage, D.fold_copy]
      constructor
      · intro hx
        cases b
        exacts [.inl ⟨x, hx, rfl⟩, .inr ⟨x, hx, rfl⟩]
      · rintro (⟨x', hx', h⟩ | ⟨x', hx', h⟩) <;>
        · obtain rfl : x' = x := by simpa [D.fold_copy] using congrArg D.fold h
          exact hx'
    rw [h]
    exact (C.isCompact.image (D.copy false).continuous).union
      (C.isCompact.image (D.copy true).continuous)
  isOpenEmbedding := D.isOpenEmbedding_doubledCollar hC
  collar_zero s := by
    show D.toCopy s (C.collar (⟨D.fold s, s.2⟩, 0)) = s
    rw [C.collar_zero, D.toCopy_fold]

/-- The flip keeps the collar and its heights. -/
theorem flip_doubledCollar (s : D.doubledSurface C) (t : ℝ) :
    D.flip (D.doubledCollar C (s, t)) =
      D.doubledCollar C (⟨D.flip s, (D.flip_mem_doubledSurface_iff C).2 s.2⟩, t) := by
  show D.flip (D.toCopy s (C.collar (⟨D.fold s, s.2⟩, t))) = D.toCopy (D.flip s) _
  rw [D.flip_toCopy (hC ⟨D.fold s, s.2⟩ t).2]
  congr 3
  exact Subtype.ext (D.fold_flip s).symm

end LowDimensionalTopology.Doubling

end
