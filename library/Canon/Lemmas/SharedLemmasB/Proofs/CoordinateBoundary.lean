/-
The boundary of a smooth manifold in a coordinate space is its boundary as a topological manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Geometry.Manifold.Euclidean.Boundary

/-!
# The boundary of a manifold in a coordinate space

A subset `M` of a coordinate space `ℝ^A` has two boundaries.  One consists of the points that lie in
the image of no smooth regular parametrization by an open subset of `ℝⁿ`, the other of those that
have no neighbourhood in `M` homeomorphic to such a subset.  For a smooth manifold with boundary the
two are the same set, by invariance of domain.  In general the first is larger: the graph of the
absolute value is a line, but its corner has no smooth regular parametrization.

## Main results

* `SharedLemmasB.CoordinateBoundary.manifoldBoundary_eq_image`: the two boundaries of a smooth
  manifold with boundary agree.
* `SharedLemmasB.CoordinateBoundary.absGraph_ne`: for the graph of the absolute value they differ.
-/

open Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SharedLemmasB.CoordinateBoundary

open CoordinateSpace

variable {A : Type*} {M : Set (A → ℝ)} {n : ℕ}

/-- A parametrization by the half-space, on a smaller relatively open set. -/
def restrict (φ : HalfSpaceParametrization M n) {V : Set (Fin n → ℝ)} (hV : IsOpen V) :
    HalfSpaceParametrization M n where
  toPartialEquiv := φ.toPartialEquiv.restr V
  isRelOpen_source := by
    obtain ⟨W, hW, h⟩ := φ.isRelOpen_source
    exact ⟨W ∩ V, hW.inter hV, by rw [PartialEquiv.restr_source, h, inter_right_comm]⟩
  isOpen_target := by
    rw [PartialEquiv.restr_target]
    exact φ.continuousOn_invFun.isOpen_inter_preimage φ.isOpen_target hV
  continuousOn_toFun := φ.continuousOn_toFun.mono inter_subset_left
  continuousOn_invFun := φ.continuousOn_invFun.mono (by
    rw [PartialEquiv.restr_target]; exact inter_subset_left)
  smoothOn := fun a => (φ.smoothOn a).mono inter_subset_left
  linearIndependent := fun u hu => by
    have h : (fun i : Fin n => partialDerivWithin (fun w => ((φ.toFun w : M) : A → ℝ))
        (φ.source ∩ V) i u) =
        fun i => partialDerivWithin (fun w => ((φ.toFun w : M) : A → ℝ)) φ.source i u := by
      funext i a
      exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
        (fderivWithin_inter (hV.mem_nhds hu.2))
    exact h ▸ φ.linearIndependent u hu.1

/-- A parametrization by an open subset of `ℝⁿ` is a chart of `M`. -/
theorem mem_interior_of_isOpen (φ : HalfSpaceParametrization M n) (ho : IsOpen φ.source) {x : M}
    (hx : x ∈ φ.target) : x ∈ Canon.manifoldInterior n M := by
  let e : OpenPartialHomeomorph (Fin n → ℝ) M :=
    { φ.toPartialEquiv with
      open_source := ho
      open_target := φ.isOpen_target
      continuousOn_toFun := φ.continuousOn_toFun
      continuousOn_invFun := φ.continuousOn_invFun }
  exact ⟨e.symm.trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toOpenPartialHomeomorph,
    by simpa [e] using hx⟩

/-- A parametrization that reaches `x` from a point of the bounding hyperplane is a chart of `M`
that sends `x` to the boundary of the half-space. -/
theorem mem_boundary_of_apply_eq_zero [NeZero n] (φ : HalfSpaceParametrization M n) {x : M}
    (hx : x ∈ φ.target) (h0 : φ.symm x 0 = 0) : x ∈ TopManifold.boundary n M := by
  let r : (Fin n → ℝ) → EuclideanHalfSpace n := fun u =>
    ⟨WithLp.toLp 2 (Function.update u 0 (max (u 0) 0)), by simp⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_id.update 0 ((continuous_apply 0).max continuous_const))
  have hhalf : ∀ u ∈ φ.source, 0 ≤ u 0 := fun u hu => by
    obtain ⟨W, -, h⟩ := φ.isRelOpen_source
    exact (h ▸ hu : u ∈ W ∩ halfSpace n).2 0 rfl
  have hru : ∀ u, 0 ≤ u 0 → (r u).1.ofLp = u := fun u hu => by
    show Function.update u 0 (max (u 0) 0) = u
    rw [max_eq_left hu, Function.update_eq_self]
  have hur : ∀ w : EuclideanHalfSpace n, r w.1.ofLp = w := fun w =>
    Subtype.ext (WithLp.ofLp_injective 2 (hru _ w.2))
  let Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n) :=
    { toFun := fun y => r (φ.symm y)
      invFun := fun w => φ.toPartialEquiv w.1.ofLp
      source := φ.target
      target := {w | w.1.ofLp ∈ φ.source}
      map_source' := fun y hy => by
        show (r (φ.symm y)).1.ofLp ∈ φ.source
        rw [hru _ (hhalf _ (φ.map_target hy))]
        exact φ.map_target hy
      map_target' := fun w hw => φ.map_source hw
      left_inv' := fun y hy => by
        show φ.toPartialEquiv (r (φ.symm y)).1.ofLp = y
        rw [hru _ (hhalf _ (φ.map_target hy))]
        exact φ.right_inv hy
      right_inv' := fun w hw => by
        show r (φ.symm (φ.toPartialEquiv w.1.ofLp)) = w
        rw [φ.left_inv hw, hur]
      open_source := φ.isOpen_target
      open_target := by
        obtain ⟨W, hW, h⟩ := φ.isRelOpen_source
        have : {w : EuclideanHalfSpace n | w.1.ofLp ∈ φ.source} =
            (fun w : EuclideanHalfSpace n => w.1.ofLp) ⁻¹' W := by
          ext w
          show w.1.ofLp ∈ φ.source ↔ w.1.ofLp ∈ W
          rw [h]
          exact ⟨fun h => h.1, fun hw => ⟨hw, fun i hi => by
            obtain rfl : i = 0 := Fin.ext hi
            exact w.2⟩⟩
        rw [this]
        exact hW.preimage ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
      continuousOn_toFun := hr.comp_continuousOn φ.continuousOn_invFun
      continuousOn_invFun := φ.continuousOn_toFun.comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).continuousOn fun _ h => h }
  refine ⟨Φ, hx, ?_⟩
  show Function.update (φ.symm x) 0 (max (φ.symm x 0) 0) 0 = 0
  simp [h0]

/-- The interior points of a smooth manifold with boundary in a coordinate space are its interior
points as a topological manifold. -/
theorem manifoldInterior_eq_image (hM : IsSmoothManifoldWithBoundary M n) :
    CoordinateSpace.manifoldInterior M n = Subtype.val '' Canon.manifoldInterior n M := by
  ext x
  constructor
  · rintro ⟨hx, φ, ho, hφ⟩
    exact ⟨⟨x, hx⟩, mem_interior_of_isOpen φ ho hφ, rfl⟩
  · rintro ⟨⟨x, hx⟩, hint, rfl⟩
    obtain ⟨φ, hφ⟩ := hM x hx
    obtain ⟨W, hW, hsource⟩ := φ.isRelOpen_source
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨hx, φ, isOpen_discrete _, hφ⟩
    have : NeZero n := ⟨hn.ne'⟩
    have hpos : 0 < φ.symm ⟨x, hx⟩ 0 := by
      refine lt_of_le_of_ne ((hsource ▸ φ.map_target hφ : _ ∈ W ∩ halfSpace n).2 0 rfl)
        fun h0 => ?_
      exact TopManifold.boundary_subset_other (mem_boundary_of_apply_eq_zero φ hφ h0.symm) hint
    have hV : IsOpen {u : Fin n → ℝ | 0 < u 0} := isOpen_lt continuous_const (continuous_apply 0)
    refine ⟨hx, restrict φ hV, ?_, ?_⟩
    · have : (restrict φ hV).source = W ∩ {u | 0 < u 0} := by
        show φ.source ∩ {u : Fin n → ℝ | 0 < u 0} = _
        rw [hsource]
        ext u
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i hi => ?_⟩, h.2⟩⟩
        obtain rfl : i = 0 := Fin.ext hi
        exact (show 0 < u 0 from h.2).le
      rw [this]
      exact hW.inter hV
    · show _ ∈ (φ.toPartialEquiv.restr _).target
      rw [PartialEquiv.restr_target]
      exact ⟨hφ, hpos⟩

/-- **The two boundaries agree.**  The boundary of a smooth manifold with boundary in a coordinate
space is the set of its boundary points as a topological manifold. -/
theorem manifoldBoundary_eq_image (hM : IsSmoothManifoldWithBoundary M n) :
    CoordinateSpace.manifoldBoundary M n = Subtype.val '' Canon.manifoldBoundary n M := by
  rw [CoordinateSpace.manifoldBoundary, manifoldInterior_eq_image hM, Canon.manifoldBoundary,
    image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]

/-- The graph of the absolute value in the plane. -/
def absGraph : Set (Fin 2 → ℝ) := {x | x 1 = |x 0|}

/-- The corner of the graph has no smooth regular parametrization: where the second coordinate is
the absolute value of the first and both vanish, the derivatives of both vanish. -/
theorem zero_mem_manifoldBoundary_absGraph :
    (0 : Fin 2 → ℝ) ∈ CoordinateSpace.manifoldBoundary absGraph 1 := by
  refine ⟨by simp [absGraph], ?_⟩
  rintro ⟨h0, φ, ho, hφ⟩
  set u := φ.symm ⟨0, h0⟩
  have hu : u ∈ φ.source := φ.map_target hφ
  let f : (Fin 1 → ℝ) → Fin 2 → ℝ := fun w => (φ.toPartialEquiv w).1
  have hfu : f u = 0 := congrArg Subtype.val (φ.right_inv hφ)
  have hf : ∀ w, f w 1 = |f w 0| := fun w => (φ.toPartialEquiv w).2
  have hd : ∀ a, DifferentiableAt ℝ (fun w => f w a) u := fun a =>
    ((φ.smoothOn a).contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun w => f w 1) u = 0 :=
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun w => by
      simp only [hf, hfu, Pi.zero_apply, abs_zero, abs_nonneg])
  have h2 : fderiv ℝ (fun w => f w 1 - f w 0) u = 0 :=
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun w => by
      simp only [hf, hfu, Pi.zero_apply, abs_zero, sub_zero]
      exact sub_nonneg.2 (le_abs_self _))
  have h3 : fderiv ℝ (fun w => f w 0) u = 0 := by
    rw [fderiv_fun_sub (hd 1) (hd 0), h1, zero_sub, neg_eq_zero] at h2
    exact h2
  refine (φ.linearIndependent u hu).ne_zero 0 ?_
  funext a
  show fderivWithin ℝ (fun w => f w a) φ.source u (Pi.single 0 1) = 0
  rw [fderivWithin_of_mem_nhds (ho.mem_nhds hu)]
  fin_cases a
  · exact congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) h3
  · exact congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) h1

/-- The graph of the absolute value is a line, so it has no boundary as a topological manifold. -/
theorem manifoldBoundary_absGraph : Canon.manifoldBoundary 1 absGraph = ∅ := by
  let e : absGraph ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x => WithLp.toLp 2 fun _ => x.1 0
      invFun := fun y => ⟨![y 0, |y 0|], by simp [absGraph]⟩
      left_inv := fun x => by
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i
        · rfl
        · exact x.2.symm
      right_inv := fun y => by
        ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => (continuous_apply 0).comp continuous_subtype_val)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.abs }
  exact compl_empty_iff.2 (eq_univ_of_forall fun x => ⟨e.toOpenPartialHomeomorph, mem_univ x⟩)

/-- For a subset that is no smooth manifold the two boundaries can differ. -/
theorem absGraph_ne :
    CoordinateSpace.manifoldBoundary absGraph 1 ≠
      Subtype.val '' Canon.manifoldBoundary 1 absGraph := fun h => by
  have h0 := zero_mem_manifoldBoundary_absGraph
  rw [h, manifoldBoundary_absGraph, image_empty] at h0
  exact h0

end SharedLemmasB.CoordinateBoundary
