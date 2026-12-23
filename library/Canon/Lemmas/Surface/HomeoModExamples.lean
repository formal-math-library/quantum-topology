/-
Elements of the topological mapping class group: diffeomorphisms, rotations of a marked sphere,
and the action on finitely many marked points.
-/
import Canon.Surface.Homeotopy
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferentiable
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Examples of homeomorphisms of a marked surface

* `Surface.HomeoExamples.ofDiffeo`: an orientation-preserving diffeomorphism as a member of
  `Surface.homeoGroup`.
* `Surface.HomeoExamples.apply_eq_of_mk_eq`: two homeomorphisms of one mapping class agree on a
  finite set of marked points.
* `Surface.HomeoExamples.exists_rotation`: rotations carrying the ends of the three axes to
  themselves, as homeomorphisms of the sphere with six marked points.
-/

namespace Surface

namespace HomeoExamples

open scoped Manifold ContDiff

section Membership

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- Without boundary, a homeomorphism that preserves orientation and the marked points is a member. -/
theorem mem_homeoGroup_of [BoundarylessManifold I S] {f : S ≃ₜ S}
    (hf : o.HomeomorphPreserves o f) (hP : f '' P = P) : f ∈ homeoGroup o P :=
  ⟨hf, fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx, hP⟩

/-- Members keep the marked points. -/
theorem mem_preserving_of_mem {f : S ≃ₜ S} (hf : f ∈ homeoGroup o P) :
    f ∈ Homeomorph.preserving P :=
  hf.2.2

/-- An orientation-preserving diffeomorphism keeping the marked points is a member. -/
theorem mem_homeoGroup_of_mem_diffeoGroup [BoundarylessManifold I S] {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) : f ∈ homeoGroup o P :=
  mem_homeoGroup_of
    (Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt
      (fun x _ => hf.1.1.1.mdifferentiable (by simp) x) fun x _ => hf.1.1.2.2 x) hf.2

/-- An orientation-preserving diffeomorphism as a member of the group of homeomorphisms. -/
def ofDiffeo [BoundarylessManifold I S] (f : diffeoGroup o P) : homeoGroup o P :=
  ⟨(f : S ≃ₜ S), mem_homeoGroup_of_mem_diffeoGroup f.2⟩

/-- Mapping classes act on a finite set of marked points. -/
theorem apply_eq_of_mk_eq [T1Space S] (hP : P.Finite) {f g : homeoGroup o P}
    (h : (QuotientGroup.mk f : HomeoMod o P) = QuotientGroup.mk g) {x : S} (hx : x ∈ P) :
    (f : S ≃ₜ S) x = (g : S ≃ₜ S) x := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.mk_eq_mk_iff_isotopicThrough.1 h)
  have hmem : ∀ t, F (t, x) ∈ P := fun t => by
    obtain ⟨k, hk, hkF⟩ := hF t
    rw [← hkF x]
    exact (mem_preserving_of_mem hk).le ⟨x, hx, rfl⟩
  have hd : DiscreteTopology P := hP.isDiscrete.to_subtype
  have hc : Continuous fun t => (⟨F (t, x), hmem t⟩ : P) := by fun_prop
  have he := congrArg Subtype.val (PreconnectedSpace.constant (inferInstance) hc (x := 0) (y := 1))
  rw [← h0 x, ← h1 x]
  exact he

end Membership

section SixPoints

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
abbrev UnitSphere : Set Space := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The half turn `(x, y, z) ↦ (-x, -y, z)` of space. -/
def halfTurnZ : Space ≃ₗᵢ[ℝ] Space where
  toFun v := !₂[-v 0, -v 1, v 2]
  invFun v := !₂[-v 0, -v 1, v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The quarter turn `(x, y, z) ↦ (z, y, -x)` of space. -/
def quarterTurnY : Space ≃ₗᵢ[ℝ] Space where
  toFun v := !₂[v 2, v 1, -v 0]
  invFun v := !₂[-v 2, v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]; ring_nf

/-- The half turn preserves orientation. -/
theorem det_halfTurnZ_pos : 0 < LinearMap.det (halfTurnZ.toLinearEquiv : Space →ₗ[ℝ] Space) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, halfTurnZ]

/-- The quarter turn preserves orientation. -/
theorem det_quarterTurnY_pos :
    0 < LinearMap.det (quarterTurnY.toLinearEquiv : Space →ₗ[ℝ] Space) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, quarterTurnY]

/-- The six marked points: the ends of the three axes. -/
def axisPoints : Set UnitSphere :=
  {x | ∃ i : Fin 3, (x : Space) i = 1 ∨ (x : Space) i = -1}

/-- A marked point is a unit vector along an axis. -/
theorem exists_eq_single {x : UnitSphere} (hx : x ∈ axisPoints) :
    ∃ i : Fin 3, (x : Space) = EuclideanSpace.single i 1 ∨
      (x : Space) = EuclideanSpace.single i (-1) := by
  obtain ⟨i, hi⟩ := hx
  have h := EuclideanSpace.real_norm_sq_eq (x : Space)
  rw [mem_sphere_zero_iff_norm.1 x.2, one_pow, Fin.sum_univ_three] at h
  refine ⟨i, hi.imp ?_ ?_⟩ <;> intro hi <;>
    · ext j
      fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;>
        nlinarith [sq_nonneg ((x : Space) 0), sq_nonneg ((x : Space) 1), sq_nonneg ((x : Space) 2)]

/-- There are finitely many marked points. -/
theorem axisPoints_finite : axisPoints.Finite := by
  refine ((Set.finite_range fun p : Fin 3 × Bool =>
    EuclideanSpace.single p.1 (if p.2 then (1 : ℝ) else -1)).preimage
      Subtype.val_injective.injOn).subset fun x hx => ?_
  obtain ⟨i, hi | hi⟩ := exists_eq_single hx
  · exact ⟨(i, true), hi.symm⟩
  · exact ⟨(i, false), hi.symm⟩

/-- A rotation carrying the axes to the axes, as a member of the group of the marked sphere. -/
theorem exists_rotation (A : Space ≃ₗᵢ[ℝ] Space)
    (hA : 0 < LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space))
    (hP : ∀ v, (∃ i, v i = 1 ∨ v i = -1) ↔ ∃ i, A v i = 1 ∨ A v i = -1) :
    ∃ h : homeoGroup (Manifold.sphereOrientation 2) axisPoints,
      ∀ x, ((h : UnitSphere ≃ₜ UnitSphere) x : Space) = A x := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have hc : ∀ B : Space ≃ₗᵢ[ℝ] Space, ContMDiff (𝓡 2) (𝓡 2) ∞ (Manifold.sphereEquiv B) := fun B =>
    (Manifold.contMDiff_sphereEquiv (n := 2) B).of_le le_top
  let D : UnitSphere ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ UnitSphere := ⟨Manifold.sphereEquiv A, hc _, hc A.symm⟩
  let h : UnitSphere ≃ₜ UnitSphere := D.toHomeomorph
  have hh : ∀ x : UnitSphere, (h x : Space) = A x := fun _ => rfl
  have ho : (Manifold.sphereOrientation 2).HomeomorphPreserves (Manifold.sphereOrientation 2) h :=
    Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt
      (fun x _ => D.mdifferentiable (by simp) x)
      fun x _ => (Manifold.preserves_sphereEquiv_iff 2 A).2 hA x
  refine ⟨⟨h, mem_homeoGroup_of ho ?_⟩, hh⟩
  rw [h.image_eq_preimage_symm]
  ext x
  change (∃ i, ((h.symm x : Space)) i = 1 ∨ ((h.symm x : Space)) i = -1) ↔ _
  rw [hP, ← hh, h.apply_symm_apply]
  exact Iff.rfl

/-- The sphere with six marked points has a mapping class that is not trivial. -/
theorem exists_mk_ne_one :
    ∃ c : homeoGroup (Manifold.sphereOrientation 2) axisPoints,
      (QuotientGroup.mk c : HomeoMod (Manifold.sphereOrientation 2) axisPoints) ≠ 1 := by
  obtain ⟨c, hc⟩ := exists_rotation quarterTurnY det_quarterTurnY_pos fun v => by
    simp [quarterTurnY, Fin.exists_fin_succ, neg_eq_iff_eq_neg]
    tauto
  let x : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp [UnitSphere]⟩
  have hx : x ∈ axisPoints := ⟨0, Or.inl (by simp [x])⟩
  refine ⟨c, fun h => ?_⟩
  have h1 := congrArg (fun y : UnitSphere => (y : Space) 0)
    (apply_eq_of_mk_eq axisPoints_finite (f := c) (g := 1) h hx)
  simp only [hc] at h1
  norm_num [quarterTurnY, x] at h1
  exact absurd h1 (by decide)

end SixPoints

end HomeoExamples

end Surface
