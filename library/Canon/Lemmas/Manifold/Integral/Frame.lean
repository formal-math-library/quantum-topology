/-
Frames, signs and densities of differential forms of top degree.
-/
import Canon.Manifold.ChartFrame
import Canon.Lemmas.Manifold.Integral.ChartChange

/-!
# The density of a differential form of top degree

Linear algebra behind the integral of differential forms: the value of an alternating map of top degree on the
image of a basis under a linear map, the sign of such an image for an orientation, and the
resulting formula for the signed coefficient of a form on the coordinate frame of a chart
(`Manifold.frameSign_smul_apply_chartFrame`).
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

/-- A top-degree alternating map is determined by its value on a basis: `g v = det_b v • g b`. -/
theorem alternatingMap_eq_det_smul {V F ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F]
    [Module ℝ F] [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) (g : V [⋀^ι]→ₗ[ℝ] F) (v : ι → V) :
    g v = b.det v • g b := by
  have key : g = (LinearMap.toSpanSingleton ℝ F (g b)).compAlternatingMap b.det := by
    refine Basis.ext_alternating b fun w hw => ?_
    obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm ι, ⇑σ = w :=
      ⟨Equiv.ofBijective w (Finite.injective_iff_bijective.1 hw), rfl⟩
    have h1 : (fun i => b (σ i)) = ⇑b ∘ ⇑σ := rfl
    rw [h1, AlternatingMap.map_perm, LinearMap.compAlternatingMap_apply, AlternatingMap.map_perm,
      Basis.det_self]
    simp
  conv_lhs => rw [key]
  simp

/-- The value of a top-degree alternating map on the image of a basis under a linear map. -/
theorem alternatingMap_apply_comp_basis {V F ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [Module ℝ F] [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (g : V [⋀^ι]→ₗ[ℝ] F) (T : V →ₗ[ℝ] V) : g (⇑T ∘ ⇑b) = LinearMap.det T • g b := by
  rw [alternatingMap_eq_det_smul b g, Basis.det_comp, Basis.det_self, mul_one]

/-- The sign of a basis which defines the orientation is `1`. -/
theorem frameSign_basis_of_eq {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] {o : _root_.Orientation ℝ V ι} {b : Basis ι ℝ V} (h : b.orientation = o) :
    frameSign o b = 1 := by
  unfold frameSign
  exact if_pos ⟨b, rfl, h⟩

/-- The sign of a basis which does not define the orientation is `-1`. -/
theorem frameSign_basis_of_ne {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] {o : _root_.Orientation ℝ V ι} {b : Basis ι ℝ V} (h : b.orientation ≠ o) :
    frameSign o b = -1 := by
  unfold frameSign
  refine if_neg ?_
  rintro ⟨b', hb', h'⟩
  rw [DFunLike.coe_injective hb'] at h'
  exact h h'

/-- The sign of the image of a basis under an invertible linear map. -/
theorem frameSign_comp_basis {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] (o : _root_.Orientation ℝ V ι) (b : Basis ι ℝ V) (T : V →ₗ[ℝ] V)
    (hT : LinearMap.det T ≠ 0) :
    frameSign o (⇑T ∘ ⇑b) = SignType.sign (LinearMap.det T) * frameSign o b := by
  set T' := LinearMap.equivOfDetNeZero T hT with hT'
  have hcoe : ⇑T ∘ ⇑b = ⇑(b.map T') := by
    rw [Basis.coe_map]; rfl
  have hdet : LinearMap.det (T' : V →ₗ[ℝ] V) = LinearMap.det T := rfl
  rw [hcoe]
  have hne : b.orientation ≠ -b.orientation := Ray.ne_neg_self _
  rcases lt_or_gt_of_ne hT with hneg | hpos
  · have h1 : (b.map T').orientation = -b.orientation :=
      (b.orientation_comp_linearEquiv_eq_neg_iff_det_neg T').2 (hdet ▸ hneg)
    rw [sign_neg hneg]
    rcases b.orientation_eq_or_eq_neg o with ho | ho
    · rw [frameSign_basis_of_eq (b := b) ho.symm,
        frameSign_basis_of_ne (b := b.map T') (by rw [h1, ho]; exact hne.symm)]
      simp
    · rw [frameSign_basis_of_ne (b := b) (by rw [ho]; exact hne),
        frameSign_basis_of_eq (b := b.map T') (by rw [h1, ho])]
      simp
  · have h1 : (b.map T').orientation = b.orientation :=
      (b.orientation_comp_linearEquiv_eq_iff_det_pos T').2 (hdet ▸ hpos)
    rw [sign_pos hpos]
    rcases b.orientation_eq_or_eq_neg o with ho | ho
    · rw [frameSign_basis_of_eq (b := b) ho.symm,
        frameSign_basis_of_eq (b := b.map T') (by rw [h1, ho])]
      simp
    · rw [frameSign_basis_of_ne (b := b) (by rw [ho]; exact hne),
        frameSign_basis_of_ne (b := b.map T') (by rw [h1, ho]; exact hne)]
      simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The density of a differential form of top degree for an orientation and a basis `b` of the
model space, as a function on the manifold: at `x` it is the value of the form on the basis `b`
of the tangent space at `x` (read in the preferred chart at `x`), with the sign of this basis for
the orientation. -/
def formDensity (o : Orientation I M) {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F)
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) : M → F :=
  fun x => frameSign (o.toFun x) (fun i => (b i : TangentSpace I x)) •
    α x (fun i => (b (Fin.cast h i) : TangentSpace I x))

/-- The signed value of a form of top degree on the image of a basis of the model space under a
linear map `T` is the absolute value of the determinant of `T` times the density of the form for
this basis.  When `T` is not invertible both sides vanish. -/
theorem frameSign_smul_apply_comp (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (x : M) (T : E →ₗ[ℝ] E) :
    frameSign (o.toFun x) (fun i => (T (b i) : TangentSpace I x)) •
        α x (fun i => (T (b (Fin.cast h i)) : TangentSpace I x)) =
      |LinearMap.det T| • formDensity I o α h b x := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := b
  have h2 : α x (fun i => (T (b (Fin.cast h i)) : TangentSpace I x)) =
      LinearMap.det T • α x (fun i => (b (Fin.cast h i) : TangentSpace I x)) :=
    alternatingMap_apply_comp_basis (V := TangentSpace I x) b'
      ((α x).toAlternatingMap.domDomCongr (finCongr h)) T
  by_cases hdet : LinearMap.det T = 0
  · rw [h2, hdet, abs_zero, zero_smul, zero_smul, smul_zero]
  have h1 : frameSign (o.toFun x) (fun i => (T (b i) : TangentSpace I x)) =
      SignType.sign (LinearMap.det T) *
        frameSign (o.toFun x) (fun i => (b i : TangentSpace I x)) :=
    frameSign_comp_basis (V := TangentSpace I x) (o.toFun x) b' T hdet
  rw [h1, h2, formDensity, smul_smul, smul_smul]
  congr 1
  have : (SignType.sign (LinearMap.det T) : ℝ) * LinearMap.det T = |LinearMap.det T| :=
    sign_mul_self _
  calc (SignType.sign (LinearMap.det T) : ℝ) *
        frameSign (o.toFun x) (fun i => (b i : TangentSpace I x)) * LinearMap.det T
      = (SignType.sign (LinearMap.det T) * LinearMap.det T) *
        frameSign (o.toFun x) (fun i => (b i : TangentSpace I x)) := by ring
    _ = _ := by rw [this]

/-- Changing the basis multiplies the density of a form by the absolute value of the determinant
of the new basis with respect to the old one. -/
theorem formDensity_basis (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ E) (x : M) :
    formDensity I o α h b' x = |b.det b'| • formDensity I o α h b x := by
  have hT : ∀ i, b.constr ℝ (⇑b') (b i) = b' i := fun i => b.constr_basis ℝ _ i
  have hdet : LinearMap.det (b.constr ℝ (⇑b') : E →ₗ[ℝ] E) = b.det b' := by
    have := Basis.det_comp b (b.constr ℝ (⇑b') : E →ₗ[ℝ] E) b
    rw [Basis.det_self, mul_one] at this
    rw [← this]
    congr 1
    funext i
    exact hT i
  rw [← hdet, ← frameSign_smul_apply_comp I o α h b x (b.constr ℝ (⇑b'))]
  simp only [hT]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The change of coordinates between two preferred charts has invertible derivative. -/
theorem det_tangentCoordChange_ne_zero {c x : M} (hx : x ∈ (extChartAt I c).source) :
    (tangentCoordChange I c x x).det ≠ 0 := by
  have h : (tangentCoordChange I x c x).comp (tangentCoordChange I c x x) =
      ContinuousLinearMap.id ℝ E := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [tangentCoordChange_comp (I := I) ⟨⟨hx, mem_extChartAt_source (I := I) x⟩, hx⟩,
      tangentCoordChange_self (I := I) hx]
  have h2 := congrArg ContinuousLinearMap.det h
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h2
  intro h0
  rw [ContinuousLinearMap.det] at h0
  rw [h0, mul_zero] at h2
  simp [ContinuousLinearMap.det] at h2

/-- In the chart at `c`, the signed coefficient of a form of top degree on the coordinate frame
is the Jacobian factor times the density of the form for the basis of the coordinate frame. -/
theorem frameSign_smul_apply_chartFrame (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E) (c x : M) :
    frameSign (o.toFun x) (chartFrame I c x) • α x (fun i => chartFrame I c x (Fin.cast h i)) =
      chartJac I c x • formDensity I o α h (finBasis ℝ E) x :=
  frameSign_smul_apply_comp I o α h (finBasis ℝ E) x
    ((tangentCoordChange I c x x : E →L[ℝ] E) : E →ₗ[ℝ] E)

end Manifold
