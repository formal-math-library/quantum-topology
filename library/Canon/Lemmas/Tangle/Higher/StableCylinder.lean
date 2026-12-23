import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Canon.Lemmas.Tangle.Higher.FramedCircle

/-!
# Framed subsets of a vector space with a stabilised framing

Let `E`, `W` be real vector spaces and `e` a linear isomorphism of `E × W` with a Euclidean space
`V`.  The constant framing of `E` given by `e` is a framing of the manifold `E` stabilised by `W`:
for `E` of dimension `m` and `V` of dimension `n` an `n`-framing of the `m`-manifold `E`.  The
Gauss plane of a subset `M` of `E` is then the normal plane in `V` of the cylinder over `M`, the
set of the points of `V` whose component in `E` lies in `M`, so that `M` is framed for the
stabilised framing exactly when its cylinder is framed in `V`.

The unit circle of the plane, which has no framing for the framing of the plane by itself, is
framed in this way for the framing of the plane stabilised by a line.

## Main statements

* `HigherTangle.StableFraming.gaussPlane_const`: the Gauss plane for a constant framing.
* `HigherTangle.nonempty_framing_const_iff`: a subset is framed for the stabilised framing if
  and only if its cylinder is framed.
* `HigherTangle.circleStableFraming`, `HigherTangle.gaussPlane_circle_stable`: the unit circle
  of the plane as a framed submanifold for the framing stabilised by a line, and its Gauss map.
-/

open scoped Manifold ContDiff Topology

namespace HigherTangle

open HigherBord

variable {E W V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a constant framing of a vector space, stabilised by `W`, the Gauss plane of a subset at a
point is the orthogonal complement of the image of the tangent space, stabilised by `W`. -/
theorem StableFraming.gaussPlane_const [FiniteDimensional ℝ E] (e : (E × W) ≃L[ℝ] V) (M : Set E)
    (x : E) :
    (StableFraming.const 𝓘(ℝ, E) e).gaussPlane M x =
      (((tangentSpace M x).prod ⊤).map (e : E × W →ₗ[ℝ] V))ᗮ := by
  rw [← tangentSpaceAt_self]
  rfl

/-- The tangent space of the cylinder over `M`, the set of the points of `V` whose component in
`E` lies in `M`, is the image of the tangent space of `M`, stabilised by `W`. -/
theorem tangentSpace_cylinder [CompleteSpace E] [CompleteSpace V] (e : (E × W) ≃L[ℝ] V)
    {M : Set E} {u : V} (hu : (e.symm u).1 ∈ M) {c : ℕ} {G : E → Fin c → ℝ}
    (hG : IsLocalEquation M (e.symm u).1 G) :
    tangentSpace {u : V | (e.symm u).1 ∈ M} u =
      ((tangentSpace M (e.symm u).1).prod ⊤).map (e : E × W →ₗ[ℝ] V) := by
  have h := tangentSpace_preimage_linear (N := M)
    ((ContinuousLinearMap.fst ℝ E W).comp (e.symm : V →L[ℝ] E × W)) (x' := u) hu hG fun y => by
      obtain ⟨v, hv⟩ := hG.2.1 y
      exact ⟨e (v, 0), by simpa using hv⟩
  refine h.trans ?_
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top,
    and_true]
  constructor
  · intro hv
    exact ⟨e.symm v, hv, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    simpa using hp

/-- A local equation of the cylinder over `M` at a point over `x` restricts to a local equation
of `M` at `x`. -/
theorem isLocalEquation_of_cylinder (e : (E × W) ≃L[ℝ] V) {M : Set E} {x : E} {c : ℕ}
    {G : V → Fin c → ℝ} (hG : IsLocalEquation {u : V | (e.symm u).1 ∈ M} (e (x, 0)) G)
    (hx : x ∈ M) :
    IsLocalEquation M x (G ∘ ((e : E × W →L[ℝ] V).comp (ContinuousLinearMap.inl ℝ E W))) := by
  have hkill : ∀ b : W, fderiv ℝ G (e (x, 0)) (e (0, b)) = 0 := fun b => by
    refine hG.fderiv_velocity_eq_zero (γ := fun t : ℝ => e (x, t • b)) ?_ (by simp) ?_
    · have h1 : HasDerivAt (fun t : ℝ => ((x, t • b) : E × W)) (0, b) 0 := by
        have h2 : HasDerivAt (fun t : ℝ => t • b) b 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
        exact (hasDerivAt_const (0 : ℝ) x).prodMk h2
      exact (e : E × W →L[ℝ] V).hasFDerivAt.comp_hasDerivAt 0 h1
    · exact Filter.Eventually.of_forall fun t => by simpa using hx
  have h := hG.comp_linear ((e : E × W →L[ℝ] V).comp (ContinuousLinearMap.inl ℝ E W)) (x' := x)
    fun y => by
      obtain ⟨v, hv⟩ := hG.2.1 y
      refine ⟨(e.symm v).1, ?_⟩
      have hsplit : v = e ((e.symm v).1, 0) + e (0, (e.symm v).2) := by
        rw [← map_add]
        simp
      have : fderiv ℝ G (e (x, 0)) (e ((e.symm v).1, 0)) = y := by
        rw [← hv]
        conv_rhs => rw [hsplit, map_add, hkill, add_zero]
      simpa using this
  have hset : ((e : E × W →L[ℝ] V).comp (ContinuousLinearMap.inl ℝ E W)) ⁻¹'
      {u : V | (e.symm u).1 ∈ M} = M := by
    ext y
    simp
  rw [hset] at h
  exact h

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] {c : ℕ} {M : Set E} {P₀ : Submodule ℝ V}

/-- A framing of the cylinder over `M` in `V`, for the framing of `V` by itself, restricts to a
framing of `M` for the constant framing of `E` stabilised by `W`: the plane at a point `x` of `M`
is the plane at the point `e (x, 0)` of the cylinder. -/
def Framing.ofCylinder (e : (E × W) ≃L[ℝ] V)
    (F : Framing (StableFraming.self V) c {u : V | (e.symm u).1 ∈ M} P₀) :
    Framing (StableFraming.const 𝓘(ℝ, E) e) c M P₀ where
  isSubmanifold x hx := by
    obtain ⟨G, hG⟩ := F.exists_isLocalEquation (e (x, 0)) (by simp [hx])
    exact ⟨_, isLocalEquationAt_self_iff.mpr (isLocalEquation_of_cylinder e hG hx)⟩
  toFun x t := F.toFun ⟨e ((x : E), 0), by simp [x.2]⟩ t
  continuous_toFun := F.continuous_toFun.comp
    ((Continuous.subtype_mk (e.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)) _).prodMk
      continuous_snd)
  map_zero x := by
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hx : (e.symm (e ((x : E), 0))).1 ∈ M := by simp
    obtain ⟨G, hG⟩ := F.exists_isLocalEquation (e ((x : E), 0)) hx
    have hG' := isLocalEquation_of_cylinder e hG x.2
    have ht := tangentSpace_cylinder e hx (G := G ∘ _) (by simpa using hG')
    rw [StableFraming.gaussPlane_const]
    refine (F.map_zero_eq ⟨e ((x : E), 0), hx⟩).trans (congrArg Submodule.orthogonal ?_)
    simpa using ht
  map_one x := F.map_one _

/-- A framing of `M` for the constant framing of `E` stabilised by `W` extends to a framing of
the cylinder over `M` in `V`, for the framing of `V` by itself: the plane at a point of the
cylinder is the plane at its component in `E`. -/
def Framing.toCylinder (e : (E × W) ≃L[ℝ] V)
    (F : Framing (StableFraming.const 𝓘(ℝ, E) e) c M P₀) :
    Framing (StableFraming.self V) c {u : V | (e.symm u).1 ∈ M} P₀ :=
  Framing.ofEuclidean
    (isSubmanifold := fun u hu => by
      obtain ⟨G, hG⟩ := F.isSubmanifold _ hu
      rw [isLocalEquationAt_self_iff] at hG
      exact ⟨_, hG.comp_linear
        ((ContinuousLinearMap.fst ℝ E W).comp (e.symm : V →L[ℝ] E × W)) fun y => by
          obtain ⟨v, hv⟩ := hG.2.1 y
          exact ⟨e (v, 0), by simpa using hv⟩⟩)
    (toFun := fun u t => F.toFun ⟨(e.symm (u : V)).1, u.2⟩ t)
    (continuous_toFun := F.continuous_toFun.comp
      ((Continuous.subtype_mk (continuous_fst.comp (e.symm.continuous.comp
        (continuous_subtype_val.comp continuous_fst))) _).prodMk continuous_snd))
    (map_zero := fun u => by
      have : CompleteSpace V := FiniteDimensional.complete ℝ V
      obtain ⟨G, hG⟩ := F.isSubmanifold _ u.2
      rw [isLocalEquationAt_self_iff] at hG
      rw [tangentSpace_cylinder (M := M) e u.2 hG]
      exact (F.map_zero ⟨(e.symm (u : V)).1, u.2⟩).trans (StableFraming.gaussPlane_const e M _))
    (map_one := fun u => F.map_one _)

/-- A subset of `E` is framed for the constant framing stabilised by `W` exactly when the
cylinder over it is framed in `V`. -/
theorem nonempty_framing_const_iff (e : (E × W) ≃L[ℝ] V) :
    Nonempty (Framing (StableFraming.const 𝓘(ℝ, E) e) c M P₀) ↔
      Nonempty (Framing (StableFraming.self V) c {u : V | (e.symm u).1 ∈ M} P₀) :=
  ⟨fun ⟨F⟩ => ⟨F.toCylinder e⟩, fun ⟨F⟩ => ⟨F.ofCylinder e⟩⟩

section Circle

/-- The plane and a line make up space: the linear isomorphism `(x + i y, s) ↦ (x, y, s)` of
`ℂ × ℝ` with `ℝ³`. -/
noncomputable def planeLineEquiv : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun u => (⟨u 0, u 1⟩, u 2)
      map_add' := fun a b => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r a => by
        ext i
        fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun u => by
        ext i
        fin_cases i <;> simp }

/-- The inverse of `planeLineEquiv` sends `(x, y, s)` to `(x + i y, s)`. -/
theorem planeLineEquiv_symm_apply (u : EuclideanSpace ℝ (Fin 3)) :
    planeLineEquiv.symm u = (⟨u 0, u 1⟩, u 2) :=
  rfl

/-- The cylinder over the unit circle of the complex plane, along `planeLineEquiv`, is the
cylinder `x² + y² = 1` of `ℝ³`. -/
theorem cylinder_planeLineEquiv_sphere :
    {u : EuclideanSpace ℝ (Fin 3) | (planeLineEquiv.symm u).1 ∈ Metric.sphere (0 : ℂ) 1} =
      circleCylinder := by
  ext u
  rw [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm, planeLineEquiv_symm_apply,
    Complex.norm_eq_sqrt_sq_add_sq]
  change _ ↔ u 0 ^ 2 + u 1 ^ 2 = 1
  rw [Real.sqrt_eq_one]

/-- The unit circle of the plane is framed in codimension one for the framing of the plane
stabilised by a line, with base line the added direction: the normal line at `z`, the line
through `(re z, im z, 0)`, is turned into the vertical axis. -/
noncomputable def circleStableFraming :
    Framing (StableFraming.const 𝓘(ℝ, ℂ) planeLineEquiv) 1 (Metric.sphere (0 : ℂ) 1)
      (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
  Framing.ofCylinder planeLineEquiv (cylinder_planeLineEquiv_sphere ▸ circleCylinderFraming)

/-- The Gauss map of the unit circle for the framing of the plane stabilised by a line: the
Gauss plane at `z` is the line through `(re z, im z, 0)`. -/
theorem gaussPlane_circle_stable {z : ℂ} (hz : ‖z‖ = 1) :
    (StableFraming.const 𝓘(ℝ, ℂ) planeLineEquiv).gaussPlane (Metric.sphere (0 : ℂ) 1) z =
      ℝ ∙ (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
  have hmem : (planeLineEquiv.symm (planeLineEquiv (z, 0))).1 ∈ Metric.sphere (0 : ℂ) 1 := by
    simp [hz]
  have h1 := tangentSpace_cylinder planeLineEquiv hmem (G := circleEq)
    (by simpa using isLocalEquation_circle hz)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
  have hcyl : planeLineEquiv (z, 0) ∈ circleCylinder := by
    rw [← cylinder_planeLineEquiv_sphere]
    exact hmem
  rw [StableFraming.gaussPlane_const, ← h1, cylinder_planeLineEquiv_sphere,
    tangentSpace_circleCylinder hcyl, Submodule.orthogonal_orthogonal]
  rfl

end Circle

end HigherTangle
