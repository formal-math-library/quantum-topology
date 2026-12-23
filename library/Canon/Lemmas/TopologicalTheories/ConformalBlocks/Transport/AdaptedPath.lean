/-
Curves adapted to a glueing map with the same points are joined by an adapted path.
-/
import Canon.Bordism.MarkedGlueingMap
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRecoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.CoordinatePath

/-!
# Paths through adapted curves

Two pointed curves on a marked surface with the same points are joined by a smooth path which keeps
the points: the interpolated complex structures, with coordinates whose differentials at the points
follow the interpolated lines and take the tangent rays to the positive real axis.  If both ends
are adapted to a glueing map so is every curve of the path, as the map then conjugates the two
lines at every time.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_adapted_path`: the path.
-/

noncomputable section

open BordismB CFT Set Filter Manifold Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Adapted coordinates are conjugate through the linear map of the glueing. -/
theorem IsAdapted.exists_conj {c : PointedCurve S m} (hc : c.IsAdapted g)
    {A : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (q : S.surface.carrier)}
    (hA : ∀ r, g r = Module.Ray.map A r) :
    ∃ α : ℝ, 0 < α ∧ ∀ w, coordinateDifferential (c.coord (Sum.inl q)) q (A w) =
      α * conj (coordinateDifferential (c.coord (Sum.inl p)) p w) := by
  have hp : (p : S.surface.carrier) ∈ c.coordDomain (Sum.inl p) := by
    rw [← c.point_inl p]
    exact (c.insertion.2 (Sum.inl p)).2.1
  exact exists_eq_mul_conj
    (coordinateDifferential (c.coord (Sum.inl p)) (p : S.surface.carrier)).toLinearMap
    ((coordinateDifferential (c.coord (Sum.inl q)) (q : S.surface.carrier)).toLinearMap.comp
      A.toLinearMap)
    (bijective_coordinateDifferential_of_preservesAt (c.preservesAt_coord hp)) fun x hx =>
      hc x hx (A x) (A.map_ne_zero_iff.2 hx) ((hA _).trans (Module.Ray.map_apply A x hx))

/-- The differential of a coordinate at a marked point is positive on the tangent ray. -/
theorem exists_pos_coordinateDifferential_someVector (c : PointedCurve S m) (p : S.points) :
    ∃ ρ : ℝ, 0 < ρ ∧ coordinateDifferential (c.coord (Sum.inl p)) (p : S.surface.carrier)
      (S.ray p).someVector = ρ := by
  obtain ⟨him, hre⟩ := c.coord_ray p _ (S.ray p).someVector_ne_zero (S.ray p).someVector_ray
  exact ⟨_, hre, Complex.ext rfl (him.trans (Complex.ofReal_im _).symm)⟩

/-- The interpolated map is homogeneous for real factors. -/
theorem interpolated_smul {x : S.surface.carrier} (f : S.surface.carrier → ℂ) (t : ℝ) (μ : ℂ)
    (r : ℝ) (w : TangentSpace (𝓡 2) x) :
    interpolated t μ (coordinateDifferential f x) (r • w) =
      r * interpolated t μ (coordinateDifferential f x) w := by
  simp only [interpolated, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- **Adapted curves with the same points are joined by a smooth path of adapted curves** with
these points, whose ends have the germs of the two curves. -/
theorem exists_adapted_path {c₀ c₁ : PointedCurve S m} (hg : S.IsGlueingMap p q g)
    (h₀ : c₀.IsAdapted g) (h₁ : c₁.IsAdapted g) (hpt : c₀.point = c₁.point) :
    ∃ c : ℝ → PointedCurve S m, IsSmoothPath c ∧
      (∀ s, (c s).IsAdapted g ∧ (c s).point = c₀.point) ∧
      IsExtension (Embedding.refl _) (c 0) c₀ ∧ IsExtension (Embedding.refl _) (c 1) c₁ := by
  obtain ⟨-, A, hA, -, hray⟩ := hg
  obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  let P : PointIndex S m → S.surface.carrier :=
    Sum.elim (fun j => (j : S.surface.carrier)) fun k => c₀.point (Sum.inr k)
  let v : ∀ i, TangentSpace (𝓡 2) (P i) := fun i =>
    match i with
    | Sum.inl j => (S.ray j).someVector
    | Sum.inr _ => u
  have hv : ∀ i, v i ≠ 0 := by
    rintro (j | k)
    · exact (S.ray j).someVector_ne_zero
    · exact hu
  have hP : ∀ i, c₀.point i = P i := by
    rintro (j | k)
    · exact c₀.point_inl j
    · rfl
  have hP' : ∀ i, c₁.point i = P i := fun i => hpt ▸ hP i
  let κ : PointIndex S m → OpenPartialHomeomorph S.surface.carrier ℂ := c₀.insertion.coord
  let χ : PointIndex S m → OpenPartialHomeomorph S.surface.carrier ℂ := c₁.insertion.coord
  have hxκ : ∀ i, P i ∈ (κ i).source := fun i => hP i ▸ (c₀.insertion.2 i).2.1
  have hxχ : ∀ i, P i ∈ (χ i).source := fun i => hP' i ▸ (c₁.insertion.2 i).2.1
  have h0κ : ∀ i, κ i (P i) = 0 := fun i => hP i ▸ (c₀.insertion.2 i).2.2
  have h0χ : ∀ i, χ i (P i) = 0 := fun i => hP' i ▸ (c₁.insertion.2 i).2.2
  let D₀ : PointIndex S m → ℂ := fun i => coordinateDifferential (κ i) (P i) (v i)
  let D₁ : PointIndex S m → ℂ := fun i => coordinateDifferential (χ i) (P i) (v i)
  have hD₀ : ∀ i, D₀ i ≠ 0 := fun i h => hv i
    ((bijective_coordinateDifferential_of_preservesAt (c₀.preservesAt_coord (i := i) (hxκ i))).1
      (h.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (κ i) (P i))).symm))
  have hD₁ : ∀ i, D₁ i ≠ 0 := fun i h => hv i
    ((bijective_coordinateDifferential_of_preservesAt (c₁.preservesAt_coord (i := i) (hxχ i))).1
      (h.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (χ i) (P i))).symm))
  let k : PointIndex S m → ℝ → ℂ := fun i s =>
    Complex.exp ((1 - (interpolationStep s : ℂ)) * Complex.log (D₀ i) +
      (interpolationStep s : ℂ) * Complex.log (D₁ i))
  have hφ : ContDiff ℝ ∞ fun s => (interpolationStep s : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_interpolationStep
  have hk : ∀ i, ContDiff ℝ ∞ (k i) := fun i =>
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (((contDiff_const.sub hφ).mul
      contDiff_const).add (hφ.mul contDiff_const))
  have hkl : ∀ i, ∀ s ≤ 1 / 4, k i s = D₀ i := fun i s hs => by
    simp [k, interpolationStep_eq_zero hs, Complex.exp_log (hD₀ i)]
  have hkr : ∀ i s, 3 / 4 ≤ s → k i s = D₁ i := fun i s hs => by
    simp [k, interpolationStep_eq_one hs, Complex.exp_log (hD₁ i)]
  let C := structurePath c₀.complexStructure c₁.complexStructure
  choose μ hμn hμ hline using fun i =>
    exists_lineCoefficient c₀.complexStructure c₁.complexStructure (κ := κ i) (c₀.insertion.2 i).1
      (χ := χ i) (c₁.insertion.2 i).1 (hxκ i) (hxχ i)
  choose e W hW hxW hes hsm hint he0 hed hel her using fun i =>
    exists_coordinatePath (C₀ := c₀.complexStructure) (C₁ := c₁.complexStructure)
      (κ := κ i) (c₀.insertion.2 i).1 (hxκ i) (h0κ i) (χ := χ i) (c₁.insertion.2 i).1 (hxχ i)
      (h0χ i) (v := v i) (hv i) (hk i) (fun _ => Complex.exp_ne_zero _) (hkl i) (hkr i) (hμn i)
      (hμ i) (hline i)
  -- the value at the ray vector
  have hkv : ∀ j s, ∃ ρ : ℝ, 0 < ρ ∧ k (Sum.inl j) s = ρ := fun j s => by
    obtain ⟨ρ₀, hρ₀, e₀⟩ := c₀.exists_pos_coordinateDifferential_someVector j
    obtain ⟨ρ₁, hρ₁, e₁⟩ := c₁.exists_pos_coordinateDifferential_someVector j
    refine ⟨Real.exp ((1 - interpolationStep s) * Real.log ρ₀ + interpolationStep s * Real.log ρ₁),
      Real.exp_pos _, ?_⟩
    show Complex.exp ((1 - (interpolationStep s : ℂ)) * Complex.log (D₀ (Sum.inl j)) +
      (interpolationStep s : ℂ) * Complex.log (D₁ (Sum.inl j))) = _
    rw [show D₀ (Sum.inl j) = ρ₀ from e₀, show D₁ (Sum.inl j) = ρ₁ from e₁,
      ← Complex.ofReal_log hρ₀.le, ← Complex.ofReal_log hρ₁.le]
    push_cast
    rfl
  have hω : ∀ i s (w : TangentSpace (𝓡 2) (P i)), w ≠ 0 →
      interpolated (interpolationStep s) (μ i) (coordinateDifferential (κ i) (P i)) w ≠ 0 :=
    fun i s w hw => interpolated_ne_zero (abs_interpolationStep_le s) (hμn i) fun h => hw
      ((bijective_coordinateDifferential_of_preservesAt (c₀.preservesAt_coord (i := i) (hxκ i))).1
        (h.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (κ i) (P i))).symm))
  let ins : ∀ s, InsertionData (C s).Curve (PointIndex S m) := fun s =>
    ⟨((c₀.insertion.1.1 : PointIndex S m ↪ S.surface.carrier), fun i => e i s), fun i => by
      refine ⟨(C s).mem_maximalAtlas_of_isHolomorphicOn fun y hy => ?_, ?_, ?_⟩
      · have hy : y ∈ W i := hes i s ▸ hy
        exact hint i s y hy
      · show c₀.point i ∈ (e i s).source
        rw [hes i s, hP i]
        exact hxW i
      · show e i s (c₀.point i) = 0
        rw [hP i]
        exact he0 i s⟩
  let c : ℝ → PointedCurve S m := fun s =>
    { complexStructure := C s
      insertion := ins s
      point_inl := c₀.point_inl
      exists_point_mem := c₀.exists_point_mem
      coord_ray := fun j w hw hr => by
        rw [← (S.ray j).someVector_ray, ray_eq_iff] at hr
        obtain ⟨r', hr', hrw⟩ := hr.exists_pos_left hw (S.ray j).someVector_ne_zero
        obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 < r ∧ w = r • (S.ray j).someVector :=
          ⟨r'⁻¹, inv_pos.2 hr', by rw [← hrw, inv_smul_smul₀ hr'.ne']⟩
        obtain ⟨ρ, hρ, hρk⟩ := hkv j s
        have h1 : coordinateDifferential (e (Sum.inl j) s) (j : S.surface.carrier)
            (r • (S.ray j).someVector) = ((r * ρ : ℝ) : ℂ) := by
          have h2 := (hed (Sum.inl j) s (v (Sum.inl j))).trans
            ((congrArg (k (Sum.inl j) s * ·) (div_self (hω (Sum.inl j) s _ (hv _)))).trans
              ((mul_one _).trans hρk))
          refine (map_smul (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (e (Sum.inl j) s) (j : S.surface.carrier)) r
            (S.ray j).someVector).trans ?_
          refine (congrArg (r • ·) h2).trans ?_
          exact (Complex.real_smul ..).trans (Complex.ofReal_mul r ρ).symm
        exact ⟨(congrArg Complex.im h1).trans (Complex.ofReal_im _),
          (mul_pos hr0 hρ).trans_eq
            (((congrArg Complex.re h1).trans (Complex.ofReal_re _)).symm)⟩ }
  have hcd : ∀ s i, (c s).coordDomain i = W i := fun s i => hes i s
  have hsmooth : IsSmoothPath c := by
    refine ⟨fun t x => ?_, fun t i => ⟨univ ×ˢ W i, ?_, fun a ha => (hcd a.1 i).symm ▸ ha.2,
      hsm i⟩⟩
    · obtain ⟨U, z, hU, hmem, hz, hzd⟩ :=
        exists_structureCoordinate c₀.complexStructure c₁.complexStructure t x
      exact ⟨z, U, hU.mem_nhds hmem, hz, fun τ y hy => (hzd _ hy).1,
        bijective_coordinateDifferential_of_preservesAt (hzd _ hmem).2⟩
    · exact (isOpen_univ.prod (hW i)).mem_nhds
        ⟨mem_univ _, show c₀.point i ∈ W i from (hP i).symm ▸ hxW i⟩
  have hadapted : ∀ s, (c s).IsAdapted g := by
    intro s w hw w' hw' hgw
    obtain ⟨α, hα, hDA⟩ := h₀.exists_conj hA
    obtain ⟨α₁, hα₁, hLA⟩ := h₁.exists_conj hA
    have hmir : ∀ x, interpolated (interpolationStep s) (μ (Sum.inl q))
        (coordinateDifferential (κ (Sum.inl q)) (q : S.surface.carrier)) (A x) =
        α * conj (interpolated (interpolationStep s) (μ (Sum.inl p))
          (coordinateDifferential (κ (Sum.inl p)) (p : S.surface.carrier)) x) :=
      HasCoefficient.mirror (bijective_coordinateDifferential_of_preservesAt
        (c₀.preservesAt_coord (i := Sum.inl p) (hxκ (Sum.inl p)))).2 hα.ne' hα₁.ne' hDA hLA
        (hμ (Sum.inl p)) (hμ (Sum.inl q)) _
    rw [hA, Module.Ray.map_apply A w hw] at hgw
    replace hgw := (ray_eq_iff _ _).1 hgw
    obtain ⟨r, hr, rfl⟩ := hgw.exists_pos_left (A.map_ne_zero_iff.2 hw) hw'
    have hq : SameRay ℝ (A (S.ray p).someVector) (S.ray q).someVector := by
      refine (ray_eq_iff (A.map_ne_zero_iff.2 (S.ray p).someVector_ne_zero)
        (S.ray q).someVector_ne_zero).1 ?_
      rw [← Module.Ray.map_apply A _ (S.ray p).someVector_ne_zero, (S.ray p).someVector_ray,
        (S.ray q).someVector_ray, ← hA]
      exact hray
    obtain ⟨rq, hrq, hqv⟩ := hq.exists_pos_left
      (A.map_ne_zero_iff.2 (S.ray p).someVector_ne_zero) (S.ray q).someVector_ne_zero
    obtain ⟨ρp, hρp, hkp⟩ := hkv p s
    obtain ⟨ρq, hρq, hkq⟩ := hkv q s
    let ωp : TangentSpace (𝓡 2) (p : S.surface.carrier) → ℂ := interpolated (interpolationStep s)
      (μ (Sum.inl p)) (coordinateDifferential (κ (Sum.inl p)) (p : S.surface.carrier))
    have hwp : ωp w ≠ 0 := hω (Sum.inl p) s w hw
    have hvp : ωp (S.ray p).someVector ≠ 0 := hω (Sum.inl p) s _ (S.ray p).someVector_ne_zero
    refine ⟨r * ρp * ρq * Complex.normSq (ωp w) /
      (rq * Complex.normSq (ωp (S.ray p).someVector)), div_pos (mul_pos (mul_pos (mul_pos hr hρp)
        hρq) (Complex.normSq_pos.2 hwp)) (mul_pos hrq (Complex.normSq_pos.2 hvp)), ?_⟩
    have e₁ := hed (Sum.inl p) s w
    have e₂ := hed (Sum.inl q) s (r • A w)
    refine (congrArg₂ (· * ·) (e₁.trans (congrArg (· * _) hkp))
      (e₂.trans (congrArg (· * _) hkq))).trans ?_
    show (ρp : ℂ) * (ωp w / ωp (S.ray p).someVector) * ((ρq : ℂ) *
      (interpolated (interpolationStep s) (μ (Sum.inl q))
        (coordinateDifferential (κ (Sum.inl q)) (q : S.surface.carrier)) (r • A w) /
      interpolated (interpolationStep s) (μ (Sum.inl q))
        (coordinateDifferential (κ (Sum.inl q)) (q : S.surface.carrier)) (S.ray q).someVector)) = _
    rw [← hqv, interpolated_smul, interpolated_smul, hmir, hmir]
    have hcv : conj (ωp (S.ray p).someVector) ≠ 0 := (map_ne_zero _).2 hvp
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
    have hrc : (rq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrq.ne'
    push_cast
    rw [← Complex.mul_conj (ωp w), ← Complex.mul_conj (ωp (S.ray p).someVector)]
    simp only [ωp] at hvp hcv ⊢
    field_simp
  have hid : ∀ i : PointIndex S m, i.map id (Embedding.refl (Fin m)) = i := by
    rintro (j | l) <;> rfl
  refine ⟨c, hsmooth, fun s => ⟨hadapted s, rfl⟩, ⟨?_, fun i => ?_⟩, ⟨?_, fun i => ?_⟩⟩
  · exact c₀.complexStructure.mdifferentiable_id_of_coefficient_eqOn
      (coefficient_structurePath_zero _ _ (by norm_num))
  · rw [hid]
    exact ⟨rfl, EventuallyEq.of_eq (hel i 0 le_rfl).symm⟩
  · exact c₀.complexStructure.mdifferentiable_id_of_coefficient_eqOn
      (coefficient_structurePath_one _ _ (by norm_num))
  · rw [hid]
    exact ⟨congrFun hpt.symm i, EventuallyEq.of_eq (her i 1 le_rfl).symm⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
