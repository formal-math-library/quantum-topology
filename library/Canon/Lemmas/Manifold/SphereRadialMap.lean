import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The radial map of the normal bundle of a sphere

The total space of the pullback of the tangent bundle of a normed space `F` along a smooth map
`ι : V → F` consists of the pairs of a point of `V` and a vector of `F`; the vector depends
smoothly on the point, and a map into the total space is smooth when its two entries are.

For the unit sphere of a Euclidean space `E`:

* `Manifold.SphereRadial.polarHomeomorph`: polar coordinates `(x, t) ↦ exp t • x`, a
  homeomorphism of the product of the sphere and the line with the complement of the origin;
* `Manifold.SphereRadial.expInner`: the map `(x, w) ↦ exp ⟨x, w⟩ • x` on the restriction of the
  tangent bundle of `E` to the sphere; it is smooth and its differential is onto at every point.
-/

open Bundle Set Metric
open scoped Manifold ContDiff Topology

namespace Manifold.PullbackTangentModel

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {V : Type*} [TopologicalSpace V]
  [ChartedSpace HB V] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ι : C^∞⟮IB, V; 𝓘(ℝ, F), F⟯)

/-- In a trivialization of the pullback of the tangent bundle of a normed space `F`, the vector
of a point is its vector of `F`. -/
theorem trivializationAt_snd (x₀ : V)
    (z : TotalSpace F (⇑ι *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _))) :
    (trivializationAt F (⇑ι *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)) x₀ z).2 = z.2 :=
  congrArg Prod.snd (trivializationAt_model_space_apply (I := 𝓘(ℝ, F))
    (⟨ι z.1, z.2⟩ : TangentBundle 𝓘(ℝ, F) F) (ι x₀))

/-- The vector of `F` of a point of the total space of the pullback of the tangent bundle of a
normed space `F` depends smoothly on the point. -/
theorem contMDiff_snd :
    ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun z : TotalSpace F (⇑ι *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)) => (z.2 : F)) := by
  intro z
  have h : ContMDiffAt (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞
      (id : TotalSpace F (⇑ι *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)) → _) z :=
    contMDiffAt_id
  rw [contMDiffAt_totalSpace] at h
  exact h.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' =>
    (trivializationAt_snd ι _ z').symm)

/-- A map to the total space of the pullback of the tangent bundle of a normed space `F` is
smooth when its point of `V` and its vector of `F` are. -/
theorem contMDiff_mk {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P]
    [ChartedSpace HP P] {a : P → V} {b : P → F} (ha : ContMDiff IP IB ∞ a)
    (hb : ContMDiff IP 𝓘(ℝ, F) ∞ b) :
    ContMDiff IP (IB.prod 𝓘(ℝ, F)) ∞ (fun p =>
      (⟨a p, b p⟩ : TotalSpace F (⇑ι *ᵖ (TangentSpace 𝓘(ℝ, F) : F → Type _)))) := by
  intro p
  rw [contMDiffAt_totalSpace]
  refine ⟨ha p, ?_⟩
  exact (hb p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p' =>
    trivializationAt_snd ι _ _)

end Manifold.PullbackTangentModel

namespace Manifold.SphereRadial

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polar coordinates: the pairs of a unit vector and a real number `t` are the non-zero vectors,
by `(x, t) ↦ exp t • x`. -/
noncomputable def polarHomeomorph : sphere (0 : E) 1 × ℝ ≃ₜ {y : E // y ≠ 0} where
  toFun q := ⟨Real.exp q.2 • (q.1 : E), by
    have h1 : (q.1 : E) ≠ 0 := ne_zero_of_mem_unit_sphere q.1
    exact smul_ne_zero (Real.exp_ne_zero _) h1⟩
  invFun y := (⟨‖(y : E)‖⁻¹ • (y : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 y.2)]⟩, Real.log ‖(y : E)‖)
  left_inv := by
    rintro ⟨x, t⟩
    have hx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
    have hn : ‖Real.exp t • (x : E)‖ = Real.exp t := by
      rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    refine Prod.ext (Subtype.ext ?_) ?_
    · change ‖Real.exp t • (x : E)‖⁻¹ • Real.exp t • (x : E) = x
      rw [hn, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero t), one_smul]
    · change Real.log ‖Real.exp t • (x : E)‖ = t
      rw [hn, Real.log_exp]
  right_inv := by
    rintro ⟨y, hy⟩
    refine Subtype.ext ?_
    change Real.exp (Real.log ‖y‖) • ‖y‖⁻¹ • y = y
    rw [Real.exp_log (norm_pos_iff.2 hy), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy),
      one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_exp.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    have hn : Continuous fun y : {y : E // y ≠ 0} => ‖(y : E)‖ :=
      continuous_norm.comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact (hn.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul continuous_subtype_val
    · exact Real.continuousOn_log.comp_continuous hn fun y => norm_ne_zero_iff.2 y.2

/-- The map `(x, t) ↦ exp t • x` on the pairs of a unit vector and a real number is a
topological embedding. -/
theorem isEmbedding_exp_smul :
    Topology.IsEmbedding (fun q : sphere (0 : E) 1 × ℝ => Real.exp q.2 • (q.1 : E)) :=
  Topology.IsEmbedding.subtypeVal.comp (polarHomeomorph (E := E)).isEmbedding

/-- The image of `(x, t) ↦ exp t • x` is the complement of the origin. -/
theorem range_exp_smul :
    range (fun q : sphere (0 : E) 1 × ℝ => Real.exp q.2 • (q.1 : E)) = {0}ᶜ := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact (polarHomeomorph q).2
  · intro hy
    exact ⟨polarHomeomorph.symm ⟨y, hy⟩,
      congrArg Subtype.val (polarHomeomorph.apply_symm_apply ⟨y, hy⟩)⟩

end Normed


open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The inclusion of the unit sphere, a smooth map. -/
def incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯ :=
  ⟨Subtype.val, contMDiff_coe_sphere⟩

/-- The map `(x, w) ↦ exp ⟨x, w⟩ • x` on the restriction to the unit sphere of the tangent
bundle of `E`. -/
noncomputable def expInner
    (z : TotalSpace E (⇑(incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯) *ᵖ
      (TangentSpace 𝓘(ℝ, E) : E → Type _))) : E :=
  Real.exp ⟪(z.1 : E), (z.2 : E)⟫_ℝ • (z.1 : E)

/-- The map `(x, w) ↦ exp ⟨x, w⟩ • x` is smooth on the restriction to the unit sphere of the
tangent bundle of `E`. -/
theorem contMDiff_expInner :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (expInner (E := E) (n := n)) := by
  have h1 : ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun z : TotalSpace E (⇑(incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯) *ᵖ
        (TangentSpace 𝓘(ℝ, E) : E → Type _)) => (z.1 : E)) :=
    (incl (E := E) (n := n)).contMDiff.comp (contMDiff_proj _)
  have h2 := PullbackTangentModel.contMDiff_snd (incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯)
  have h3 : ContDiff ℝ ∞ (fun p : E × E => Real.exp ⟪p.1, p.2⟫_ℝ • p.1) :=
    (Real.contDiff_exp.comp (contDiff_fst.inner ℝ contDiff_snd)).smul contDiff_fst
  exact h3.contMDiff.comp (h1.prodMk_space h2)

/-- The differential of `(x, w) ↦ exp ⟨x, w⟩ • x` is onto at the point `(x, w)`: the image of
the vectors along the sphere is the hyperplane orthogonal to `x`, and moving `w` along `x`
gives the direction of `x`. -/
theorem surjective_mfderiv_expInner_mk (x : sphere (0 : E) 1) (w : E) :
    Function.Surjective
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (expInner (E := E) (n := n))
        (⟨x, w⟩ : TotalSpace E (⇑(incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯) *ᵖ
          (TangentSpace 𝓘(ℝ, E) : E → Type _)))) := by
  set t₀ : ℝ := ⟪(x : E), (w : E)⟫_ℝ with ht₀
  have hxx : ∀ x' : sphere (0 : E) 1, ⟪(x' : E), (x' : E)⟫_ℝ = 1 := fun x' => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  let j₁ : sphere (0 : E) 1 →
      TotalSpace E (⇑(incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯) *ᵖ
        (TangentSpace 𝓘(ℝ, E) : E → Type _)) :=
    fun x' => ⟨x', t₀ • (x' : E) + (w : E) - ⟪(w : E), (x' : E)⟫_ℝ • (x' : E)⟩
  let j₂ : ℝ → TotalSpace E (⇑(incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯) *ᵖ
        (TangentSpace 𝓘(ℝ, E) : E → Type _)) :=
    fun s => ⟨x, s • (x : E) + (w : E) - ⟪(w : E), (x : E)⟫_ℝ • (x : E)⟩
  have hval : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (fun x' : sphere (0 : E) 1 => (x' : E)) :=
    contMDiff_coe_sphere
  have hj₁ : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ j₁ := by
    refine PullbackTangentModel.contMDiff_mk _ contMDiff_id ?_
    have h3 : ContDiff ℝ ∞ (fun u : E => t₀ • u + (w : E) - ⟪(w : E), u⟫_ℝ • u) :=
      ((contDiff_const.smul contDiff_id).add contDiff_const).sub
        ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id)
    exact h3.contMDiff.comp hval
  have hj₂ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ j₂ := by
    refine PullbackTangentModel.contMDiff_mk _ contMDiff_const ?_
    have h3 : ContDiff ℝ ∞ (fun s : ℝ => s • (x : E) + (w : E) - ⟪(w : E), (x : E)⟫_ℝ • (x : E)) :=
      ((contDiff_id.smul contDiff_const).add contDiff_const).sub contDiff_const
    exact h3.contMDiff
  have hz₁ : j₁ x = ⟨x, w⟩ := by
    refine congrArg (TotalSpace.mk x) ?_
    change t₀ • (x : E) + (w : E) - ⟪(w : E), (x : E)⟫_ℝ • (x : E) = w
    rw [ht₀, real_inner_comm]
    abel
  have hz₂ : j₂ t₀ = ⟨x, w⟩ := by
    refine congrArg (TotalSpace.mk x) ?_
    change t₀ • (x : E) + (w : E) - ⟪(w : E), (x : E)⟫_ℝ • (x : E) = w
    rw [ht₀, real_inner_comm]
    abel
  have hG₁ : expInner ∘ j₁ =
      (fun u : E => Real.exp t₀ • u) ∘ (Subtype.val : sphere (0 : E) 1 → E) := by
    funext x'
    change Real.exp ⟪(x' : E), t₀ • (x' : E) + (w : E) - ⟪(w : E), (x' : E)⟫_ℝ • (x' : E)⟫_ℝ •
      (x' : E) = Real.exp t₀ • (x' : E)
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hxx,
      real_inner_comm (x' : E) (w : E)]
    congr 2
    ring
  have hG₂ : expInner ∘ j₂ = fun s : ℝ => Real.exp s • (x : E) := by
    funext s
    change Real.exp ⟪(x : E), s • (x : E) + (w : E) - ⟪(w : E), (x : E)⟫_ℝ • (x : E)⟫_ℝ •
      (x : E) = Real.exp s • (x : E)
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hxx,
      real_inner_comm (x : E) (w : E)]
    congr 2
    ring
  have hGd : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (expInner (E := E) (n := n))
      ⟨x, w⟩ := (contMDiff_expInner (E := E) (n := n)).mdifferentiableAt (by simp)
  -- the directions along the sphere
  have key₁ : ∀ v : E, ⟪(x : E), v⟫_ℝ = 0 → ∃ p,
      mfderiv ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (expInner (E := E) (n := n)) ⟨x, w⟩ p = v := by
    intro v hv
    have hrange : LinearMap.range
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) x).toLinearMap =
        (ℝ ∙ (x : E))ᗮ := range_mvfderiv_subtypeVal x
    have hmem : (Real.exp t₀)⁻¹ • v ∈ (ℝ ∙ (x : E))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right, hv, mul_zero]
    rw [← hrange] at hmem
    obtain ⟨u, hu⟩ := hmem
    have hc := mfderiv_comp x (hz₁ ▸ hGd) (hj₁.mdifferentiableAt (x := x) (by simp))
    rw [hG₁, hz₁] at hc
    have hlin : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun u : E => Real.exp t₀ • u) (x : E) :=
      ((Real.exp t₀ • ContinuousLinearMap.id ℝ E).differentiableAt).mdifferentiableAt
    have hc2 := mfderiv_comp x hlin (hval.mdifferentiableAt (x := x) (by simp))
    have hfd : fderiv ℝ (fun u : E => Real.exp t₀ • u) (x : E) =
        Real.exp t₀ • ContinuousLinearMap.id ℝ E :=
      ((Real.exp t₀ • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := (x : E))).fderiv
    rw [hc2, mfderiv_eq_fderiv, hfd] at hc
    refine ⟨mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) j₁ x u, ?_⟩
    have h4 := congrArg (fun A : TangentSpace (𝓡 n) x →L[ℝ] E => A u) hc
    refine h4.symm.trans ?_
    change Real.exp t₀ • (mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) x u) = v
    have hu' : mfderiv (𝓡 n) 𝓘(ℝ, E) (Subtype.val : sphere (0 : E) 1 → E) x u =
        (Real.exp t₀)⁻¹ • v := hu
    have h5 : Real.exp t₀ • ((Real.exp t₀)⁻¹ • v) = v := by
      rw [smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero t₀), one_smul]
    exact (congrArg (fun a : E => Real.exp t₀ • a) hu').trans h5
  -- the direction of `x`
  have key₂ : ∃ p,
      mfderiv ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (expInner (E := E) (n := n)) ⟨x, w⟩ p =
        Real.exp t₀ • (x : E) := by
    have hc := mfderiv_comp t₀ (hz₂ ▸ hGd) (hj₂.mdifferentiableAt (x := t₀) (by simp))
    rw [hG₂, hz₂, mfderiv_eq_fderiv] at hc
    have hd : HasDerivAt (fun s : ℝ => Real.exp s • (x : E)) (Real.exp t₀ • (x : E)) t₀ :=
      (Real.hasDerivAt_exp t₀).smul_const (x : E)
    refine ⟨mfderiv 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, E)) j₂ t₀ (1 : ℝ), ?_⟩
    have h4 := congrArg (fun A : ℝ →L[ℝ] E => A 1) hc
    refine h4.symm.trans ?_
    change fderiv ℝ (fun s : ℝ => Real.exp s • (x : E)) t₀ 1 = Real.exp t₀ • (x : E)
    rw [hd.hasFDerivAt.fderiv]
    simp
  have hsurj : ∀ y : E, ∃ p,
      mfderiv ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (expInner (E := E) (n := n)) ⟨x, w⟩ p = y := by
    intro y
    obtain ⟨p₁, hp₁⟩ := key₁ (y - ⟪(x : E), y⟫_ℝ • (x : E)) (by
      rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self])
    obtain ⟨p₂, hp₂⟩ := key₂
    refine ⟨p₁ + (⟪(x : E), y⟫_ℝ / Real.exp t₀) • p₂, ?_⟩
    rw [map_add, map_smul, hp₁, hp₂]
    have h6 : (⟪(x : E), y⟫_ℝ / Real.exp t₀) • Real.exp t₀ • (x : E) =
        ⟪(x : E), y⟫_ℝ • (x : E) := by
      rw [smul_smul, div_mul_cancel₀ _ (Real.exp_ne_zero t₀)]
    exact (congrArg (fun a : E => y - ⟪(x : E), y⟫_ℝ • (x : E) + a) h6).trans (sub_add_cancel _ _)
  exact fun y => hsurj y

/-- The differential of `(x, w) ↦ exp ⟨x, w⟩ • x` is onto at every point. -/
theorem surjective_mfderiv_expInner
    (z : TotalSpace E (⇑(incl : C^∞⟮𝓡 n, sphere (0 : E) 1; 𝓘(ℝ, E), E⟯) *ᵖ
      (TangentSpace 𝓘(ℝ, E) : E → Type _))) :
    Function.Surjective
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (expInner (E := E) (n := n)) z) := by
  obtain ⟨x, w⟩ := z
  exact surjective_mfderiv_expInner_mk x w

end Manifold.SphereRadial
