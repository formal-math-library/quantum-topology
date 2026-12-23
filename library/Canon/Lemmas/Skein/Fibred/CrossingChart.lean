/-
Corner coordinates at a transversal crossing of two curves on a surface.
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.SurfaceDiagram.LocalModels
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Corner coordinates at a crossing

Two plane curves `γ₁`, `γ₂` which cross transversally at `γ₁ s₁ = γ₂ s₂` define the **corner map**
`(a, b) ↦ γ₁ (s₁ + a) + γ₂ (s₂ + b) - γ₁ s₁` (`Skein.Fibred.cornerMap`), a diffeomorphism near the
origin which maps the two coordinate axes onto the two curves.  The corners of the crossing
(`Skein.Fibred.cornerSet`) are the images of the quadrants of a small square.  Composing a chart
of a surface with the inverse of the corner map gives coordinates of the surface near the
crossing in which the two curves are the two axes: a system of **corner coordinates**
(`Skein.Fibred.IsCrossingChart`).

## Main definitions and results

* `Skein.Fibred.exists_forall_sign_apply_eq`: a continuous injective map of a square of the plane
  which fixes the two axes preserves the signs of the two coordinates.
* `Skein.Fibred.cornerMap`, `Skein.Fibred.exists_openPartialHomeomorph_cornerMap`: the corner map
  is a local diffeomorphism at a transversal crossing.
* `Skein.Fibred.IsCrossingChart`, `Skein.Fibred.exists_isCrossingChart`: corner coordinates, and
  their existence at a transversal crossing of smooth curves read in a smooth chart.
* `Skein.Fibred.IsCrossingChart.exists_eventuallyEq`: the corners of all small sizes have the same
  germ at the crossing, the set of the points whose corner coordinates lie in the quadrants.
* `Skein.Fibred.IsCrossingChart.eventually_sign_eq`: corner coordinates for the same two curves
  read in two charts have the same signs near the crossing.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

/-! ### Boxes in the plane -/

/-- The open square of half side `r` about the origin of the plane is open. -/
theorem isOpen_plane_box (r : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r ∧ |x 1| < r} := by
  have h0 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r} :=
    isOpen_lt (by fun_prop) continuous_const
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | |x 1| < r} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h0.inter h1

/-- The open square of half side `r` about the origin of the plane is a neighbourhood of the
origin. -/
theorem plane_box_mem_nhds {r : ℝ} (hr : 0 < r) :
    {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r ∧ |x 1| < r} ∈ 𝓝 0 :=
  (isOpen_plane_box r).mem_nhds (by simp [hr])

/-- Every neighbourhood of the origin of the plane contains an open square about the origin. -/
theorem exists_plane_box_subset {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r → |x 1| < r → x ∈ U := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ρ / 2, half_pos hρ, fun x h0 h1 => hball ?_⟩
  rw [mem_ball_zero_iff]
  have hx : x = EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1) := by
    ext i
    fin_cases i <;> simp
  rw [hx]
  refine (norm_add_le _ _).trans_lt ?_
  rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- A product of three real numbers is positive exactly if the product of three numbers with the
same signs is. -/
theorem mul_mul_pos_iff_of_sign_eq {a b d a' b' d' : ℝ}
    (ha : SignType.sign a = SignType.sign a') (hb : SignType.sign b = SignType.sign b')
    (hd : SignType.sign d = SignType.sign d') : 0 < a * (d * b) ↔ 0 < a' * (d' * b') := by
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, sign_mul, sign_mul, ha, hb, hd]

/-- **A map of the plane fixing both axes preserves the signs of the coordinates.**  Let `H` be
continuous and injective on an open square about the origin and fix every point of the two
coordinate axes in the square.  Then on a smaller square `H` preserves the sign of each
coordinate: it maps each open quadrant into itself. -/
theorem exists_forall_sign_apply_eq {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn H {x | |x 0| < r ∧ |x 1| < r})
    (hinj : InjOn H {x | |x 0| < r ∧ |x 1| < r})
    (hfix : ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r → |x 1| < r → (x 0 = 0 ∨ x 1 = 0) →
      H x = x) :
    ∃ r' : ℝ, 0 < r' ∧ ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r' → |x 1| < r' →
      ∀ k, SignType.sign (H x k) = SignType.sign (x k) := by
  have hH0 : H 0 = 0 := hfix 0 (by simpa using hr) (by simpa using hr) (Or.inl rfl)
  have hcont0 : ContinuousAt H 0 := hcont.continuousAt (plane_box_mem_nhds hr)
  have hpre : H ⁻¹' {x | |x 0| < r ∧ |x 1| < r} ∈ 𝓝 0 :=
    hcont0.preimage_mem_nhds (by rw [hH0]; exact plane_box_mem_nhds hr)
  obtain ⟨r₁, hr₁, hbox₁⟩ := exists_plane_box_subset hpre
  set r' : ℝ := min r r₁ with hr'
  have hr'pos : 0 < r' := lt_min hr hr₁
  -- off an axis the image is off that axis
  have hne : ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r' → |x 1| < r' → ∀ k, x k ≠ 0 →
      H x k ≠ 0 := by
    intro x h0 h1 k hk hHk
    have hx : |x 0| < r ∧ |x 1| < r :=
      ⟨h0.trans_le (min_le_left _ _), h1.trans_le (min_le_left _ _)⟩
    have hz : |H x 0| < r ∧ |H x 1| < r :=
      hbox₁ x (h0.trans_le (min_le_right _ _)) (h1.trans_le (min_le_right _ _))
    have hfz : H (H x) = H x := by
      refine hfix (H x) hz.1 hz.2 ?_
      fin_cases k
      · exact Or.inl hHk
      · exact Or.inr hHk
    have hxz : H x = x := hinj hz hx hfz
    rw [hxz] at hHk
    exact hk hHk
  -- on each open half of the square the coordinate of the image keeps its sign
  have hhalf : ∀ σ : ℝ, σ ≠ 0 → ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r' → |x 1| < r' →
      ∀ k, 0 < σ * x k → 0 < σ * H x k := by
    intro σ hσ x h0 h1 k hk
    set S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | -r' < x 0} ∩ {x | x 0 < r'} ∩ {x | -r' < x 1} ∩ {x | x 1 < r'} ∩ {x | 0 < σ * x k}
      with hS
    have hlin : ∀ i : Fin 2, IsLinearMap ℝ fun x : EuclideanSpace ℝ (Fin 2) => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.isLinear
    have hlinσ : IsLinearMap ℝ fun x : EuclideanSpace ℝ (Fin 2) => σ * x k :=
      (σ • (EuclideanSpace.proj (𝕜 := ℝ) k)).toLinearMap.isLinear
    have hconv : Convex ℝ S :=
      ((((convex_halfSpace_gt (hlin 0) _).inter (convex_halfSpace_lt (hlin 0) _)).inter
        (convex_halfSpace_gt (hlin 1) _)).inter (convex_halfSpace_lt (hlin 1) _)).inter
        (convex_halfSpace_gt hlinσ _)
    have hmemS : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ S ↔
        |z 0| < r' ∧ |z 1| < r' ∧ 0 < σ * z k := by
      intro z
      simp only [hS, mem_inter_iff, mem_ofPred_eq, abs_lt]
      tauto
    have hSsub : S ⊆ {x | |x 0| < r ∧ |x 1| < r} := fun z hz =>
      ⟨((hmemS z).1 hz).1.trans_le (min_le_left _ _),
        ((hmemS z).1 hz).2.1.trans_le (min_le_left _ _)⟩
    have hf : ContinuousOn (fun z => σ * H z k) S := by
      have h1 : ContinuousOn (fun z => H z k) S :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn (hcont.mono hSsub)
      exact continuousOn_const.mul h1
    -- the point of the axis with the same coordinate
    set a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k (x k) with ha
    have hak : a k = x k := by simp [ha]
    have haS : a ∈ S := by
      rw [hmemS, hak]
      refine ⟨?_, ?_, hk⟩
      · fin_cases k
        · simpa [ha] using h0
        · simpa [ha] using hr'pos
      · fin_cases k
        · simpa [ha] using hr'pos
        · simpa [ha] using h1
    have hxS : x ∈ S := (hmemS x).2 ⟨h0, h1, hk⟩
    have hHa : H a = a := by
      refine hfix a (hSsub haS).1 (hSsub haS).2 ?_
      fin_cases k
      · exact Or.inr (by simp [ha])
      · exact Or.inl (by simp [ha])
    by_contra hcon
    have hle : σ * H x k ≤ 0 := not_lt.1 hcon
    have hpos : 0 < σ * H a k := by rw [hHa, hak]; exact hk
    have hmem : (0 : ℝ) ∈ Icc (σ * H x k) (σ * H a k) := ⟨hle, hpos.le⟩
    obtain ⟨z, hzS, hz⟩ := hconv.isPreconnected.intermediate_value hxS haS hf hmem
    have hzk : z k ≠ 0 := by
      intro h
      have := ((hmemS z).1 hzS).2.2
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    have hHz : H z k ≠ 0 := hne z ((hmemS z).1 hzS).1 ((hmemS z).1 hzS).2.1 k hzk
    rcases mul_eq_zero.1 hz with h | h
    · exact hσ h
    · exact hHz h
  refine ⟨r', hr'pos, fun x h0 h1 k => ?_⟩
  rcases lt_trichotomy (x k) 0 with hk | hk | hk
  · have h := hhalf (-1) (by norm_num) x h0 h1 k (by linarith)
    rw [sign_neg hk, sign_neg (by linarith)]
  · have hx : H x = x := by
      refine hfix x (h0.trans_le (min_le_left _ _)) (h1.trans_le (min_le_left _ _)) ?_
      fin_cases k
      · exact Or.inl hk
      · exact Or.inr hk
    rw [hx]
  · have h := hhalf 1 one_ne_zero x h0 h1 k (by linarith)
    rw [sign_pos hk, sign_pos (by linarith)]

/-! ### The corner map of two plane curves -/

/-- The **corner map** of two plane curves `γ₁`, `γ₂` at the parameters `s₁`, `s₂`: the map
`(a, b) ↦ γ₁ (s₁ + a) + γ₂ (s₂ + b) - γ₁ s₁` of the plane.  Where the curves cross, at
`γ₁ s₁ = γ₂ s₂`, it maps the two coordinate axes onto the two curves. -/
def cornerMap (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  γ₁ (s₁ + x 0) + γ₂ (s₂ + x 1) - γ₁ s₁

section CornerMap

variable {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ}

/-- At a crossing the corner map sends the first axis to the first curve. -/
theorem cornerMap_of_apply_one_eq_zero (h : γ₁ s₁ = γ₂ s₂) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0) : cornerMap γ₁ γ₂ s₁ s₂ x = γ₁ (s₁ + x 0) := by
  rw [cornerMap, hx, add_zero, ← h, add_sub_cancel_right]

/-- The corner map sends the second axis to the second curve. -/
theorem cornerMap_of_apply_zero_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) :
    cornerMap γ₁ γ₂ s₁ s₂ x = γ₂ (s₂ + x 1) := by
  rw [cornerMap, hx, add_zero, add_sub_cancel_left]

/-- The corner map sends the origin to the point of the second curve. -/
theorem cornerMap_zero : cornerMap γ₁ γ₂ s₁ s₂ 0 = γ₂ s₂ := by
  rw [cornerMap_of_apply_zero_eq_zero (by simp)]
  simp

/-- The corner map is smooth where the two curves are. -/
theorem contDiffAt_cornerMap {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : ContDiffAt ℝ ∞ γ₁ (s₁ + x 0)) (h₂ : ContDiffAt ℝ ∞ γ₂ (s₂ + x 1)) :
    ContDiffAt ℝ ∞ (cornerMap γ₁ γ₂ s₁ s₂) x := by
  have c0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => s₁ + x 0 :=
    contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have c1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => s₂ + x 1 :=
    contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((h₁.comp x c0.contDiffAt).add (h₂.comp x c1.contDiffAt)).sub contDiffAt_const

/-- The derivative of the corner map at the origin sends the two basis vectors to the two
velocities. -/
theorem hasFDerivAt_cornerMap {T₁ T₂ : EuclideanSpace ℝ (Fin 2)} (h₁ : HasDerivAt γ₁ T₁ s₁)
    (h₂ : HasDerivAt γ₂ T₂ s₂) :
    HasFDerivAt (cornerMap γ₁ γ₂ s₁ s₂)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight T₁ +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight T₂) 0 := by
  have a₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => s₁ + x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_add s₁
  have a₂ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => s₂ + x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_add s₂
  have b₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => γ₁ (s₁ + x 0))
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight T₁) 0 := by
    have h₁' : HasDerivAt γ₁ T₁ (s₁ + (0 : EuclideanSpace ℝ (Fin 2)) 0) := by simpa using h₁
    exact (h₁'.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) a₁).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have b₂ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => γ₂ (s₂ + x 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight T₂) 0 := by
    have h₂' : HasDerivAt γ₂ T₂ (s₂ + (0 : EuclideanSpace ℝ (Fin 2)) 1) := by simpa using h₂
    exact (h₂'.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) a₂).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  exact (b₁.add b₂).sub_const _

/-- The linear map of the plane sending the two basis vectors to two linearly independent
vectors is bijective. -/
theorem bijective_smulRight_add_smulRight {T₁ T₂ : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet T₁ T₂ ≠ 0) :
    Bijective ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight T₁ +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight T₂ :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight T₁ +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight T₂ with hL
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e0 : x 0 * T₁ 0 + x 1 * T₂ 0 = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hx
      simpa [hL] using this
    have e1 : x 0 * T₁ 1 + x 1 * T₂ 1 = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hx
      simpa [hL] using this
    have hx0 : x 0 * planeDet T₁ T₂ = 0 := by
      simp only [planeDet]
      linear_combination T₂ 1 * e0 - T₂ 0 * e1
    have hx1 : x 1 * planeDet T₁ T₂ = 0 := by
      simp only [planeDet]
      linear_combination T₁ 0 * e1 - T₁ 1 * e0
    ext i
    fin_cases i
    · simpa using (mul_eq_zero.1 hx0).resolve_right h
    · simpa using (mul_eq_zero.1 hx1).resolve_right h
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2)))).1 hinj⟩

/-- **The corner map is a local diffeomorphism at a transversal crossing.**  If the two curves are
smooth near the parameters `s₁`, `s₂`, pass through the same point there and have linearly
independent velocities, the corner map is, near the origin, a diffeomorphism between open sets of
the plane. -/
theorem exists_openPartialHomeomorph_cornerMap (h₁ : ∀ᶠ t in 𝓝 s₁, ContDiffAt ℝ ∞ γ₁ t)
    (h₂ : ∀ᶠ t in 𝓝 s₂, ContDiffAt ℝ ∞ γ₂ t)
    (hdet : planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ψ.source ∧
      (∀ x ∈ Ψ.source, Ψ x = cornerMap γ₁ γ₂ s₁ s₂ x) ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ Ψ Ψ.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ Ψ.symm Ψ.target := by
  have hsm : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ContDiffAt ℝ ∞ (cornerMap γ₁ γ₂ s₁ s₂) x := by
    have c₁ : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => s₁ + x 0) (𝓝 0) (𝓝 s₁) := by
      have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => s₁ + x 0) 0 := by fun_prop
      simpa [ContinuousAt] using hc
    have c₂ : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => s₂ + x 1) (𝓝 0) (𝓝 s₂) := by
      have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => s₂ + x 1) 0 := by fun_prop
      simpa [ContinuousAt] using hc
    filter_upwards [c₁.eventually h₁, c₂.eventually h₂] with x hx1 hx2
    exact contDiffAt_cornerMap hx1 hx2
  have hd₁ : HasDerivAt γ₁ (deriv γ₁ s₁) s₁ :=
    (h₁.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hd₂ : HasDerivAt γ₂ (deriv γ₂ s₂) s₂ :=
    (h₂.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) (cornerMap γ₁ γ₂ s₁ s₂) 0) := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_cornerMap hd₁ hd₂).fderiv]
    exact bijective_smulRight_add_smulRight hdet
  obtain ⟨Ψ, h0, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (hsm.mono fun x hx => hx.contMDiffAt) hbij
  exact ⟨Ψ.toOpenPartialHomeomorph, h0, fun x hx => (hΨ hx).symm, Ψ.contMDiffOn_toFun,
    Ψ.contMDiffOn_invFun⟩

end CornerMap

/-! ### Corner coordinates on a surface -/

section CrossingChart

variable {F : Type*} [TopologicalSpace F]
  {e e' κ κ' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ} {y : F}

/-- A point lies in the pair of opposite corners of two plane curves read in the chart `e`
exactly if `e` maps it to the image under the corner map of a point of the corresponding pair of
open quadrants of a small square. -/
theorem mem_cornerSet_iff {η : ℝ} {q : F} :
    q ∈ cornerSet e γ₁ γ₂ s₁ s₂ η ↔ q ∈ e.source ∧ ∃ x : EuclideanSpace ℝ (Fin 2),
      |x 0| < η ∧ |x 1| < η ∧ 0 < x 0 * (planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) * x 1) ∧
      e q = cornerMap γ₁ γ₂ s₁ s₂ x := by
  constructor
  · rintro ⟨hq, a, b, ha, hb, h1, h2⟩
    exact ⟨hq, !₂[a, b], by simpa using ha, by simpa using hb, by simpa using h1,
      by simpa [cornerMap] using h2⟩
  · rintro ⟨hq, x, h0, h1, h2, h3⟩
    exact ⟨hq, x 0, x 1, h0, h1, h2, h3⟩

/-- The pair of opposite corners of two plane curves taken in the other order, through the corner
map of the first order: the two coordinates change places. -/
theorem mem_cornerSet_swap_iff (h : γ₁ s₁ = γ₂ s₂) {η : ℝ} {q : F} :
    q ∈ cornerSet e γ₂ γ₁ s₂ s₁ η ↔ q ∈ e.source ∧ ∃ x : EuclideanSpace ℝ (Fin 2),
      |x 0| < η ∧ |x 1| < η ∧ 0 < x 1 * (planeDet (deriv γ₂ s₂) (deriv γ₁ s₁) * x 0) ∧
      e q = cornerMap γ₁ γ₂ s₁ s₂ x := by
  constructor
  · rintro ⟨hq, a, b, ha, hb, h1, h2⟩
    refine ⟨hq, !₂[b, a], by simpa using hb, by simpa using ha, by simpa using h1, ?_⟩
    rw [h2, cornerMap, h]
    simp [add_comm]
  · rintro ⟨hq, x, h0, h1, h2, h3⟩
    refine ⟨hq, x 1, x 0, h1, h0, h2, ?_⟩
    rw [h3, cornerMap, h, add_comm (γ₁ (s₁ + x 0))]

/-- The corners of two curves of period one do not change when the parameters of the crossing are
translated by integers. -/
theorem cornerSet_add_intCast (h₁ : ∀ t, γ₁ (t + 1) = γ₁ t) (h₂ : ∀ t, γ₂ (t + 1) = γ₂ t)
    (k₁ k₂ : ℤ) (η : ℝ) :
    cornerSet e γ₁ γ₂ (s₁ + k₁) (s₂ + k₂) η = cornerSet e γ₁ γ₂ s₁ s₂ η := by
  have p₁ : ∀ t, γ₁ (t + k₁) = γ₁ t := fun t => by
    have hper : Function.Periodic γ₁ 1 := h₁
    simpa using hper.int_mul k₁ t
  have p₂ : ∀ t, γ₂ (t + k₂) = γ₂ t := fun t => by
    have hper : Function.Periodic γ₂ 1 := h₂
    simpa using hper.int_mul k₂ t
  have d₁ : deriv γ₁ (s₁ + k₁) = deriv γ₁ s₁ := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g s₁) (funext p₁)
  have d₂ : deriv γ₂ (s₂ + k₂) = deriv γ₂ s₂ := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g s₂) (funext p₂)
  have q₁ : ∀ a : ℝ, γ₁ (s₁ + k₁ + a) = γ₁ (s₁ + a) := fun a => by rw [add_right_comm, p₁]
  have q₂ : ∀ b : ℝ, γ₂ (s₂ + k₂ + b) = γ₂ (s₂ + b) := fun b => by rw [add_right_comm, p₂]
  simp only [cornerSet, d₁, d₂, q₁, q₂, p₁ s₁]

/-- The partial homeomorphism `κ` of the surface to the plane is a system of **corner
coordinates** at `y` for the plane curves `γ₁`, `γ₂` read in the chart `e`: it is centred at `y`,
its domain lies in the domain of `e`, the chart `e` is the corner map of `γ₁`, `γ₂` applied to
`κ`, and `κ q` is the only small point of the plane which the corner map sends to `e q`.  In these
coordinates the two curves are the two axes. -/
structure IsCrossingChart (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : ℝ) (y : F)
    (κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- The coordinates are defined at the point. -/
  mem_source : y ∈ κ.source
  /-- The coordinates are centred at the point. -/
  apply_self : κ y = 0
  /-- The coordinates are defined inside the domain of the chart. -/
  source_subset : κ.source ⊆ e.source
  /-- The chart is the corner map of the coordinates. -/
  apply_eq : ∀ q ∈ κ.source, e q = cornerMap γ₁ γ₂ s₁ s₂ (κ q)
  /-- The coordinates are the only small solution. -/
  exists_forall_eq : ∃ r : ℝ, 0 < r ∧ ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r → |x 1| < r →
    ∀ q ∈ κ.source, e q = cornerMap γ₁ γ₂ s₁ s₂ x → κ q = x

/-- In corner coordinates `κ`, the set of the points which the chart `e` sends to the image under
the corner map of the points of a small square with a property `P` is, near the centre, the set
of the points whose corner coordinates have the property `P`; in particular its germ does not
depend on the size of the small square. -/
theorem IsCrossingChart.exists_eventuallyEq (hκ : IsCrossingChart e γ₁ γ₂ s₁ s₂ y κ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ → ∀ P : EuclideanSpace ℝ (Fin 2) → Prop,
      (fun q => q ∈ e.source ∧ ∃ x : EuclideanSpace ℝ (Fin 2), |x 0| < η ∧ |x 1| < η ∧ P x ∧
        e q = cornerMap γ₁ γ₂ s₁ s₂ x) =ᶠ[𝓝 y] fun q => P (κ q) := by
  obtain ⟨r, hr, huniq⟩ := hκ.exists_forall_eq
  refine ⟨r, hr, fun η hη hηr P => ?_⟩
  have hbox : κ ⁻¹' {x | |x 0| < η ∧ |x 1| < η} ∈ 𝓝 y :=
    (κ.continuousAt hκ.mem_source).preimage_mem_nhds (by
      rw [hκ.apply_self]
      exact plane_box_mem_nhds hη)
  filter_upwards [κ.open_source.mem_nhds hκ.mem_source, hbox] with q hq hqb
  refine propext ⟨?_, fun hP => ⟨hκ.source_subset hq, κ q, hqb.1, hqb.2, hP, hκ.apply_eq q hq⟩⟩
  rintro ⟨-, x, h0, h1, hP, hx⟩
  rwa [huniq x (h0.trans_le hηr) (h1.trans_le hηr) q hq hx]

/-- **Corner coordinates exist at a transversal crossing.**  Let `e` be a smooth chart of the
surface and let two plane curves, smooth near the parameters `s₁` and `s₂`, have linearly
independent velocities there, the second passing through the image of `y`.  Then `y` has smooth
corner coordinates. -/
theorem exists_isCrossingChart [ChartedSpace (EuclideanHalfSpace 2) F]
    (he : IsSmoothChart (𝓡 2) e) (h₁ : ∀ᶠ t in 𝓝 s₁, ContDiffAt ℝ ∞ γ₁ t)
    (h₂ : ∀ᶠ t in 𝓝 s₂, ContDiffAt ℝ ∞ γ₂ t) (hy : y ∈ e.source)
    (hy₂ : e y = γ₂ s₂) (hdet : planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) ≠ 0) :
    ∃ κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsCrossingChart e γ₁ γ₂ s₁ s₂ y κ ∧ IsSmoothChart (𝓡 2) κ := by
  obtain ⟨Ψ, h0, hΨ, hsm, hsm'⟩ := exists_openPartialHomeomorph_cornerMap h₁ h₂ hdet
  have hΨ0 : Ψ 0 = e y := by rw [hΨ 0 h0, cornerMap_zero, hy₂]
  have hsrc : ∀ q, q ∈ (e ≫ₕ Ψ.symm).source ↔ q ∈ e.source ∧ e q ∈ Ψ.target := by
    intro q
    simp
  have hval : ∀ q, (e ≫ₕ Ψ.symm) q = Ψ.symm (e q) := fun q => rfl
  obtain ⟨r, hr, hbox⟩ := exists_plane_box_subset (Ψ.open_source.mem_nhds h0)
  refine ⟨e ≫ₕ Ψ.symm, ⟨(hsrc y).2 ⟨hy, hΨ0 ▸ Ψ.map_source h0⟩, ?_,
    fun q hq => ((hsrc q).1 hq).1, fun q hq => ?_, r, hr, fun x hx0 hx1 q hq hqx => ?_⟩,
    he.trans hsm' hsm⟩
  · rw [hval, ← hΨ0, Ψ.left_inv h0]
  · have hq' := (hsrc q).1 hq
    rw [hval, ← hΨ _ (Ψ.map_target hq'.2), Ψ.right_inv hq'.2]
  · have hx : x ∈ Ψ.source := hbox x hx0 hx1
    rw [hval, hqx, ← hΨ x hx, Ψ.left_inv hx]

/-- **Corner coordinates in two charts have the same signs.**  Let `α`, `β` be two curves of the
surface through `y = α s₁ = β s₂`, continuous there, and let `κ`, `κ'` be corner coordinates at
`y` for these two curves read in the charts `e` and `e'`.  Then near `y` each coordinate of `κ'`
has the same sign as the corresponding coordinate of `κ`: the change of coordinates fixes the
two axes, hence it maps each quadrant into itself. -/
theorem IsCrossingChart.eventually_sign_eq {α β : ℝ → F} (hα : ContinuousAt α s₁)
    (hβ : ContinuousAt β s₂) (hαβ : α s₁ = β s₂)
    (hκ : IsCrossingChart e (fun t => e (α t)) (fun t => e (β t)) s₁ s₂ (α s₁) κ)
    (hκ' : IsCrossingChart e' (fun t => e' (α t)) (fun t => e' (β t)) s₁ s₂ (α s₁) κ') :
    ∀ᶠ q in 𝓝 (α s₁), ∀ k, SignType.sign (κ' q k) = SignType.sign (κ q k) := by
  obtain ⟨r', hr', huniq'⟩ := hκ'.exists_forall_eq
  -- the change of coordinates
  set T : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    κ.symm ≫ₕ κ' with hT
  have hTsrc : ∀ x, x ∈ T.source ↔ x ∈ κ.target ∧ κ.symm x ∈ κ'.source := by
    intro x
    simp [hT]
  have hTval : ∀ x, T x = κ' (κ.symm x) := fun x => rfl
  have h0T : (0 : EuclideanSpace ℝ (Fin 2)) ∈ T.source := by
    rw [hTsrc, ← hκ.apply_self]
    exact ⟨κ.map_source hκ.mem_source, by rw [κ.left_inv hκ.mem_source]; exact hκ'.mem_source⟩
  obtain ⟨r₁, hr₁, hbox₁⟩ := exists_plane_box_subset (T.open_source.mem_nhds h0T)
  -- the two curves stay in the domains of the charts
  have hnear : ∀ {γ : ℝ → F} {s : ℝ}, ContinuousAt γ s → γ s = α s₁ →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, |t| < ρ → γ (s + t) ∈ e.source ∩ κ'.source := by
    intro γ s hγ hγs
    have hmem : e.source ∩ κ'.source ∈ 𝓝 (γ s) := by
      rw [hγs]
      exact inter_mem (e.open_source.mem_nhds (hκ.source_subset hκ.mem_source))
        (κ'.open_source.mem_nhds hκ'.mem_source)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (hγ.preimage_mem_nhds hmem)
    refine ⟨ρ, hρ, fun t ht => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    simpa using ht
  obtain ⟨r₂, hr₂, hα'⟩ := hnear hα rfl
  obtain ⟨r₃, hr₃, hβ'⟩ := hnear hβ hαβ.symm
  set r : ℝ := min (min r₁ r₂) (min r₃ r') with hr
  have hrpos : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr')
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrr₃ : r ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr' : r ≤ r' := (min_le_right _ _).trans (min_le_right _ _)
  have hboxT : {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r ∧ |x 1| < r} ⊆ T.source := fun x hx =>
    hbox₁ x (hx.1.trans_le hrr₁) (hx.2.trans_le hrr₁)
  have hee : e (α s₁) = e (β s₂) := by rw [hαβ]
  have hee' : e' (α s₁) = e' (β s₂) := by rw [hαβ]
  -- the change of coordinates fixes the axes
  have hfix : ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < r → |x 1| < r → (x 0 = 0 ∨ x 1 = 0) →
      T x = x := by
    intro x h0 h1 hx
    have hxT := (hTsrc x).1 (hboxT ⟨h0, h1⟩)
    have hq : κ.symm x ∈ κ.source := κ.map_target hxT.1
    have heq : e (κ.symm x) = cornerMap (fun t => e (α t)) (fun t => e (β t)) s₁ s₂ x := by
      rw [hκ.apply_eq _ hq, κ.right_inv hxT.1]
    rw [hTval]
    rcases hx with hx | hx
    · -- a point of the second axis
      have hmem := hβ' (x 1) (h1.trans_le hrr₃)
      have hqβ : κ.symm x = β (s₂ + x 1) := by
        refine e.injOn (hκ.source_subset hq) hmem.1 ?_
        rw [heq, cornerMap_of_apply_zero_eq_zero hx]
      refine huniq' x (h0.trans_le hrr') (h1.trans_le hrr') _ hxT.2 ?_
      rw [hqβ, cornerMap_of_apply_zero_eq_zero hx]
    · -- a point of the first axis
      have hmem := hα' (x 0) (h0.trans_le hrr₂)
      have hqα : κ.symm x = α (s₁ + x 0) := by
        refine e.injOn (hκ.source_subset hq) hmem.1 ?_
        rw [heq, cornerMap_of_apply_one_eq_zero hee hx]
      refine huniq' x (h0.trans_le hrr') (h1.trans_le hrr') _ hxT.2 ?_
      rw [hqα, cornerMap_of_apply_one_eq_zero hee' hx]
  obtain ⟨r'', hr'', hsign⟩ := exists_forall_sign_apply_eq hrpos (T.continuousOn.mono hboxT)
    (T.injOn.mono hboxT) hfix
  have hbox : κ ⁻¹' {x | |x 0| < r'' ∧ |x 1| < r''} ∈ 𝓝 (α s₁) :=
    (κ.continuousAt hκ.mem_source).preimage_mem_nhds (by
      rw [hκ.apply_self]
      exact plane_box_mem_nhds hr'')
  filter_upwards [κ.open_source.mem_nhds hκ.mem_source, hbox] with q hq hqb k
  have h := hsign (κ q) hqb.1 hqb.2 k
  rwa [hTval, κ.left_inv hq] at h

end CrossingChart

end Skein.Fibred
