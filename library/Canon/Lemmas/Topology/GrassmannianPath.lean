import Canon.Topology.Grassmannian
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Connected.PathConnected

/-!
# The real Grassmannian is path connected

Any two `d`-planes of a finite-dimensional real inner product space `E` are joined by a path in
the Grassmannian `RealGrassmannian d E`.

The orthogonal projection onto the range of an injective linear map `f` is `f (f* f)⁻¹ f*`, with
`f*` the adjoint of `f`, and this operator depends continuously on `f`
(`RealGrassmannian.continuous_rangeProjection`).  If a plane `K` meets the orthogonal complement
of a plane `R` of the same dimension only in the origin, the maps `x ↦ (1 - t) x + t π_R x` from
`K` to `E`, for `t` in `[0, 1]`, are injective, and their ranges form a path of planes from `K`
to `R` (`RealGrassmannian.joined_of_disjoint`).  Two planes `K` and `L` of dimension `d` have a
common transversal `C` of the complementary dimension
(`RealGrassmannian.exists_finrank_eq_and_disjoint`), and both are joined in this way to the
orthogonal complement of `C`.

## Main results

* `RealGrassmannian.ofInjective f hf hd`: the point of the Grassmannian whose plane is the range
  of the injective linear map `f`.
* `RealGrassmannian.joined`: any two points of the Grassmannian are joined by a path.
* `RealGrassmannian.pathConnectedSpace`: a Grassmannian with a point is a path-connected space.
-/

open Module Function ContinuousLinearMap

namespace RealGrassmannian

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The operator `f (f* f)⁻¹ f*` of a linear map `f`, where `f*` is the adjoint of `f`: for an
injective map `f` it is the orthogonal projection onto the range of `f`. -/
noncomputable def rangeProjection (f : F →L[ℝ] E) : E →L[ℝ] E :=
  f ∘L Ring.inverse (adjoint f ∘L f) ∘L adjoint f

/-- For an injective linear map `f` the operator `f* f` is invertible. -/
theorem isUnit_adjoint_comp_self {f : F →L[ℝ] E} (hf : Injective f) :
    IsUnit (adjoint f ∘L f) := by
  have hinj : Injective (adjoint f ∘L f) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h1 : inner ℝ (f x) (f x) = 0 := by
      rw [← adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hx, inner_zero_right]
    exact (injective_iff_map_eq_zero f).mp hf x (inner_self_eq_zero.mp h1)
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, (LinearMap.injective_iff_surjective
    (f := ((adjoint f ∘L f : F →L[ℝ] F) : F →ₗ[ℝ] F))).mp hinj⟩

/-- The operator `f (f* f)⁻¹ f*` of an injective linear map `f` fixes the values of `f`. -/
theorem rangeProjection_comp_self {f : F →L[ℝ] E} (hf : Injective f) :
    rangeProjection f ∘L f = f := by
  have h := Ring.inverse_mul_cancel _ (isUnit_adjoint_comp_self hf)
  rw [ContinuousLinearMap.mul_def] at h
  unfold rangeProjection
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h]
  exact ContinuousLinearMap.comp_id f

/-- The operator `f (f* f)⁻¹ f*` of an injective linear map `f` is an orthogonal projection. -/
theorem isStarProjection_rangeProjection {f : F →L[ℝ] E} (hf : Injective f) :
    IsStarProjection (rangeProjection f) := by
  refine ⟨?_, ?_⟩
  · change rangeProjection f ∘L rangeProjection f = rangeProjection f
    conv_lhs => rhs; rw [rangeProjection]
    rw [← ContinuousLinearMap.comp_assoc, rangeProjection_comp_self hf]
    rfl
  · rw [ContinuousLinearMap.isSelfAdjoint_iff']
    unfold rangeProjection
    rw [adjoint_comp, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_assoc]
    have h : IsSelfAdjoint (adjoint f ∘L f) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp h.ringInverse]

/-- The range of the operator `f (f* f)⁻¹ f*` of an injective linear map `f` is the range of
`f`. -/
theorem range_rangeProjection {f : F →L[ℝ] E} (hf : Injective f) :
    (rangeProjection f).range = f.range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨f x, DFunLike.congr_fun (rangeProjection_comp_self hf) x⟩

/-- The point of the Grassmannian `Gr_d(E)` whose plane is the range of an injective linear map
`f` from a space of dimension `d` to `E`. -/
noncomputable def ofInjective (f : F →L[ℝ] E) (hf : Injective f) (hd : finrank ℝ F = d) :
    RealGrassmannian d E :=
  ⟨rangeProjection f, isStarProjection_rangeProjection hf, by
    rw [range_rangeProjection hf]
    exact (LinearMap.finrank_range_of_inj hf).trans hd⟩

/-- The plane of the point of the Grassmannian given by an injective linear map is the range of
the map. -/
theorem toSubmodule_ofInjective (f : F →L[ℝ] E) (hf : Injective f) (hd : finrank ℝ F = d) :
    (ofInjective f hf hd).toSubmodule = f.range :=
  range_rangeProjection hf

/-- The orthogonal projection onto the range of an injective linear map depends continuously on
the map: for a continuous family `f` of injective linear maps, the family of the operators
`f t (f t* f t)⁻¹ f t*` is continuous. -/
theorem continuous_rangeProjection {T : Type*} [TopologicalSpace T] {f : T → F →L[ℝ] E}
    (hf : Continuous f) (hinj : ∀ t, Injective (f t)) :
    Continuous fun t => rangeProjection (f t) := by
  have h1 : Continuous fun t => adjoint (f t) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := F) (F := E)).continuous.comp hf
  have h2 : Continuous fun t => adjoint (f t) ∘L f t := h1.clm_comp hf
  have h3 : Continuous fun t => Ring.inverse (adjoint (f t) ∘L f t) :=
    continuous_iff_continuousAt.mpr fun t => by
      obtain ⟨u, hu⟩ := isUnit_adjoint_comp_self (hinj t)
      have := NormedRing.inverse_continuousAt u
      rw [hu] at this
      exact ContinuousAt.comp (f := fun t => adjoint (f t) ∘L f t) this h2.continuousAt
  exact hf.clm_comp (h3.clm_comp h1)

/-- The plane of a point of `Gr_d(E)` has dimension `d`. -/
theorem finrank_toSubmodule_eq (P : RealGrassmannian d E) : finrank ℝ P.toSubmodule = d :=
  P.2.2

/-- The linear map `x ↦ (1 - t) x + t π_R x` from the subspace `K` to `E`, where `π_R` is the
orthogonal projection onto the subspace `R`. -/
noncomputable def slide (K R : Submodule ℝ E) (t : ℝ) : K →L[ℝ] E :=
  (1 - t) • K.subtypeL + t • (R.starProjection ∘L K.subtypeL)

/-- The inner product of a vector `x` of `K` with its image under the map
`x ↦ (1 - t) x + t π_R x`. -/
theorem inner_slide (K R : Submodule ℝ E) (t : ℝ) (x : K) :
    inner ℝ (slide K R t x) (x : E) =
      (1 - t) * ‖(x : E)‖ ^ 2 + t * ‖R.starProjection (x : E)‖ ^ 2 := by
  have h : inner ℝ (R.starProjection (x : E)) (x : E) =
      inner ℝ (R.starProjection (x : E)) (R.starProjection (x : E)) := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem R _)]
  simp only [slide, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, inner_add_left, inner_smul_left, h, real_inner_self_eq_norm_sq,
    conj_trivial]

/-- If the subspace `K` meets the orthogonal complement of the subspace `R` only in the origin,
the maps `x ↦ (1 - t) x + t π_R x` from `K` to `E` are injective for `t` in `[0, 1]`. -/
theorem injective_slide {K R : Submodule ℝ E} (h : Disjoint K Rᗮ) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : Injective (slide K R t) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h2 := inner_slide K R t x
  rw [hx, inner_zero_left] at h2
  have h3 : 0 ≤ (1 - t) * ‖(x : E)‖ ^ 2 := by positivity [sub_nonneg.mpr h1]
  have h4 : 0 ≤ t * ‖R.starProjection (x : E)‖ ^ 2 := by positivity
  have h5 : (1 - t) * ‖(x : E)‖ ^ 2 = 0 := by linarith
  have h6 : t * ‖R.starProjection (x : E)‖ ^ 2 = 0 := by linarith
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · have h7 : R.starProjection (x : E) = 0 := by simpa using h6
    have h8 : (x : E) ∈ Rᗮ := (Submodule.starProjection_apply_eq_zero_iff R).mp h7
    exact Subtype.ext (Submodule.disjoint_def.mp h _ x.2 h8)
  · have h7 : ‖(x : E)‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h5 with h | h
      · linarith
      · exact h
    exact Subtype.ext (by simpa using h7)

/-- The map `x ↦ (1 - t) x + t π_R x` depends continuously on `t`. -/
theorem continuous_slide (K R : Submodule ℝ E) : Continuous fun t : ℝ => slide K R t := by
  unfold slide
  fun_prop

/-- Two planes of the same dimension, the first of which meets the orthogonal complement of the
second only in the origin, are joined by a path in the Grassmannian: the path of the ranges of
the maps `x ↦ (1 - t) x + t π x` from the first plane to `E`, with `π` the orthogonal projection
onto the second plane. -/
theorem joined_of_disjoint {P Q : RealGrassmannian d E}
    (h : Disjoint P.toSubmodule Q.toSubmoduleᗮ) : Joined P Q := by
  have hinj : ∀ t : unitInterval, Injective (slide P.toSubmodule Q.toSubmodule t) :=
    fun t => injective_slide h t.2.1 t.2.2
  have hext : ∀ {S S' : RealGrassmannian d E}, S.toSubmodule = S'.toSubmodule → S = S' :=
    fun {S S'} hS =>
      Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff S.2.1 S'.2.1).mpr hS)
  refine ⟨⟨⟨fun t => ofInjective _ (hinj t) P.finrank_toSubmodule_eq, ?_⟩, ?_, ?_⟩⟩
  · exact Continuous.subtype_mk (continuous_rangeProjection
      ((continuous_slide _ _).comp continuous_subtype_val) hinj) _
  · apply hext
    change (ofInjective _ (hinj 0) P.finrank_toSubmodule_eq).toSubmodule = _
    rw [toSubmodule_ofInjective]
    have : slide P.toSubmodule Q.toSubmodule ((0 : unitInterval) : ℝ) =
        P.toSubmodule.subtypeL := by
      simp [slide]
    rw [this]
    exact Submodule.range_subtype _
  · apply hext
    change (ofInjective _ (hinj 1) P.finrank_toSubmodule_eq).toSubmodule = _
    rw [toSubmodule_ofInjective]
    have : slide P.toSubmodule Q.toSubmodule ((1 : unitInterval) : ℝ) =
        Q.toSubmodule.starProjection ∘L P.toSubmodule.subtypeL := by
      simp [slide]
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      rw [this]
      exact Submodule.starProjection_apply_mem _ _
    · exact ((LinearMap.finrank_range_of_inj (hinj 1)).trans P.finrank_toSubmodule_eq).trans
        Q.finrank_toSubmodule_eq.symm

omit [FiniteDimensional ℝ E] in
/-- Two proper subspaces do not cover the space. -/
theorem exists_notMem_of_ne_top {A B : Submodule ℝ E} (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ v, v ∉ A ∧ v ∉ B := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ A := not_forall.mp fun h => hA (Submodule.eq_top_iff'.mpr h)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ B := not_forall.mp fun h => hB (Submodule.eq_top_iff'.mpr h)
  by_cases haB : a ∈ B
  · by_cases hbA : b ∈ A
    · exact ⟨a + b, fun h => ha ((Submodule.add_mem_iff_left A hbA).mp h),
        fun h => hb ((Submodule.add_mem_iff_right B haB).mp h)⟩
    · exact ⟨b, hbA, hb⟩
  · exact ⟨a, ha, haB⟩

/-- Two subspaces `K` and `L` have a common transversal of every dimension `j` that their
dimensions allow: a subspace of dimension `j` that meets `K` and `L` only in the origin. -/
theorem exists_finrank_eq_and_disjoint (K L : Submodule ℝ E) (j : ℕ)
    (hK : j + finrank ℝ K ≤ finrank ℝ E) (hL : j + finrank ℝ L ≤ finrank ℝ E) :
    ∃ C : Submodule ℝ E, finrank ℝ C = j ∧ Disjoint K C ∧ Disjoint L C := by
  induction j with
  | zero => exact ⟨⊥, finrank_bot ℝ E, disjoint_bot_right, disjoint_bot_right⟩
  | succ j ih =>
    obtain ⟨C, hC, hKC, hLC⟩ := ih (by omega) (by omega)
    have hne : ∀ N : Submodule ℝ E, j + 1 + finrank ℝ N ≤ finrank ℝ E → N ⊔ C ≠ ⊤ := by
      intro N hN htop
      have h1 := Submodule.finrank_add_le_finrank_add_finrank N C
      rw [htop, finrank_top] at h1
      omega
    obtain ⟨v, hvK, hvL⟩ := exists_notMem_of_ne_top (hne K hK) (hne L hL)
    have hv0 : v ≠ 0 := fun h => hvK (h ▸ Submodule.zero_mem _)
    have hvC : v ∉ C := fun h => hvK (Submodule.mem_sup_right h)
    have hdis : ∀ N : Submodule ℝ E, Disjoint N C → v ∉ N ⊔ C →
        Disjoint N (C ⊔ ℝ ∙ v) := by
      intro N hNC hvN
      rw [Submodule.disjoint_def]
      intro x hxN hx
      obtain ⟨c, hc, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have ht : t = 0 := by
        by_contra ht
        apply hvN
        have h2 : t • v ∈ N ⊔ C := by
          have : t • v = (c + t • v) - c := by abel
          rw [this]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left hxN) (Submodule.mem_sup_right hc)
        exact (Submodule.smul_mem_iff _ ht).mp h2
      subst ht
      rw [zero_smul, add_zero] at hxN ⊢
      exact Submodule.disjoint_def.mp hNC c hxN hc
    refine ⟨C ⊔ ℝ ∙ v, ?_, hdis K hKC hvK, hdis L hLC hvL⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (ℝ ∙ v)
    rw [((Submodule.disjoint_span_singleton' hv0).mpr hvC).eq_bot, finrank_bot,
      finrank_span_singleton hv0, hC] at h1
    omega

/-- The Grassmannian is path connected: any two planes of the same dimension are joined by a
path of planes. -/
theorem joined (P Q : RealGrassmannian d E) : Joined P Q := by
  have hP := P.finrank_toSubmodule_eq
  have hQ := Q.finrank_toSubmodule_eq
  have hd : d ≤ finrank ℝ E := hP ▸ Submodule.finrank_le _
  obtain ⟨C, hC, hPC, hQC⟩ := exists_finrank_eq_and_disjoint P.toSubmodule Q.toSubmodule
    (finrank ℝ E - d) (by omega) (by omega)
  have hR : finrank ℝ Cᗮ = d := by
    have := Submodule.finrank_add_finrank_orthogonal C
    omega
  let S : RealGrassmannian d E := ⟨Cᗮ.starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]; exact hR⟩
  have hS : S.toSubmoduleᗮ = C := by
    change (Cᗮ.starProjection).rangeᗮ = C
    rw [Submodule.range_starProjection, Submodule.orthogonal_orthogonal]
  exact (joined_of_disjoint (hS ▸ hPC)).trans (joined_of_disjoint (hS ▸ hQC)).symm

/-- A Grassmannian that has a point, that is, the Grassmannian of `d`-planes of a space of
dimension at least `d`, is a path-connected space. -/
theorem pathConnectedSpace [Nonempty (RealGrassmannian d E)] :
    PathConnectedSpace (RealGrassmannian d E) :=
  ⟨inferInstance, joined⟩

end RealGrassmannian
