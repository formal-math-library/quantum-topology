/-
The band of the sphere between two opposite rims, as a cylinder.
-/
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The band of a sphere as a cylinder

The unit sphere of `ℝⁿ⁺²` outside the open balls of radius `1 / 5` about the poles `± e₀` is the
band `|x₀| ≤ 49 / 50`.  The map `SphereBand.band`, which puts `(y, t)` at height
`49 / 50 * (2 t - 1)` over the point `y` of the equator, is a smooth embedding of the cylinder
`Sⁿ × [0, 1]` with that image, the two ends going to the two rims.

## Main results

* `SphereBand.isSmoothEmbedding_band`: the band map is a smooth embedding.
* `SphereBand.range_band`: its image is the sphere outside the two balls.
* `SphereBand.band_bot_iff`, `SphereBand.band_top_iff`: the images of its ends are the two rims.
-/

open Set Metric Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SphereBand

variable {n : ℕ}

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

local instance (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The north pole `e₀` of the unit sphere of `ℝⁿ⁺²`. -/
def pole (n : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1

/-- The linear map that puts `(v, h)` at height `h` over `v`. -/
def lift (n : ℕ) :
    (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.2 (WithLp.ofLp p.1))
      invFun := fun x => (WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)), x 0)
      map_add' := fun p q => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => by ext <;> simp [Fin.tail]
      right_inv := fun x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail] }

theorem lift_apply_zero (p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) : lift n p 0 = p.2 := rfl

theorem norm_lift_sq (p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    ‖lift n p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, lift, Fin.sum_univ_succ, sq_abs]
  ring

theorem norm_sub_pole_sq (x : EuclideanSpace ℝ (Fin (n + 2))) (c : ℝ) :
    ‖x - c • pole n‖ ^ 2 = ‖x‖ ^ 2 - 2 * c * x 0 + c ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp [pole, EuclideanSpace.inner_single_right]
  ring

/-- The height at the parameter `t`. -/
def height (t : ℝ) : ℝ := 49 / 50 * (2 * t - 1)

/-- The change of coordinates that bends the cylinder over the equator into the sphere. -/
def bend (n : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)) × ℝ)
      (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) where
  toFun p := (Real.sqrt (1 - height p.2 ^ 2) • p.1, height p.2)
  invFun q := ((Real.sqrt (1 - q.2 ^ 2))⁻¹ • q.1, (50 / 49 * q.2 + 1) / 2)
  source := {p | height p.2 ^ 2 < 1}
  target := {q | q.2 ^ 2 < 1}
  map_source' := fun _ h => h
  map_target' := fun q (h : q.2 ^ 2 < 1) => by
    show height ((50 / 49 * q.2 + 1) / 2) ^ 2 < 1
    convert h using 2
    simp [height]
    ring
  left_inv' := fun p (h : height p.2 ^ 2 < 1) => by
    refine Prod.ext ?_ ?_
    · exact inv_smul_smul₀ (Real.sqrt_pos.2 (sub_pos.2 h)).ne' _
    · simp [height]
      ring
  right_inv' := fun q (h : q.2 ^ 2 < 1) => by
    have e : height ((50 / 49 * q.2 + 1) / 2) = q.2 := by simp [height]; ring
    refine Prod.ext ?_ e
    show Real.sqrt (1 - height ((50 / 49 * q.2 + 1) / 2) ^ 2) • _ = _
    rw [e]
    exact smul_inv_smul₀ (Real.sqrt_pos.2 (sub_pos.2 h)).ne' _
  open_source := isOpen_lt (by simp only [height]; fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by unfold height; fun_prop
  continuousOn_invFun :=
    ((((continuous_const.sub (continuous_snd.pow 2)).sqrt.continuousOn).inv₀
      fun q (h : q.2 ^ 2 < 1) => (Real.sqrt_pos.2 (sub_pos.2 h)).ne').smul
        continuous_fst.continuousOn).prodMk (by fun_prop)

theorem contDiffOn_bend : ContDiffOn ℝ ∞ (bend n) (bend n).source := fun p hp => by
  have hs : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => 1 - height p.2 ^ 2) p := by
    unfold height; fun_prop
  exact (((hs.sqrt (sub_pos.2 hp).ne').smul contDiffAt_fst).prodMk
    (by unfold height; fun_prop)).contDiffWithinAt

theorem contDiffOn_bend_symm : ContDiffOn ℝ ∞ (bend n).symm (bend n).target := fun q hq => by
  have hs : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ => 1 - q.2 ^ 2) q := by
    fun_prop
  exact ((((hs.sqrt (sub_pos.2 hq).ne').inv (Real.sqrt_pos.2 (sub_pos.2 hq)).ne').smul
    contDiffAt_fst).prodMk (by fun_prop)).contDiffWithinAt

/-- An immersion into a vector space stays one after a change of coordinates. -/
theorem isImmersion_comp {E H M X E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : M → X}
    (hf : IsImmersion I 𝓘(ℝ, X) ∞ f) (Φ : OpenPartialHomeomorph X E')
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    (hsrc : ∀ x, f x ∈ Φ.source) (L : X ≃L[ℝ] E') :
    IsImmersion I 𝓘(ℝ, E') ∞ (Φ ∘ f) := by
  obtain ⟨F, _, _, hF⟩ := hf
  refine ⟨F, inferInstance, inferInstance, fun x => ?_⟩
  have h := hF x
  let c : OpenPartialHomeomorph E' E' :=
    (Φ.symm ≫ₕ h.codChart) ≫ₕ L.toHomeomorph.toOpenPartialHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ E' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · refine contMDiffOn_iff_contDiffOn.2 (L.contDiff.comp_contDiffOn ?_)
      refine (contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)).comp
          (hΦ'.mono fun y hy => hy.1.1) fun y hy => hy.1.2
    · refine contMDiffOn_iff_contDiffOn.2 (hΦ.comp ((contMDiffOn_iff_contDiffOn.1
        (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)).comp
          L.symm.contDiff.contDiffOn fun y hy => hy.2.1) fun y hy => hy.2.2)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((Φ.continuousAt (hsrc x)).comp h.continuousAt) (h.equiv.trans L) h.domChart c
    h.mem_domChart_source
    ⟨⟨Φ.map_source (hsrc x), by
      change Φ.symm (Φ (f x)) ∈ h.codChart.source
      rw [Φ.left_inv (hsrc x)]
      exact h.mem_codChart_source⟩, mem_univ _⟩
    h.domChart_mem_maximalAtlas hc ?_
  intro z hz
  have hw := h.writtenInCharts hz
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    id_eq] at hw ⊢
  show L (h.codChart (Φ.symm (Φ _))) = _
  rw [Φ.left_inv (hsrc _)]
  exact congrArg L hw

/-- The band map. -/
def band (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc (0 : ℝ) 1) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  lift n (bend n (x.1.1, x.2.1))

theorem height_sq_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : height t ^ 2 < 1 := by
  unfold height
  nlinarith [ht.1, ht.2]

theorem norm_band (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc (0 : ℝ) 1) :
    ‖band x‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  have h := sub_pos.2 (height_sq_lt x.2.2)
  rw [band, norm_lift_sq]
  show ‖Real.sqrt (1 - height x.2.1 ^ 2) • x.1.1‖ ^ 2 + height x.2.1 ^ 2 = 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h.le,
    mem_sphere_zero_iff_norm.1 x.1.2]
  ring

theorem band_zero (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × Icc (0 : ℝ) 1) :
    band x 0 = height x.2.1 :=
  rfl

/-- The inclusion of the unit interval in the line is an immersion. -/
theorem isImmersion_val_Icc :
    IsImmersion (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
  refine Manifold.HalfSpace.isImmersion_of_injective_mfderiv (by simp) contMDiff_subtypeVal_Icc
    fun s => ?_
  set L := mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s
  have h1 := mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := (1 : ℝ)) s
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := ⟨_, fun h => by
    rw [h] at h1; exact zero_ne_one (α := ℝ) h1⟩
  have hne : u ≠ 0 := fun h => by
    rw [h, map_zero] at hu; exact hu rfl
  have hfr : finrank ℝ (TangentSpace (𝓡∂ 1) s) = 1 := by
    change finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hfr v
  have : c • L u = 0 := by rw [← map_smul]; exact hv
  rw [(smul_eq_zero.1 this).resolve_right hu, zero_smul]

/-- The band map is a smooth embedding of the cylinder. -/
theorem isSmoothEmbedding_band :
    IsSmoothEmbedding ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 2))) ∞
      (band (n := n)) := by
  have hsph : IsImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) :=
    isImmersion_of_injective_mfderiv (by simp) contMDiff_coe_sphere
      fun y => injective_mvfderiv_subtypeVal_sphere y
  have hp := hsph.prodMap isImmersion_val_Icc
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hp
  refine ⟨isImmersion_comp hp
    ((bend n).trans (lift n).toHomeomorph.toOpenPartialHomeomorph) ?_ ?_
    (fun x => ⟨height_sq_lt x.2.2, mem_univ _⟩) (lift n), ?_⟩
  · exact (lift n).contDiff.comp_contDiffOn (contDiffOn_bend.mono fun p hp => hp.1)
  · exact contDiffOn_bend_symm.comp (lift n).symm.contDiff.contDiffOn fun y hy => hy.2
  · refine (Continuous.isClosedEmbedding ?_ fun x y h => ?_).isEmbedding
    · refine (lift n).continuous.comp ((bend n).continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) fun x => height_sq_lt x.2.2)
    · have := (bend n).injOn (height_sq_lt x.2.2) (height_sq_lt y.2.2) ((lift n).injective h)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))

theorem le_norm_sub_iff {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : ‖x‖ = 1) {c : ℝ}
    (hc : c ^ 2 = 1) : 1 / 5 ≤ ‖x - c • pole n‖ ↔ c * x 0 ≤ 49 / 50 := by
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), norm_sub_pole_sq, hx, hc]
  constructor <;> intro h <;> linarith

theorem norm_sub_eq_iff {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : ‖x‖ = 1) {c : ℝ}
    (hc : c ^ 2 = 1) : ‖x - c • pole n‖ = 1 / 5 ↔ c * x 0 = 49 / 50 := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero, norm_sub_pole_sq, hx, hc]
  constructor <;> intro h <;> linarith

/-- A point of the sphere at a height in the band is in the image of the band map. -/
theorem exists_band_eq {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : ‖x‖ = 1)
    (h1 : x 0 ≤ 49 / 50) (h2 : -(49 / 50) ≤ x 0) : ∃ y, band y = x := by
  set q := (lift n).symm x
  have hq : lift n q = x := (lift n).apply_symm_apply x
  have hq0 : q.2 = x 0 := by rw [← hq, lift_apply_zero]
  have hqn : ‖q.1‖ ^ 2 = 1 - q.2 ^ 2 := by
    have h := norm_lift_sq q
    rw [hq, hx] at h
    linarith
  have hlt : q.2 ^ 2 < 1 := by rw [hq0]; nlinarith
  have hs := Real.sqrt_pos.2 (sub_pos.2 hlt)
  refine ⟨(⟨((bend n).symm q).1, ?_⟩, ⟨((bend n).symm q).2, ?_⟩), ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    show ‖(Real.sqrt (1 - q.2 ^ 2))⁻¹ • q.1‖ = 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, ← hqn, Real.sqrt_sq (norm_nonneg _)]
    exact inv_mul_cancel₀ fun h => by simp [h] at hqn; linarith
  · show (50 / 49 * q.2 + 1) / 2 ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [hq0]
  · show lift n (bend n ((bend n).symm q)) = x
    rw [(bend n).right_inv hlt, hq]

/-- The image of the band map is the sphere outside the two balls. -/
theorem range_band : range (band (n := n)) =
    {x | ‖x‖ = 1 ∧ 1 / 5 ≤ ‖x - (-1 : ℝ) • pole n‖ ∧ 1 / 5 ≤ ‖x - (1 : ℝ) • pole n‖} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have ht := y.2.2
    refine ⟨norm_band y, (le_norm_sub_iff (norm_band y) (by norm_num)).2 ?_,
      (le_norm_sub_iff (norm_band y) (by norm_num)).2 ?_⟩ <;>
      rw [band_zero] <;> simp only [height] <;> linarith [ht.1, ht.2]
  · rintro ⟨hx, h1, h2⟩
    rw [le_norm_sub_iff hx (by norm_num)] at h1 h2
    exact exists_band_eq hx (by linarith) (by linarith)

/-- The bottom end goes onto the rim about `-e₀`. -/
theorem band_bot_iff (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (∃ y, band (n := n) (y, ⊥) = x) ↔ ‖x - (-1 : ℝ) • pole n‖ = 1 / 5 ∧ ‖x‖ = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(norm_sub_eq_iff (norm_band _) (by norm_num)).2 ?_, norm_band _⟩
    rw [band_zero]
    simp [height]
  · rintro ⟨h, hx⟩
    rw [norm_sub_eq_iff hx (by norm_num)] at h
    obtain ⟨⟨y, t⟩, rfl⟩ := exists_band_eq hx (by linarith) (by linarith)
    rw [band_zero] at h
    simp only [height] at h
    exact ⟨y, congrArg band (Prod.ext rfl (Subtype.ext (by
      show (0 : ℝ) = t.1
      linarith)))⟩

/-- The top end goes onto the rim about `e₀`. -/
theorem band_top_iff (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (∃ y, band (n := n) (y, ⊤) = x) ↔ ‖x - (1 : ℝ) • pole n‖ = 1 / 5 ∧ ‖x‖ = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(norm_sub_eq_iff (norm_band _) (by norm_num)).2 ?_, norm_band _⟩
    rw [band_zero]
    simp [height]
    norm_num
  · rintro ⟨h, hx⟩
    rw [norm_sub_eq_iff hx (by norm_num)] at h
    obtain ⟨⟨y, t⟩, rfl⟩ := exists_band_eq hx (by linarith) (by linarith)
    rw [band_zero] at h
    simp only [height] at h
    exact ⟨y, congrArg band (Prod.ext rfl (Subtype.ext (by
      show (1 : ℝ) = t.1
      linarith)))⟩

end SphereBand
