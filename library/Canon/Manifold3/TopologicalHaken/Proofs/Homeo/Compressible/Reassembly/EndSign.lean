/-
The reflections at the two ends of a band agree.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndPlane
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Reflections at the ends

A homeomorphism of cores of one sign that carries both ends of a band to the ends of another, each
up to the reflection of the disc, uses the same reflection at both: the band prolongs it across
each end to an open embedding, whose sign is the sign of the homeomorphism.

## Main results

* `LowDimensionalTopology.DiscSystem.reflection_eq`.
-/

open Set Metric Topology Function AlgebraicTopology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The first two coordinates as a point of the plane. -/
private def planePart : E3 →ₗ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  map_add' p q := Complex.ext rfl rfl
  map_smul' c p := Complex.ext (by simp) (by simp)

/-- The solid cylinder over the open disc. -/
private def tube : Set E3 := {p | ‖planePart p‖ < 1}

/-- The reflection of three-space in the plane of the first and last coordinates. -/
private def flipSecond : E3 →ₗ[ℝ] E3 :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal ![1, -1, 1])

private theorem det_flipSecond : LinearMap.det flipSecond = -1 := by
  rw [flipSecond, LinearMap.det_toLin, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

private theorem flipSecond_apply (p : E3) (i : Fin 3) :
    flipSecond p i = (![1, -1, 1] : Fin 3 → ℝ) i * p i := by
  simp [flipSecond, Matrix.toLin_apply, Matrix.mulVec_diagonal,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, Pi.single_apply, mul_ite,
    Finset.sum_ite_eq]

private theorem planePart_flipSecond (p : E3) : planePart (flipSecond p) = conj (planePart p) := by
  refine Complex.ext ?_ ?_ <;>
    simp [planePart, flipSecond_apply, Complex.conj_re, Complex.conj_im]

/-- An open part of three-space has charts in it. -/
private theorem exists_chart_open {A : Set E3} (hA : IsOpen A) (x : A) :
    ∃ φ : OpenPartialHomeomorph A E3, x ∈ φ.source := by
  have : Nonempty A := ⟨x⟩
  exact ⟨hA.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ x⟩

private theorem isOpen_tube : IsOpen tube :=
  isOpen_lt (continuous_norm.comp planePart.continuous_of_finiteDimensional) continuous_const

private theorem convex_tube : Convex ℝ tube := by
  have h : tube = planePart ⁻¹' ball 0 1 := by
    ext p
    simp [tube]
  exact h ▸ (convex_ball _ _).linear_preimage planePart

namespace DiscSystem

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  (D : DiscSystem X) (E : DiscSystem Y)

/-- The point of a band with given coordinates. -/
private def tubePoint (D : DiscSystem X) (i : Fin D.num) (p : tube) : X :=
  D.band (i, ⟨planePart p, mem_closedBall_zero_iff.2 (le_of_lt p.2)⟩, (p : E3) 2)

/-- The open tube of a band in the interior. -/
private def tubeMap (D : DiscSystem X) (i : Fin D.num) : C(tube, manifoldInterior 3 X) where
  toFun p := ⟨D.tubePoint i p, not_not.1 fun h => ne_of_lt p.2 ((D.band_mem_boundary _).1 h)⟩
  continuous_toFun := (D.isOpenEmbedding.continuous.comp (continuous_const.prodMk
    (((planePart.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _).prodMk
      (by fun_prop)))).subtype_mk _

omit [T2Space X] in
private theorem injective_tubeMap (i : Fin D.num) : Injective (D.tubeMap i) := by
  intro p q h
  have h' := D.isOpenEmbedding.injective (congrArg Subtype.val h)
  obtain ⟨-, h2⟩ := Prod.ext_iff.1 h'
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  have h5 : planePart p = planePart q := congrArg Subtype.val h3
  refine Subtype.ext ((EuclideanSpace.equiv (Fin 3) ℝ).injective (funext fun j => ?_))
  fin_cases j
  · exact congrArg Complex.re h5
  · exact congrArg Complex.im h5
  · exact h4

omit [T2Space X] in
private theorem isOpenEmbedding_tubeMap (i : Fin D.num) : IsOpenEmbedding (D.tubeMap i) :=
  isOpenEmbedding_of_injective_of_euclidean_charts (exists_chart_open isOpen_tube)
    exists_chart_manifoldInterior (D.tubeMap i).continuous (D.injective_tubeMap i)

variable (hX : IsTopologicalManifoldWithBoundary 3 X) (hY : IsTopologicalManifoldWithBoundary 3 Y)
  {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop}
  {O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop}

/-- A matched end makes the sign of the band, with its reflection, the sign of the cores. -/
private theorem sign_tubeMap_of_end (hO : IsOrientation O) (hO' : IsOrientation O')
    {k : D.core ≃ₜ E.core} {e v : ℤˣ}
    (hk : HasOrientationSign ((E.coreInteriorMap hY).comp (interiorMap k))
      (pullbackOrientation (D.coreInteriorMap hX) O) O' e)
    {i : Fin D.num} {j : Fin E.num} {b : Bool} {R : C(tube, tube)} (hR : Injective R)
    (hR2 : ∀ p : tube, (R p : E3) 2 = (p : E3) 2)
    (hends : ∀ p : tube, (p : E3) 2 = height b → ∀ hp : D.tubePoint i p ∈ D.core,
      (k ⟨D.tubePoint i p, hp⟩ : Y) = E.tubePoint j (R p))
    (hv : HasOrientationSign ((E.tubeMap j).comp R) (pullbackOrientation (D.tubeMap i) O) O' v) :
    v = e := by
  classical
  have hsq : height b * height b = 1 := by cases b <;> simp [height]
  let side : Set E3 := {p | 0 < height b * p 2}
  let Vb : Set E3 := tube ∩ side
  have hVo : IsOpen Vb := isOpen_tube.inter (isOpen_lt continuous_const (by fun_prop))
  have hlin : ∀ c : ℝ, Convex ℝ {p : E3 | c < height b * p 2} ∧
      Convex ℝ {p : E3 | height b * p 2 < c} := fun c => by
    have hl : IsLinearMap ℝ fun p : E3 => height b * p 2 :=
      ⟨fun p q => by simp [mul_add], fun a p => by simp; ring⟩
    exact ⟨convex_halfSpace_gt hl c, convex_halfSpace_lt hl c⟩
  let ι : C(Vb, tube) := ⟨fun p => ⟨p.1, p.2.1⟩, by fun_prop⟩
  -- the coordinate point in the core
  let cp : Vb → tube := fun p =>
    ⟨(p : E3) + (height b * max 1 (height b * (p : E3) 2) - (p : E3) 2) •
      EuclideanSpace.single 2 1, by
      show ‖planePart _‖ < 1
      have : planePart ((EuclideanSpace.single 2 1 : E3)) = 0 := by
        refine Complex.ext ?_ ?_ <;> simp [planePart]
      rw [map_add, map_smul, this, smul_zero, add_zero]
      exact p.2.1⟩
  have hcp2 : ∀ p : Vb, ((cp p : tube) : E3) 2 = height b * max 1 (height b * (p : E3) 2) :=
    fun p => by simp [cp]
  have hcpge : ∀ p : Vb, 1 ≤ height b * (p : E3) 2 → cp p = ι p := fun p hp => by
    refine Subtype.ext ?_
    show (p : E3) + _ = (p : E3)
    rw [max_eq_right hp, ← mul_assoc, hsq, one_mul, sub_self, zero_smul, add_zero]
  have hcore : ∀ p : Vb, D.tubePoint i (cp p) ∈ D.core := fun p => by
    refine D.band_mem_core_iff.2 ?_
    show 1 ≤ |((cp p : tube) : E3) 2|
    rw [hcp2, abs_mul, abs_height, one_mul]
    exact (le_max_left _ _).trans (le_abs_self _)
  have hcoreint : ∀ p : Vb, 1 < height b * (p : E3) 2 →
      (⟨D.tubePoint i (cp p), hcore p⟩ : D.core) ∈ manifoldInterior 3 D.core := fun p hgt => by
    refine not_not.1 fun h => ?_
    rcases (D.mem_manifoldBoundary_core_iff hX).1 h with hb | ⟨q, hq, hqe⟩
    · exact hb (D.tubeMap i (cp p)).2
    · have hq' : |q.2.2| = 1 := hq
      have h' : q.2.2 = ((cp p : tube) : E3) 2 :=
        congrArg (fun r : Fin D.num × Disc × ℝ => r.2.2) (D.isOpenEmbedding.injective hqe)
      rw [h', hcp2, abs_mul, abs_height, one_mul, max_eq_right hgt.le,
        abs_of_pos (by linarith)] at hq'
      linarith
  -- the homeomorphism prolonged by the band
  let fY : Vb → Y := fun p => if height b * (p : E3) 2 ≤ 1 then E.tubePoint j (R (ι p))
    else (k ⟨D.tubePoint i (cp p), hcore p⟩ : Y)
  have heq : ∀ p : Vb, 1 ≤ height b * (p : E3) 2 →
      fY p = (k ⟨D.tubePoint i (cp p), hcore p⟩ : Y) := fun p hp => by
    by_cases hle : height b * (p : E3) 2 ≤ 1
    · have h1 : height b * (p : E3) 2 = 1 := le_antisymm hle hp
      have h2 : ((cp p : tube) : E3) 2 = height b := by rw [hcp2, h1, max_self, mul_one]
      simp only [fY, if_pos hle]
      rw [hends (cp p) h2 (hcore p), hcpge p hp]
    · simp only [fY, if_neg hle]
  have hint : ∀ p : Vb, fY p ∈ manifoldInterior 3 Y := fun p => by
    rcases le_or_gt (height b * (p : E3) 2) 1 with hle | hgt
    · simp only [fY, if_pos hle]
      exact (E.tubeMap j (R (ι p))).2
    · rw [heq p hgt.le]
      have hi := hcoreint p hgt
      exact (E.coreInteriorMap hY (interiorMap k ⟨_, hi⟩)).2
  have hcont : Continuous fY := by
    refine continuous_if_le (by fun_prop) continuous_const
      ((E.isOpenEmbedding.continuous.comp ?_).continuousOn)
      ((continuous_subtype_val.comp (k.continuous.comp
        ((D.isOpenEmbedding.continuous.comp ?_).subtype_mk _))).continuousOn) fun p hp => ?_
    · exact continuous_const.prodMk (((planePart.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp (R.continuous.comp ι.continuous))).subtype_mk _).prodMk
          (by fun_prop))
    · exact continuous_const.prodMk (((planePart.continuous_of_finiteDimensional.comp
        (by simp only [cp]; fun_prop)).subtype_mk _).prodMk (by simp only [cp]; fun_prop))
    · have h := heq p hp.ge
      simp only [fY, if_pos hp.le] at h
      exact h
  have hlt : ∀ p : Vb, height b * (p : E3) 2 < 1 → fY p ∉ E.core := fun p hp hc => by
    simp only [fY, if_pos hp.le] at hc
    have h1 : 1 ≤ |((R (ι p) : tube) : E3) 2| := E.band_mem_core_iff.1 hc
    rw [hR2, show |((ι p : tube) : E3) 2| = height b * (p : E3) 2 by
      rw [← abs_of_pos (show 0 < height b * (p : E3) 2 from p.2.2), abs_mul, abs_height, one_mul]
      rfl] at h1
    linarith
  have hinj : Injective fY := fun p q h => by
    rcases lt_or_ge (height b * (p : E3) 2) 1 with hp | hp <;>
      rcases lt_or_ge (height b * (q : E3) 2) 1 with hq | hq
    · simp only [fY, if_pos hp.le, if_pos hq.le] at h
      exact Subtype.ext (congrArg (fun r : tube => (r : E3))
        (hR (E.injective_tubeMap j (Subtype.ext h))))
    · exact absurd (by rw [h, heq q hq]; exact (k _).2) (hlt p hp)
    · exact absurd (by rw [← h, heq p hp]; exact (k _).2) (hlt q hq)
    · rw [heq p hp, heq q hq] at h
      have h' : cp p = cp q := D.injective_tubeMap i
        (Subtype.ext (congrArg Subtype.val (k.injective (Subtype.ext h)) :))
      rw [hcpge p hp, hcpge q hq] at h'
      exact Subtype.ext (congrArg (fun r : tube => (r : E3)) h')
  let f : C(Vb, manifoldInterior 3 Y) := ⟨fun p => ⟨fY p, hint p⟩, hcont.subtype_mk _⟩
  let bV : C(Vb, manifoldInterior 3 X) := (D.tubeMap i).comp ι
  have hι : IsOpenEmbedding ι := isOpenEmbedding_of_injective_of_euclidean_charts
    (exists_chart_open hVo) (exists_chart_open isOpen_tube) ι.continuous
    fun p q h => Subtype.ext (congrArg (fun r : tube => (r : E3)) h)
  have hbV : IsOpenEmbedding bV := (D.isOpenEmbedding_tubeMap i).comp hι
  have hOV := hO.pullback hbV.isLocalHomeomorph
  have hz0 : (height b • EuclideanSpace.single 2 (2⁻¹ : ℝ) : E3) ∈ Vb := by
    refine ⟨?_, ?_⟩
    · show ‖planePart _‖ < 1
      have : planePart ((EuclideanSpace.single 2 (2⁻¹ : ℝ) : E3)) = 0 := by
        refine Complex.ext ?_ ?_ <;> simp [planePart]
      rw [map_smul, this, smul_zero, norm_zero]
      exact one_pos
    · show 0 < height b * _
      simp [← mul_assoc, hsq]
  have hVc : Convex ℝ Vb := convex_tube.inter (hlin 0).1
  have : PreconnectedSpace Vb := isPreconnected_iff_preconnectedSpace.1 hVc.isPreconnected
  have : Nonempty Vb := ⟨⟨_, hz0⟩⟩
  obtain ⟨u, hu⟩ := exists_hasOrientationSign hOV hO' three_ne_zero (f := f)
    (isOpenEmbedding_of_injective_of_euclidean_charts (exists_chart_open hVo)
      exists_chart_manifoldInterior f.continuous fun p q h => hinj (congrArg Subtype.val h))
  -- below the end it is the band
  have hιO : MapsOrientation ι (pullbackOrientation bV O) (pullbackOrientation (D.tubeMap i) O) :=
    mapsOrientation_pullbackOrientation_of_comp_eq hι.injective hι.isOpenMap fun _ => rfl
  have hg := (hasOrientationSign_one_iff.2 hιO).comp hv
  rw [mul_one] at hg
  have huv : u = v := by
    refine hu.eq_of_eqOn hOV hO' three_ne_zero hg
      (W := {p : Vb | height b * (p : E3) 2 < 1}) (isOpen_lt (by fun_prop) continuous_const)
      ⟨⟨_, hz0⟩, by show height b * _ < 1; simp [← mul_assoc, hsq]; norm_num⟩
      fun p hp => Subtype.ext ?_
    show fY p = E.tubePoint j (R (ι p))
    simp only [fY, if_pos (show height b * (p : E3) 2 ≤ 1 from le_of_lt hp)]
  -- beyond the end it is the homeomorphism
  let Wp : Set E3 := tube ∩ {p | 1 < height b * p 2}
  have hWo : IsOpen Wp := isOpen_tube.inter (isOpen_lt continuous_const (by fun_prop))
  let ιW : C(Wp, Vb) := ⟨fun p => ⟨p.1, p.2.1,
    show 0 < height b * (p : E3) 2 from lt_trans one_pos (show 1 < _ from p.2.2)⟩, by fun_prop⟩
  have hιW : IsOpenEmbedding ιW := isOpenEmbedding_of_injective_of_euclidean_charts
    (exists_chart_open hWo) (exists_chart_open hVo) ιW.continuous
    fun p q h => Subtype.ext (congrArg (fun r : Vb => (r : E3)) h)
  let bW : C(Wp, manifoldInterior 3 X) := bV.comp ιW
  have hbW : IsOpenEmbedding bW := hbV.comp hιW
  have hcW : ∀ p : Wp, (⟨D.tubePoint i (cp (ιW p)), hcore _⟩ : D.core) ∈
      manifoldInterior 3 D.core := fun p => hcoreint (ιW p) p.2.2
  let c : C(Wp, manifoldInterior 3 D.core) := ⟨fun p => ⟨_, hcW p⟩,
    (((D.isOpenEmbedding.continuous.comp (continuous_const.prodMk
      (((planePart.continuous_of_finiteDimensional.comp
        (by simp only [cp]; fun_prop)).subtype_mk _).prodMk
          (by simp only [cp]; fun_prop)))).subtype_mk _).subtype_mk _)⟩
  have hc : (D.coreInteriorMap hX).comp c = bW := ContinuousMap.ext fun p => Subtype.ext
    (congrArg (D.tubePoint i) (hcpge (ιW p) (le_of_lt p.2.2)))
  have hbWO : MapsOrientation bW (pullbackOrientation bW O) O :=
    mapsOrientation_pullbackOrientation_self hO hbW.injective
  have hcO := mapsOrientation_pullback (g := c) (D.coreInteriorMap_injective hX) (hc ▸ hbWO)
  have h1 := (hasOrientationSign_one_iff.2 hcO).comp hk
  rw [mul_one] at h1
  have h2 := (hasOrientationSign_one_iff.2 (mapsOrientation_pullbackOrientation_of_comp_eq
    (O := O) (p := bW) (p' := bV) hιW.injective hιW.isOpenMap fun _ => rfl)).comp hu
  rw [mul_one] at h2
  rw [show ((E.coreInteriorMap hY).comp (interiorMap k)).comp c = f.comp ιW from
    ContinuousMap.ext fun p => Subtype.ext (heq (ιW p) (le_of_lt p.2.2)).symm] at h1
  have : Nonempty Wp := by
    refine ⟨⟨height b • EuclideanSpace.single 2 (2 : ℝ), ?_, ?_⟩⟩
    · show ‖planePart _‖ < 1
      have : planePart ((EuclideanSpace.single 2 (2 : ℝ) : E3)) = 0 := by
        refine Complex.ext ?_ ?_ <;> simp [planePart]
      rw [map_smul, this, smul_zero, norm_zero]
      exact one_pos
    · show 1 < height b * _
      simp [← mul_assoc, hsq]
  rw [hc] at h1
  rw [← huv, h2.eq (hO.pullback hbW.isLocalHomeomorph) hO' three_ne_zero h1]

/-- **The reflections at the two ends agree.** -/
theorem reflection_eq (hO : IsOrientation O) (hO' : IsOrientation O') {k : D.core ≃ₜ E.core}
    {e : ℤˣ} (hk : HasOrientationSign ((E.coreInteriorMap hY).comp (interiorMap k))
      (pullbackOrientation (D.coreInteriorMap hX) O) O' e)
    {i : Fin D.num} {j : Fin E.num} {r : Bool → ℂ → ℂ} (hr : ∀ b, r b = id ∨ r b = conj)
    (hends : ∀ b (z : Disc) (hp : D.band (i, z, height b) ∈ D.core) (hz : r b z ∈ closedBall 0 1),
      (k ⟨D.band (i, z, height b), hp⟩ : Y) = E.band (j, ⟨r b z, hz⟩, height b)) :
    r true = r false := by
  have hflip : ∀ p : E3, p ∈ tube → flipSecond p ∈ tube := fun p hp => by
    show ‖planePart (flipSecond p)‖ < 1
    rwa [planePart_flipSecond, Complex.norm_conj]
  let refl : C(tube, tube) := ⟨fun p => ⟨flipSecond p, hflip _ p.2⟩,
    ((flipSecond.continuous_of_finiteDimensional).comp continuous_subtype_val).subtype_mk _⟩
  have hreflinj : Injective refl := fun p q h => by
    have h' := congrArg (fun t : tube => flipSecond t) h
    refine Subtype.ext ((EuclideanSpace.equiv (Fin 3) ℝ).injective (funext fun l => ?_))
    have hl := congrArg (fun t : E3 => t l) h'
    simp only [refl, ContinuousMap.coe_mk, flipSecond_apply] at hl
    fin_cases l <;> simp at hl ⊢ <;> linarith
  have hO₀ := hO.pullback (D.isOpenEmbedding_tubeMap i).isLocalHomeomorph
  have hrefl : HasOrientationSign refl (pullbackOrientation (D.tubeMap i) O)
      (pullbackOrientation (D.tubeMap i) O) (-1) :=
    hasOrientationSign_neg_of_det_neg three_ne_zero isOpen_tube convex_tube hO₀
      (by rw [det_flipSecond]; norm_num) fun _ => rfl
  have : PreconnectedSpace tube :=
    isPreconnected_iff_preconnectedSpace.1 convex_tube.isPreconnected
  have : Nonempty tube := ⟨⟨0, by show ‖planePart 0‖ < 1; simp⟩⟩
  obtain ⟨v, hv⟩ := exists_hasOrientationSign hO₀ hO' three_ne_zero
    (E.isOpenEmbedding_tubeMap j)
  have hv' := hrefl.comp hv
  let R : Bool → C(tube, tube) := fun b =>
    open Classical in if r b = id then ContinuousMap.id tube else refl
  have hcase : ∀ b, (r b = id → v = e) ∧ (r b = conj → v * -1 = e) := fun b => by
    have hne : (conj : ℂ → ℂ) ≠ id := fun h => by
      have := congrFun h Complex.I
      norm_num [Complex.ext_iff] at this
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · refine D.sign_tubeMap_of_end E hX hY hO hO' hk (R := ContinuousMap.id tube) (b := b)
        injective_id (fun _ => rfl) (fun p hp h => ?_) hv
      have h' := hends b ⟨planePart p, mem_closedBall_zero_iff.2 (le_of_lt p.2)⟩
        (by rw [← hp]; exact h) (by rw [hb]; exact mem_closedBall_zero_iff.2 (le_of_lt p.2))
      simp only [hb, id] at h'
      simpa [tubePoint, hp] using h'
    · refine D.sign_tubeMap_of_end E hX hY hO hO' hk (R := refl) (b := b) hreflinj
        (fun p => by simp [refl, flipSecond_apply]) (fun p hp h => ?_) hv'
      have h' := hends b ⟨planePart p, mem_closedBall_zero_iff.2 (le_of_lt p.2)⟩
        (by rw [← hp]; exact h)
        (by rw [hb, mem_closedBall_zero_iff, Complex.norm_conj]; exact le_of_lt p.2)
      simp only [hb] at h'
      simpa [tubePoint, hp, refl, planePart_flipSecond, flipSecond_apply] using h'
  have hcon : ∀ {a b}, r a = id → r b = conj → False := fun {a b} ha hb => by
    have h1 := (hcase a).1 ha
    have h2 := (hcase b).2 hb
    rw [h1, mul_neg_one] at h2
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp at h2
  rcases hr true with h1 | h1 <;> rcases hr false with h2 | h2 <;>
    first | exact h1.trans h2.symm | exact (hcon h1 h2).elim | exact (hcon h2 h1).elim

end DiscSystem

end LowDimensionalTopology

end
