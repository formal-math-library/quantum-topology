import Canon.Other.Proofs.Knot.Genus
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SpaceDiffeo
import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Seifert surfaces and ambient isotopy

An orientation-preserving diffeomorphism defined near a Seifert surface carries it to one of the
image link, oriented by the pulled back normal and of the same genus, so isotopic links have the
same Seifert genus.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Matrix
open Set

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The cross product of two vectors of space. -/
private abbrev cross (x y : Space) : Space := WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp y)

private lemma inner_cross_eq_det (x y z : Space) :
    ⟪x, cross y z⟫ = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z] := by
  rw [cross, Module.Basis.det_apply, Matrix.det_fin_three, cross_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_three, Module.Basis.toMatrix_apply]
  ring

/-- A linear map changes triple products by its determinant. -/
private lemma inner_cross_map (B : Space →L[ℝ] Space) (x y z : Space) :
    ⟪B x, cross (B y) (B z)⟫ = B.det * ⟪x, cross y z⟫ := by
  rw [inner_cross_eq_det, inner_cross_eq_det, ContinuousLinearMap.det,
    ← Module.Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The inner product of two cross products. -/
private lemma inner_cross_cross (a b c d : Space) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three, cross_apply]
  ring

private lemma inner_left_cross (a b : Space) : ⟪a, cross a b⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three, cross_apply]
  ring

/-- A form that kills the normal plane of `N` is a multiple of the product with `N`. -/
private lemma apply_eq_of_normal {N : Space} (hN : ‖N‖ = 1) {φ : Space →L[ℝ] ℝ}
    (h : ∀ v, ⟪N, v⟫ = 0 → φ v = 0) (v : Space) : φ v = φ N * ⟪N, v⟫ := by
  have := h (v - ⟪N, v⟫ • N) (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN]; ring)
  rw [map_sub, map_smul, smul_eq_mul] at this
  linarith

private lemma plane_identity (a b c p q r x y z : ℝ) (hN : a * a + b * b + c * c = 1)
    (hv : a * p + b * q + c * r = 0) (hz : a * x + b * y + c * z = 0) :
    (p * p + q * q + r * r) * x = (x * p + y * q + z * r) * p +
      (x * (b * r - c * q) + y * (c * p - a * r) + z * (a * q - b * p)) * (b * r - c * q) ∧
    (p * p + q * q + r * r) * y = (x * p + y * q + z * r) * q +
      (x * (b * r - c * q) + y * (c * p - a * r) + z * (a * q - b * p)) * (c * p - a * r) ∧
    (p * p + q * q + r * r) * z = (x * p + y * q + z * r) * r +
      (x * (b * r - c * q) + y * (c * p - a * r) + z * (a * q - b * p)) * (a * q - b * p) := by
  refine ⟨?_, ?_, ?_⟩ <;> grobner

/-- A form on the plane orthogonal to `N` that kills `v` and is positive on `N × v` is positive on
every vector of the plane with positive product with `N × v`. -/
private lemma apply_pos_of_inner_cross_pos {N v z : Space} (hN : ‖N‖ = 1) (hv : ⟪N, v⟫ = 0)
    (hz : ⟪N, z⟫ = 0) {φ : Space →L[ℝ] ℝ} (hφv : φ v = 0) (hφ : 0 < φ (cross N v))
    (hzv : 0 < ⟪z, cross N v⟫) : 0 < φ z := by
  have hv0 : v ≠ 0 := fun h => by simp [h, cross] at hφ
  have hpos : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv0
  have hNN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have key : ⟪v, v⟫ • z = ⟪z, v⟫ • v + ⟪z, cross N v⟫ • (cross N v) := by
    have hc : ∀ a b : Space, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
      simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [hc] at hNN hv hz
    ext j
    fin_cases j <;> simp [-inner_self_eq_norm_sq_to_K, hc, cross, cross_apply]
    · exact (plane_identity _ _ _ _ _ _ _ _ _ hNN hv hz).1
    · exact (plane_identity _ _ _ _ _ _ _ _ _ hNN hv hz).2.1
    · exact (plane_identity _ _ _ _ _ _ _ _ _ hNN hv hz).2.2
  have := congrArg φ key
  rw [map_smul, map_add, map_smul, map_smul, hφv, smul_zero, zero_add, smul_eq_mul, smul_eq_mul]
    at this
  exact pos_of_mul_pos_right (this ▸ mul_pos hzv hφ) hpos.le

namespace SeifertSurface

variable {L L' : Link} (F : SeifertSurface L) (e : Fin L.numComponents ≃ Fin L'.numComponents)
  (φ : SpaceDiffeo) (h : Fin L.numComponents → CircleReparam)

/-- The normal of the surface pulled back by the inverse of a diffeomorphism. -/
def pulledNormal (y : Space) : Space :=
  ContinuousLinearMap.adjoint (fderiv ℝ φ.toPartialHomeo.symm y)
    (F.normal (φ.toPartialHomeo.symm y))

/-- The defining property of the pulled back normal. -/
lemma inner_pulledNormal (y v : Space) :
    ⟪F.pulledNormal φ y, v⟫ =
      ⟪F.normal (φ.toPartialHomeo.symm y), fderiv ℝ φ.toPartialHomeo.symm y v⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The unit vector along the pulled back normal. -/
def mapNormal (y : Space) : Space := ‖F.pulledNormal φ y‖⁻¹ • F.pulledNormal φ y

private lemma exists_preimage {y : Space}
    (hy : y ∈ φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source)) :
    φ.toPartialHomeo.symm y ∈ F.carrier ∧ y ∈ φ.toPartialHomeo.target := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [φ.toPartialHomeo.left_inv hx.2]
  exact ⟨hx.1, φ.toPartialHomeo.map_source hx.2⟩

/-- The pulled back normal does not vanish on the image of the surface. -/
lemma pulledNormal_ne_zero {y : Space}
    (hy : y ∈ φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source)) :
    F.pulledNormal φ y ≠ 0 := fun h0 => by
  obtain ⟨x, hx, rfl⟩ := hy
  have := F.inner_pulledNormal φ (φ.toPartialHomeo x)
    (fderiv ℝ φ.toPartialHomeo x (F.normal x))
  rw [h0, inner_zero_left, ← ContinuousLinearMap.comp_apply, φ.fderiv_symm_comp hx.2,
    φ.toPartialHomeo.left_inv hx.2, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    F.norm_normal x hx.1] at this
  norm_num at this

/-- The pulled back normal has length one after scaling. -/
lemma norm_mapNormal {y : Space}
    (hy : y ∈ φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source)) :
    ‖F.mapNormal φ y‖ = 1 :=
  norm_smul_inv_norm (F.pulledNormal_ne_zero φ hy)

/-- The unit pulled back normal is continuous on the image of the surface. -/
lemma continuousOn_mapNormal :
    ContinuousOn (F.mapNormal φ) (φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source)) := by
  have hw : ContinuousOn (F.pulledNormal φ)
      (φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source)) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).continuous.comp_continuousOn
      ((φ.smooth_symm.continuousOn_fderiv_of_isOpen φ.toPartialHomeo.open_target (by simp)).mono
        fun y hy => (F.exists_preimage φ hy).2)).clm_apply
      (F.continuousOn_normal.comp
        (φ.smooth_symm.continuousOn.mono fun y hy => (F.exists_preimage φ hy).2)
        fun y hy => (F.exists_preimage φ hy).1)
  exact (hw.norm.inv₀ fun y hy => norm_ne_zero_iff.2 (F.pulledNormal_ne_zero φ hy)).smul hw

/-- A chart of the surface off the link gives one of its image, with the pulled back normal. -/
lemma exists_chart_map {x : Space} (hx : x ∈ F.carrier) (hxs : x ∈ φ.toPartialHomeo.source)
    (hxi : x ∉ L.image) :
    ∃ U : Set Space, IsOpen U ∧ φ.toPartialHomeo x ∈ U ∧ ∃ f : Space → ℝ, ContDiffOn ℝ ∞ f U ∧
      φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source) ∩ U = {y ∈ U | f y = 0} ∧
      0 < fderiv ℝ f (φ.toPartialHomeo x) (F.mapNormal φ (φ.toPartialHomeo x)) ∧
      ∀ v, ⟪F.mapNormal φ (φ.toPartialHomeo x), v⟫ = 0 →
        fderiv ℝ f (φ.toPartialHomeo x) v = 0 := by
  obtain ⟨U, hU, hxU, f, hf, heq, hN, hk⟩ := F.exists_chart x hx hxi
  have hxt := φ.toPartialHomeo.map_source hxs
  refine ⟨φ.toPartialHomeo.target ∩ φ.toPartialHomeo.symm ⁻¹' U,
    φ.toPartialHomeo.isOpen_inter_preimage_symm hU,
    ⟨hxt, by simpa [φ.toPartialHomeo.left_inv hxs] using hxU⟩, f ∘ φ.toPartialHomeo.symm,
    hf.comp (φ.smooth_symm.mono fun y hy => hy.1) fun y hy => hy.2, ?_, ?_⟩
  · ext y
    have := Set.ext_iff.1 heq (φ.toPartialHomeo.symm y)
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨hyU, (this.1 ⟨(F.exists_preimage φ hy).1, hyU.2⟩).2⟩
    · intro hy
      exact ⟨⟨_, ⟨(this.2 ⟨hy.1.2, hy.2⟩).1, φ.toPartialHomeo.map_target hy.1.1⟩,
        φ.toPartialHomeo.right_inv hy.1.1⟩, hy.1⟩
  · have hd : ∀ v, fderiv ℝ (f ∘ φ.toPartialHomeo.symm) (φ.toPartialHomeo x) v =
        fderiv ℝ f x (F.normal x) * ⟪F.pulledNormal φ (φ.toPartialHomeo x), v⟫ := fun v => by
      rw [fderiv_comp _ (((φ.toPartialHomeo.left_inv hxs).symm ▸
          hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
        ((φ.smooth_symm.contDiffAt (φ.toPartialHomeo.open_target.mem_nhds hxt)).differentiableAt
          (by simp)),
        ContinuousLinearMap.comp_apply, F.inner_pulledNormal,
        φ.toPartialHomeo.left_inv hxs, apply_eq_of_normal (F.norm_normal x hx) hk]
    have hw := F.pulledNormal_ne_zero φ ⟨x, ⟨hx, hxs⟩, rfl⟩
    refine ⟨?_, fun v hv => ?_⟩
    · rw [hd, mapNormal, real_inner_smul_right]
      exact mul_pos hN (mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) (real_inner_self_pos.2 hw))
    · rw [mapNormal, real_inner_smul_left] at hv
      rw [hd, (mul_eq_zero.1 hv).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hw)), mul_zero]

/-- A chart of the surface at a point of the link gives one of its image, lying to the left of
every vector that is a positive multiple of the image of the velocity. -/
lemma exists_boundary_chart_map (i : Fin L.numComponents) (t : ℝ)
    (hts : L.curve i t ∈ φ.toPartialHomeo.source) {a : ℝ} {v' : Space} (ha : 0 < a)
    (hv' : HasDerivAt (fun u => φ.toPartialHomeo (L.curve i u)) (a • v') t) :
    ∃ U : Set Space, IsOpen U ∧ φ.toPartialHomeo (L.curve i t) ∈ U ∧ ∃ f k : Space → ℝ,
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ k U ∧
      φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source) ∩ U =
        {y ∈ U | f y = 0 ∧ 0 ≤ k y} ∧
      k (φ.toPartialHomeo (L.curve i t)) = 0 ∧
      0 < fderiv ℝ f (φ.toPartialHomeo (L.curve i t))
        (F.mapNormal φ (φ.toPartialHomeo (L.curve i t))) ∧
      (∀ v, ⟪F.mapNormal φ (φ.toPartialHomeo (L.curve i t)), v⟫ = 0 →
        fderiv ℝ f (φ.toPartialHomeo (L.curve i t)) v = 0) ∧
      0 < fderiv ℝ k (φ.toPartialHomeo (L.curve i t))
        (cross (F.mapNormal φ (φ.toPartialHomeo (L.curve i t))) v') := by
  obtain ⟨U, hU, hxU, f, k, hf, hk', heq, hk0, hN, hk, hleft⟩ := F.exists_boundary_chart i t
  set p := L.curve i t with hp
  set q := φ.toPartialHomeo p with hq
  have hpq : φ.toPartialHomeo.symm q = p := by
    rw [hq, φ.toPartialHomeo.left_inv hts]
  have hqt : q ∈ φ.toPartialHomeo.target :=
    φ.toPartialHomeo.map_source hts
  have hqc : q ∈ φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source) :=
    ⟨p, ⟨F.image_subset (mem_iUnion.2 ⟨i, t, rfl⟩), hts⟩, rfl⟩
  refine ⟨φ.toPartialHomeo.target ∩ φ.toPartialHomeo.symm ⁻¹' U,
    φ.toPartialHomeo.isOpen_inter_preimage_symm hU,
    ⟨hqt, show φ.toPartialHomeo.symm q ∈ U from hpq.symm ▸ hxU⟩, f ∘ φ.toPartialHomeo.symm, k ∘ φ.toPartialHomeo.symm,
    hf.comp (φ.smooth_symm.mono fun y hy => hy.1) fun y hy => hy.2,
    hk'.comp (φ.smooth_symm.mono fun y hy => hy.1) fun y hy => hy.2, ?_,
    show k (φ.toPartialHomeo.symm q) = 0 from hpq.symm ▸ hk0, ?_⟩
  · ext y
    have := Set.ext_iff.1 heq (φ.toPartialHomeo.symm y)
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨hyU, (this.1 ⟨(F.exists_preimage φ hy).1, hyU.2⟩).2⟩
    · intro hy
      exact ⟨⟨_, ⟨(this.2 ⟨hy.1.2, hy.2⟩).1, φ.toPartialHomeo.map_target hy.1.1⟩,
        φ.toPartialHomeo.right_inv hy.1.1⟩, hy.1⟩
  set B := fderiv ℝ (φ.toPartialHomeo.symm) q with hB
  set N := F.normal p with hNdef
  set v := deriv (L.curve i) t with hv
  set w := F.pulledNormal φ q with hwdef
  have hcomp : ∀ {g : Space → ℝ}, ContDiffOn ℝ ∞ g U → ∀ u,
      fderiv ℝ (g ∘ φ.toPartialHomeo.symm) q u = fderiv ℝ g p (B u) := fun {g} hg u => by
    rw [fderiv_comp _ ((hpq.symm ▸ hg.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      ((φ.smooth_symm.contDiffAt (φ.toPartialHomeo.open_target.mem_nhds hqt)).differentiableAt
        (by simp)), ContinuousLinearMap.comp_apply, hpq]
  have hN1 : ‖N‖ = 1 := F.norm_normal p (F.image_subset (mem_iUnion.2 ⟨i, t, rfl⟩))
  have hd : ∀ u, fderiv ℝ (f ∘ φ.toPartialHomeo.symm) q u = fderiv ℝ f p N * ⟪w, u⟫ := fun u => by
    rw [hcomp hf, apply_eq_of_normal hN1 hk, hwdef, F.inner_pulledNormal, hpq]
  have hw := F.pulledNormal_ne_zero φ hqc
  refine ⟨?_, fun u hu => ?_, ?_⟩
  · rw [hd, mapNormal, real_inner_smul_right]
    exact mul_pos hN (mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) (real_inner_self_pos.2 hw))
  · rw [mapNormal, real_inner_smul_left] at hu
    rw [hd, (mul_eq_zero.1 hu).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hw)), mul_zero]
  have hcurve : ∀ᶠ u in nhds t, L.curve i u ∈ U :=
    (L.smooth i).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  have hmem : ∀ᶠ u in nhds t, f (L.curve i u) = 0 ∧ 0 ≤ k (L.curve i u) :=
    hcurve.mono fun u hu =>
      ((Set.ext_iff.1 heq _).1 ⟨F.image_subset (mem_iUnion.2 ⟨i, u, rfl⟩), hu⟩).2
  have hder : ∀ {g : Space → ℝ}, ContDiffOn ℝ ∞ g U →
      HasDerivAt (fun u => g (L.curve i u)) (fderiv ℝ g p v) t := fun {g} hg =>
    ((hg.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((L.smooth i).differentiable (by simp) t).hasDerivAt
  have hkv : fderiv ℝ k p v = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (hmem.mono fun u hu => by rw [hk0]; exact hu.2) (hder hk')
  have hfv : fderiv ℝ f p v = 0 :=
    ((hder hf).congr_of_eventuallyEq (hmem.mono fun u hu => hu.1.symm)).unique
      (hasDerivAt_const t (0 : ℝ))
  have hNv : ⟪N, v⟫ = 0 := by
    rw [apply_eq_of_normal hN1 hk] at hfv
    exact (mul_eq_zero.1 hfv).resolve_left hN.ne'
  have hvv : v = a • B v' := by
    have h1 := ((φ.smooth_symm.contDiffAt
      (φ.toPartialHomeo.open_target.mem_nhds hqt)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t hv'
    have h2 : HasDerivAt (L.curve i) (fderiv ℝ φ.toPartialHomeo.symm q (a • v')) t := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(L.smooth i).continuous.continuousAt.preimage_mem_nhds
        (φ.toPartialHomeo.open_source.mem_nhds hts)] with u hu
      exact (φ.toPartialHomeo.left_inv hu).symm
    rw [hv, h2.deriv, map_smul]
  have hv0 : v' ≠ 0 := fun h0 => by
    rw [h0, map_zero, smul_zero] at hvv
    exact L.deriv_ne_zero i t hvv
  have hwv : ⟪w, v'⟫ = 0 := by
    rw [hvv, real_inner_smul_right] at hNv
    rw [hwdef, F.inner_pulledNormal, hpq]
    exact (mul_eq_zero.1 hNv).resolve_left ha.ne'
  rw [mapNormal, hcomp hk']
  set N' := ‖w‖⁻¹ • w with hN'
  set z := B (cross N' v') with hz
  have hzN : ⟪N, z⟫ = 0 := by
    rw [hz, hNdef, ← hpq, hB, ← F.inner_pulledNormal, ← hwdef]
    have := inner_left_cross N' v'
    rw [hN', real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hw))
  refine apply_pos_of_inner_cross_pos hN1 hNv hzN hkv hleft ?_
  set n := fderiv ℝ (φ.toPartialHomeo) p N with hn
  have hBn : B n = N := by
    rw [hn, hB, hq, ← ContinuousLinearMap.comp_apply,
      φ.fderiv_symm_comp hts, ContinuousLinearMap.id_apply]
  have e1 : cross N v = a • (cross (B n) (B v')) := by
    rw [hBn, hvv, cross, cross, WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]
  have e2 : ⟪cross N' v', cross n v'⟫ = ‖w‖⁻¹ * ⟪v', v'⟫ := by
    rw [inner_cross_cross, hN', real_inner_smul_left, real_inner_smul_left, hwv, mul_zero,
      zero_mul, sub_zero, hwdef, F.inner_pulledNormal, hpq, ← hB, hBn,
      real_inner_self_eq_norm_sq, hN1, one_pow, mul_one]
  rw [e1, real_inner_smul_right, hz, inner_cross_map, e2]
  exact mul_pos ha (mul_pos (φ.det_fderiv_symm_pos hqt)
    (mul_pos (inv_pos.2 (norm_pos_iff.2 hw))
      (real_inner_self_pos.2 hv0)))

variable (hF : F.carrier ⊆ φ.toPartialHomeo.source)
include hF

private lemma image_carrier :
    φ.toPartialHomeo '' F.carrier =
      φ.toPartialHomeo '' (F.carrier ∩ φ.toPartialHomeo.source) := by
  rw [inter_eq_left.2 hF]

private lemma curve_mem_source (i : Fin L.numComponents) (t : ℝ) :
    L.curve i t ∈ φ.toPartialHomeo.source :=
  hF (F.image_subset (mem_iUnion.2 ⟨i, t, rfl⟩))

/-- The image of a Seifert surface under an orientation-preserving diffeomorphism that is defined
near it and carries its link to `L'`. -/
def mapDiffeo (hc : ∀ i t, φ.toPartialHomeo (L.curve i t) = L'.curve (e i) ((h i).toFun t)) :
    SeifertSurface L' where
  carrier := φ.toPartialHomeo '' F.carrier
  normal := F.mapNormal φ
  numComponents_pos := Fin.pos (e ⟨0, F.numComponents_pos⟩)
  isCompact := F.isCompact.image_of_continuousOn (φ.smooth.continuousOn.mono hF)
  isConnected := F.isConnected.image _ (φ.smooth.continuousOn.mono hF)
  image_subset p hp := by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨t, rfl⟩ := (h i).surjective s
    exact ⟨L.curve i t, F.image_subset (mem_iUnion.2 ⟨i, t, rfl⟩), hc i t⟩
  continuousOn_normal := F.image_carrier φ hF ▸ F.continuousOn_mapNormal φ
  norm_normal y hy := F.norm_mapNormal φ (F.image_carrier φ hF ▸ hy)
  exists_chart := by
    rintro _ ⟨x, hx, rfl⟩ hxi
    rw [F.image_carrier φ hF]
    refine F.exists_chart_map φ hx (hF hx) fun hx' => hxi ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨e i, (h i).toFun t, (hc i t).symm⟩
  exists_boundary_chart j s := by
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨t, rfl⟩ := (h i).surjective s
    rw [F.image_carrier φ hF, ← hc i t]
    refine F.exists_boundary_chart_map φ i t (F.curve_mem_source φ hF i t) ((h i).deriv_pos t) ?_
    simpa [Function.comp_def, hc] using
      ((L'.smooth (e i)).differentiable (by simp) ((h i).toFun t)).hasDerivAt.scomp t
        ((h i).differentiable t).hasDerivAt

/-- The image of a surface has the same genus. -/
lemma hasGenus_mapDiffeo {g : ℕ} (hg : F.HasGenus g)
    (hc : ∀ i t, φ.toPartialHomeo (L.curve i t) = L'.curve (e i) ((h i).toFun t)) :
    (F.mapDiffeo e φ h hF hc).HasGenus g := by
  intro y
  have hy : ∀ y : (F.mapDiffeo e φ h hF hc).carrier,
      φ.toPartialHomeo.symm (y : Space) ∈ F.carrier ∧ (y : Space) ∈ φ.toPartialHomeo.target :=
    fun y => F.exists_preimage φ (F.image_carrier φ hF ▸ y.2)
  let Φ : (F.mapDiffeo e φ h hF hc).carrier ≃ₜ F.carrier :=
    { toFun := fun y => ⟨φ.toPartialHomeo.symm y, (hy y).1⟩
      invFun := fun x => ⟨φ.toPartialHomeo x, x, x.2, rfl⟩
      left_inv := fun y => Subtype.ext (φ.toPartialHomeo.right_inv (hy y).2)
      right_inv := fun x => Subtype.ext (φ.toPartialHomeo.left_inv (hF x.2))
      continuous_toFun := (φ.smooth_symm.continuousOn.comp_continuous continuous_subtype_val
        fun y => (hy y).2).subtype_mk _
      continuous_invFun := (φ.smooth.continuousOn.comp_continuous continuous_subtype_val
        fun x => hF x.2).subtype_mk _ }
  obtain ⟨e₁⟩ := Φ.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv y
  obtain ⟨e₂⟩ := hg (Φ y)
  have hn : L'.numComponents = L.numComponents := (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  rw [hn]
  exact ⟨(MulEquiv.toAdditive e₁.abelianizationCongr).trans e₂⟩

end SeifertSurface

namespace SeifertSurface

variable {L L' : Link} (F : SeifertSurface L) (e : Fin L.numComponents ≃ Fin L'.numComponents)
  (ψ : AmbientIsotopy) (h : Fin L.numComponents → CircleReparam)

/-- The image of a Seifert surface under an ambient isotopy that carries its link to `L'`. -/
def map (hc : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((h i).toFun t)) :
    SeifertSurface L' :=
  F.mapDiffeo e (.ofIsotopy ψ) h (subset_univ _) hc

/-- The derivative of the inverse of the isotopy carries the normal of the image of a surface to
the positive side of the surface. -/
lemma inner_normal_fderiv_invFun_map_pos
    (hc : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((h i).toFun t)) {x : Space}
    (hx : x ∈ F.carrier) :
    0 < ⟪F.normal x,
      fderiv ℝ (ψ.invFun 1) (ψ.toFun 1 x) ((F.map e ψ h hc).normal (ψ.toFun 1 x))⟫ := by
  show 0 < ⟪F.normal x,
    fderiv ℝ (ψ.invFun 1) (ψ.toFun 1 x) (F.mapNormal (.ofIsotopy ψ) (ψ.toFun 1 x))⟫
  set w := F.pulledNormal (.ofIsotopy ψ) (ψ.toFun 1 x) with hw
  have hne : w ≠ 0 := F.pulledNormal_ne_zero _ ⟨x, ⟨hx, trivial⟩, rfl⟩
  have h1 := F.inner_pulledNormal (.ofIsotopy ψ) (ψ.toFun 1 x) (‖w‖⁻¹ • w)
  simp only [SpaceDiffeo.ofIsotopy_symm_apply, ψ.left_inv, ← hw] at h1
  have h2 : (SpaceDiffeo.ofIsotopy ψ).toPartialHomeo.symm = ψ.invFun 1 :=
    funext fun _ => rfl
  rw [h2] at h1
  rw [mapNormal, ← hw, ← h1, real_inner_smul_right]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) (real_inner_self_pos.2 hne)

/-- The image of a surface has the same genus. -/
lemma hasGenus_map {g : ℕ} (hg : F.HasGenus g)
    (hc : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((h i).toFun t)) :
    (F.map e ψ h hc).HasGenus g :=
  F.hasGenus_mapDiffeo e (.ofIsotopy ψ) h (subset_univ _) hg hc

end SeifertSurface

/-- Isotopic links have the same Seifert genus. -/
theorem Link.IsIsotopic.hasSeifertGenus {L L' : Link} {g : ℕ} (hL : L.IsIsotopic L')
    (hg : L.HasSeifertGenus g) : L'.HasSeifertGenus g := by
  obtain ⟨⟨F, hF⟩, hle⟩ := hg
  obtain ⟨e, ψ, h, hc⟩ := hL
  obtain ⟨e', ψ', h', hc'⟩ := Link.IsIsotopic.symm (L := L) (L' := L') ⟨e, ψ, h, hc⟩
  exact ⟨⟨F.map e ψ h hc, F.hasGenus_map e ψ h hF hc⟩,
    fun k ⟨G, hG⟩ => hle ⟨G.map e' ψ' h' hc', G.hasGenus_map e' ψ' h' hG hc'⟩⟩

end Canon
