/-
Boundary vectors of a balanced diagram under an isotopy of the sutured manifold.
-/
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap
import Canon.Lemmas.Sutured.OutwardField
import Canon.Lemmas.Sutured.Spinc.Equivalence
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Boundary vectors under an isotopy

The height of a balanced diagram separates, on the boundary, the side of `R₊` from that of `R₋`
at the sutures, and a compatible field points out on the first side, or along it, and in on the
second, or along it.  An isotopy that keeps `R₊`, `R₋` and the sutures keeps the sides and carries
outward vectors to outward vectors.

## Main results

* `Sutured.BalancedDiagram.normal_nonpos_of_height_nonneg`: the sign of a compatible field.
* `Sutured.BalancedDiagram.height_sign_isotopy`: isotopies keep the sides.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

/-- The model space of the tangent spaces of the manifold. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]


omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- At a boundary point a diffeomorphism carries vectors of negative first coordinate to such
vectors, and vectors tangent to the boundary to tangent ones. -/
theorem normal_mfderiv_diffeomorph (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) {p : M}
    (hp : p ∈ (𝓡∂ 3).boundary M) (w : E3) :
    (w 0 < 0 → (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p w) 0 < 0) ∧
      (0 < w 0 → 0 < (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p w) 0) ∧
      (w 0 = 0 → (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p w) 0 = 0) := by
  set A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p
  have hq : φ p ∈ (𝓡∂ 3).boundary M := by
    rw [← ModelWithCorners.compl_interior] at hp ⊢
    exact fun h => hp (((φ.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2 h)
  have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ p) :=
    ((φ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective
  have hneg : ∀ v : E3, v 0 < 0 → (A v) 0 < 0 := fun v hv =>
    ((isOutwardPointing_iff_apply_zero_neg (φ p) (A v)).1
      (IsOutwardPointing.map_mfderiv ((φ.contMDiff p).mdifferentiableAt (by simp)) hbij hq
        (v := v) ((isOutwardPointing_iff_apply_zero_neg p v).2 ⟨hp, hv⟩))).2
  have hpos : ∀ v : E3, 0 < v 0 → 0 < (A v) 0 := fun v hv => by
    have h := hneg (-v) (by simpa using hv)
    simpa using h
  refine ⟨hneg w, hpos w, fun h0 => le_antisymm ?_ ?_⟩
  · show (A w) 0 ≤ 0
    by_contra hlt
    set e : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he : (A e) 0 > 0 := hpos e (by simp [e])
    have h := hneg (w - ((A w) 0 / (2 * (A e) 0)) • e)
      (by simp [e, h0, div_pos (not_le.1 hlt) (mul_pos two_pos he)])
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
    field_simp at h
    linarith [not_le.1 hlt]
  · show 0 ≤ (A w) 0
    by_contra hlt
    set e : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he : (A e) 0 > 0 := hpos e (by simp [e])
    have h := hpos (w + (-(A w) 0 / (2 * (A e) 0)) • e)
      (by simp [e, h0, div_pos (neg_pos.2 (not_le.1 hlt)) (mul_pos two_pos he)])
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    field_simp at h
    linarith [not_le.1 hlt]

variable [CompactSpace M] [T2Space M]

namespace BalancedDiagram

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} (D : BalancedDiagram γ)

include D in
/-- A boundary point outside `R₊` and `R₋` is in an open annulus. -/
theorem exists_mem_openAnnulus {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) (hp : q ∉ γ.rPlus)
    (hm : q ∉ γ.rMinus) : ∃ i z t, t ∈ Ioo (-1 : ℝ) 1 ∧ γ.collar i (z, t) = q := by
  rw [γ.boundary_eq, D.tori_eq_empty, union_empty] at hq
  rcases hq with (h | h) | h
  · exact absurd h hp
  · exact absurd h hm
  · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 h
    exact ⟨i, z, t, ht, he⟩

/-- The height increases along the field on the open annuli. -/
theorem mfderiv_height_field_pos_of_openAnnulus {q : M} {i : Fin γ.numAnnuli} {z : Circle}
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (he : γ.collar i (z, t) = q) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q (D.field q)) := by
  subst he
  refine D.isGradientLike.2.2.2.2.2.2.2.1 _ ?_
    (D.field_ne_zero_of_mem_boundary (γ.collar_subset i (mem_range_self _)))
  rintro ⟨j, w, he⟩
  obtain ⟨r, hr, her⟩ : ∃ r, (r = (-1 : ℝ) ∨ r = 1) ∧ γ.collar i (z, t) = γ.collar j (w, r) :=
    he.elim (fun h => ⟨_, .inl rfl, h⟩) (fun h => ⟨_, .inr rfl, h⟩)
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (γ.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, her.symm⟩
  obtain ⟨-, rfl⟩ := Prod.mk.inj ((γ.collar_isEmbedding i).injective her)
  rcases hr with rfl | rfl <;> simp at ht

/-- On the open annuli a compatible field is a positive multiple of the field of the diagram. -/
theorem exists_pos_smul_field {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hv : γ.IsBoundaryCompatible v) {q : M} {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (he : γ.collar i (z, t) = q) :
    ∃ c : ℝ, 0 < c ∧ (show E3 from v q) = c • (show E3 from D.field q) := by
  obtain ⟨a, ha, hav⟩ := (hv.2.2.1 q).2.2 i z t (Ioo_subset_Icc_self ht) he
  obtain ⟨b, hb, hbw⟩ := (D.isGradientLike.2.2.2.2.2.2.2.2 q).2.2 i z t (Ioo_subset_Icc_self ht) he
  exact ⟨a / b, div_pos ha hb, by rw [hav, hbw, smul_smul, div_mul_cancel₀ _ hb.ne']⟩

/-- The sign of the height fixes the side of a boundary vector: out or along where the height
is not negative, in or along where it is not positive. -/
theorem normal_nonpos_of_height_nonneg {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    {u : TangentSpace (𝓡∂ 3) q} (hu : γ.IsBoundaryVector q u) :
    (0 ≤ D.height q → (show E3 from u) 0 ≤ 0) ∧ (D.height q ≤ 0 → 0 ≤ (show E3 from u) 0) := by
  obtain ⟨-, hm, hp, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  by_cases hA : q ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 hA
    obtain ⟨a, -, hau⟩ := hu.2.2 i z t ht he
    have h0 : (show E3 from u) 0 = 0 := by
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t :=
        (((γ.collar i).contMDiff.comp
          (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt (by simp)
      rw [hau, PiLp.smul_apply,
        velocity_apply_zero_of_mem_boundary hc fun s => γ.collar_subset i (mem_range_self _),
        smul_zero]
    exact ⟨fun _ => h0.le, fun _ => h0.ge⟩
  · by_cases hP : q ∈ γ.rPlus
    · exact ⟨fun _ => ((isOutwardPointing_iff_apply_zero_neg q u).1 (hu.1 ⟨hP, hA⟩)).2.le,
        fun h => absurd (hp q hP ▸ h) (by norm_num)⟩
    by_cases hM : q ∈ γ.rMinus
    · refine ⟨fun h => absurd (hm q hM ▸ h) (by norm_num), fun _ => ?_⟩
      have h := ((isOutwardPointing_iff_apply_zero_neg q
        (-(show E3 from u))).1 (hu.2.1 ⟨hM, hA⟩)).2
      rw [PiLp.neg_apply, neg_lt_zero] at h
      exact h.le
    obtain ⟨i, z, t, ht, he⟩ := D.exists_mem_openAnnulus hq hP hM
    exact absurd (show q ∈ γ.annuli from
      mem_iUnion.2 ⟨i, (z, t), Ioo_subset_Icc_self ht, he⟩) hA

/-- An isotopy that keeps the sutures keeps the side of every boundary point. -/
theorem height_sign_isotopy (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : Continuous fun a : ℝ × M => H a.1 a.2) (hH0 : ∀ q, H 0 q = q)
    (hs : ∀ τ i, H τ '' range (γ.suture i) = range (γ.suture i))
    {p : M} (hp : p ∈ (𝓡∂ 3).boundary M) (τ : ℝ) :
    (0 ≤ D.height (H τ p) ↔ 0 ≤ D.height p) ∧ (D.height (H τ p) ≤ 0 ↔ D.height p ≤ 0) := by
  have hzero : ∀ σ, D.height (H σ p) = 0 ↔ D.height p = 0 := fun σ => by
    constructor
    · intro h
      have hb : H σ p ∈ (𝓡∂ 3).boundary M := by
        rw [← ModelWithCorners.compl_interior] at hp ⊢
        exact fun h' => hp ((((H σ).isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2 h')
      obtain ⟨i, z, hiz⟩ := D.exists_eq_suture_of_height_eq_zero hb h
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (hs σ i).ge (mem_range_self z)
      rw [← (H σ).injective (hw.trans hiz.symm)]
      exact D.isGradientLike.2.2.2.2.2.2.1.2.2.2 i w
    · intro h
      obtain ⟨i, z, rfl⟩ := D.exists_eq_suture_of_height_eq_zero hp h
      obtain ⟨w, hw⟩ := (hs σ i).subset (mem_image_of_mem (H σ) (mem_range_self z))
      rw [← hw]
      exact D.isGradientLike.2.2.2.2.2.2.1.2.2.2 i w
  have hf : Continuous fun σ => D.height (H σ p) :=
    D.isGradientLike.2.1.continuous.comp (hH.comp (continuous_id.prodMk continuous_const))
  by_cases h0 : D.height p = 0
  · simp [(hzero τ).2 h0, h0]
  have hne : ∀ σ, D.height (H σ p) ≠ 0 := fun σ h => h0 ((hzero σ).1 h)
  have hside : 0 < D.height (H τ p) ↔ 0 < D.height p := by
    constructor <;> intro h <;> by_contra hcon <;> rw [not_lt] at hcon
    · obtain ⟨σ, -, hσ⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ τ)
        hf.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [hH0]; exact hcon, h.le⟩)
      exact hne σ hσ
    · obtain ⟨σ, -, hσ⟩ := isPreconnected_univ.intermediate_value (mem_univ τ) (mem_univ (0 : ℝ))
        hf.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hcon, by rw [hH0]; exact h.le⟩)
      exact hne σ hσ
  exact ⟨⟨fun h => (hside.1 (h.lt_of_ne (hne τ).symm)).le,
      fun h => (hside.2 (h.lt_of_ne (Ne.symm h0))).le⟩,
    ⟨fun h => not_lt.1 fun h' => h.not_gt (hside.2 h'),
      fun h => not_lt.1 fun h' => h.not_gt (hside.1 h')⟩⟩

end BalancedDiagram

end Sutured
