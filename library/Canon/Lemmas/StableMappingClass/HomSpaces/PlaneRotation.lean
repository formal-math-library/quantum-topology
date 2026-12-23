/-
The rotation by a right angle of a field of oriented planes with a metric.
-/
import Canon.Lemmas.StableMappingClass.Classifying.PlaneFields
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Rotations of oriented fields of planes

Two fields of linear maps to `ℝ^∞` without common kernel give a metric on a field of planes.  When
the planes are oriented, by a class of frames, the positive rotation by a right angle is a
continuous complex structure.  It is the only one that is orthogonal for the metric and positive,
so where the metric is pulled back along a structure of complex lines it is that of the structure.

## Main definitions

* `StableMappingClass.HomSpaces.coordDot`: the scalar product of `ℝ^∞`.
* `StableMappingClass.HomSpaces.planeMetric`: the metric of two fields of linear maps.

## Main results

* `StableMappingClass.HomSpaces.exists_rotation`
-/

open Set Filter Topology Function
open StableMappingClass.Classifying (PlaneField IsFinitary)

noncomputable section

namespace StableMappingClass.HomSpaces

/-- The scalar product of `ℝ^∞`. -/
def coordDot : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun n => LinearMap.toSpanSingleton ℝ ((ℕ →₀ ℝ) →ₗ[ℝ] ℝ) (Finsupp.lapply n)

/-- The scalar product over a finite set containing the support of a factor. -/
theorem coordDot_eq_sum {u : ℕ →₀ ℝ} {s : Finset ℕ} (h : u.support ⊆ s) (v : ℕ →₀ ℝ) :
    coordDot u v = ∑ n ∈ s, u n * v n := by
  rw [coordDot, Finsupp.lsum_apply, Finsupp.sum_of_support_subset u h _ (fun n _ => by simp),
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ => rfl

/-- The scalar product as a sum over all coordinates. -/
theorem coordDot_eq_finsum (u v : ℕ →₀ ℝ) : coordDot u v = ∑ᶠ n, u n * v n := by
  rw [coordDot_eq_sum (subset_refl u.support), finsum_eq_finsetSum_of_support_subset]
  intro n hn
  exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hn)

/-- The scalar product is symmetric. -/
theorem coordDot_comm (u v : ℕ →₀ ℝ) : coordDot u v = coordDot v u := by
  simp only [coordDot_eq_finsum, mul_comm]

/-- The scalar product is positive. -/
theorem coordDot_self_pos {u : ℕ →₀ ℝ} (h : u ≠ 0) : 0 < coordDot u u := by
  obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.2 h
  rw [coordDot_eq_sum (subset_refl u.support)]
  exact Finset.sum_pos' (fun k _ => mul_self_nonneg _)
    ⟨n, hn, mul_self_pos.2 (Finsupp.mem_support_iff.1 hn)⟩

/-- The square of a vector is not negative. -/
theorem coordDot_self_nonneg (u : ℕ →₀ ℝ) : 0 ≤ coordDot u u := by
  rw [coordDot_eq_sum (subset_refl u.support)]
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- The sign changes in a pair. -/
theorem pairSign_pairIndex (n : ℕ) : pairSign (pairIndex n) = -pairSign n := by
  rcases Nat.even_or_odd n with h | h
  · simp [pairSign, pairIndex, h, Nat.even_add_one]
  · obtain ⟨k, rfl⟩ := h
    simp [pairSign, pairIndex]

/-- Multiplication by `i` keeps the scalar product. -/
theorem coordDot_complexJ (u v : ℕ →₀ ℝ) :
    coordDot (complexJ u) (complexJ v) = coordDot u v := by
  rw [coordDot_eq_finsum, coordDot_eq_finsum,
    ← finsum_comp_equiv (Involutive.toPerm pairIndex pairIndex_pairIndex)]
  refine finsum_congr fun n => ?_
  simp only [show ∀ m, (Involutive.toPerm pairIndex pairIndex_pairIndex) m =
      pairIndex m from fun _ => rfl,
    complexJ_apply, pairIndex_pairIndex]
  have hs : pairSign (pairIndex n) * pairSign (pairIndex n) = 1 := by
    unfold pairSign
    split_ifs <;> norm_num
  linear_combination u n * v n * hs

/-- A vector is orthogonal to its product with `i`. -/
theorem coordDot_self_complexJ (u : ℕ →₀ ℝ) : coordDot u (complexJ u) = 0 := by
  have h : coordDot u (complexJ u) = -coordDot u (complexJ u) := by
    conv_lhs =>
      rw [coordDot_eq_finsum, ← finsum_comp_equiv (Involutive.toPerm pairIndex pairIndex_pairIndex)]
    rw [coordDot_eq_finsum, ← finsum_neg_distrib]
    refine finsum_congr fun n => ?_
    simp only [show ∀ m, (Involutive.toPerm pairIndex pairIndex_pairIndex) m =
        pairIndex m from fun _ => rfl,
    complexJ_apply, pairIndex_pairIndex, pairSign_pairIndex]
    ring
  linarith

/-- The scalar product of finitary maps is continuous. -/
theorem continuous_coordDot {Z : Type*} [TopologicalSpace Z] {h h' : Z → ℕ →₀ ℝ}
    (hh : IsFinitary h) (hh' : IsFinitary h') : Continuous fun z => coordDot (h z) (h' z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨N, hN⟩ := hh.exists_bound z
  refine (continuous_finsetSum (Finset.range N) fun n _ =>
    (hh.continuous_apply n).mul (hh'.continuous_apply n)).continuousAt.congr ?_
  filter_upwards [hN] with x hx
  exact (coordDot_eq_sum (fun n hn => Finset.mem_range.2 (not_le.1 fun hle =>
    Finsupp.mem_support_iff.1 hn (hx n hle))) _).symm

variable {Y W : Type} [TopologicalSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P : PlaneField Y W}

/-- The metric of two fields of linear maps. -/
def planeMetric (K₀ K₁ : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)) (y : Y) :
    P.plane y →ₗ[ℝ] P.plane y →ₗ[ℝ] ℝ :=
  coordDot.compl₁₂ (K₀ y) (K₀ y) + coordDot.compl₁₂ (K₁ y) (K₁ y)

/-- The value of the metric. -/
theorem planeMetric_apply (K₀ K₁ : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)) {y : Y} (u v : P.plane y) :
    planeMetric K₀ K₁ y u v = coordDot (K₀ y u) (K₀ y v) + coordDot (K₁ y u) (K₁ y v) :=
  rfl

/-- The rotation of a frame. -/
def frameRotation {V : Type*} [AddCommGroup V] [Module ℝ V] (ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u w : V) :
    V →ₗ[ℝ] V :=
  (Real.sqrt (ip u u * ip w w - ip u w * ip u w))⁻¹ •
    ((ip u).smulRight w - (ip w).smulRight u)

/-- The value of the rotation of a frame. -/
theorem frameRotation_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u w v : V) : frameRotation ip u w v =
      (Real.sqrt (ip u u * ip w w - ip u w * ip u w))⁻¹ • (ip u v • w - ip w v • u) :=
  rfl

section Frame

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ip : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {u w : V}

/-- The Gram determinant of independent vectors for a metric is positive. -/
theorem gram_pos (hcomm : ∀ x y, ip x y = ip y x) (hpos : ∀ v, v ≠ 0 → 0 < ip v v)
    (hind : ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0) :
    0 < ip u u * ip w w - ip u w * ip u w := by
  have h := (LinearMap.BilinForm.apply_mul_apply_lt_iff_linearIndependent ip hpos u w).2
    (LinearIndependent.pair_iff.2 hind)
  rw [hcomm w u] at h
  exact sub_pos.2 h

/-- The rotation is the same for frames of one orientation. -/
theorem frameRotation_eq_frameRotation (hcomm : ∀ x y, ip x y = ip y x) {u' w' : V} {a b c d : ℝ}
    (hu : u' = a • u + b • w) (hw : w' = c • u + d • w) (hD : 0 < a * d - b * c) :
    frameRotation ip u' w' = frameRotation ip u w := by
  have e : ip u' u' * ip w' w' - ip u' w' * ip u' w' =
      (a * d - b * c) * (a * d - b * c) * (ip u u * ip w w - ip u w * ip u w) := by
    simp only [hu, hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hcomm w u]
    ring
  refine LinearMap.ext fun v => ?_
  rw [frameRotation_apply, frameRotation_apply, e,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hD.le]
  have e' : ip u' v • w' - ip w' v • u' = (a * d - b * c) • (ip u v • w - ip w v • u) := by
    simp only [hu, hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    module
  rw [e', smul_smul]
  refine congrArg (· • (ip u v • w - ip w v • u)) ?_
  field_simp

/-- On the span of the frame the rotation squares to minus one. -/
theorem frameRotation_frameRotation (hcomm : ∀ x y, ip x y = ip y x)
    (hp : 0 < ip u u * ip w w - ip u w * ip u w) (a b : ℝ) :
    frameRotation ip u w (frameRotation ip u w (a • u + b • w)) = -(a • u + b • w) := by
  set Δ := ip u u * ip w w - ip u w * ip u w with hΔdef
  have hu' : frameRotation ip u w u = (Real.sqrt Δ)⁻¹ • (ip u u • w - ip w u • u) := rfl
  have hw' : frameRotation ip u w w = (Real.sqrt Δ)⁻¹ • (ip u w • w - ip w w • u) := rfl
  have hs : (Real.sqrt Δ)⁻¹ * (Real.sqrt Δ)⁻¹ * Δ = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  simp only [map_add, map_smul, map_sub, hu', hw', hcomm w u]
  rw [hΔdef] at hs
  match_scalars
  · linear_combination (-b) * hs
  · linear_combination (-a) * hs

/-- An orthogonal complex structure is the rotation of a vector and its image. -/
theorem frameRotation_apply_of_orthogonal (hcomm : ∀ x y, ip x y = ip y x) {J : V →ₗ[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) (h1 : ip (J u) (J u) = ip u u) (h2 : ip u (J u) = 0)
    (hu : 0 < ip u u) (a b : ℝ) :
    frameRotation ip u (J u) (a • u + b • J u) = J (a • u + b • J u) := by
  rw [frameRotation_apply, h2, h1, mul_zero, sub_zero, Real.sqrt_mul_self hu.le]
  simp only [map_add, map_smul, smul_eq_mul, hcomm (J u) u, h1, h2, mul_zero, add_zero,
    zero_add, hJ, smul_neg]
  rw [smul_sub, smul_smul, smul_smul, mul_comm a, ← mul_assoc,
    inv_mul_cancel₀ hu.ne', one_mul, mul_comm b, ← mul_assoc,
    inv_mul_cancel₀ hu.ne', one_mul, sub_eq_add_neg]

end Frame

/-- The metric of two fields without common kernel is positive. -/
theorem planeMetric_self_pos {K₀ K₁ : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hK : ∀ y v, K₀ y v = 0 → K₁ y v = 0 → v = 0) {y : Y} {v : P.plane y} (hv : v ≠ 0) :
    0 < planeMetric K₀ K₁ y v v := by
  rw [planeMetric_apply]
  by_cases h₀ : K₀ y v = 0
  · exact add_pos_of_nonneg_of_pos (coordDot_self_nonneg _)
      (coordDot_self_pos fun h₁ => hv (hK y v h₀ h₁))
  · exact add_pos_of_pos_of_nonneg (coordDot_self_pos h₀) (coordDot_self_nonneg _)

/-- Two independent vectors of a plane of the field span it. -/
theorem exists_eq_smul_add_smul {y : Y} {u w : P.plane y}
    (hind : ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0) (v : P.plane y) :
    ∃ a b : ℝ, v = a • u + b • w := by
  let f : ℝ × ℝ →ₗ[ℝ] P.plane y :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  have hf : Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    obtain ⟨h1, h2⟩ := hind x.1 x.2 hx
    exact Prod.ext h1 h2
  obtain ⟨⟨a, b⟩, hab⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [PlaneField.finrank_plane]; simp)).1 hf v
  exact ⟨a, b, hab.symm⟩

/-- **The rotation of an oriented field of planes with a metric.** -/
theorem exists_rotation {K₀ K₁ : ∀ y, P.plane y →ₗ[ℝ] (ℕ →₀ ℝ)} (hK₀ : P.IsContinuousHom K₀)
    (hK₁ : P.IsContinuousHom K₁) (hK : ∀ y v, K₀ y v = 0 → K₁ y v = 0 → v = 0)
    (Pos : ∀ y, P.plane y → P.plane y → Prop)
    (hframe : ∀ y, ∃ (U : Set Y) (w₁ w₂ : Y → W), IsOpen U ∧ y ∈ U ∧ ContinuousOn w₁ U ∧
      ContinuousOn w₂ U ∧ ∀ x ∈ U, ∃ (h₁ : w₁ x ∈ P.plane x) (h₂ : w₂ x ∈ P.plane x),
        Pos x ⟨w₁ x, h₁⟩ ⟨w₂ x, h₂⟩)
    (hind : ∀ y u w, Pos y u w → ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0)
    (hsame : ∀ y u w u' w', Pos y u w → Pos y u' w' → ∀ a b c d : ℝ, u' = a • u + b • w →
      w' = c • u + d • w → 0 < a * d - b * c) :
    ∃ J : ∀ y, P.plane y →ₗ[ℝ] P.plane y, P.IsContinuousEnd J ∧ (∀ y v, J y (J y v) = -v) ∧
      ∀ y (J' : P.plane y →ₗ[ℝ] P.plane y), (∀ v, J' (J' v) = -v) →
        (∀ v, planeMetric K₀ K₁ y (J' v) (J' v) = planeMetric K₀ K₁ y v v) →
        (∀ v, planeMetric K₀ K₁ y v (J' v) = 0) → (∃ u, Pos y u (J' u)) → J y = J' := by
  let ip := planeMetric K₀ K₁
  have hcomm : ∀ y u v, ip y u v = ip y v u := fun y u v => by
    simp only [ip, planeMetric_apply, coordDot_comm]
  have hpos : ∀ y v, v ≠ 0 → 0 < ip y v v := fun y v => planeMetric_self_pos hK
  have hexists : ∀ y, ∃ u w, Pos y u w := fun y => by
    obtain ⟨U, w₁, w₂, -, hy, -, -, h⟩ := hframe y
    exact ⟨_, _, (h y hy).2.2⟩
  choose u₀ w₀ hPos using hexists
  have hrot : ∀ y u w u' w', Pos y u w → Pos y u' w' →
      frameRotation (ip y) u' w' = frameRotation (ip y) u w := by
    intro y u w u' w' h h'
    obtain ⟨a, b, hu⟩ := exists_eq_smul_add_smul (hind y u w h) u'
    obtain ⟨c, d, hw⟩ := exists_eq_smul_add_smul (hind y u w h) w'
    exact frameRotation_eq_frameRotation (hcomm y) hu hw (hsame y u w u' w' h h' a b c d hu hw)
  refine ⟨fun y => frameRotation (ip y) (u₀ y) (w₀ y), ?_, fun y v => ?_,
    fun y J' hJ' horth hskew ⟨u, hu⟩ => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z₀ => ?_
    obtain ⟨U, w₁, w₂, hU, hy, hc₁, hc₂, h⟩ := hframe z₀.1.1
    set O : Set P.Point := (fun z : P.Point => z.1.1) ⁻¹' U
    have hbase : Continuous fun z : P.Point => z.1.1 := continuous_fst.comp continuous_subtype_val
    refine ((continuousOn_iff_continuous_domRestrict (s := O) (f := fun z : P.Point =>
      (frameRotation (ip z.1.1) (u₀ z.1.1) (w₀ z.1.1) (P.vector z) : W))).2 ?_).continuousAt
      ((hU.preimage hbase).mem_nhds hy)
    let e₁ : O → P.Point := fun z => ⟨(z.1.1.1, w₁ z.1.1.1), (h _ z.2).1⟩
    let e₂ : O → P.Point := fun z => ⟨(z.1.1.1, w₂ z.1.1.1), (h _ z.2).2.1⟩
    have hb : Continuous fun z : O => z.1.1.1 := hbase.comp continuous_subtype_val
    have hf₁ : Continuous fun z : O => w₁ z.1.1.1 := hc₁.comp_continuous hb fun z => z.2
    have hf₂ : Continuous fun z : O => w₂ z.1.1.1 := hc₂.comp_continuous hb fun z => z.2
    have he₁ : Continuous e₁ := (hb.prodMk hf₁).subtype_mk _
    have he₂ : Continuous e₂ := (hb.prodMk hf₂).subtype_mk _
    let g₁ : ∀ z : O, P.plane z.1.1.1 := fun z => ⟨_, (h _ z.2).1⟩
    let g₂ : ∀ z : O, P.plane z.1.1.1 := fun z => ⟨_, (h _ z.2).2.1⟩
    have hip : ∀ {a b : ∀ z : O, P.plane z.1.1.1},
        (Continuous fun z : O => (⟨(z.1.1.1, (a z : W)), (a z).2⟩ : P.Point)) →
        (Continuous fun z : O => (⟨(z.1.1.1, (b z : W)), (b z).2⟩ : P.Point)) →
        Continuous fun z : O => ip z.1.1.1 (a z) (b z) := fun {a b} ha hb' =>
      (continuous_coordDot (IsFinitary.comp hK₀ ha) (IsFinitary.comp hK₀ hb')).add
        (continuous_coordDot (IsFinitary.comp hK₁ ha) (IsFinitary.comp hK₁ hb'))
    let g₀ : ∀ z : O, P.plane z.1.1.1 := fun z => P.vector z.1
    have hv₀ : Continuous fun z : O => (⟨(z.1.1.1, (g₀ z : W)), (g₀ z).2⟩ : P.Point) :=
      continuous_subtype_val
    refine ((Real.continuous_sqrt.comp (((hip (a := g₁) (b := g₁) he₁ he₁).mul
      (hip (a := g₂) (b := g₂) he₂ he₂)).sub
      ((hip (a := g₁) (b := g₂) he₁ he₂).mul (hip (a := g₁) (b := g₂) he₁ he₂)))).inv₀
          fun z => ?_).smul
      (((hip (a := g₁) (b := g₀) he₁ hv₀).smul hf₂).sub
        ((hip (a := g₂) (b := g₀) he₂ hv₀).smul hf₁)) |>.congr fun z => ?_
    · exact (Real.sqrt_pos.2 (gram_pos (hcomm _) (hpos _)
        (hind _ (g₁ z) (g₂ z) (h _ z.2).2.2))).ne'
    · show _ = (frameRotation (ip z.1.1.1) (u₀ z.1.1.1) (w₀ z.1.1.1) (g₀ z) : W)
      rw [hrot _ (g₁ z) (g₂ z) _ _ (h _ z.2).2.2 (hPos _), frameRotation_apply]
      rfl
  · obtain ⟨a, b, rfl⟩ := exists_eq_smul_add_smul (hind y _ _ (hPos y)) v
    exact frameRotation_frameRotation (hcomm y) (gram_pos (hcomm y) (hpos y)
      (hind y _ _ (hPos y))) a b
  · have hu0 : u ≠ 0 := fun h0 => one_ne_zero (hind y u _ hu 1 0 (by simp [h0])).1
    show frameRotation (ip y) (u₀ y) (w₀ y) = J'
    rw [hrot y u (J' u) _ _ hu (hPos y)]
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_add_smul (hind y u (J' u) hu) v
    exact frameRotation_apply_of_orthogonal (hcomm y) hJ' (horth u) (hskew u) (hpos y u hu0) a b

end StableMappingClass.HomSpaces
