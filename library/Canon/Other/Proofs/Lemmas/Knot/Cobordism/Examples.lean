import Canon.Other.Proofs.Knot.Cobordism.Basic
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Profiles
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Tubes

/-!
# The cylinder, the cap, the sphere and the empty cobordism

Five surfaces of revolution: the cylinder over the round unknot, the paraboloid born at time `1/2`
that ends in the round unknot, a round sphere about the centre of the slab, the same sphere
widened to radius one in the plane, and the empty surface.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Revolution

variable {w : ℝ → ℝ}

/-- A level of squared radius one is the round unknot, run anticlockwise. -/
theorem isOrientedSlice_unlink_one (hw : ContDiff ℝ ∞ w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : w t = 1) : IsOrientedSlice (surface w) (IsPositive w) t (Link.unlink 1) :=
  ⟨(slice_unlink_one hw ht h1).1, fun i s =>
    ⟨_, one_pos, (slice_unlink_one hw ht h1).2 i s⟩⟩

/-- A level of negative squared radius is empty. -/
theorem isOrientedSlice_unlink_zero {t : ℝ} (h : w t < 0) :
    IsOrientedSlice (surface w) (IsPositive w) t (Link.unlink 0) :=
  ⟨slice_unlink_zero h, fun i => Fin.elim0 (show Fin 0 from i)⟩

/-- A surface of revolution is a cobordism between its two ends. -/
def toCobordism {L₀ L₁ : Link} (hw : ContDiff ℝ ∞ w)
    (hax : ∀ t ∈ Icc (0 : ℝ) 1, w t = 0 → deriv w t ≠ 0)
    (hchart : ∀ p ∈ surface w,
      ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
        p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
        ∀ x ∈ φ.source, x ∈ surface w ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0)
    (h₀ : IsOrientedSlice (surface w) (IsPositive w) 0 L₀)
    (h₁ : IsOrientedSlice (surface w) (IsPositive w) 1 L₁) : LinkCobordism L₀ L₁ where
  carrier := surface w
  IsPositiveFrame := IsPositive w
  isCompact := isCompact_surface hw.continuous
  exists_chart := hchart
  exists_form := ⟨form w, (continuous_form hw).continuousOn,
    fun p _ u => by rw [form_apply]; ring,
    fun _ hp _ hu _ hv h => form_ne_zero hw hax hp hu hv h, fun _ _ _ => Iff.rfl⟩
  slice_zero := h₀
  slice_one := h₁

/-- Coordinates of the sphere pulled back along a shrinking of space by four. -/
theorem exists_chart_smul {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ surface fun t => 16 * sphereRadiusSq t) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ surface (fun t => 16 * sphereRadiusSq t) ↔
        0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  let S : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 4 : ℝ) (by norm_num))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)
  have hS : ∀ x, x ∈ surface (fun t => 16 * sphereRadiusSq t) ↔ S x ∈ surface sphereRadiusSq :=
    fun x => by
      simp only [mem_surface, S]
      refine and_congr (by simp) (and_congr Iff.rfl ?_)
      simp [mul_pow]
      constructor <;> intro h <;> linarith
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅⟩ := exists_chart_sphere ((hS p).1 hp)
  refine ⟨S.toHomeomorph.toOpenPartialHomeomorph.trans φ, by simpa using h₁,
    h₂.comp S.contDiff.contDiffOn fun x hx => by simpa using hx,
    S.symm.contDiff.comp_contDiffOn (h₃.mono fun y hy => hy.1),
    fun x hx => h₄ (S x) (by simpa using hx), fun x hx => ?_⟩
  rw [hS]
  exact h₅ (S x) (by simpa using hx)

end Canon.Revolution

namespace Canon.LinkCobordism

open Revolution
open Canon.Link (unlink)

/-- The cylinder over the round unknot. -/
def cylinder : LinkCobordism (unlink 1) (unlink 1) :=
  Revolution.toCobordism (w := fun _ => (1 : ℝ)) contDiff_const
    (fun _ _ h => absurd h one_ne_zero)
    (fun _ hp => exists_chart_rim contDiff_const hp one_pos)
    (isOrientedSlice_unlink_one contDiff_const (by simp) rfl)
    (isOrientedSlice_unlink_one contDiff_const (by simp) rfl)

/-- The paraboloid born at time `1/2` at the origin, ending in the round unknot. -/
def cap : LinkCobordism (unlink 0) (unlink 1) :=
  Revolution.toCobordism contDiff_capRadiusSq (fun t _ _ => by simp [deriv_capRadiusSq])
    (fun _ hp => exists_chart_cap hp)
    (isOrientedSlice_unlink_zero (by norm_num [capRadiusSq]))
    (isOrientedSlice_unlink_one contDiff_capRadiusSq (by simp) (by norm_num [capRadiusSq]))

/-- The sphere of radius `1/4` about the point at the origin at time `1/2`. -/
def sphere : LinkCobordism (unlink 0) (unlink 0) :=
  Revolution.toCobordism contDiff_sphereRadiusSq (fun _ _ h => deriv_sphereRadiusSq_ne_zero h)
    (fun _ hp => exists_chart_sphere hp)
    (isOrientedSlice_unlink_zero (by norm_num [sphereRadiusSq]))
    (isOrientedSlice_unlink_zero (by norm_num [sphereRadiusSq]))

/-- The sphere of radius one in the plane, between the times `1/4` and `3/4`. -/
def unitSphere : LinkCobordism (Link.unlink 0) (Link.unlink 0) :=
  Revolution.toCobordism (w := fun t => 16 * Revolution.sphereRadiusSq t)
    (contDiff_const.mul Revolution.contDiff_sphereRadiusSq)
    (fun t _ h => by
      rw [deriv_const_mul_field]
      exact mul_ne_zero (by norm_num) (Revolution.deriv_sphereRadiusSq_ne_zero (by simpa using h)))
    (fun _ hp => Revolution.exists_chart_smul hp)
    (Revolution.isOrientedSlice_unlink_zero (by norm_num [Revolution.sphereRadiusSq]))
    (Revolution.isOrientedSlice_unlink_zero (by norm_num [Revolution.sphereRadiusSq]))

/-- At time one half the sphere is cut in the round unknot. -/
theorem isSliceAt_unitSphere : unitSphere.IsSliceAt (1 / 2) (unlink 1) :=
  Revolution.isOrientedSlice_unlink_one (w := fun t => 16 * Revolution.sphereRadiusSq t)
    (contDiff_const.mul Revolution.contDiff_sphereRadiusSq) (by norm_num)
    (by norm_num [Revolution.sphereRadiusSq])

/-- The empty cobordism. -/
def empty : LinkCobordism (unlink 0) (unlink 0) :=
  Revolution.toCobordism (w := fun _ => (-1 : ℝ)) contDiff_const
    (fun _ _ h => absurd h (by norm_num))
    (fun p hp => absurd (radiusSq_nonneg hp) (by norm_num))
    (isOrientedSlice_unlink_zero (by norm_num)) (isOrientedSlice_unlink_zero (by norm_num))

/-- The positive frames of the two tubes for their orienting form. -/
def IsPositiveTubes (θ : ℝ) (p u v : SpaceTime) : Prop :=
  p ∈ Tubes.carrier θ ∧ u ∈ tangentSpan (Tubes.carrier θ) p ∧
    v ∈ tangentSpan (Tubes.carrier θ) p ∧ 0 < Tubes.form θ p u v

/-- The straight tubes over two circles, and for `θ = π` the tubes that change places. -/
def tubes (θ : ℝ) (hθ : θ = 0 ∨ θ = Real.pi) : LinkCobordism (unlink 2) (unlink 2) where
  carrier := Tubes.carrier θ
  IsPositiveFrame := IsPositiveTubes θ
  isCompact := Tubes.isCompact_carrier θ
  exists_chart := fun _ hp => Tubes.exists_chart hp
  exists_form := ⟨Tubes.form θ, Tubes.continuousOn_form θ,
    fun p _ u => by rw [Tubes.form_apply]; ring,
    fun _ hp _ hu _ hv h => Tubes.form_ne_zero hp hu hv h, fun _ _ _ => Iff.rfl⟩
  slice_zero := Tubes.slice_unlink_two (by simp) (Or.inl rfl) (by simp) (by simp)
  slice_one := by
    rcases hθ with rfl | rfl
    · exact Tubes.slice_unlink_two (by simp) (Or.inl rfl) (by simp) (by simp)
    · exact Tubes.slice_unlink_two (by simp) (Or.inr rfl) (by simp) (by simp)

end Canon.LinkCobordism
