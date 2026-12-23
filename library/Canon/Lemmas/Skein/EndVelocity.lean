/-
The order of two ends at a point, read from their velocities.
-/
import Canon.Lemmas.Skein.EndOrder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Positively oriented pairs from velocities

Two curves `f` and `g` of an oriented plane which start at the same point with one-sided
velocities `u` and `u'` are compared by the pairs of vectors `(f s - f 0, g s' - g 0)` from the
starting point to their points.  If the pair of velocities `(u, u')` is a positively oriented
basis, then so are all these pairs for small positive parameters `s` and `s'`
(`Skein.EndOrder.exists_basis_sub_of_hasDerivWithinAt`): the order of two ends at a point that
leave it in different directions is the orientation of their pair of velocities.

The proof is a computation in the coordinates of the basis `(u, u')`: the difference quotients
of the coordinates of `f` tend to `(1, 0)`, those of `g` to `(0, 1)`, and the determinant of the
pair is the product `s s'` times a number close to `1`.
-/

open Module Set Filter Topology

noncomputable section

namespace Skein.EndOrder

/-- The determinant of a pair of vectors in a basis of a plane, in the coordinates of the
basis. -/
theorem det_pair_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (β : Basis (Fin 2) ℝ V)
    (a b : V) : β.det ![a, b] = β.coord 0 a * β.coord 1 b - β.coord 1 a * β.coord 0 b := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Basis.coord_apply]
  ring

/-- A pair of vectors of positive determinant in a basis of a plane is a basis with the same
orientation. -/
theorem exists_basis_of_det_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (β : Basis (Fin 2) ℝ V) {a b : V} (hpos : 0 < β.det ![a, b]) :
    ∃ (e : Fin 2 ≃o Fin 2) (β' : Basis (Fin 2) ℝ V),
      β'.orientation = β.orientation ∧ β' (e 0) = a ∧ β' (e 1) = b := by
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det β).2 (IsUnit.mk0 _ hpos.ne')
  refine ⟨OrderIso.refl (Fin 2), Basis.mk hli hsp.ge, ?_, ?_, ?_⟩
  · rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact hpos
  · rw [Basis.coe_mk]
    rfl
  · rw [Basis.coe_mk]
    rfl

/-- A coordinate of a curve with a one-sided velocity at `0`: for small positive parameters `s`
the coordinate of `F s - F 0` differs from `s` times the coordinate of the velocity by less than
`η s`. -/
theorem eventually_abs_coord_sub_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : V →ₗ[ℝ] ℝ) {F : ℝ → V} {v : V}
    (hF : HasDerivWithinAt F v (Ici 0) 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), |φ (F s - F 0) - s * φ v| < η * s := by
  have h1 : HasDerivWithinAt (fun s => φ (F s)) (φ v) (Ioi 0) 0 :=
    ((LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivWithinAt 0 hF).Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi (0 : ℝ))] at h1
  filter_upwards [h1.eventually (Metric.ball_mem_nhds _ hη), self_mem_nhdsWithin] with s hs hpos
  have hs0 : (0 : ℝ) < s := hpos
  rw [Real.dist_eq, slope_def_field, sub_zero] at hs
  have h2 : φ (F s - F 0) - s * φ v = s * ((φ (F s) - φ (F 0)) / s - φ v) := by
    rw [map_sub]
    field_simp
  rw [h2, abs_mul, abs_of_pos hs0, mul_comm]
  exact mul_lt_mul_of_pos_right hs hs0

/-- **The order of two ends from their velocities.**  Let `f` and `g` be curves of a
finite-dimensional real vector space with one-sided velocities `u` and `u'` at the parameter
`0`.  If the pair `(u, u')` is, along an order isomorphism of `Fin 2` and the index type, a basis
with the orientation `w`, then for all small positive parameters `s` and `s'` so is the pair
`(f s - f 0, g s' - g 0)` of the vectors from the starting points to the points of the
curves. -/
theorem exists_basis_sub_of_hasDerivWithinAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (w : Orientation ℝ V (Fin n))
    {f g : ℝ → V} {u u' : V} (hf : HasDerivWithinAt f u (Set.Ici 0) 0)
    (hg : HasDerivWithinAt g u' (Set.Ici 0) 0)
    (h : ∃ (e : Fin 2 ≃o Fin n) (β : Module.Basis (Fin n) ℝ V),
      β.orientation = w ∧ β (e 0) = u ∧ β (e 1) = u') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo 0 ε, ∀ s' ∈ Set.Ioo 0 ε,
      ∃ (e : Fin 2 ≃o Fin n) (β : Module.Basis (Fin n) ℝ V),
        β.orientation = w ∧ β (e 0) = f s - f 0 ∧ β (e 1) = g s' - g 0 := by
  obtain ⟨e, β, rfl, rfl, rfl⟩ := h
  have hn := eq_two_of_orderIso e
  subst hn
  have he : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
  subst he
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  -- the four coordinates of the two difference quotients
  have h00 := eventually_abs_coord_sub_lt (β.coord 0) hf hq
  have h10 := eventually_abs_coord_sub_lt (β.coord 1) hf hq
  have h01 := eventually_abs_coord_sub_lt (β.coord 0) hg hq
  have h11 := eventually_abs_coord_sub_lt (β.coord 1) hg hq
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h00.and (h10.and (h01.and h11)))
  refine ⟨ε, hε, fun s hs s' hs' => exists_basis_of_det_pos β ?_⟩
  obtain ⟨ha0, ha1, -, -⟩ := hsub hs
  obtain ⟨-, -, hb0, hb1⟩ := hsub hs'
  have hs0 : 0 < s := hs.1
  have hs0' : 0 < s' := hs'.1
  simp only [OrderIso.refl_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    Fin.isValue] at ha0 ha1 hb0 hb1
  rw [det_pair_eq]
  simp only [Basis.coord_apply]
  set A₀ := β.repr (f s - f 0) 0
  set A₁ := β.repr (f s - f 0) 1
  set B₀ := β.repr (g s' - g 0) 0
  set B₁ := β.repr (g s' - g 0) 1
  norm_num at ha0 ha1 hb0 hb1
  rw [abs_lt] at ha0 ha1 hb0 hb1
  nlinarith [mul_pos (sub_pos.2 (by linarith [ha0.1] : 3 / 4 * s < A₀))
    (sub_pos.2 (by linarith [hb1.1] : 3 / 4 * s' < B₁)), mul_pos hs0 hs0',
    mul_pos (sub_pos.2 ha1.2) (sub_pos.2 hb0.2), mul_pos (sub_pos.2 ha1.1) (sub_pos.2 hb0.1),
    mul_pos (sub_pos.2 ha1.2) (sub_pos.2 hb0.1), mul_pos (sub_pos.2 ha1.1) (sub_pos.2 hb0.2)]

end Skein.EndOrder
