/-
Reduction of the periods of a glued surface by the classes which die on the surface that is glued.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapExponent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Periods

/-!
# Reduction of periods

Isotropic vectors of a complex inner product space have an orthogonal complement; on the vectors
whose pairings with them have no imaginary part the projection onto it keeps the imaginary part of
the inner product and lengthens nothing.  Ratios of periods on two bases of the same subgroups
have the same frame exponent.

## Main results

* `FarTopology.ConformalBlocks.FrameCocycle.exists_reduction`.
* `FarTopology.ConformalBlocks.FrameCocycle.exists_ratio_of_span_eq`.
-/

noncomputable section

open Complex AlgebraicTopology BordismB
open scoped Matrix InnerProductSpace ComplexConjugate

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- A combination of isotropic independent vectors whose pairings with them are real is real. -/
theorem conj_eq_self_of_isotropic {w : Fin k → V} (hw : LinearIndependent ℂ w)
    (hww : ∀ l m, (⟪w l, w m⟫_ℂ).im = 0) {c : Fin k → ℂ}
    (h : ∀ m, (⟪w m, ∑ l, c l • w l⟫_ℂ).im = 0) (l : Fin k) : conj (c l) = c l := by
  have key : ∀ m, ⟪w m, ∑ l, (conj (c l) - c l) • w l⟫_ℂ = 0 := fun m => by
    have h1 : ∀ l, conj (⟪w m, w l⟫_ℂ) = ⟪w m, w l⟫_ℂ := fun l =>
      Complex.conj_eq_iff_im.2 (hww m l)
    have h2 := Complex.conj_eq_iff_im.2 (h m)
    simp only [inner_sum, inner_smul_right, map_sum, map_mul, h1] at h2
    simp only [inner_sum, inner_smul_right, sub_mul, Finset.sum_sub_distrib, h2, sub_self]
  have h0 : ∑ l, (conj (c l) - c l) • w l = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), sum_inner]
    exact Finset.sum_eq_zero fun m _ => by rw [inner_smul_left, key, mul_zero]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hw _ h0 l)

/-- **Reduction by isotropic vectors.** -/
theorem exists_reduction {u : Fin n → V} {w : Fin k → V} (hn : Module.finrank ℂ V = n + k)
    (hli : LinearIndependent ℂ (Sum.elim u w)) (hww : ∀ l m, (⟪w l, w m⟫_ℂ).im = 0) :
    ∃ (U : Submodule ℂ V) (π : V →ₗ[ℂ] U), Module.finrank ℂ U = n ∧ (∀ l, π (w l) = 0) ∧
      (∀ x, ‖π x‖ ≤ ‖x‖) ∧ ∀ x y, (∀ l, (⟪w l, x⟫_ℂ).im = 0) → (∀ l, (⟪w l, y⟫_ℂ).im = 0) →
        (⟪π x, π y⟫_ℂ).im = (⟪x, y⟫_ℂ).im := by
  have hw : LinearIndependent ℂ w := hli.comp Sum.inr Sum.inr_injective
  set W := Submodule.span ℂ (Set.range w)
  refine ⟨Wᗮ, (Wᗮ.orthogonalProjectionOnto : V →L[ℂ] Wᗮ), ?_, fun l => ?_, fun x =>
    Wᗮ.norm_orthogonalProjectionOnto_apply_le x, fun x y hx hy => ?_⟩
  · have h := W.finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card hw, Fintype.card_fin, hn] at h
    omega
  · exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal W (Submodule.subset_span (Set.mem_range_self l)))
  · have hdec : ∀ z, ∃ c : Fin k → ℂ, z = (Wᗮ.orthogonalProjectionOnto z : V) + ∑ l, c l • w l ∧
        ((∀ l, (⟪w l, z⟫_ℂ).im = 0) → ∀ l, conj (c l) = c l) := by
      intro z
      have hz : z - (Wᗮ.orthogonalProjectionOnto z : V) ∈ W := by
        have := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) z
        rwa [Submodule.orthogonal_orthogonal] at this
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hz
      refine ⟨c, by rw [hc]; abel, fun h => conj_eq_self_of_isotropic hw hww fun m => ?_⟩
      rw [hc, inner_sub_right, Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self m)) (Wᗮ.orthogonalProjectionOnto z).2, sub_zero]
      exact h m
    obtain ⟨a, hxa, ha⟩ := hdec x
    obtain ⟨b, hyb, hb⟩ := hdec y
    have horth : ∀ (z : Wᗮ) (c : Fin k → ℂ), ⟪(z : V), ∑ l, c l • w l⟫_ℂ = 0 := fun z c =>
      Submodule.inner_left_of_mem_orthogonal
        (W.sum_mem fun l _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self l))) z.2
    have horth' : ∀ (z : Wᗮ) (c : Fin k → ℂ), ⟪∑ l, c l • w l, (z : V)⟫_ℂ = 0 := fun z c => by
      rw [← inner_conj_symm, horth, map_zero]
    have h0 : (⟪∑ l, a l • w l, ∑ l, b l • w l⟫_ℂ).im = 0 := by
      rw [sum_inner, Complex.im_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [inner_smul_left, ha hx l, inner_sum, Finset.mul_sum, Complex.im_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h1 := Complex.conj_eq_iff_im.1 (ha hx l)
      have h2 := Complex.conj_eq_iff_im.1 (hb hy m)
      simp [inner_smul_right, Complex.mul_im, Complex.mul_re, h1, h2, hww l m]
    conv_rhs => rw [hxa, hyb]
    rw [inner_add_left, inner_add_right, inner_add_right, horth, horth', zero_add, add_zero,
      Complex.add_im, h0, add_zero]
    rfl

omit [FiniteDimensional ℂ V] in
/-- The rows of the conjugate coordinates determine the combinations. -/
theorem eq_sum_conj_smul_of_coord_eq (o : OrthonormalBasis (Fin n) ℂ V) {u v : Fin n → V}
    {R : Matrix (Fin n) (Fin n) ℂ}
    (h : (Matrix.of fun i j => conj (o.repr (v i) j)) =
      R * Matrix.of fun i j => conj (o.repr (u i) j)) (i : Fin n) :
    v i = ∑ j, conj (R i j) • u j := by
  refine o.repr.injective (PiLp.ext fun l => ?_)
  have e := congrArg conj (congrFun (congrFun h i) l)
  simpa [Matrix.mul_apply, map_sum] using e

variable {S : MarkedSurface}

/-- **The ratio of periods on other bases of the same subgroups** has the same frame exponent. -/
theorem exists_ratio_of_span_eq (Θ : singularCohomologyB ℤ S.surface.carrier ℤ 1 →+ V)
    (hn : Module.finrank ℂ V = n)
    {a b a' b' : Fin n → singularCohomologyB ℤ S.surface.carrier ℤ 1}
    (ha : LinearIndependent ℤ a) (hb : LinearIndependent ℤ b)
    (hsa : Submodule.span ℤ (Set.range a') = Submodule.span ℤ (Set.range a))
    (hsb : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b))
    (hu : LinearIndependent ℂ fun i => Θ (a i)) {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : ∀ i, Θ (b i) = ∑ j, conj (R i j) • Θ (a j)) :
    ∃ R' : Matrix (Fin n) (Fin n) ℂ, (∀ i, Θ (b' i) = ∑ j, conj (R' i j) • Θ (a' j)) ∧
      frameExponent R' = frameExponent R := by
  let o : OrthonormalBasis (Fin n) ℂ V := (stdOrthonormalBasis ℂ V).reindex (finCongr hn)
  let per : singularCohomologyB ℤ S.surface.carrier ℤ 1 →ₗ[ℤ] (Fin n → ℂ) :=
    ({ toFun := fun a j => conj (o.repr (Θ a) j)
       map_zero' := funext fun j => by simp
       map_add' := fun x y => funext fun j => by simp } : _ →+ (Fin n → ℂ)).toIntLinearMap
  have hper : ∀ x j, per x j = conj (o.repr (Θ x) j) := fun _ _ => rfl
  obtain ⟨U, hU, hUa⟩ := exists_periodMatrix_eq_mul (per := per) ha hsa
  obtain ⟨W, hW, hWb⟩ := exists_periodMatrix_eq_mul (per := per) hb hsb
  have hQ : periodMatrix per b = R * periodMatrix per a := by
    ext i j
    simp [periodMatrix, hper, hR i, Matrix.mul_apply, map_sum]
  have hPdet : (periodMatrix per a).det ≠ 0 := by
    have h := (Module.Basis.is_basis_iff_det o.toBasis).1
      ⟨hu, hu.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans hn.symm)⟩
    have e : periodMatrix per a =
        ((o.toBasis.toMatrix fun i => Θ (a i)).transpose).map (starRingEnd ℂ) := by
      ext i j
      simp [periodMatrix, hper, Module.Basis.toMatrix_apply]
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
    exact (map_ne_zero (starRingEnd ℂ)).2 h.ne_zero
  have hP'det : (periodMatrix per a').det ≠ 0 := by
    rw [hUa, Matrix.det_mul]
    refine mul_ne_zero ?_ hPdet
    rw [toComplex, ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.2 fun h => by rw [h, abs_zero] at hU; exact zero_ne_one hU
  refine ⟨periodMatrix per b' * (periodMatrix per a')⁻¹, eq_sum_conj_smul_of_coord_eq o
    (u := fun i => Θ (a' i)) (v := fun i => Θ (b' i)) ?_, ?_⟩
  · rw [Matrix.mul_assoc]
    exact ((congrArg (periodMatrix per b' * ·)
      (Matrix.nonsing_inv_mul (periodMatrix per a') (isUnit_iff_ne_zero.2 hP'det))).trans
        (Matrix.mul_one _)).symm
  · rw [hWb, hUa, frameExponent_change _ _ hU hW, hQ, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hPdet), Matrix.mul_one]

end FarTopology.ConformalBlocks.FrameCocycle

end
