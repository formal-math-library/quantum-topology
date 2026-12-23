/-
The two discs and the rim of the folded cylinder.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.BandFold
import Canon.Lemmas.Topology.ClosedQuotient
import Canon.Lemmas.Topology.SolidTorusExtension

/-!
# Folding over a cylinder times a circle

The involution `(σ, x) ↦ (-σ, flip x)` of `S¹ × (ℝ × S¹)` is free.  Over a disc of radius `1/4`
around a branch value of `fold` its quotient is a solid torus, with the circles `σ ↦ (σ, x)` as
fibres of type `(-1, 2)`.

## Main results

* `Manifold3.BandFold.exists_rim`: the circle of radius `2` lifts equivariantly.
* `Manifold3.BandFold.exists_disc_chart`: the solid torus over a disc.
-/

open Real Set Function Topology Metric
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.BandFold

/-- The points over `0` and `3 / 4` are fixed. -/
theorem flip_eq_of_fold_eq_zero {x : ℝ × Circle} (h : fold x = 0) : flip x = x := by
  have h0 : fold (0, 1) = 0 := by apply Complex.ext <;> simp [fold]
  have hf : flip (0, (1 : Circle)) = (0, 1) := by simp [flip]
  rcases fold_eq_fold_iff.1 (h0.trans h.symm) with rfl | rfl
  · exact hf
  · rw [hf, hf]

/-- Near `0` the root determines the point. -/
theorem root_inj {x y : ℝ × Circle} (hx : ‖fold x‖ ≤ 1 / 4) (hy : ‖fold y‖ ≤ 1 / 4)
    (h : root x = root y) : x = y := by
  have hsx := root_sq (q := x) (by linarith [re_pos_of_norm_fold_le hx])
  have hsy := root_sq (q := y) (by linarith [re_pos_of_norm_fold_le hy])
  have hf : fold x = fold y :=
    mul_left_cancel₀ (show (-4 : ℂ) ≠ 0 by norm_num) (by rw [← hsx, h, hsy])
  rcases fold_eq_fold_iff.1 hf with e | e
  · exact e.symm
  · rw [e, root_flip] at h
    have h0 : root x = 0 := by linear_combination h / 2
    have hx0 : fold x = 0 := by linear_combination (root x / -4) * h0 - hsx / -4
    rw [e, flip_eq_of_fold_eq_zero hx0]

/-- The rim of the disc of radius `2`, as an equivariant parametrisation of the circle. -/
theorem exists_rim : ∃ η : Circle ≃ₜ Circle,
    (∀ v, fold (height v, v) = 2 * (η v : ℂ)) ∧ ∀ v, η v⁻¹ = (η v)⁻¹ := by
  have hn : ∀ v, ‖fold (height v, v)‖ = 2 := fun v =>
    (norm_fold_eq_two_iff _).2 (abs_of_pos (height_pos v))
  let g : Circle → Circle := fun v => ⟨fold (height v, v) / 2, by
    show _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, hn]
    norm_num⟩
  have hg : ∀ v, fold (height v, v) = 2 * (g v : ℂ) := fun v => by
    show _ = 2 * (fold (height v, v) / 2)
    ring
  have hgc : Continuous g :=
    ((continuous_fold.comp (continuous_height.prodMk continuous_id)).div_const 2).subtype_mk _
  have hgb : Bijective g := by
    refine ⟨fun v w h => ?_, fun u => ?_⟩
    · have hf : fold (height v, v) = fold (height w, w) := by rw [hg, hg, h]
      rcases fold_eq_fold_iff.1 hf with e | e
      · exact (congrArg Prod.snd e).symm
      · have h1 : height w = -height v := congrArg Prod.fst e
        linarith [height_pos v, height_pos w]
    · obtain ⟨⟨T, v⟩, hT⟩ := fold_surjective (2 * (u : ℂ))
      have h2 : |T| = height v := by
        refine (norm_fold_eq_two_iff (T, v)).1 ?_
        rw [hT]
        simp [Circle.norm_coe]
      rcases (abs_eq (height_pos v).le).1 h2 with h | h
      · refine ⟨v, Circle.ext (mul_left_cancel₀ two_ne_zero ?_)⟩
        rw [← hg, ← hT, h]
      · refine ⟨v⁻¹, Circle.ext (mul_left_cancel₀ two_ne_zero ?_)⟩
        rw [← hg, ← hT, height_inv, show (height v, v⁻¹) = flip (T, v) by simp [flip, h], fold_flip]
  refine ⟨hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb), hg, fun v => ?_⟩
  refine Circle.ext (mul_left_cancel₀ two_ne_zero ?_)
  show 2 * (g v⁻¹ : ℂ) = 2 * ((g v)⁻¹ : Circle)
  rw [Circle.coe_inv_eq_conj, ← hg, height_inv, fold_inv, hg, map_mul, map_ofNat]

/-- **The solid torus over a disc.**  Let `μ` commute with the involution and carry the disc of
radius `1/4` around `c` to the one around `0`, as multiplication by `-ω ^ 2` in the plane. Over
the disc around `c` the quotient by `(σ, x) ↦ (-σ, flip x)` is a solid torus, in which the boundary
point `(z, w)` lies over `c + (z ^ 2 w)⁻¹ / 4`. -/
theorem exists_disc_chart {M : Type*} [TopologicalSpace M] [T2Space M] {c : ℂ} {ω : Circle}
    {μ : ℝ × Circle → ℝ × Circle} (hμc : Continuous μ) (hμμ : Involutive μ)
    (hμf : ∀ x, μ (flip x) = flip (μ x))
    (hfold : ∀ x, (ω : ℂ) ^ 2 * (fold x - c) = -fold (μ x))
    {Q : Circle × (ℝ × Circle) → M} (hQc : Continuous Q)
    (hQ : ∀ x y : Circle × (ℝ × Circle), ‖fold x.2 - c‖ ≤ 1 / 4 → ‖fold y.2 - c‖ ≤ 1 / 4 →
      (Q x = Q y ↔ y = x ∨ y = (-x.1, flip x.2))) :
    ∃ φ : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding φ ∧
      (∀ x : Circle × (ℝ × Circle), ‖fold x.2 - c‖ ≤ 1 / 4 → Q x ∈ range φ) ∧
      ∀ a, ∃ x : Circle × (ℝ × Circle), φ a = Q x ∧
        4 * conj (fold x.2 - c) = (a.1 : ℂ) ^ 2 * (a.2 : ℂ) := by
  have hnorm : ∀ x, ‖fold (μ x)‖ = ‖fold x - c‖ := fun x => by
    rw [← norm_neg, ← hfold, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  set X : Set (Circle × (ℝ × Circle)) := {x | ‖fold x.2 - c‖ ≤ 1 / 4} with hX
  have hre : ∀ x ∈ X, -1 < ((μ x.2).2 : ℂ).re := fun x hx => by
    have := re_pos_of_norm_fold_le (q := μ x.2) (by rw [hnorm]; exact hx)
    linarith
  have hsq : ∀ x ∈ X, root (μ x.2) ^ 2 = -4 * fold (μ x.2) := fun x hx => root_sq (hre x hx)
  have hX' : IsCompact X := by
    obtain ⟨H, hH⟩ := (isCompact_univ.image continuous_height).bddAbove
    refine ((isCompact_univ.prod ((isCompact_Icc (a := -H) (b := H)).prod isCompact_univ)).image
      (continuous_fst.prodMk (hμc.comp continuous_snd))).of_isClosed_subset
      (isClosed_le (((continuous_fold.comp continuous_snd).sub continuous_const).norm)
        continuous_const) fun x (hx : ‖fold x.2 - c‖ ≤ 1 / 4) => ?_
    refine ⟨(x.1, μ x.2), ⟨trivial, ?_, trivial⟩, by simp [hμμ x.2]⟩
    have h1 : |(μ x.2).1| ≤ height (μ x.2).2 :=
      (norm_fold_le_two_iff _).1 ((hnorm _).le.trans (hx.trans (by norm_num)))
    exact abs_le.1 (h1.trans (hH (mem_image_of_mem _ (mem_univ _))))
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX'
  let F : X → closedBall (0 : ℂ) 1 × Circle := fun x =>
    (⟨((ω * x.1.1 : Circle) : ℂ) * conj (root (μ x.1.2)), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]
      have h := congrArg norm (hsq x.1 x.2)
      rw [norm_pow, norm_mul, hnorm] at h
      norm_num at h
      have h2 : ‖fold x.1.2 - c‖ ≤ 1 / 4 := x.2
      nlinarith [norm_nonneg (root (μ x.1.2))]⟩, (x.1.1 * x.1.1)⁻¹)
  have hFc : Continuous F := by
    have hr : Continuous fun x : X => root (μ x.1.2) := continuousOn_root.comp_continuous
      (hμc.comp (continuous_snd.comp continuous_subtype_val)) fun x => hre x.1 x.2
    have hσ : Continuous fun x : X => x.1.1 := continuous_fst.comp continuous_subtype_val
    exact ((continuous_subtype_val.comp (continuous_const.mul hσ)).mul
      (Complex.continuous_conj.comp hr) |>.subtype_mk _).prodMk (hσ.mul hσ).inv
  have hFs : Surjective F := by
    rintro ⟨⟨z, hz⟩, w⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective w⁻¹
    let σ := Circle.exp (s / 2)
    have hσ : σ * σ = w⁻¹ := by rw [← Circle.exp_add, ← hs]; ring_nf
    set r : ℂ := conj (((ω * σ)⁻¹ : Circle) * z) with hr
    obtain ⟨y, hy⟩ := fold_surjective (-(r ^ 2) / 4)
    have hrn : ‖r‖ ≤ 1 := by
      rw [hr, Complex.norm_conj, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 hz
    have hyn : ‖fold y‖ ≤ 1 / 4 := by
      rw [hy, norm_div, norm_neg, norm_pow]
      norm_num
      nlinarith [norm_nonneg r]
    obtain ⟨y', hy', hyr⟩ : ∃ y', ‖fold y'‖ ≤ 1 / 4 ∧ root y' = r := by
      have h := root_sq (q := y) (by linarith [re_pos_of_norm_fold_le hyn])
      rw [hy, show -4 * (-(r ^ 2) / 4) = r ^ 2 by ring, sq_eq_sq_iff_eq_or_eq_neg] at h
      rcases h with h | h
      · exact ⟨y, hyn, h⟩
      · exact ⟨flip y, by rwa [fold_flip], by rw [root_flip, h, neg_neg]⟩
    refine ⟨⟨(σ, μ y'), ?_⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · show ‖fold (μ y') - c‖ ≤ 1 / 4
      rwa [← hnorm, hμμ y']
    · show ((ω * σ : Circle) : ℂ) * conj (root (μ (μ y'))) = z
      rw [hμμ y', hyr, hr, Complex.conj_conj, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one, one_mul]
    · show (σ * σ)⁻¹ = w
      rw [hσ, inv_inv]
  have hker : ∀ x y : X, F x = F y ↔ Q x.1 = Q y.1 := by
    rintro ⟨⟨σ, x⟩, hx⟩ ⟨⟨σ', y⟩, hy⟩
    rw [hQ _ _ hx hy]
    simp only [F, Prod.mk.injEq, Subtype.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : (σ : ℂ) * σ = σ' * σ' := by
        rw [← Circle.coe_mul, ← Circle.coe_mul, inv_inj.1 h2]
      have hx' : ‖fold (μ x)‖ ≤ 1 / 4 := (hnorm x).trans_le hx
      have hy' : ‖fold (μ y)‖ ≤ 1 / 4 := (hnorm y).trans_le hy
      rcases mul_self_eq_mul_self_iff.1 h2' with e | e
      · obtain rfl : σ = σ' := Circle.ext e
        have h3 := congrArg conj (mul_left_cancel₀ (Circle.coe_ne_zero _) h1)
        rw [Complex.conj_conj, Complex.conj_conj] at h3
        exact Or.inl ⟨rfl, hμμ.injective (root_inj hy' hx' h3.symm)⟩
      · right
        obtain rfl : σ' = -σ := Circle.ext (by simp [e])
        refine ⟨rfl, hμμ.injective ?_⟩
        rw [hμf]
        refine root_inj hy' (by rwa [fold_flip]) ?_
        have h3 := congrArg conj h1
        simp only [map_mul, Complex.conj_conj] at h3
        rw [root_flip]
        refine mul_left_cancel₀ (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2
          (Circle.coe_ne_zero (ω * σ))) (show (-1 : ℂ) ≠ 0 by norm_num)) ?_
        simp only [Circle.coe_mul] at h3 ⊢
        have hn : ((-σ : Circle) : ℂ) = -(σ : ℂ) := rfl
        rw [hn] at h3
        simp only [map_mul, map_neg] at h3 ⊢
        linear_combination -h3
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · refine ⟨?_, by simp⟩
        rw [hμf, root_flip]
        simp
  have hQX : Continuous fun x : X => Q x.1 := hQc.comp continuous_subtype_val
  obtain ⟨φ, hφ, hφF⟩ := Manifold3.exists_isClosedEmbedding_of_isQuotientMap
    (hFc.isClosedMap.isQuotientMap hFc hFs) hQX hQX.isClosedMap hker
  refine ⟨φ, hφ, fun x hx => ⟨_, hφF ⟨x, hx⟩⟩, fun a => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hFs a
  refine ⟨x, hφF _, ?_⟩
  show 4 * conj (fold x.2 - c) =
    (((ω * x.1 : Circle) : ℂ) * conj (root (μ x.2))) ^ 2 * (((x.1 * x.1)⁻¹ : Circle) : ℂ)
  rw [mul_pow, ← map_pow, hsq x hx, map_mul, map_neg, map_ofNat]
  have h := congrArg conj (hfold x.2)
  simp only [map_mul, map_pow, map_neg] at h
  have hω : (ω : ℂ) * conj (ω : ℂ) = 1 := by rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]; simp
  have hσ : ((x.1 : ℂ) ^ 2) * (((x.1 * x.1)⁻¹ : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_pow, ← Circle.coe_mul, sq, mul_inv_cancel, Circle.coe_one]
  simp only [Circle.coe_mul] at hσ ⊢
  linear_combination (4 * (ω : ℂ) ^ 2 * conj (fold (μ x.2))) * hσ + (4 * (ω : ℂ) ^ 2) * h -
    4 * conj (fold x.2 - c) * ((ω : ℂ) * conj (ω : ℂ) + 1) * hω

end Manifold3.BandFold

end
