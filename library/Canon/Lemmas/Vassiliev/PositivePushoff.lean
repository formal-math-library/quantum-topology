/-
Positive complete resolutions of a singular knot by push-offs of one curve along a vertical
regular direction.
-/
import Canon.Lemmas.Vassiliev.ResolutionDiagram
import Canon.Lemmas.Vassiliev.SignedResolution
import Canon.Vassiliev.Symbol

/-!
# Positive resolutions by vertical push-offs

A singular knot `K` in `ℝ³` with `k` double points can be turned, by a linear isometry `A` that
is the end of a path of rotations, so that the vertical direction is regular for its curve
`κ = A ∘ K`.  The knots `κ + (∑ l, ± ζ l) • e₃`, in which the first branch through the `l`-th
double point is pushed up or down by a bump function `ζ l` supported in an arbitrarily short
window around its parameter, then represent a *positive* complete resolution of `K`: the branch is
pushed up at the positive corner exactly when the velocities of the two branches and the vertical
vector form a positive basis.

## Main results

* `Knot.tripleProduct_map`: the triple product of the images of three vectors under a linear map.
* `Knot.exists_isometry_apply_eq_vertical_pos`: the rotation carrying a unit vector to the
  vertical one preserves the orientation.
* `Vassiliev.IsSingCurve.map_isometry`, `Vassiliev.IsRegularDir.map_isometry`: singular curves and
  their regular directions under a linear isometry.
* `Vassiliev.exists_window_off_crossings`: short windows around the first parameters of the double
  points avoid the other parameters of double points and of crossings of the projection.
* `Vassiliev.exists_isPositiveResolution_pushoff`: the positive resolution by vertical push-offs.
-/

open scoped Manifold ContDiff

namespace Knot

/-! ### The triple product and orientation -/

/-- The triple product with the vertical unit vector as third vector. -/
theorem tripleProduct_single_two (v w : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct v w (EuclideanSpace.single 2 1) = v 0 * w 1 - v 1 * w 0 := by
  rw [Vassiliev.tripleProduct_eq]
  simp

/-- The standard basis has triple product one. -/
theorem tripleProduct_basis :
    tripleProduct (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 (1 : ℝ)) = 1 := by
  rw [Vassiliev.tripleProduct_eq]
  simp

/-- The triple product of the images of three vectors under a linear map is the triple product
of the vectors, multiplied by the triple product of the images of the standard basis. -/
theorem tripleProduct_map
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct (A x) (A y) (A z) =
      tripleProduct (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
        (A (EuclideanSpace.single 2 1)) * tripleProduct x y z := by
  have hdec : ∀ v : EuclideanSpace ℝ (Fin 3), v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) + v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    intro v
    ext i
    fin_cases i <;> simp
  have hA : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      (A v) i = v 0 * A (EuclideanSpace.single 0 1) i + v 1 * A (EuclideanSpace.single 1 1) i +
        v 2 * A (EuclideanSpace.single 2 1) i := by
    intro v i
    conv_lhs => rw [hdec v]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Vassiliev.tripleProduct_eq]
  rw [hA x 0, hA x 1, hA x 2, hA y 0, hA y 1, hA y 2, hA z 0, hA z 1, hA z 2]
  ring

/-- The images of the standard basis under a linear isometry have nonzero triple product. -/
theorem tripleProduct_isometry_ne_zero
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    tripleProduct (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
      (A (EuclideanSpace.single 2 1)) ≠ 0 := by
  intro h
  have h1 := tripleProduct_map A.symm.toLinearEquiv.toLinearMap (A (EuclideanSpace.single 0 1))
    (A (EuclideanSpace.single 1 1)) (A (EuclideanSpace.single 2 1))
  rw [h, mul_zero] at h1
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply] at h1
  rw [tripleProduct_basis] at h1
  exact one_ne_zero h1

/-- The end of a continuous path of linear isometries of `ℝ³` that starts at the identity
preserves the orientation. -/
theorem tripleProduct_isometry_path_pos
    (R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    (hR : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) => R q.1 q.2) :
    0 < tripleProduct (R 1 (EuclideanSpace.single 0 1)) (R 1 (EuclideanSpace.single 1 1))
      (R 1 (EuclideanSpace.single 2 1)) := by
  have hc : ∀ v : EuclideanSpace ℝ (Fin 3), Continuous fun u : ℝ => R u v := fun v =>
    hR.comp (continuous_id.prodMk continuous_const)
  have hf : Continuous fun u : ℝ => tripleProduct (R u (EuclideanSpace.single 0 1))
      (R u (EuclideanSpace.single 1 1)) (R u (EuclideanSpace.single 2 1)) :=
    Vassiliev.continuous_tripleProduct (hc _) (hc _) (hc _)
  by_contra hneg
  have hmem : (0 : ℝ) ∈ Set.Icc
      (tripleProduct (R 1 (EuclideanSpace.single 0 1)) (R 1 (EuclideanSpace.single 1 1))
        (R 1 (EuclideanSpace.single 2 1)))
      (tripleProduct (R 0 (EuclideanSpace.single 0 1)) (R 0 (EuclideanSpace.single 1 1))
        (R 0 (EuclideanSpace.single 2 1))) := by
    refine ⟨not_lt.1 hneg, ?_⟩
    rw [h0]
    simp only [LinearIsometryEquiv.coe_refl, id_eq]
    rw [tripleProduct_basis]
    exact zero_le_one
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn hmem
  exact tripleProduct_isometry_ne_zero (R u) hu

/-- Every unit vector of `ℝ³` is carried to the vertical unit vector `(0, 0, 1)` by a linear
isometry that preserves the orientation and under which every link is isotopic to its image. -/
theorem exists_isometry_apply_eq_vertical_pos (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      A v = EuclideanSpace.single 2 1 ∧
      0 < tripleProduct (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
        (A (EuclideanSpace.single 2 1)) ∧
      ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        L.IsotopicB (L.mapEquiv A.toContinuousLinearEquiv) := by
  have he : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hw : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  by_cases hne : v = -EuclideanSpace.single 2 1
  · have h1 : v ≠ -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      rw [hne]
      intro h
      have h2 := congrFun (congrArg WithLp.ofLp h) 0
      simp at h2
    have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠
        -EuclideanSpace.single 2 1 := by
      intro h
      have h2 := congrFun (congrArg WithLp.ofLp h) 0
      simp at h2
    obtain ⟨R₁, h10, h11, h1s, -, -⟩ := InnerProductGeometry.exists_rotation_path hw hv h1
    obtain ⟨R₂, h20, h21, h2s, -, -⟩ := InnerProductGeometry.exists_rotation_path he hw h2
    refine ⟨(R₁ 1).trans (R₂ 1), ?_, ?_, fun L => ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, h11, h21]
    · have p1 := tripleProduct_isometry_path_pos R₁ h10 h1s.continuous
      have p2 := tripleProduct_isometry_path_pos R₂ h20 h2s.continuous
      have h3 := tripleProduct_map (R₂ 1).toLinearEquiv.toLinearMap
        (R₁ 1 (EuclideanSpace.single 0 1)) (R₁ 1 (EuclideanSpace.single 1 1))
        (R₁ 1 (EuclideanSpace.single 2 1))
      simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at h3
      simp only [LinearIsometryEquiv.trans_apply]
      rw [h3]
      exact mul_pos p2 p1
    · have i1 := L.isotopic_mapEquiv_of_isometry_path R₁ h10 h1s
      have i2 := (L.mapEquiv (R₁ 1).toContinuousLinearEquiv).isotopic_mapEquiv_of_isometry_path
        R₂ h20 h2s
      exact i1.trans i2
  · obtain ⟨R, h0, h1, hs, -, -⟩ := InnerProductGeometry.exists_rotation_path he hv hne
    exact ⟨R 1, h1, tripleProduct_isometry_path_pos R h0 hs.continuous,
      fun L => L.isotopic_mapEquiv_of_isometry_path R h0 hs⟩

end Knot

namespace Vassiliev

open Knot

variable {k : ℕ}

/-! ### Singular curves under a linear isometry -/

/-- The velocity of the image of a curve under a linear isometry. -/
theorem deriv_isometry_comp (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : Differentiable ℝ κ) (t : ℝ) :
    deriv (fun t => A (κ t)) t = A (deriv κ t) :=
  (A.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (hκ t).hasDerivAt).deriv

/-- The images of linearly independent vectors under a linear isometry are linearly
independent. -/
theorem linearIndependent_isometry_pair
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {v w : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![A v, A w] := by
  have e : ![A v, A w] = ⇑A.toLinearEquiv.toLinearMap ∘ ![v, w] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h.map' A.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.2 A.injective)

/-- The images of three linearly independent vectors under a linear isometry are linearly
independent. -/
theorem linearIndependent_isometry_triple
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {v w z : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![v, w, z]) :
    LinearIndependent ℝ ![A v, A w, A z] := by
  have e : ![A v, A w, A z] = ⇑A.toLinearEquiv.toLinearMap ∘ ![v, w, z] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact h.map' A.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.2 A.injective)

/-- The image of a singular closed curve under a linear isometry is a singular closed curve with
the double points at the same parameters. -/
theorem IsSingCurve.map_isometry {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsSingCurve (fun t => A (κ t)) a b := by
  have hd : Differentiable ℝ κ := hκ.1.differentiable (by simp)
  refine ⟨A.toContinuousLinearEquiv.contDiff.comp hκ.1, fun t => ?_, fun s t => ?_, fun j => ?_⟩
  · rw [deriv_isometry_comp A hd]
    exact fun h => hκ.2.1 t (A.injective (h.trans (map_zero A).symm))
  · rw [← hκ.2.2.1 s t]
    exact A.injective.eq_iff
  · rw [deriv_isometry_comp A hd, deriv_isometry_comp A hd]
    exact linearIndependent_isometry_pair A (hκ.2.2.2 j)

/-- A linear isometry carries a regular direction of a singular closed curve to a regular
direction of the image of the curve. -/
theorem IsRegularDir.map_isometry {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) (hd : Differentiable ℝ κ)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsRegularDir (fun t => A (κ t)) a b (A e) := by
  have hsub : ∀ (s t r : ℝ), A (κ s) - A (κ t) = r • A e ↔ κ s - κ t = r • e := by
    intro s t r
    rw [← map_sub, ← map_smul]
    exact A.injective.eq_iff
  refine ⟨fun t => ?_, fun j => ?_, fun s t r hr h => ?_, fun s j r hr h => ?_,
    fun s t u r r' hr hr' hrr h h' => ?_⟩
  · rw [deriv_isometry_comp A hd]
    exact linearIndependent_isometry_pair A (he.1 t)
  · rw [deriv_isometry_comp A hd, deriv_isometry_comp A hd]
    exact linearIndependent_isometry_triple A (he.2.1 j)
  · rw [deriv_isometry_comp A hd, deriv_isometry_comp A hd]
    exact linearIndependent_isometry_triple A (he.2.2.1 s t r hr ((hsub s t r).1 h))
  · exact he.2.2.2.1 s j r hr ((hsub _ _ r).1 h)
  · exact he.2.2.2.2 s t u r r' hr hr' hrr ((hsub s t r).1 h) ((hsub t u r').1 h')

/-! ### Short windows around the double points -/

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ x ∈ S, 0 < f x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, ρ ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x S hx ih =>
    obtain ⟨ρ, hρ, h⟩ := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
    refine ⟨min ρ (f x), lt_min hρ (hf x (Finset.mem_insert_self x S)), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h y hy)

/-- **Short windows off the crossings.** For a regular direction `e` of a singular closed curve
there is a width `δ₀` such that functions `ζ l` that vanish outside the windows of half-width `δ₀`
around the first parameters `a l` of the double points vanish at the other parameters of double
points and at all parameters of pairs of points of the curve that differ by a nonzero multiple
of `e`. -/
theorem exists_window_off_crossings {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) (hab : IsChordParams a b) {e : EuclideanSpace ℝ (Fin 3)}
    (he : IsRegularDir κ a b e) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ζ : Fin k → ℝ → ℝ,
      (∀ l t, ζ l t ≠ 0 → ∃ m : ℤ, |t - a l - m * (2 * Real.pi)| < δ₀) →
      (∀ l j, j ≠ l → ζ l (a j) = 0) ∧ (∀ l j, ζ l (b j) = 0) ∧
      ∀ (l : Fin k) (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → ζ l s = 0 ∧ ζ l t = 0 := by
  classical
  obtain ⟨C, hC, hCall⟩ := exists_finset_crossings hκ he
  -- the parameters to avoid, and the windows
  set B : Finset ℝ := Finset.univ.image b ∪ C.image Prod.fst ∪ C.image Prod.snd with hB
  have hBa : ∀ x ∈ B, ∀ l, ¬ SamePt x (a l) := by
    intro x hx l
    simp only [hB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨j, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact fun h => hab.2.2 l j h.symm
    · obtain ⟨r, hr, hcr⟩ := hC c hc
      intro h
      refine he.2.2.2.1 c.2 l (-r) (neg_ne_zero.2 hr) ?_
      rw [← h.apply_eq hκ.periodic, neg_smul, ← hcr]
      abel
    · obtain ⟨r, hr, hcr⟩ := hC c hc
      intro h
      refine he.2.2.2.1 c.1 l r hr ?_
      rw [← h.apply_eq hκ.periodic]
      exact hcr
  have hsep : ∀ p : ℝ × Fin k, ¬ SamePt p.1 (a p.2) →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ m : ℤ, ρ ≤ |p.1 - a p.2 - m * (2 * Real.pi)| := fun p hp =>
    Pushoff.exists_pos_le_abs_sub_int_mul fun m hm => hp ⟨m, hm⟩
  have hex : ∀ p : ℝ × Fin k, ∃ ρ : ℝ, 0 < ρ ∧
      (¬ SamePt p.1 (a p.2) → ∀ m : ℤ, ρ ≤ |p.1 - a p.2 - m * (2 * Real.pi)|) := by
    intro p
    by_cases hp : SamePt p.1 (a p.2)
    · exact ⟨1, one_pos, fun h => absurd hp h⟩
    · obtain ⟨ρ, hρ, h⟩ := hsep p hp
      exact ⟨ρ, hρ, fun _ => h⟩
  choose ρ hρ hρle using hex
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_forall_le
    ((B ∪ Finset.univ.image a) ×ˢ (Finset.univ : Finset (Fin k))) ρ fun p _ => hρ p
  refine ⟨δ₀, hδ₀, fun ζ hζ => ?_⟩
  have hzero : ∀ (l : Fin k) (x : ℝ), x ∈ B ∪ Finset.univ.image a → ¬ SamePt x (a l) →
      ∀ s, SamePt s x → ζ l s = 0 := by
    intro l x hx hne s hs
    by_contra h0
    obtain ⟨m, hm⟩ := hζ l s h0
    obtain ⟨m', hm'⟩ := hs
    have h1 := hρle (x, l) hne (m - m')
    have h2 := hδ₀le (x, l) (Finset.mem_product.2 ⟨hx, Finset.mem_univ l⟩)
    have h3 : s - a l - m * (2 * Real.pi) = x - a l - ((m - m' : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linear_combination hm'
    rw [h3] at hm
    linarith
  refine ⟨fun l j hj => ?_, fun l j => ?_, fun l s t r hr hst => ?_⟩
  · refine hzero l (a j) (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ j)))
      (fun h => hj (hab.1 j l h)) _ (SamePt.refl _)
  · have hb : b j ∈ B := by
      simp only [hB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨j, rfl⟩)
    exact hzero l (b j) (Finset.mem_union_left _ hb) (hBa _ hb l) _ (SamePt.refl _)
  · obtain ⟨c, hc, hs, ht⟩ := hCall s t r hr hst
    have h1 : c.1 ∈ B := by
      simp only [hB, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
    have h2 : c.2 ∈ B := by
      simp only [hB, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨c, hc, rfl⟩
    exact ⟨hzero l c.1 (Finset.mem_union_left _ h1) (hBa _ h1 l) s hs,
      hzero l c.2 (Finset.mem_union_left _ h2) (hBa _ h2 l) t ht⟩

/-- The periodic bump takes its values in the unit interval. -/
theorem Pushoff.bump_mem_Icc (r c x : ℝ) : Pushoff.bump r c x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The periodic bump vanishes outside the windows of half-width `3r` around its centres. -/
theorem Pushoff.exists_abs_lt_of_bump_ne_zero {r c x : ℝ} (hr : 0 < r)
    (h : Pushoff.bump r c x ≠ 0) : ∃ m : ℤ, |x - c - m * (2 * Real.pi)| < 3 * r := by
  by_contra hne
  exact h (Pushoff.bump_eq_zero hr fun m => not_lt.1 fun hm => hne ⟨m, hm⟩)

end Vassiliev

namespace Vassiliev

open Knot

variable {k : ℕ}

/-! ### The positive resolution by vertical push-offs -/

/-- The triple product on the walls at the centre of the push-off family of
`Vassiliev.isUnfolding_add_height`: that of the velocities of the two branches through the
double point and of the direction of the push-off. -/
theorem wallTriple_add_height_zero
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    (e : EuclideanSpace ℝ (Fin 3)) {ζ : Fin k → ℝ → ℝ}
    (h3 : ∀ l, ζ l (K.branch l true).2 = 1)
    (h4 : ∀ l j, j ≠ l → ζ l (K.branch j true).2 = 0) (h5 : ∀ l j, ζ l (K.branch j false).2 = 0)
    (j : Fin k) :
    wallTriple (fun u (_ : Fin 1) t => K 0 t + (∑ l, u l * ζ l t) • e) K.branch j 0 =
      tripleProduct (deriv (K 0) (K.branch j true).2) (deriv (K 0) (K.branch j false).2) e := by
  have hG0 : (fun t => K 0 t + (∑ l, (0 : Fin k → ℝ) l * ζ l t) • e) = K 0 := by
    funext t
    simp
  have d1 : deriv (fun s : ℝ => K 0 (K.branch j true).2 +
      (∑ l, Function.update (0 : Fin k → ℝ) j s l * ζ l (K.branch j true).2) • e) 0 = e := by
    have h7 : (fun s : ℝ => K 0 (K.branch j true).2 +
        (∑ l, Function.update (0 : Fin k → ℝ) j s l * ζ l (K.branch j true).2) • e) =
        fun s : ℝ => K 0 (K.branch j true).2 + s • e := by
      funext s
      rw [sum_mul_bump_eq h3 h4, Function.update_self]
    rw [h7]
    have h8 := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (K 0 (K.branch j true).2)
    rw [one_smul] at h8
    exact h8.deriv
  have d2 : deriv (fun s : ℝ => K 0 (K.branch j false).2 +
      (∑ l, Function.update (0 : Fin k → ℝ) j s l * ζ l (K.branch j false).2) • e) 0 = 0 := by
    have h7 : (fun s : ℝ => K 0 (K.branch j false).2 +
        (∑ l, Function.update (0 : Fin k → ℝ) j s l * ζ l (K.branch j false).2) • e) =
        fun _ : ℝ => K 0 (K.branch j false).2 := by
      funext s
      rw [Finset.sum_eq_zero fun l _ => by rw [h5, mul_zero], zero_smul, add_zero]
    rw [h7, deriv_const]
  show tripleProduct
    (deriv (fun t => K 0 t + (∑ l, (0 : Fin k → ℝ) l * ζ l t) • e) (K.branch j true).2)
    (deriv (fun t => K 0 t + (∑ l, (0 : Fin k → ℝ) l * ζ l t) • e) (K.branch j false).2)
    (deriv (fun s : ℝ => K 0 (K.branch j true).2 +
        (∑ l, Function.update (0 : Fin k → ℝ) j s l * ζ l (K.branch j true).2) • e) 0 -
      deriv (fun s : ℝ => K 0 (K.branch j false).2 +
        (∑ l, Function.update (0 : Fin k → ℝ) j s l * ζ l (K.branch j false).2) • e) 0) = _
  rw [hG0, d1, d2, sub_zero]

/-- **A positive resolution by vertical push-offs.** Every singular knot `K` in `ℝ³` with `k`
double points is carried by a linear isometry `A`, under which every link is isotopic to its
image, to a singular curve `κ = A ∘ K` for which the vertical direction is regular.  Let `up j`
say whether the velocities of the two branches of `κ` through the `j`-th double point and the
vertical unit vector form a positive basis.  Then for every `δ > 0` there are a positive complete
resolution `T` of `K` and periodic bump functions `ζ l` with values in `[0, 1]`, equal to `1` at
the first parameter of the `l`-th double point and vanishing outside the window of half-width `δ`
around it, such that the knot `T ε` is isotopic to a knot with the curve
`κ + (∑ l, ± ζ l) • e₃`, the sign being `+` exactly when `ε l = up l`. -/
theorem exists_isPositiveResolution_pushoff
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (up : Fin k → Bool),
      IsSingCurve (fun t => A (K 0 t)) (fun j => (K.branch j true).2)
        (fun j => (K.branch j false).2) ∧
      IsRegularDir (fun t => A (K 0 t)) (fun j => (K.branch j true).2)
        (fun j => (K.branch j false).2) (EuclideanSpace.single 2 1) ∧
      (∀ j, up j = true ↔ 0 < tripleProduct (deriv (fun t => A (K 0 t)) (K.branch j true).2)
        (deriv (fun t => A (K 0 t)) (K.branch j false).2) (EuclideanSpace.single 2 1)) ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ (T : (Fin k → Bool) →
            Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (ζ : Fin k → ℝ → ℝ),
          K.IsPositiveResolution T ∧ (∀ l, ContDiff ℝ ∞ (ζ l)) ∧
          (∀ l t, ζ l (t + 2 * Real.pi) = ζ l t) ∧ (∀ l, ζ l (K.branch l true).2 = 1) ∧
          (∀ l t, ζ l t ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ l t, ζ l t ≠ 0 → ∃ m : ℤ, |t - (K.branch l true).2 - m * (2 * Real.pi)| < δ) ∧
          ∀ ε, ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            (T ε).IsotopicB L ∧ ∀ t, L 0 t = A (K 0 t) +
              (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) •
                EuclideanSpace.single 2 (1 : ℝ) := by
  classical
  have hκ := isSingCurve_singularLink K
  have hab := isChordParams_branch K
  have hd : Differentiable ℝ (K 0) := hκ.1.differentiable (by simp)
  obtain ⟨e, he1, he⟩ := exists_isRegularDir hκ
  obtain ⟨A, hA, hApos, hiso⟩ := exists_isometry_apply_eq_vertical_pos e he1
  obtain ⟨δ₀, hδ₀, hwin⟩ := exists_window_off_crossings hκ hab he
  -- the signs of the double points
  set tp : Fin k → ℝ := fun j =>
    tripleProduct (deriv (K 0) (K.branch j true).2) (deriv (K 0) (K.branch j false).2) e with htp
  have htp0 : ∀ j, tp j ≠ 0 := fun j => tripleProduct_ne_zero_of_linearIndependent (he.2.1 j)
  refine ⟨A, fun j => decide (0 < tp j), hκ.map_isometry A, ?_, fun j => ?_, fun δ hδ => ?_⟩
  · have h := he.map_isometry hd A
    rwa [hA] at h
  · rw [deriv_isometry_comp A hd, deriv_isometry_comp A hd, ← hA]
    have h3 := tripleProduct_map A.toLinearEquiv.toLinearMap (deriv (K 0) (K.branch j true).2)
      (deriv (K 0) (K.branch j false).2) e
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at h3
    rw [h3, decide_eq_true_iff]
    exact (mul_pos_iff_of_pos_left hApos).symm
  · -- the bumps
    have hmin : 0 < min δ δ₀ := lt_min hδ hδ₀
    set r : ℝ := min δ δ₀ / 3 with hr
    have hr0 : 0 < r := by positivity
    set ζ : Fin k → ℝ → ℝ := fun l => Pushoff.bump r (K.branch l true).2 with hζ
    have z1 : ∀ l, ContDiff ℝ ∞ (ζ l) := fun l => Pushoff.contDiff_bump _ _
    have z2 : ∀ l t, ζ l (t + 2 * Real.pi) = ζ l t := fun l t => by
      have h := Pushoff.bump_add_int_mul r (K.branch l true).2 t 1
      simpa using h
    have z3 : ∀ l, ζ l (K.branch l true).2 = 1 := fun l => Pushoff.bump_center _ _
    have zsupp : ∀ l t, ζ l t ≠ 0 →
        ∃ m : ℤ, |t - (K.branch l true).2 - m * (2 * Real.pi)| < min δ δ₀ := by
      intro l t h
      obtain ⟨m, hm⟩ := Pushoff.exists_abs_lt_of_bump_ne_zero hr0 h
      refine ⟨m, lt_of_lt_of_eq hm ?_⟩
      rw [hr]
      ring
    obtain ⟨z4, z5, z6⟩ := hwin ζ fun l t h => by
      obtain ⟨m, hm⟩ := zsupp l t h
      exact ⟨m, hm.trans_le (min_le_right _ _)⟩
    have hG := isUnfolding_add_height K he z1 z2 z3 z4 z5 z6
    -- the walls are made positive by reversing coordinates
    set σ : Fin k → Bool := fun j => decide (tp j < 0) with hσ
    have hGc := hG.isCurveUnfolding.comp_negCoords σ
    have hF := MarkedSingularLink.isUnfolding_of_isCurveUnfolding hGc
    have hpos := hGc.wallTriple_pos fun j => by
      have hw := wallTriple_comp_negCoords
        (fun u (_ : Fin 1) t => K 0 t + (∑ l, u l * ζ l t) • e) K.branch σ j 0
      rw [negCoords_zero, wallTriple_add_height_zero K e z3 z4 z5 j] at hw
      refine lt_of_lt_of_eq ?_ hw.symm
      show 0 < (if σ j = true then (-1 : ℝ) else 1) * tp j
      by_cases hj : tp j < 0
      · rw [if_pos (by simp [hσ, hj])]
        linarith
      · rw [if_neg (by simp [hσ, hj])]
        have := lt_of_le_of_ne (not_lt.1 hj) (htp0 j).symm
        linarith
    refine ⟨fun ε => hF.link (fun j => if ε j then 1 else -1)
        (MarkedSingularLink.IsUnfolding.corner_ne_zero ε), ζ,
      ⟨_, hF, fun u j hu => ?_, fun ε i t => rfl⟩, z1, z2, z3,
      fun l t => Pushoff.bump_mem_Icc _ _ _, fun l t h => ?_, fun ε =>
        ⟨(hF.link _ (MarkedSingularLink.IsUnfolding.corner_ne_zero ε)).mapEquiv
          A.toContinuousLinearEquiv, hiso _, fun t => ?_⟩⟩
    · exact lt_of_lt_of_eq (hpos u j hu) (MarkedSingularLink.wallTriple_eq_velocity
        (fun u (_ : Fin 1) t => K 0 t + (∑ l, negCoords σ u l * ζ l t) • e) K.branch j u)
    · obtain ⟨m, hm⟩ := zsupp l t h
      exact ⟨m, hm.trans_le (min_le_left _ _)⟩
    · rw [Link.mapEquiv_apply, MarkedSingularLink.IsUnfolding.link_apply]
      show A (K 0 t + (∑ l, negCoords σ (fun j => if ε j then 1 else -1) l * ζ l t) • e) = _
      rw [map_add, map_smul, hA, negCoords_corner]
      congr 2
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      show (if xor (σ l) (ε l) = true then (1 : ℝ) else -1) =
        if ε l = decide (0 < tp l) then 1 else -1
      by_cases hl : tp l < 0
      · have h1 : σ l = true := by simp [hσ, hl]
        have h2 : decide (0 < tp l) = false := by simp [le_of_lt hl]
        rw [h1, h2]
        cases ε l <;> simp
      · have h1 : σ l = false := by simp [hσ, hl]
        have h2 : decide (0 < tp l) = true := by
          simp [lt_of_le_of_ne (not_lt.1 hl) (htp0 l).symm]
        rw [h1, h2]
        cases ε l <;> simp

end Vassiliev
