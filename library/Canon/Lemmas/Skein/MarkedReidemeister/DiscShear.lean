/-
Shears of `ℝ³` along horizontal planes, and the diffeomorphisms of a three-manifold which they
give in a chart.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Carry
import Canon.Lemmas.Skein.Fibred.ChartChange

/-!
# Shears along horizontal planes

Let arcs of a link in `ℝ³` lie at pairwise different heights.  Then a homotopy which moves every
point of the arcs horizontally is realised by an ambient isotopy, however the shadows of the arcs
cross during the homotopy: translate the horizontal plane at the height `z` by the displacement
`v z` of the point of the arcs at that height.  This is a shear of `ℝ³`, and a diffeomorphism.
To keep the support compact the translation is multiplied by a function `β` of the horizontal
coordinates which is `1` on the region swept by the arcs; the resulting map is a diffeomorphism
when the displacement is small, so the displacement is divided into `N` equal steps.

## Main definitions

* `Skein.DiscShear.shearField β v`: the displacement `β (x, y) • (v z, 0)` at `(x, y, z)`.
* `Skein.DiscShear.shearStep N β v`: the map `q ↦ q + (1 / N) • shearField β v q`.

## Main results

* `Skein.DiscShear.iterate_shearStep`: a point over `x` at the height `z` is moved by `N` steps
  to the point over `x + v z`, if `β = 1` on the segment between them.
* `Skein.DiscShear.exists_isCompactIsotopy_shearStep`: for large `N` the step is the end of a
  compactly supported isotopy of `ℝ³`.
* `Skein.DiscShear.exists_diffeomorph_shear`: in a chart `χ : ℝ³ → M`, the `N`-fold step is
  the restriction of a diffeomorphism of `M` which is the end of a compactly supported isotopy.
-/

open scoped ContDiff Manifold NNReal

open Set

noncomputable section

namespace Skein.DiscShear

open Fibred BallStandard

/-- The horizontal coordinates of the point of `ℝ³` over the point `x` of the plane at the
height `z` are `x`. -/
theorem planeCoordinates_planeLift_add_heightLift (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    planeCoordinates (planeLift x + heightLift z) = x := by
  rw [planeCoordinates_apply]
  exact shadow_planeLift_add_heightLift x z

/-- The height of the point of `ℝ³` over the point `x` of the plane at the height `z` is
`z`. -/
theorem planeLift_add_heightLift_two (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    (planeLift x + heightLift z) 2 = z := by
  simp [planeLift, heightLift, ContinuousLinearMap.toSpanSingleton_apply]

/-- A horizontal vector has height zero. -/
theorem planeLift_two (x : EuclideanSpace ℝ (Fin 2)) : planeLift x 2 = 0 := by
  simp [planeLift]

/-- Every point of `ℝ³` lies over its horizontal coordinates at its height. -/
theorem planeLift_planeCoordinates_add_heightLift (q : E3) :
    planeLift (planeCoordinates q) + heightLift (q 2) = q := by
  rw [planeCoordinates_apply]
  exact planeLift_add_heightLift q

/-- The displacement of the shear of `ℝ³` with profile `v`, cut off by `β`: at the point
`(x, y, z)` it is the horizontal vector `v z` multiplied by `β (x, y)`. -/
def shearField (β : EuclideanSpace ℝ (Fin 2) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2)) (q : E3) :
    E3 :=
  β (planeCoordinates q) • planeLift (v (q 2))

variable {β : EuclideanSpace ℝ (Fin 2) → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The displacement of a shear is horizontal. -/
theorem shearField_two (β : EuclideanSpace ℝ (Fin 2) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2))
    (q : E3) : shearField β v q 2 = 0 := by
  simp [shearField, planeLift_two]

/-- The displacement of a shear vanishes where the cut-off vanishes. -/
theorem shearField_of_cutoff_eq_zero {q : E3} (h : β (planeCoordinates q) = 0) :
    shearField β v q = 0 := by
  simp [shearField, h]

/-- The displacement of a shear vanishes at the heights where the profile vanishes. -/
theorem shearField_of_profile_eq_zero {q : E3} (h : v (q 2) = 0) : shearField β v q = 0 := by
  simp [shearField, h]

/-- The displacement of a shear with smooth profile and smooth cut-off is smooth. -/
theorem contDiff_shearField (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (shearField β v) := by
  have h2 : ContDiff ℝ ∞ fun q : E3 => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact (hβ.comp planeCoordinates.contDiff).smul (planeLift.contDiff.comp (hv.comp h2))

/-- The compact set outside of which the shear with profile `v` and cut-off `β` does not move
any point: the points over the support of `β` at the heights in the support of `v`. -/
def shearSupport (β : EuclideanSpace ℝ (Fin 2) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Set E3 :=
  (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => planeLift z.1 + heightLift z.2) ''
    (tsupport β ×ˢ tsupport v)

/-- The support set of a shear with compactly supported profile and cut-off is compact. -/
theorem isCompact_shearSupport (hβ : HasCompactSupport β) (hv : HasCompactSupport v) :
    IsCompact (shearSupport β v) := by
  refine (IsCompact.prod hβ hv).image ?_
  exact (planeLift.continuous.comp continuous_fst).add (heightLift.continuous.comp continuous_snd)

/-- The displacement of a shear vanishes outside its support set. -/
theorem shearField_of_notMem_shearSupport {q : E3} (hq : q ∉ shearSupport β v) :
    shearField β v q = 0 := by
  by_cases h1 : planeCoordinates q ∈ tsupport β
  · by_cases h2 : q 2 ∈ tsupport v
    · exact absurd ⟨(planeCoordinates q, q 2), ⟨h1, h2⟩,
        planeLift_planeCoordinates_add_heightLift q⟩ hq
    · exact shearField_of_profile_eq_zero (image_eq_zero_of_notMem_tsupport h2)
  · exact shearField_of_cutoff_eq_zero (image_eq_zero_of_notMem_tsupport h1)

/-- The displacement of a shear with compactly supported smooth profile and cut-off is
Lipschitz. -/
theorem exists_lipschitzWith_shearField (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v)
    (hβc : HasCompactSupport β) (hvc : HasCompactSupport v) :
    ∃ C : ℝ≥0, LipschitzWith C (shearField β v) := by
  have hc : HasCompactSupport (shearField β v) :=
    HasCompactSupport.intro (isCompact_shearSupport hβc hvc)
      fun q hq => shearField_of_notMem_shearSupport hq
  exact (contDiff_shearField hβ hv).lipschitzWith_of_hasCompactSupport hc (by simp)

/-- One step of the shear with profile `v` and cut-off `β` in `N` steps: every point is moved by
the `N`-th part of the displacement. -/
def shearStep (N : ℕ) (β : EuclideanSpace ℝ (Fin 2) → ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 2))
    (q : E3) : E3 :=
  q + (1 / (N : ℝ)) • shearField β v q

/-- A step of a shear keeps the heights. -/
theorem shearStep_two (N : ℕ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (q : E3) : shearStep N β v q 2 = q 2 := by
  simp [shearStep, shearField_two]

/-- Any number of steps of a shear keep the heights. -/
theorem iterate_shearStep_two (N : ℕ) (β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) (j : ℕ) (q : E3) :
    (shearStep N β v)^[j] q 2 = q 2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', shearStep_two, ih]

/-- The steps of a shear fix the points at the heights where the profile vanishes. -/
theorem iterate_shearStep_of_profile_eq_zero (N : ℕ) {q : E3} (h : v (q 2) = 0) (j : ℕ) :
    (shearStep N β v)^[j] q = q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, shearStep, shearField_of_profile_eq_zero h]
    simp

/-- The steps of a shear fix the points where the cut-off vanishes. -/
theorem iterate_shearStep_of_cutoff_eq_zero (N : ℕ) {q : E3} (h : β (planeCoordinates q) = 0)
    (j : ℕ) : (shearStep N β v)^[j] q = q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, shearStep, shearField_of_cutoff_eq_zero h]
    simp

/-- **The steps of a shear along a segment.**  If the cut-off `β` is `1` at the points
`x + (i / N) • v z` for `i < j`, then `j` steps of the shear in `N` steps move the point over
`x` at the height `z` to the point over `x + (j / N) • v z` at the same height. -/
theorem iterate_shearStep (N : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (j : ℕ)
    (h : ∀ i < j, β (x + ((i : ℝ) / N) • v z) = 1) :
    (shearStep N β v)^[j] (planeLift x + heightLift z) =
      planeLift (x + ((j : ℝ) / N) • v z) + heightLift z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih fun i hi => h i (Nat.lt_succ_of_lt hi), shearStep,
      shearField, planeCoordinates_planeLift_add_heightLift, planeLift_add_heightLift_two,
      h j (Nat.lt_succ_self j), one_smul, ← map_smul, add_right_comm, ← map_add]
    congr 2
    rw [add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- **A shear in `N` steps along a segment.**  If the cut-off `β` is `1` on the segment from `x`
to `x + v z`, the `N` steps of the shear move the point over `x` at the height `z` to the point
over `x + v z` at the same height. -/
theorem iterate_shearStep_self {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, β (x + t • v z) = 1) :
    (shearStep N β v)^[N] (planeLift x + heightLift z) = planeLift (x + v z) + heightLift z := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [iterate_shearStep N x z N fun i hi => h _ ⟨by positivity, ?_⟩, div_self hN'.ne', one_smul]
  rw [div_le_one hN']
  exact_mod_cast hi.le

/-- **The steps of a shear are isotopic to the identity.**  For a smooth compactly supported
profile and cut-off there is a number `N > 0` of steps for which the step of the shear is the
end of a compactly supported isotopy of `ℝ³`. -/
theorem exists_isCompactIsotopy_shearStep (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v)
    (hβc : HasCompactSupport β) (hvc : HasCompactSupport v) :
    ∃ (N : ℕ) (D : ℝ → E3 → E3), 0 < N ∧ IsCompactIsotopy D (shearSupport β v) ∧
      D 1 = shearStep N β v := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_shearField hβ hv hβc hvc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C : ℝ))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNpos : 0 < N := Nat.cast_pos.1 hN0
  set d : ℝ → E3 → E3 := fun s q => (Real.smoothTransition s / N) • shearField β v q with hd
  have hsm : ContDiff ℝ ∞ fun z : ℝ × E3 => d z.1 z.2 :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).div_const _).smul
      ((contDiff_shearField hβ hv).comp contDiff_snd)
  have hlip : ∀ s, LipschitzWith (1 / 2 : ℝ≥0) (d s) := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 : dist (shearField β v x) (shearField β v y) ≤ C * dist x y := hC.dist_le_mul x y
    have h2 : dist (d s x) (d s y) =
        (Real.smoothTransition s / N) * dist (shearField β v x) (shearField β v y) := by
      rw [hd, dist_smul₀, Real.norm_of_nonneg
        (div_nonneg (Real.smoothTransition.nonneg s) hN0.le)]
    have h3 : Real.smoothTransition s / N ≤ 1 / N :=
      div_le_div_of_nonneg_right (Real.smoothTransition.le_one s) hN0.le
    have h4 : (1 / (N : ℝ)) * C ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN0]
      linarith
    rw [h2]
    calc Real.smoothTransition s / N * dist (shearField β v x) (shearField β v y)
        ≤ 1 / N * (C * dist x y) :=
          mul_le_mul h3 h1 dist_nonneg (by positivity)
      _ = (1 / N * C) * dist x y := by ring
      _ ≤ 1 / 2 * dist x y := mul_le_mul_of_nonneg_right h4 dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by norm_num
  refine ⟨N, fun s q => q + d s q, hNpos,
    isCompactIsotopy_id_add hsm (fun q => by simp [hd, Real.smoothTransition.zero])
      (isCompact_shearSupport hβc hvc)
      (fun s q hq => by simp [hd, shearField_of_notMem_shearSupport hq])
      (by norm_num) hlip, ?_⟩
  funext q
  simp [hd, shearStep, Real.smoothTransition.one]

/-! ### The diffeomorphisms of a manifold given by a shear in a chart -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If the identity of `M` is carried to the map `Θ` by an ambient isotopy, every map into `M`
is carried to its composition with `Θ`. -/
theorem isotopyCarries_comp_of_id {Θ : M → M} (h : IsotopyCarries I univ (id : M → M) Θ)
    {α : Type*} (A : Set α) (f : α → M) : IsotopyCarries I A f (Θ ∘ f) := by
  obtain ⟨Φ, h1, h0, hK, hA⟩ := h
  exact ⟨Φ, h1, h0, hK, fun a _ => hA (f a) (mem_univ _)⟩

/-- The maps to which the identity of `M` is carried by ambient isotopies are closed under
composition. -/
theorem isotopyCarries_id_comp {Θ Θ' : M → M} (h : IsotopyCarries I univ (id : M → M) Θ)
    (h' : IsotopyCarries I univ (id : M → M) Θ') :
    IsotopyCarries I univ (id : M → M) (Θ' ∘ Θ) :=
  h.trans (isotopyCarries_comp_of_id h' univ Θ)

/-- **Iterating the end of an isotopy in a chart.**  Let `χ` be an injective local
diffeomorphism of `ℝ³` into the Hausdorff manifold `M` and `D` a compactly supported isotopy of
`ℝ³`.  For every `N` there is a diffeomorphism of `M`, the end of a compactly supported isotopy
of `M`, which in the chart `χ` is the `N`-fold iterate of `D 1` and which fixes the points
outside the image of `χ`. -/
theorem exists_diffeomorph_iterate [T2Space M] {χ : E3 → M} (hinj : Function.Injective χ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ) {D : ℝ → E3 → E3} {K : Set E3}
    (hD : IsCompactIsotopy D K) (N : ℕ) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, IsotopyCarries I univ (id : M → M) Θ ∧
      (∀ y, Θ (χ y) = χ ((D 1)^[N] y)) ∧ ∀ x, x ∉ range χ → Θ x = x := by
  obtain ⟨Ξ, -, -, hΞχ, hΞK⟩ := exists_diffeomorph_family_of_isCompactIsotopy (I := I) hinj hloc hD
  have hnot : ∀ x, x ∉ range χ → x ∉ χ '' K := fun x hx ⟨y, _, hy⟩ => hx ⟨y, hy⟩
  have hstep : IsotopyCarries I univ (id : M → M) (Ξ 1) := by
    refine isotopyCarries_of_isCompactIsotopy hinj hloc hD fun a _ => ?_
    by_cases ha : a ∈ range χ
    · obtain ⟨y, rfl⟩ := ha
      exact Or.inl ⟨y, rfl, hΞχ 1 y⟩
    · exact Or.inr ⟨hnot a ha, hΞK 1 a (hnot a ha)⟩
  induction N with
  | zero =>
    exact ⟨Diffeomorph.refl I M ∞, IsotopyCarries.refl _ _, fun y => rfl, fun x _ => rfl⟩
  | succ N ih =>
    obtain ⟨Θ, hΘ, hΘχ, hΘx⟩ := ih
    have hcomp : IsotopyCarries I univ (id : M → M) (⇑(Ξ 1) ∘ ⇑Θ) :=
      isotopyCarries_id_comp hΘ hstep
    refine ⟨Θ.trans (Ξ 1), hcomp, fun y => ?_, fun x hx => ?_⟩
    · change Ξ 1 (Θ (χ y)) = _
      rw [hΘχ, hΞχ, Function.iterate_succ_apply']
    · change Ξ 1 (Θ x) = x
      rw [hΘx x hx, hΞK 1 x (hnot x hx)]

/-- **A shear in a chart.**  Let `χ` be an injective local diffeomorphism of `ℝ³` into the
Hausdorff manifold `M`, and let `v` be a smooth compactly supported profile and `β` a smooth
compactly supported cut-off.  There is a diffeomorphism `Θ` of `M`, the end of a compactly
supported isotopy of `M`, which in the chart `χ` keeps the heights and

* moves the point over `x` at the height `z` to the point over `x + v z`, if `β = 1` on the
  segment from `x` to `x + v z`;
* fixes the points at the heights where `v` vanishes and the points at which `β` vanishes;

and which fixes the points outside the image of `χ`. -/
theorem exists_diffeomorph_shear [T2Space M] {χ : E3 → M} (hinj : Function.Injective χ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ) (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v)
    (hβc : HasCompactSupport β) (hvc : HasCompactSupport v) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, IsotopyCarries I univ (id : M → M) Θ ∧
      (∀ x z, (∀ t ∈ Icc (0 : ℝ) 1, β (x + t • v z) = 1) →
        Θ (χ (planeLift x + heightLift z)) = χ (planeLift (x + v z) + heightLift z)) ∧
      (∀ y, v (y 2) = 0 → Θ (χ y) = χ y) ∧
      (∀ y, β (planeCoordinates y) = 0 → Θ (χ y) = χ y) ∧
      (∀ y, ∃ y', Θ (χ y) = χ y' ∧ y' 2 = y 2) ∧
      ∀ x, x ∉ range χ → Θ x = x := by
  obtain ⟨N, D, hN, hD, hD1⟩ := exists_isCompactIsotopy_shearStep hβ hv hβc hvc
  obtain ⟨Θ, hΘ, hΘχ, hΘx⟩ := exists_diffeomorph_iterate (I := I) hinj hloc hD N
  rw [hD1] at hΘχ
  refine ⟨Θ, hΘ, fun x z h => ?_, fun y h => ?_, fun y h => ?_, fun y => ?_, hΘx⟩
  · rw [hΘχ, iterate_shearStep_self hN x z h]
  · rw [hΘχ, iterate_shearStep_of_profile_eq_zero N h]
  · rw [hΘχ, iterate_shearStep_of_cutoff_eq_zero N h]
  · exact ⟨_, hΘχ y, iterate_shearStep_two N β v N y⟩

end Manifold

end Skein.DiscShear
