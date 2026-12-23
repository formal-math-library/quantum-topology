import Canon.Lemmas.MainEquivalence.HighestWeightLine.Quadrics
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscBand

/-!
# Modifications between bundles of the Levi subgroup

Let `V` be an irreducible representation whose highest weight vector is stabilised by a parabolic
subgroup.  Two modifications whose product is a modification of bundles of the Levi subgroup, and
whose poles in `V` add up to the pole of the product on the highest weight vector, are both
modifications of bundles of the Levi subgroup, locally on the base.

## Main results

* `MainEquivalence.exists_mul_mem_levi`: this for points with denominators, given a translate of the
  highest weight vector on which the first one has its largest pole.
* `MainEquivalence.exists_arc_mul_mem_levi`: this for loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory
  SatakeTheory.Parabolic SatakeTheory.OneLabel
open scoped TensorProduct PowerSeries LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

section Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}

/-- Matrix coefficients of a product. -/
theorem pointHom_mul_coeffMap_eq_sum {V : FDComod k H} (g g' : Points k H A) (η : V →ₗ[k] k)
    (w : V) : pointHom (g * g') (FDComod.coeffMap V η w) =
      ∑ i, pointHom g (FDComod.coeffMap V η (Module.finBasis k V i)) *
        pointHom g' (FDComod.coeffMap V ((Module.finBasis k V).coord i) w) := by
  have h : V.coact w = ∑ i, Module.finBasis k V i ⊗ₜ[k]
      FDComod.coeffMap V ((Module.finBasis k V).coord i) w :=
    (FDComod.sum_basis_tmul_coordTensor _ _).symm
  rw [pointHom_mul, FDComod.comul_coeffMap, h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul]

/-- Integral points on the right keep the bounds of matrix coefficients. -/
theorem exists_pointHom_coeffMap_mul_eq {V : FDComod k H} {g : Points k H K} {c : K}
    (hg : ∀ (η : V →ₗ[k] k) (w : V), ∃ a, c * pointHom g (FDComod.coeffMap V η w) = j a)
    (n : Points k H A) (η : V →ₗ[k] k) (w : V) :
    ∃ a, c * pointHom (g * pointsMap k H j n) (FDComod.coeffMap V η w) = j a := by
  choose a ha using fun i => hg η (Module.finBasis k V i)
  refine ⟨∑ i, a i * pointHom n (FDComod.coeffMap V ((Module.finBasis k V).coord i) w), ?_⟩
  rw [pointHom_mul_coeffMap_eq_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← ha, mul_assoc]
  rfl

end Points

section Series

variable {k : Type u} [CommRing k]

/-- Coefficients of multiples of Laurent series. -/
theorem coeff_algebraMap_mul {R : Type u} [CommRing R] [Algebra k R] (c : k) (x : R⸨X⸩) (n : ℤ) :
    (algebraMap k R⸨X⸩ c * x).coeff n = c • x.coeff n := by
  have e : algebraMap k R⸨X⸩ c = HahnSeries.C (algebraMap k R c) := by
    rw [← (LaurentSeries.ofPowerSeriesAlgHom k R).commutes, PowerSeries.algebraMap_apply]
    exact HahnSeries.ofPowerSeries_C _
  rw [e, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, ← Algebra.smul_def]

/-- Changes of the coordinate keep the constant coefficient. -/
theorem constantCoeff_disc {R S : CommAlgCat.{u} k} (c : DiscChange R S) (y : (R : Type u)⟦X⟧) :
    PowerSeries.constantCoeff (c.disc y) = c.base.hom (PowerSeries.constantCoeff y) := by
  obtain ⟨d, hd⟩ := c.associated_X.symm
  conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const y]
  rw [map_add, map_mul, c.disc_C, ← hd]
  simp

end Series

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {l : X →+ ℤ} {V : FDComod k H} {χ : X}
  {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H X) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)

include hH hl hχ hv hξv hξ hlt

/-- **Factors with small poles of a point of the Levi subgroup** are points of the Levi subgroup, up
to integral ones. -/
theorem exists_mul_mem_levi [Simple V] (hV : B.IsHighestWeight V χ)
    {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}
    (hj : Function.Injective j) {g m : Points k H K}
    (hm : ∀ a ∈ fixedIdeal (innerAction B.torus) l, pointHom m a = 0) {c c' : K}
    (hg : ∀ (η : V →ₗ[k] k) (w : V), ∃ a, c * pointHom g (FDComod.coeffMap V η w) = j a)
    (hgm : ∀ (η : V →ₗ[k] k) (w : V), ∃ a,
      c' * pointHom (g⁻¹ * m) (FDComod.coeffMap V η w) = j a)
    (hu : ∃ a, IsUnit a ∧ c * c' * pointHom m (FDComod.coeffMap V ξ v) = j a) {γ : Points k H A}
    (hγ : ∃ a, IsUnit a ∧
      c * pointHom (g * pointsMap k H j γ) (FDComod.coeffMap V ξ v) = j a) :
    ∃ n : Points k H A, ∀ a ∈ fixedIdeal (innerAction B.torus) l,
      pointHom (g * pointsMap k H j n) a = 0 := by
  obtain ⟨u, m', n, hu', hm', hn, h⟩ := exists_opposite_mul_levi_mul_integral hH B hl hχ hv hξv hξ
    hlt hV hj (exists_pointHom_coeffMap_mul_eq hg γ) hγ
  have hvχ : v ∈ FDComod.weightSpace B.torus V χ := hv ▸ Submodule.mem_span_singleton_self v
  have h0 : v ≠ 0 := fun h => by simp [h] at hξv
  -- the character of the parabolic subgroup on the highest weight vector
  obtain ⟨L, hL, hLχ⟩ := hV
  have hLv : L = k ∙ v := by
    refine Submodule.eq_of_le_of_finrank_le (hLχ.trans hv.le) ?_
    rw [hL.1, finrank_span_singleton h0]
  rw [hLv] at hL
  obtain ⟨x, hx⟩ := exists_groupLike_of_isStableLine hH B hl hvχ hL
    fun α hα c hc => (hχ α hα c hc).1
  have hP {q : Points k H K} (hq : ∀ a ∈ fixedIdeal (innerAction B.torus) l, pointHom q a = 0) :
      ∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom q a = 0 :=
    fun a ha => hq a (attractorIdeal_le_fixedIdeal _ _ ha)
  have key (y : Points k H K) {q : Points k H K}
      (hq : ∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom q a = 0) (η : V →ₗ[k] k) :
      pointHom (y * q) (FDComod.coeffMap V η v) =
        pointHom y (FDComod.coeffMap V η v) * pointHom q (FDComod.coeffMap V ξ v) := by
    have h1 := pointHom_mul_coeffMap_of_coact_eq hx 1 hq ξ
    rw [one_mul, pointHom_one, FDComod.counit_coeffMap, hξv, map_one, one_mul] at h1
    rw [pointHom_mul_coeffMap_of_coact_eq hx y hq, h1]
  -- points of the unipotent groups keep the coordinate
  have hone (l' : X →+ ℤ) {y : Points k H A}
      (hy : ∀ a ∈ unipotentIdeal (innerAction B.torus) l', pointHom y a = 0) :
      pointHom (pointsMap k H j y) (FDComod.coeffMap V ξ v) = 1 := by
    have h1 := hy _ (sub_algebraMap_counit_mem (innerAction B.torus) l'
      (FDComod.coeffMap_mem_grading V hξ hvχ) (by simp))
    rw [FDComod.counit_coeffMap, hξv, map_one, map_sub, map_one, sub_eq_zero] at h1
    exact (congrArg j h1).trans (map_one j)
  have hnP : ∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom (pointsMap k H j n) a = 0 := by
    intro a ha
    exact (congrArg j (hn a (attractorIdeal_le_unipotentIdeal _ _ ha))).trans (map_zero j)
  have hmn : ∀ a ∈ attractorIdeal (innerAction B.torus) l,
      pointHom (m' * pointsMap k H j n) a = 0 := by
    obtain ⟨p, hp⟩ := exists_subgroupPoints_eq _ (hP hm')
    obtain ⟨q, hq⟩ := exists_subgroupPoints_eq _ hnP
    rw [← hp, ← hq, ← map_mul]
    exact fun a ha => subgroupPoints_vanish _ _ ha
  obtain ⟨a₁, ha₁, h₁⟩ := hγ
  obtain ⟨a₂, ha₂, h₂⟩ := hu
  rw [← h, mul_assoc, key _ (q := m' * pointsMap k H j n) hmn, hone _ hu', one_mul, key _ hnP,
    hone _ hn, mul_one] at h₁
  obtain ⟨b₂, hb₂⟩ := ha₂.exists_left_inv
  have hmul : m'⁻¹ * (pointsMap k H j u)⁻¹ = pointsMap k H j (n * γ⁻¹) * g⁻¹ := by
    rw [← mul_inv_rev, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv, ← map_inv, mul_inv_rev, inv_inv,
      map_mul, ← mul_assoc, ← h, map_inv, mul_inv_cancel_right]
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  have hN : ∀ a ∈ unipotentIdeal (innerAction B.torus) (-l),
      pointHom (m'⁻¹ * (pointsMap k H j u)⁻¹ * m') a = 0 := by
    obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq _ hm'
    obtain ⟨q, rfl⟩ := exists_subgroupPoints_eq _ hu'
    have e : fixedIdeal (innerAction B.torus) (-l) = fixedIdeal (innerAction B.torus) l := by
      simp [fixedIdeal]
    have h := conj_unipotentIdeal (innerAction B.torus) (-l)
      (p := subgroupPoints (fixedIdeal (innerAction B.torus) l) p⁻¹)
      (u := subgroupPoints (unipotentIdeal (innerAction B.torus) (-l)) (pointsMap k _ j q⁻¹))
      (fun a ha => subgroupPoints_vanish _ _ (e ▸ attractorIdeal_le_fixedIdeal _ _ ha))
      fun a ha => subgroupPoints_vanish _ _ ha
    rwa [map_inv, map_inv, map_inv, inv_inv] at h
  obtain ⟨n', hn', h'⟩ := exists_pointsMap_eq_of_adjoin (adjoin_coeffMap_vector_eq_top D hvχ h0
    (fun i hi => by
      have h2 := lieAction_rootVec_mem D hvχ i
      by_contra h3
      have h4 := hlt (χ + R.root i) (by simpa using R.ne_zero i) fun h => h3 (by simpa [h] using h2)
      rw [map_add] at h4
      omega) fun i hi => coroot'_ne_zero_of_pos B hl hχ D hi) hj hN (by
    rintro _ ⟨η, rfl⟩
    change pointHom (m'⁻¹ * (pointsMap k H j u)⁻¹ * m') (FDComod.coeffMap V η v) ∈ j.range
    obtain ⟨b, hb⟩ := exists_pointHom_mul_coeffMap_eq hgm (n * γ⁻¹) η v
    rw [← mul_assoc, ← hmul, key _ (hP hm)] at hb
    refine ⟨b * a₁ * b₂, ?_⟩
    change j (b * a₁ * b₂) = _
    rw [key _ (hP hm'), map_mul, map_mul, ← hb, ← h₁]
    have h3 := congrArg j hb₂
    rw [map_mul, map_one, ← h₂] at h3
    linear_combination (pointHom (m'⁻¹ * (pointsMap k H j u)⁻¹) (FDComod.coeffMap V η v) *
      pointHom m' (FDComod.coeffMap V ξ v)) * h3)
  have h3 : g * pointsMap k H j (γ * n⁻¹ * n') = m' := by
    rw [map_mul, h', map_mul, map_inv, eq_mul_inv_of_mul_eq h.symm]
    group
  exact ⟨γ * n⁻¹ * n', by rwa [h3]⟩

/-- **Factors with small poles of a modification of bundles of the Levi subgroup** are locally
modifications of bundles of the Levi subgroup. -/
theorem exists_arc_mul_mem_levi [Simple V] (hV : B.IsHighestWeight V χ) {R : CommAlgCat.{u} k}
    {g m : LoopGroup k H R} (hm : ∀ a ∈ fixedIdeal (innerAction B.torus) l, pointHom m a = 0)
    {a b : ℤ} (hg : ∀ (η : V →ₗ[k] k) (w : V), ∀ n < -a,
      (pointHom g (FDComod.coeffMap V η w)).coeff n = 0)
    (hgm : ∀ (η : V →ₗ[k] k) (w : V), ∀ n < -b,
      (pointHom (g⁻¹ * m) (FDComod.coeffMap V η w)).coeff n = 0)
    (hd : ∃ u : (R : Type u)⟦X⟧, IsUnit u ∧ pointHom m (FDComod.coeffMap V ξ v) =
      HahnSeries.single (-(a + b)) 1 * HahnSeries.ofPowerSeries ℤ R u) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∀ {S : CommAlgCat.{u} k} (c : DiscChange R S), IsUnit (c.base.hom f) →
      ∃ n : ArcGroup k H S, ∀ a ∈ fixedIdeal (innerAction B.torus) l,
        pointHom (c.loops H g * ArcGroup.toLoopGroup k H S n) a = 0 := by
  choose y hy using fun η w => exists_ofPowerSeries (hg η w)
  choose z hz using fun η w => exists_ofPowerSeries (hgm η w)
  obtain ⟨u, hu, hu'⟩ := hd
  have hps {T : Type u} [CommRing T] : Function.Injective (HahnSeries.ofPowerSeries ℤ T) :=
    HahnSeries.ofPowerSeries_injective
  have hsingle (n : ℤ) : IsUnit (HahnSeries.single n (1 : R)) :=
    .of_mul_eq_one (HahnSeries.single (-n) 1) (by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
  have hsum : u = ∑ i, y ξ (Module.finBasis k V i) * z ((Module.finBasis k V).coord i) v := by
    refine hps ((hsingle (-(a + b))).mul_left_cancel ?_)
    rw [← hu', ← mul_inv_cancel_left g m, pointHom_mul_coeffMap_eq_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy, hz, map_mul, mul_mul_mul_comm, HahnSeries.single_mul_single, mul_one, neg_add]
  let α : V →ₗ[k] R :=
    { toFun := fun w => (pointHom g (FDComod.coeffMap V ξ w)).coeff (-a)
      map_add' := fun w w' => by simp
      map_smul' := fun c w => by
        rw [map_smul, Algebra.smul_def, map_mul, AlgHom.commutes]
        exact coeff_algebraMap_mul c _ _ }
  have hα (w : V) : α w = PowerSeries.constantCoeff (y ξ w) := by
    change (pointHom g (FDComod.coeffMap V ξ w)).coeff (-a) = _
    rw [hy, HahnSeries.coeff_single_mul, one_mul, sub_self]
    exact (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (y ξ w) 0).trans
      (PowerSeries.coeff_zero_eq_constantCoeff_apply _)
  obtain ⟨i, hi⟩ : ∃ i, α (Module.finBasis k V i) ∉ p.asIdeal := by
    by_contra! h
    refine p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (x := PowerSeries.constantCoeff u) ?_
      (PowerSeries.isUnit_iff_constantCoeff.1 hu))
    rw [hsum, map_sum]
    exact sum_mem fun i _ => by
      rw [map_mul, ← hα]
      exact Ideal.mul_mem_right _ _ (h i)
  -- a translate of the highest weight vector
  have hv0 : v ≠ 0 := fun h => by simp [h] at hξv
  let q : R →ₐ[k] R ⧸ p.asIdeal := Ideal.Quotient.mkₐ k _
  have hqi : q (α (Module.finBasis k V i)) ≠ 0 := fun h => hi (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hqi
  obtain ⟨γ, hγ⟩ := exists_point_apply_act_ne_zero (c := ψ ∘ₗ q.toLinearMap ∘ₗ α) hψ hv0
  let w : V := FDComod.act γ.toLinearMap V v
  refine ⟨α w, fun h => hγ ?_, fun {S} c hc => ?_⟩
  · change ψ (q (α w)) = 0
    rw [show q (α w) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  let j := LaurentSeries.ofPowerSeriesAlgHom k S
  have hbound {n : ℤ} {x : (R : Type u)⸨X⸩} {y : (R : Type u)⟦X⟧}
      (h : x = HahnSeries.single (-n) 1 * HahnSeries.ofPowerSeries ℤ R y) :
      c.laurent (HahnSeries.single n 1) * c.laurent x = j (c.disc y) := by
    rw [h, ← map_mul, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    exact (congrArg c.laurent (one_mul _)).trans (c.laurent_ofPowerSeries y)
  have hw : w = ∑ i, γ (FDComod.coeffMap V ((Module.finBasis k V).coord i) v) •
      Module.finBasis k V i := by
    have h : V.coact v = ∑ i, Module.finBasis k V i ⊗ₜ[k]
        FDComod.coeffMap V ((Module.finBasis k V).coord i) v :=
      (FDComod.sum_basis_tmul_coordTensor _ _).symm
    simp [w, FDComod.act_apply, h]
  refine exists_mul_mem_levi hH B hl hχ hv hξv hξ hlt hV HahnSeries.ofPowerSeries_injective
    (j := j) (g := c.loops H g) (m := c.loops H m) (c := c.laurent (HahnSeries.single a 1))
    (c' := c.laurent (HahnSeries.single b 1)) (fun x hx => ?_) (fun η w => ⟨_, hbound (hy η w)⟩)
    (fun η w => ⟨c.disc (z η w), ?_⟩) ⟨c.disc u, hu.map c.disc, ?_⟩
    (γ := Points.ofAlgHom k H ((Algebra.ofId k _).comp γ)) ⟨c.disc (y ξ w), ?_, ?_⟩
  · exact (congrArg c.laurent (hm x hx)).trans (map_zero _)
  · rw [← map_inv, ← map_mul]
    exact hbound (hz η w)
  · rw [← map_mul, HahnSeries.single_mul_single, mul_one]
    exact hbound hu'
  · rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_disc, ← hα]
    exact hc
  · rw [← hbound (hy ξ w), pointHom_mul_coeffMap_eq_sum, hw, map_sum, map_sum, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, Algebra.smul_def, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_comm]
    refine congrArg (· * _) ?_
    exact j.commutes _

end MainEquivalence
