/-
The normalised differentials of the second kind and the projective connection along a family.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyModel

/-!
# Smooth dependence of the normalised projective connection

Along a smooth family of pointed curves the normalised differentials of the second kind are
smooth in parameter and point off their pole and have smooth coefficients in the coordinates at
it.  So the series of the normalised projective connection depend smoothly on the parameter.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.contDiff_secondKind`: the differentials.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.contDiff_connection_coeff`: the series.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.isSmoothFormFamilyNear_secondKind`.
-/

open Set Filter Metric BordismB StableMappingClass.Moduli FarTopology.Beltrami
open scoped Manifold ContDiff Topology Nat

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {c : P → PointedCurve S m}

/-- **The normalised differentials of the second kind depend smoothly on the parameter**: as
families of forms off the pole, and by their coefficients at it. -/
theorem IsSmoothFamily.contDiff_secondKind (hc : IsSmoothFamily c) (i : PointIndex S m) (n : ℕ)
    {η : P → CovectorField S.surface.carrier} {d : P → LaurentSeries ℂ}
    (h : ∀ p, letI := (c p).complexStructure.chartedSpace;
      IsNormalisedSecondKind S.surface S.lagrangian ((c p).point i) ((c p).insertion.coord i) n
        (η p) (d p)) :
    IsSmoothFormFamilyOn η {q | q.2 ≠ (c q.1).point i} ∧
      ∀ k, ContDiff ℝ ∞ fun p => (d p).coeff k := by
  constructor
  · rintro x ⟨p, z⟩ hz
    obtain ⟨V, r, G, Ω, hV, hpV, -, -, hG, hΩ, hmod⟩ := exists_secondKind_model hc i n p
    set O : Set (P × S.surface.carrier) := {q | q.1 ∈ V ∧ q.2 ≠ (c q.1).point i}
    have hO : IsOpen O := (hV.preimage continuous_fst).inter (hc.isOpen_ne_point i)
    have hs := ((isSmoothFormFamilyOn_differential hO hG).add
      (Ω := fun p y => coordinateDifferential (G p) y) (Ω' := Ω)
        fun x => (hΩ x).mono fun q hq => ⟨hq.1, hq.2.1, mem_univ _⟩) x
    refine ((hs (p, z) ⟨hz.1, hpV, hz.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuousAt_fst.preimage_mem_nhds (hV.mem_nhds hpV))] with q hq hqV
      exact ⟨hq.1, hqV, hq.2⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuousAt_fst.preimage_mem_nhds (hV.mem_nhds hpV))] with q hq hqV
      exact congrArg (fun A : TangentSpace (𝓡 2) _ →L[ℝ] ℂ => A.comp _)
        ((hmod q.1 hqV).2.2 _ _ (h q.1) _ hq.2)
    · exact congrArg (fun A : TangentSpace (𝓡 2) _ →L[ℝ] ℂ => A.comp _)
        ((hmod p hpV).2.2 _ _ (h p) _ hz.2)
  intro k
  refine contDiff_iff_contDiffAt.2 fun p₀ => ?_
  obtain ⟨V, r, G, Ω, hV, hpV, hr, hg, -, hΩ, hmod⟩ := exists_secondKind_model hc i n p₀
  rcases lt_or_ge k 0 with hk | hk
  · exact (contDiffAt_const (c := if k = -((n : ℤ) + 2) then (1 : ℂ) else 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun p => (h p).2.2.1 k hk)
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  set H : P × ℂ → ℂ := fun b => Ω b.1 ((c b.1).coordInv i b.2)
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((c b.1).coordInv i) b.2 (1 : ℂ))
  have hH : ContDiffOn ℝ ∞ H (V ×ˢ ball 0 r) := fun b hb =>
    (hΩ.contDiffAt_pullback (g := fun p => (c p).coordInv i) (hV.prod isOpen_univ)
      ⟨hb.1, mem_univ _⟩
      (hg.contMDiffAt ((hV.prod isOpen_ball).mem_nhds hb))).contDiffWithinAt
  have hone : ∀ p ∈ V, ∀ s ∈ ball (0 : ℂ) r, coordinateDifferential ((c p).coord i)
      ((c p).coordInv i s) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((c p).coordInv i) s (1 : ℂ)) = 1 :=
    fun p hp s hs => (mfderiv_symm_coordinateDifferential (e := (c p).insertion.coord i)
      ((c p).contMDiffOn_coord i)
      (fun y hy => bijective_coordinateDifferential_of_preservesAt ((c p).preservesAt_coord hy))
      ((hmod p hp).2.1 s hs).1).1 (1 : ℂ)
  have hHd : ∀ p ∈ V, DifferentiableOn ℂ (fun s => H (p, s)) (ball 0 r) := by
    intro p hp
    let := (c p).complexStructure.chartedSpace
    let ξ : OpenPartialHomeomorph S.surface.carrier ℂ := (c p).insertion.coord i
    obtain ⟨f, hf, hfΩ⟩ := (hmod p hp).1 ξ ((c p).insertion.2 i).1
    have hmem : ∀ s ∈ ball (0 : ℂ) r, ξ.symm s ∈ ξ.source ∩ (c p).coordInv i '' ball 0 r ∧
        ξ (ξ.symm s) = s := fun s hs =>
      ⟨⟨ξ.map_target ((hmod p hp).2.1 s hs).1, mem_image_of_mem _ hs⟩,
        ξ.right_inv ((hmod p hp).2.1 s hs).1⟩
    refine (hf.mono fun s hs => ⟨_, (hmem s hs).1, (hmem s hs).2⟩).congr fun s hs => ?_
    refine (hfΩ _ (hmem s hs).1 _).trans ?_
    rw [show coordinateDifferential ξ (ξ.symm s)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((c p).coordInv i) s (1 : ℂ)) = 1 from hone p hp s hs, mul_one,
      (hmem s hs).2]
  have hcoef : ∀ p ∈ V, (d p).coeff (j : ℤ) = iteratedDeriv j (fun s => H (p, s)) 0 / j ! := by
    intro p hp
    obtain ⟨-, -, hpol, f, hf, hfη⟩ := h p
    let ξ : OpenPartialHomeomorph S.surface.carrier ℂ := (c p).insertion.coord i
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s = s ^ (-((n : ℤ) + 2)) + H (p, s) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
        with s hs (hs0 : s ≠ 0)
      obtain ⟨hst, hdG⟩ := (hmod p hp).2.1 s hs
      have hne : (c p).coordInv i s ≠ (c p).point i := fun e => hs0 (by
        rw [← coordInv_zero] at e
        exact ξ.symm.injOn hst (((hmod p hp).2.1 0 (mem_ball_self hr)).1) e)
      set v := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ((c p).coordInv i) s (1 : ℂ)
      have h1 := hfη _ ⟨ξ.map_target hst, hne⟩ v
      rw [show η p (ξ.symm s) = _ from (hmod p hp).2.2 _ _ (h p) _ hne] at h1
      change coordinateDifferential (G p) ((c p).coordInv i s) v + H (p, s) = _ at h1
      rw [hdG hs0 v, hone p hp s hs, mul_one] at h1
      refine Eq.trans ?_ h1.symm
      rw [show coordinateDifferential ξ (ξ.symm s) v = 1 from hone p hp s hs, mul_one,
        show ξ (ξ.symm s) = s from ξ.right_inv hst]
    have hd' : (d p - HahnSeries.single (-((n : ℤ) + 2)) 1 : LaurentSeries ℂ).IsExpansionAtZero
        fun s => H (p, s) := by
      filter_upwards [hf, LaurentSeries.isExpansionAtZero_monomial (-((n : ℤ) + 2)) 1, hev]
        with s hs hs' hsev
      simpa [sub_mul, hsev] using hs.sub hs'
    obtain ⟨A, hA, hHA, hco⟩ := hd'.exists_eq_zpow_mul (N := 0) fun b hb => by
      rw [HahnSeries.coeff_sub, hpol b hb, HahnSeries.coeff_single]
      split_ifs <;> ring
    have hcont : ContinuousAt (fun s => H (p, s)) 0 :=
      ((hHd p hp).differentiableAt (ball_mem_nhds 0 hr)).continuousAt
    have hAH : A =ᶠ[𝓝 0] fun s => H (p, s) :=
      (hA.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).1
        (hHA.mono fun s hs => by simpa using hs.symm)
    have := hco j
    rw [TopologicalRecursion.taylorSeries, PowerSeries.coeff_mk, hAH.iteratedDeriv_eq, zero_add,
      HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
    exact this.symm
  have hD := (contDiffOn_iteratedDeriv_param hV isOpen_ball hH hHd j).contDiffAt
    ((hV.prod isOpen_ball).mem_nhds (mk_mem_prod hpV (mem_ball_self hr)))
  refine ((hD.comp p₀ (contDiffAt_id.prodMk contDiffAt_const)).div_const
    (j ! : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hpV] with p hp using hcoef p hp

omit [FiniteDimensional ℝ P] in
/-- **Along a smooth curve of parameters the differentials are a smooth family** near every point
off the pole. -/
theorem IsSmoothFamily.isSmoothFormFamilyNear_secondKind (hc : IsSmoothFamily c)
    (i : PointIndex S m) (n : ℕ) {η : P → CovectorField S.surface.carrier}
    {d : P → LaurentSeries ℂ}
    (h : ∀ p, letI := (c p).complexStructure.chartedSpace;
      IsNormalisedSecondKind S.surface S.lagrangian ((c p).point i) ((c p).insertion.coord i) n
        (η p) (d p)) {δ : ℝ → P} (hδ : ContDiff ℝ ∞ δ) {t : ℝ} {y : S.surface.carrier}
    (hy : y ≠ (c (δ t)).point i) : IsSmoothFormFamilyNear (fun τ => η (δ τ)) t y := by
  have hc' : IsSmoothFamily fun τ => c (δ τ) := hc.comp hδ
  obtain ⟨hΩ, -⟩ := hc'.contDiff_secondKind i n fun τ => h (δ τ)
  refine ⟨_, inter_mem (continuousAt_snd.preimage_mem_nhds
    ((isOpen_extChartAt_target (I := 𝓡 2) y).mem_nhds (mem_extChartAt_target (I := 𝓡 2) y))) ?_,
      hΩ y⟩
  refine ContinuousAt.preimage_mem_nhds (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
    (q.1, (extChartAt (𝓡 2) y).symm q.2)) (continuousAt_fst.prodMk
      ((continuousAt_extChartAt_symm (I := 𝓡 2) y).comp_of_eq continuousAt_snd rfl))
    ((hc'.isOpen_ne_point i).mem_nhds ?_)
  simpa [(extChartAt (𝓡 2) y).left_inv (mem_extChartAt_source y)] using hy

/-- **The series of the normalised projective connection depend smoothly on the parameter.** -/
theorem IsSmoothFamily.contDiff_connection_coeff (hc : IsSmoothFamily c)
    {σ : P → PointIndex S m → LaurentSeries ℂ} (hσ : ∀ p, IsNormalisedConnectionAt (c p) (σ p))
    (i : PointIndex S m) (k : ℤ) : ContDiff ℝ ∞ fun p => (σ p i).coeff k := by
  choose _ η d hd hneg hs using fun p => hσ p i
  rcases lt_or_ge k 0 with hk | hk
  · exact contDiffOn_univ.1 ((contDiffOn_const (c := (0 : ℂ))).congr fun p _ => hneg p k hk)
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  refine contDiffOn_univ.1 (((contDiff_const (c := (6 : ℂ))).mul
    (ContDiff.sum (s := Finset.range (j + 1)) fun b _ => (contDiff_const (c := ((b : ℂ) + 1))).mul
      ((hc.contDiff_secondKind i b (η := fun p => η p b) fun p => hd p b).2 _))).contDiffOn.congr
        fun p _ => hs p j)

end FarTopology.ConformalBlocks.PointedCurve

end
