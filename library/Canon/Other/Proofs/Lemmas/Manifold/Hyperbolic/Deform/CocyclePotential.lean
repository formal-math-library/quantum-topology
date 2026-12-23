import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndExtension
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ChartMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameOperator
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Partition

/-!
# A potential of a cocycle

For a cocycle without class at the cusps a partition of unity on the core and affine models on the
horoballs give a smooth function whose increments along the group are the cocycle, and which high
in each cusp is affine in the imaginary part of the horizontal coordinate.

## Main results

* `Canon.IsCoreCover.exists_potential`
-/

noncomputable section

open Set Topology Metric Filter
open scoped MatrixGroups ContDiff

namespace Canon

open UpperHalfSpace3 CoreCover EquivariantForm

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}
  {κ : Γ → Sl2}

/-- A cocycle vanishes at one. -/
theorem Sl2.cocycle_one (hκ : ∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ)) : κ 1 = 0 := by
  have h1 := hκ 1 1
  rw [mul_one, OneMemClass.coe_one, Sl2.adjoint_one] at h1
  simpa using h1

/-- A cocycle on an inverse. -/
theorem Sl2.cocycle_inv (hκ : ∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ)) (γ : Γ) :
    κ γ⁻¹ = -Sl2.adjoint γ⁻¹.1 (κ γ) := by
  have h1 := hκ γ⁻¹ γ
  rw [inv_mul_cancel, Sl2.cocycle_one hκ] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

namespace IsCuspData

variable (hD : IsCuspData Γ g h m l τ)
include hD

/-- A cocycle without class at a cusp has there a potential that is affine in the imaginary part
of the horizontal coordinate. -/
theorem exists_cuspPotential (hκ : ∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ)) (i : ι)
    (hz : Sl2.frameAdjoint (g i) (κ (m i)) 2 = 0) :
    ∃ (b : ℂ) (Y : Sl2), ∀ (a a' : ℤ) (p : UpperHalfSpace3),
      ((g i)⁻¹ • (m i ^ a * l i ^ a') • p).base.im • Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, b, 0]
          + Y =
        Sl2.adjoint (m i ^ a * l i ^ a').1 (((g i)⁻¹ • p).base.im •
          Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, b, 0] + Y) + κ (m i ^ a * l i ^ a') := by
  obtain ⟨v, β, hv, hw⟩ := hD.exists_cocycle_normalForm i (u := κ (m i)) (w := κ (l i)) (by
    have h1 := hκ (m i) (l i)
    rw [hD.meridian_mul_longitude i, hκ (l i) (m i)] at h1
    exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm, ← h1, add_comm])) hz
  set X := Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, β / ((τ i).im : ℂ), 0] with hX
  have hfix : ∀ a a' : ℤ, Sl2.adjoint (m i ^ a * l i ^ a').1 X = X := fun a a' =>
    hD.adjoint_lattice_upperRight i a a' _
  have hXτ : (τ i).im • X = Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, β, 0] := by
    rw [hX, ← map_smul]
    congr 1
    refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [Complex.real_smul, hD.tau_im_ne_zero i, mul_div_cancel₀]
  set G : UpperHalfSpace3 → Sl2 := fun p => ((g i)⁻¹ • p).base.im • X + -v with hG
  let L : Subgroup Γ :=
    { carrier := {γ | ∀ p, G (γ • p) = Sl2.adjoint γ.1 (G p) + κ γ}
      one_mem' := fun p => by simp [Sl2.cocycle_one hκ, Sl2.adjoint_one]
      mul_mem' := fun {γ δ} hγ hδ p => by
        rw [mul_smul, hγ, hδ, hκ, map_add, Subgroup.coe_mul, Sl2.adjoint_mul]
        abel
      inv_mem' := fun {γ} hγ p => by
        have h1 := hγ (γ⁻¹ • p)
        rw [smul_inv_smul] at h1
        rw [h1, Sl2.cocycle_inv hκ, map_add, ← Sl2.adjoint_mul, Subgroup.coe_inv, inv_mul_cancel,
          Sl2.adjoint_one]
        abel }
  have him : ∀ (a a' : ℤ) (p : UpperHalfSpace3),
      ((g i)⁻¹ • (m i ^ a * l i ^ a') • p).base.im = ((g i)⁻¹ • p).base.im + a' * (τ i).im :=
    fun a a' p => by
      rw [hD.lattice_smul, translationMatrix_smul_base]
      simp
  have hm : m i ∈ L := fun p => by
    have h1 := him 1 0 p
    have h2 := hfix 1 0
    simp only [zpow_one, zpow_zero, mul_one, Int.cast_zero, zero_mul, add_zero] at h1 h2
    simp only [hG, h1, map_add, map_smul, h2, map_neg, ← hv]
    abel
  have hl : l i ∈ L := fun p => by
    have h1 := him 0 1 p
    have h2 := hfix 0 1
    simp only [zpow_one, zpow_zero, one_mul, Int.cast_one] at h1 h2
    simp only [hG, h1, map_add, map_smul, h2, map_neg, ← hw, ← hXτ, add_smul]
    abel
  exact ⟨_, -v, fun a a' p => L.mul_mem (L.zpow_mem hm a) (L.zpow_mem hl a') p⟩

end IsCuspData

/-- Models on the horoballs, one for each translate, agree where two translates apply and change
along the group by the cocycle. -/
theorem IsCoreCover.exists_horoballPotential (hC : IsCoreCover Γ g h c r)
    (hD : IsCuspData Γ g h m l τ) (hκ : ∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ))
    (hz : ∀ i, Sl2.frameAdjoint (g i) (κ (m i)) 2 = 0) :
    ∃ (b : ι → ℂ) (Y : ι → Sl2) (E : UpperHalfSpace3 → Sl2),
      (∀ (i : ι) (δ : Γ) (p : UpperHalfSpace3),
        h i * Real.exp (-r) ≤ ((g i)⁻¹ • δ • p).height → E p = Sl2.adjoint δ⁻¹.1
          (((g i)⁻¹ • δ • p).base.im • Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, b i, 0] + Y i) +
            κ δ⁻¹) ∧
      ∀ (γ : Γ) (i : ι) (δ : Γ) (p : UpperHalfSpace3),
        h i * Real.exp (-r) ≤ ((g i)⁻¹ • δ • p).height →
          E (γ • p) = Sl2.adjoint γ.1 (E p) + κ γ := by
  classical
  choose b Y hG using fun i => hD.exists_cuspPotential hκ i (hz i)
  set G : ι → UpperHalfSpace3 → Sl2 := fun i p =>
    ((g i)⁻¹ • p).base.im • Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, b i, 0] + Y i with hGdef
  let M : ι × Γ → UpperHalfSpace3 → Sl2 := fun x p =>
    Sl2.adjoint x.2⁻¹.1 (G x.1 (x.2 • p)) + κ x.2⁻¹
  let adm : UpperHalfSpace3 → ι × Γ → Prop := fun p x =>
    h x.1 * Real.exp (-r) ≤ ((g x.1)⁻¹ • x.2 • p).height
  have hM : ∀ p x y, adm p x → adm p y → M x p = M y p := by
    rintro p ⟨i, δ⟩ ⟨j, δ'⟩ hx hy
    obtain ⟨rfl, a, a', rfl⟩ := hC.exists_eq_lattice_mul_of_frameHeight hD hx hy
      (by simp [hC.radius_pos.le])
    simp only [M]
    rw [mul_smul (m i ^ a * l i ^ a'), show G i ((m i ^ a * l i ^ a') • δ • p) = _ from
      hG i a a' (δ • p)]
    generalize m i ^ a * l i ^ a' = lam
    rw [mul_inv_rev, hκ δ⁻¹, Sl2.cocycle_inv hκ lam, Subgroup.coe_mul, Sl2.adjoint_mul]
    simp only [map_add, map_neg, ← Sl2.adjoint_mul, Subgroup.coe_inv, inv_mul_cancel,
      mul_one, hGdef]
    abel
  let E : UpperHalfSpace3 → Sl2 := fun p => if hp : ∃ x, adm p x then M hp.choose p else 0
  have hE : ∀ p x, adm p x → E p = M x p := fun p x hx => by
    have hp : ∃ y, adm p y := ⟨x, hx⟩
    simp only [E, dif_pos hp]
    exact hM p _ _ hp.choose_spec hx
  refine ⟨b, Y, E, fun i δ p hx => hE p (i, δ) hx, fun γ i δ p hx => ?_⟩
  rw [hE (γ • p) (i, δ * γ⁻¹) (by
    simp only [adm]
    rwa [mul_smul, inv_smul_smul]), hE p (i, δ) hx]
  simp only [M, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, hκ γ, Subgroup.coe_mul,
    Sl2.adjoint_mul, map_add]
  abel

/-- Near a point below all enlarged horoballs a partition of unity sums to one. -/
theorem CoreCover.IsPartition.finsum_eq_one_of_dist_lt {χ : Γ × V → Space → ℝ}
    (hχ : IsPartition g h c r χ) {p q : UpperHalfSpace3}
    (hp : ¬∃ x : ι × Γ, h x.1 * Real.exp (-r) < ((g x.1)⁻¹ • x.2 • p).height)
    (hq : dist q p < r) : ∑ᶠ x, χ x q.toEuclidean = 1 := by
  refine hχ.finsum_eq_one q fun i δ => ?_
  simp only [not_exists, not_lt] at hp
  calc ((g i)⁻¹ • δ • q).height
      ≤ Real.exp (dist ((g i)⁻¹ • δ • p) ((g i)⁻¹ • δ • q)) * ((g i)⁻¹ • δ • p).height :=
        height_le_exp_dist _ _
    _ ≤ Real.exp r * (h i * Real.exp (-r)) := by
        gcongr
        · exact (UpperHalfSpace3.height_pos _).le
        · rw [dist_smul, dist_isometry_smul, dist_comm]
          exact hq.le
        · exact hp (i, δ)
    _ = h i := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The sums of a partition of unity and of its multiples by a cocycle along the group. -/
theorem CoreCover.IsPartition.finsum_smul_toEuclidean {χ : Γ × V → Space → ℝ}
    (hχ : IsPartition g h c r χ) (hκ : ∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ))
    (γ : Γ) (p : UpperHalfSpace3) :
    ∑ᶠ x, χ x (γ • p).toEuclidean = ∑ᶠ x, χ x p.toEuclidean ∧
      ∑ᶠ x : Γ × V, χ x (γ • p).toEuclidean • κ x.1 =
        (∑ᶠ x, χ x p.toEuclidean) • κ γ +
          Sl2.adjoint γ.1 (∑ᶠ x : Γ × V, χ x p.toEuclidean • κ x.1) := by
  have hfin : ∀ p : UpperHalfSpace3, {x : Γ × V | χ x p.toEuclidean ≠ 0}.Finite := fun p =>
    (hχ.finite_meeting {p.toEuclidean} isCompact_singleton
      (singleton_subset_iff.2 (toEuclidean_mem_upperHalf p))).subset
      fun x hx => ⟨_, subset_tsupport _ hx, rfl⟩
  have hs : ∀ x : Γ × V, χ x (γ • p).toEuclidean = χ (γ⁻¹ * x.1, x.2) p.toEuclidean :=
    fun x => by rw [← hχ.translate γ (γ⁻¹ * x.1, x.2) p, mul_inv_cancel_left]
  refine ⟨?_, ?_⟩
  · simp only [hs]
    exact finsum_comp_equiv ((Equiv.mulLeft γ⁻¹).prodCongr (Equiv.refl V))
      (f := fun x => χ x p.toEuclidean)
  · rw [← finsum_comp_equiv ((Equiv.mulLeft γ).prodCongr (Equiv.refl V)),
      finsum_eq_sum_of_support_subset _ (s := (hfin p).toFinset),
      finsum_eq_sum_of_support_subset (fun x => χ x p.toEuclidean) (s := (hfin p).toFinset),
      finsum_eq_sum_of_support_subset (fun x => χ x p.toEuclidean • κ x.1)
        (s := (hfin p).toFinset), Finset.sum_smul, map_sum, ← Finset.sum_add_distrib]
    · exact Finset.sum_congr rfl fun x _ => by
        simp [hs, hκ γ x.1, smul_add]
    all_goals intro x hx; simp only [Set.Finite.coe_toFinset]; intro h0; apply hx; simp [hs, h0]

/-- High in a cusp all members of a partition of unity vanish. -/
theorem CoreCover.IsPartition.exists_height_bound [Finite ι] [Finite V] {χ : Γ × V → Space → ℝ}
    (hχ : IsPartition g h c r χ) (hD : IsCuspData Γ g h m l τ) (i : ι) :
    ∃ H : ℝ, h i ≤ H ∧ ∀ q : UpperHalfSpace3, H < q.height →
      ∀ x, χ x (g i • q).toEuclidean = 0 := by
  have hKc : IsCompact (⋃ x, closedBall (c x) r) :=
    isCompact_iUnion fun x => isCompact_closedBall _ _
  obtain ⟨T, hT, hTmem⟩ := hD.exists_finite_translates hKc
  obtain ⟨H, hH⟩ : BddAbove (⋃ x ∈ T, (fun q => ((g x.1)⁻¹ • x.2 • q).height) ''
      ⋃ y, closedBall (c y) r) :=
    (hT.isCompact_biUnion fun x _ => hKc.image (continuous_height.comp
      ((continuous_const_smul _).comp (continuous_const_smul _)))).bddAbove
  refine ⟨max H (h i), le_max_right _ _, fun q hwH x => ?_⟩
  by_contra hne
  obtain ⟨z, hz, hzq⟩ := hχ.tsupport_subset x (subset_tsupport _ hne)
  rw [toEuclidean_injective hzq] at hz
  have hmem : x.1⁻¹ • g i • q ∈ ⋃ y, closedBall (c y) r := mem_iUnion.2 ⟨x.2, by
    rw [mem_closedBall, ← dist_isometry_smul x.1, smul_inv_smul]
    exact (mem_ball.1 hz).le⟩
  have hxq : (g i)⁻¹ • x.1 • x.1⁻¹ • g i • q = q := by rw [smul_inv_smul, inv_smul_smul]
  obtain ⟨δ, hδ, hδw⟩ := hTmem i x.1 _ hmem (by
    rw [hxq]
    exact le_of_max_le_right hwH.le)
  have := hH (mem_biUnion hδ ⟨_, hmem, rfl⟩)
  simp only at this
  rw [← hδw, hxq] at this
  exact this.not_gt (lt_of_le_of_lt (le_max_left _ _) hwH)

/-- **A potential of a cocycle without class at the cusps**: a smooth function whose increments
are the cocycle and which high in the cusps is affine in the imaginary horizontal coordinate. -/
theorem IsCoreCover.exists_potential [Finite ι] [Finite V] (hC : IsCoreCover Γ g h c r)
    (hD : IsCuspData Γ g h m l τ) (hκ : ∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ))
    (hz : ∀ i, Sl2.frameAdjoint (g i) (κ (m i)) 2 = 0) :
    ∃ F : Space → Sl2, ContDiffOn ℝ ∞ F upperHalf ∧
      (∀ (γ : Γ), ∀ v ∈ upperHalf, F (chartMap γ.1 v) = Sl2.adjoint γ.1 (F v) + κ γ) ∧
      ∀ i, ∃ (H : ℝ) (b : ℂ) (Y : Sl2), h i ≤ H ∧ ∀ w : Space, H < w 2 →
        F (chartMap (toIsometryEquiv (g i)) w) =
          w 1 • Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, b, 0] + Y := by
  classical
  obtain ⟨χ, hχ⟩ := hC.exists_partition hD
  obtain ⟨b, Y, E, hE, hEγ⟩ := hC.exists_horoballPotential hD hκ hz
  let ρ : UpperHalfSpace3 → ℝ := fun p => ∑ᶠ x, χ x p.toEuclidean
  let S : UpperHalfSpace3 → Sl2 := fun p => ∑ᶠ x, χ x p.toEuclidean • κ x.1
  let P : UpperHalfSpace3 → Sl2 := fun p => S p + (1 - ρ p) • E p
  have hone : ∀ p : UpperHalfSpace3,
      (¬∃ x : ι × Γ, h x.1 * Real.exp (-r) < ((g x.1)⁻¹ • x.2 • p).height) →
      ∀ q, dist q p < r → ρ q = 1 := fun p hp q hq => hχ.finsum_eq_one_of_dist_lt hp hq
  have hequiv : ∀ (γ : Γ) (p : UpperHalfSpace3),
      P (γ • p) = Sl2.adjoint γ.1 (P p) + κ γ := by
    intro γ p
    obtain ⟨he, hS⟩ := hχ.finsum_smul_toEuclidean hκ γ p
    simp only [P, S, ρ, hS, he, map_add, map_smul]
    by_cases hp : ∃ x : ι × Γ, h x.1 * Real.exp (-r) < ((g x.1)⁻¹ • x.2 • p).height
    · obtain ⟨⟨i, δ⟩, hx⟩ := hp
      rw [hEγ γ i δ p hx.le]
      simp only [smul_add, sub_smul, one_smul]
      abel
    · simp [hχ.finsum_eq_one_of_dist_lt hp (show dist p p < r by simp [hC.radius_pos])]
      abel
  refine ⟨fun v => P (euclideanChart.symm v), fun v hv => ?_, fun γ v hv => ?_, fun i => ?_⟩
  · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    obtain ⟨K, hK, hKu, hKc⟩ := local_compact_nhds (isOpen_upperHalf.mem_nhds hv)
    set t := (hχ.finite_meeting K hKc hKu).toFinset
    have hts : ∀ q : UpperHalfSpace3, q.toEuclidean ∈ K → ∀ x, χ x q.toEuclidean ≠ 0 → x ∈ t :=
      fun q hq x hx => (hχ.finite_meeting K hKc hKu).mem_toFinset.2
        ⟨_, subset_tsupport _ hx, hq⟩
    have hSs : ∀ q : UpperHalfSpace3, q.toEuclidean ∈ K →
        S q = ∑ x ∈ t, χ x q.toEuclidean • κ x.1 := fun q hq =>
      finsum_eq_sum_of_support_subset _ fun x hx =>
        hts q hq x fun h0 => hx (by simp [h0])
    have hρs : ∀ q : UpperHalfSpace3, q.toEuclidean ∈ K → ρ q = ∑ x ∈ t, χ x q.toEuclidean :=
      fun q hq => finsum_eq_sum_of_support_subset _ fun x hx => hts q hq x hx
    have hsum : ContDiffAt ℝ ∞ (fun w : Space => ∑ x ∈ t, χ x w • κ x.1) p.toEuclidean :=
      ContDiffAt.sum fun x _ => (hχ.contDiff x).contDiffAt.smul contDiffAt_const
    have hcont : ContinuousAt euclideanChart.symm p.toEuclidean :=
      euclideanChart.continuousAt_symm (by simp [euclideanChart])
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hp : ∃ x : ι × Γ, h x.1 * Real.exp (-r) < ((g x.1)⁻¹ • x.2 • p).height
    · obtain ⟨⟨i, δ⟩, hx⟩ := hp
      set e := (toIsometryEquiv (g i))⁻¹ * δ.1 with he
      have hev : (fun w => P (euclideanChart.symm w)) =ᶠ[𝓝 p.toEuclidean] fun w =>
          (∑ x ∈ t, χ x w • κ x.1) + (1 - ∑ x ∈ t, χ x w) •
            (Sl2.adjoint δ⁻¹.1 (chartMap e w 1 • Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, b i, 0]
              + Y i) + κ δ⁻¹) := by
        have hop : IsOpen {q : UpperHalfSpace3 |
            h i * Real.exp (-r) < ((g i)⁻¹ • δ • q).height} :=
          isOpen_lt continuous_const
            (continuous_height.comp ((continuous_const_smul _).comp (continuous_const_smul _)))
        filter_upwards [hK, isOpen_upperHalf.mem_nhds hv,
          hcont.preimage_mem_nhds
            (hop.mem_nhds (by simpa [euclideanChart_symm_toEuclidean] using hx))] with w hw hwu hwq
        obtain ⟨q, rfl⟩ := exists_toEuclidean_eq hwu
        rw [mem_preimage, euclideanChart_symm_toEuclidean] at hwq
        have hq : chartMap e q.toEuclidean = ((g i)⁻¹ • δ • q).toEuclidean := by
          rw [chartMap_toEuclidean, he, ← map_inv]
          rfl
        simp only [euclideanChart_symm_toEuclidean, P, hSs q hw, hρs q hw, hE i δ q hwq.le, hq]
        rfl
      refine (hsum.add ((contDiffAt_const.sub (ContDiffAt.sum fun x _ =>
        (hχ.contDiff x).contDiffAt)).smul (((Sl2.adjoint _).contDiff.contDiffAt.comp _
          ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp _
            ((contDiffOn_chartMap e).contDiffAt (isOpen_upperHalf.mem_nhds hv))).smul
              contDiffAt_const).add contDiffAt_const)).add
                contDiffAt_const))).congr_of_eventuallyEq hev
    · refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [hK, isOpen_upperHalf.mem_nhds hv,
        hcont.preimage_mem_nhds (ball_mem_nhds _ hC.radius_pos)] with w hw hwu hwq
      obtain ⟨q, rfl⟩ := exists_toEuclidean_eq hwu
      rw [mem_preimage, euclideanChart_symm_toEuclidean, euclideanChart_symm_toEuclidean] at hwq
      simp [P, euclideanChart_symm_toEuclidean, hSs q hw, hone p hp q hwq]
  · obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    simp only [chartMap_toEuclidean, euclideanChart_symm_toEuclidean]
    exact hequiv γ p
  · obtain ⟨H, hH, h0⟩ := hχ.exists_height_bound hD i
    refine ⟨H, b i, Y i, hH, fun w hw => ?_⟩
    obtain ⟨q, rfl⟩ := exists_toEuclidean_eq
      (show 0 < w 2 from (hD.height_pos i).trans (hH.trans_lt hw))
    simp only [chartMap_toEuclidean, euclideanChart_symm_toEuclidean]
    show P (g i • q) = _
    have hadm : h i * Real.exp (-r) ≤ ((g i)⁻¹ • (1 : Γ) • g i • q).height := by
      rw [one_smul, inv_smul_smul]
      exact (mul_le_of_le_one_right (hD.height_pos i).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hC.radius_pos.le))).trans (hH.trans hw.le)
    simp [P, S, ρ, h0 q hw, hE _ _ _ hadm, Sl2.cocycle_one hκ, Sl2.adjoint_one, inv_smul_smul]
    rfl

end Canon

end
