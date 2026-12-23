/-
Homeomorphisms of the sphere that are linear on the radii of discs.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.VertexMap
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Homeomorphisms of the sphere that are linear on the radii of discs

-/

open Set Metric Filter Topology
open scoped OnePoint

noncomputable section

namespace FurtherNotions.PlanarIsotopy

section SphereCone

variable {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {c c' : ℂ} {r r' : ℝ}

/-- Interiors in the plane are interiors in the sphere. -/
theorem interior_image_some (A : Set ℂ) :
    interior (OnePoint.some '' A) = OnePoint.some '' interior A := by
  have h1 := OnePoint.isOpenMap_coe.preimage_interior_eq_interior_preimage
    OnePoint.continuous_coe (OnePoint.some '' A)
  rw [preimage_image_eq _ OnePoint.coe_injective] at h1
  rw [← h1, image_preimage_eq_of_subset]
  exact interior_subset.trans (image_subset_range _ _)

/-- A homeomorphism of the sphere that carries a round disc onto another one carries the boundary
circle onto the other one. -/
theorem image_some_sphere (hr : 0 < r) (hr' : 0 < r')
    (hΦ : Φ '' (OnePoint.some '' closedBall c r) = OnePoint.some '' closedBall c' r') :
    Φ '' (OnePoint.some '' sphere c r) = OnePoint.some '' sphere c' r' := by
  have h1 : Φ '' (OnePoint.some '' ball c r) = OnePoint.some '' ball c' r' := by
    rw [← interior_closedBall c hr.ne', ← interior_closedBall c' hr'.ne', ← interior_image_some,
      Φ.image_interior, hΦ, interior_image_some]
  rw [← closedBall_sdiff_ball, ← closedBall_sdiff_ball, image_sdiff OnePoint.coe_injective,
    image_sdiff Φ.injective, hΦ, h1, image_sdiff OnePoint.coe_injective]

/-- The map which is linear on the radii of the unit disc and has the values of `f` elsewhere. -/
def sphereCone (f : OnePoint ℂ → OnePoint ℂ) (q : OnePoint ℂ) : OnePoint ℂ :=
  q.elim (f ∞) fun z => if ‖z‖ ≤ 1 then ↑((‖z‖ : ℂ) * (f ↑(z / ‖z‖)).elim 0 id) else f z

section

variable (hΦ : Φ '' (OnePoint.some '' closedBall 0 1) = OnePoint.some '' closedBall 0 1)
include hΦ

/-- The points of the unit circle go to points of the unit circle. -/
theorem apply_coe_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ↑((Φ z).elim 0 id) = Φ z ∧ ‖(Φ z).elim 0 id‖ = 1 := by
  obtain ⟨z', hz', h⟩ : Φ z ∈ OnePoint.some '' sphere (0 : ℂ) 1 := by
    rw [← image_some_sphere one_pos one_pos hΦ]
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz))
  rw [← h]
  exact ⟨rfl, mem_sphere_zero_iff_norm.1 hz'⟩

/-- On the unit circle the map has the values of `Φ`. -/
theorem sphereCone_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : sphereCone Φ z = Φ z := by
  rw [sphereCone, OnePoint.elim_some]
  split_ifs with h
  · have h1 := le_antisymm h hz
    rw [h1, Complex.ofReal_one, one_mul, div_one]
    exact (apply_coe_of_norm_eq_one hΦ h1).1
  · rfl

/-- The map made from a homeomorphism of the sphere that preserves the unit disc is continuous. -/
theorem continuous_sphereCone : Continuous (sphereCone Φ) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  cases q with
  | infty =>
    refine Φ.continuous.continuousAt.congr ?_
    rw [EventuallyEq, OnePoint.nhds_infty_eq, eventually_sup, eventually_map,
      coclosedCompact_eq_cocompact]
    refine ⟨?_, rfl⟩
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)] with z hz
    exact (sphereCone_of_one_le hΦ hz).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    refine Continuous.continuousAt ?_
    refine Continuous.if_le (OnePoint.continuous_coe.comp ?_)
      (Φ.continuous.comp OnePoint.continuous_coe) continuous_norm continuous_const fun z hz => ?_
    · refine continuous_iff_continuousAt.2 fun z => ?_
      rcases eq_or_ne z 0 with rfl | hz
      · have h : ∀ z : ℂ, ‖(‖z‖ : ℂ) * (Φ ↑(z / ‖z‖)).elim 0 id‖ = ‖z‖ := fun z => by
          rcases eq_or_ne z 0 with rfl | hz
          · simp
          · rw [norm_mul, (apply_coe_of_norm_eq_one hΦ _).2, mul_one, Complex.norm_real, norm_norm]
            rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
        rw [ContinuousAt, norm_zero, Complex.ofReal_zero, zero_mul,
          tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [h]
        exact tendsto_norm_zero
      · have h : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
        have h1 : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) z :=
          (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        have h2 : ContinuousAt (fun q : OnePoint ℂ => q.elim 0 id) (Φ ↑(z / ‖z‖)) := by
          rw [← (apply_coe_of_norm_eq_one hΦ _).1, OnePoint.continuousAt_coe]
          · exact continuousAt_id
          · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
        have h3 : ContinuousAt (fun z : ℂ => Φ ↑(z / ‖z‖)) z :=
          (Φ.continuous.comp OnePoint.continuous_coe).continuousAt.comp (continuousAt_id.div h1 h)
        exact h1.mul (ContinuousAt.comp (f := fun z : ℂ => Φ ↑(z / ‖z‖)) h2 h3)
    · rw [hz, Complex.ofReal_one, one_mul, div_one]
      exact (apply_coe_of_norm_eq_one hΦ hz).1

/-- Outside the open unit disc the map has the values of `Φ`. -/
theorem sphereCone_of_notMem {q : OnePoint ℂ} (hq : q ∉ OnePoint.some '' ball (0 : ℂ) 1) :
    sphereCone Φ q = Φ q := by
  cases q with
  | infty => rfl
  | coe z =>
    rw [OnePoint.coe_injective.mem_set_image, mem_ball_zero_iff, not_lt] at hq
    exact sphereCone_of_one_le hΦ hq

/-- The maps made from a homeomorphism that preserves the unit disc and from its inverse cancel. -/
theorem sphereCone_symm (q : OnePoint ℂ) : sphereCone Φ.symm (sphereCone Φ q) = q := by
  have hΦ' : Φ.symm '' (OnePoint.some '' closedBall 0 1) = OnePoint.some '' closedBall 0 1 := by
    conv_lhs => rw [← hΦ]
    rw [← image_comp, Φ.symm_comp_self, image_id]
  have hsub : OnePoint.some '' ball (0 : ℂ) 1 ⊆ OnePoint.some '' closedBall (0 : ℂ) 1 :=
    image_mono ball_subset_closedBall
  by_cases hq : q ∈ OnePoint.some '' closedBall (0 : ℂ) 1
  · obtain ⟨z, hz, rfl⟩ := hq
    rw [mem_closedBall_zero_iff] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [sphereCone]
    have h0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
    obtain ⟨h1, h2⟩ := apply_coe_of_norm_eq_one hΦ (z := z / ‖z‖) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz0)])
    have h3 : sphereCone Φ z = ↑((‖z‖ : ℂ) * (Φ ↑(z / ‖z‖)).elim 0 id) := if_pos hz
    have h4 : ‖(‖z‖ : ℂ) * (Φ ↑(z / ‖z‖)).elim 0 id‖ = ‖z‖ := by
      rw [norm_mul, h2, mul_one, Complex.norm_real, norm_norm]
    rw [h3, sphereCone, OnePoint.elim_some, h4, if_pos hz, mul_div_cancel_left₀ _ h0, h1,
      Φ.symm_apply_apply, OnePoint.elim_some, id, mul_div_cancel₀ _ h0]
  · rw [sphereCone_of_notMem hΦ fun h => hq (hsub h), sphereCone_of_notMem hΦ' fun h => hq ?_,
      Φ.symm_apply_apply]
    rw [← Φ.injective.mem_set_image, hΦ]
    exact hsub h

end

/-- **Alexander's trick on the sphere.** A homeomorphism of the sphere that carries a round disc
onto another one may be changed inside the disc so that it is linear on every radius. -/
theorem exists_sphere_linear_on_radii_disc (hr : 0 < r) (hr' : 0 < r')
    (hΦ : Φ '' (OnePoint.some '' closedBall c r) = OnePoint.some '' closedBall c' r') :
    ∃ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ q ∉ OnePoint.some '' ball c r, Ψ q = Φ q) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        Ψ ↑(c + t * (r * z)) = ↑(c' + t * ((Φ ↑(c + r * z)).elim 0 id - c')) := by
  have hA : ∀ (c : ℂ) {r : ℝ}, 0 < r → ∃ A : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ z : ℂ, A z = ↑(c + r * z)) ∧
      A '' (OnePoint.some '' ball 0 1) = OnePoint.some '' ball c r ∧
      A '' (OnePoint.some '' closedBall 0 1) = OnePoint.some '' closedBall c r := by
    intro c r hr
    have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have key : ∀ {s t : Set ℂ}, (∀ z : ℂ, c + r * z ∈ t ↔ z ∈ s) →
        ((Homeomorph.mulLeft₀ (r : ℂ) h0).trans (Homeomorph.addLeft c)).onePointCongr ''
          (OnePoint.some '' s) = OnePoint.some '' t := by
      refine fun {s t} h => Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨c + r * z, (h z).2 hz, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨z, rfl, -⟩ := IsSameDisc.exists_eq hr c p
        exact ⟨z, ⟨z, (h z).1 hp, rfl⟩, rfl⟩
    refine ⟨_, fun _ => rfl, key fun z => ?_, key fun z => ?_⟩
    · rw [mem_ball, IsSameDisc.dist_eq hr, mul_lt_iff_lt_one_right hr, mem_ball_zero_iff]
    · rw [mem_closedBall, IsSameDisc.dist_eq hr, mul_le_iff_le_one_right hr,
        mem_closedBall_zero_iff]
  obtain ⟨A, hA1, hA2, hA3⟩ := hA c hr
  obtain ⟨A', hA1', -, hA3'⟩ := hA c' hr'
  have hB : A.trans (Φ.trans A'.symm) '' (OnePoint.some '' closedBall 0 1) =
      OnePoint.some '' closedBall 0 1 := by
    change (fun z => A'.symm (Φ (A z))) '' _ = _
    rw [← image_image (fun z => A'.symm (Φ z)) A, hA3, ← image_image A'.symm Φ, hΦ, ← hA3',
      ← image_comp, A'.symm_comp_self, image_id]
  have hB' : (A.trans (Φ.trans A'.symm)).symm '' (OnePoint.some '' closedBall 0 1) =
      OnePoint.some '' closedBall 0 1 := by
    conv_lhs => rw [← hB]
    rw [← image_comp, Homeomorph.symm_comp_self, image_id]
  obtain ⟨κ, hκ⟩ : ∃ κ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      ⇑κ = sphereCone (A.trans (Φ.trans A'.symm)) :=
    ⟨⟨⟨_, _, sphereCone_symm hB, fun z => by
      have h := sphereCone_symm hB' z
      rwa [Homeomorph.symm_symm] at h⟩, continuous_sphereCone hB, continuous_sphereCone hB'⟩, rfl⟩
  refine ⟨A.symm.trans (κ.trans A'), fun q hq => ?_, fun z hz t ht => ?_⟩
  · obtain ⟨q, rfl⟩ := A.surjective q
    rw [← hA2, A.injective.mem_set_image] at hq
    change A' (κ (A.symm (A q))) = _
    rw [A.symm_apply_apply, hκ, sphereCone_of_notMem hB hq]
    exact A'.apply_symm_apply _
  · have hz1 := mem_sphere_zero_iff_norm.1 hz
    have h1 : A.symm ↑(c + t * (r * z)) = ↑((t : ℂ) * z) := by
      rw [A.symm_apply_eq, hA1]
      exact congrArg _ (by ring)
    have h2 : ‖(t : ℂ) * z‖ = t := by
      rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    change A' (κ (A.symm _)) = _
    rw [hκ, h1, sphereCone, OnePoint.elim_some, h2, if_pos ht.2, hA1']
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 ht0)]
    obtain ⟨p, hp⟩ : ∃ p : ℂ, Φ ↑(c + r * z) = ↑(c' + r' * p) := by
      obtain ⟨p, -, hp⟩ : Φ ↑(c + r * z) ∈ OnePoint.some '' closedBall c' r' := by
        rw [← hΦ, Φ.injective.mem_set_image, OnePoint.coe_injective.mem_set_image, mem_closedBall,
          IsSameDisc.dist_eq hr, hz1, mul_one]
      obtain ⟨p, rfl, -⟩ := IsSameDisc.exists_eq hr' c' p
      exact ⟨p, hp.symm⟩
    have h3 : A.trans (Φ.trans A'.symm) ↑z = ↑p := by
      change A'.symm (Φ (A z)) = _
      rw [A'.symm_apply_eq, hA1, hA1', hp]
    rw [h3, hp, OnePoint.elim_some, OnePoint.elim_some, id, id]
    exact congrArg _ (by ring)

/-- **Alexander's trick for several discs on the sphere**: a homeomorphism of the sphere that
carries disjoint round discs onto disjoint round discs may be changed inside the discs so that it is
linear on every radius. -/
theorem exists_sphere_linear_on_radii {ι : Type*} [Finite ι] {v v' : ι → ℂ} {ρ ρ' : ι → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, 0 < ρ' i)
    (hd : Pairwise fun i j => Disjoint (closedBall (v i) (ρ i)) (closedBall (v j) (ρ j)))
    (hΦ : ∀ i, Φ '' (OnePoint.some '' closedBall (v i) (ρ i)) =
      OnePoint.some '' closedBall (v' i) (ρ' i)) :
    ∃ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ q, (∀ i, q ∉ OnePoint.some '' ball (v i) (ρ i)) → Ψ q = Φ q) ∧
      ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        Ψ ↑(v i + t * (ρ i * z)) = ↑(v' i + t * ((Φ ↑(v i + ρ i * z)).elim 0 id - v' i)) := by
  classical
  cases nonempty_fintype ι
  have hin : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      v i + t * (ρ i * z) ∈ closedBall (v i) (ρ i) := fun i z hz t ht => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, mem_sphere_zero_iff_norm.1 hz, mul_one, Real.norm_of_nonneg (hρ i).le,
      Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (hρ i).le ht.2
  have hdisj : ∀ i j, i ≠ j → ∀ q ∈ OnePoint.some '' closedBall (v i) (ρ i),
      q ∉ OnePoint.some '' ball (v j) (ρ j) := by
    rintro i j hij _ ⟨p, hp, rfl⟩ h
    rw [OnePoint.coe_injective.mem_set_image] at h
    exact disjoint_left.1 (hd hij) hp (ball_subset_closedBall h)
  suffices h : ∀ s : Finset ι, ∃ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ q, (∀ i ∈ s, q ∉ OnePoint.some '' ball (v i) (ρ i)) → Ψ q = Φ q) ∧
      ∀ i ∈ s, ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        Ψ ↑(v i + t * (ρ i * z)) = ↑(v' i + t * ((Φ ↑(v i + ρ i * z)).elim 0 id - v' i)) by
    obtain ⟨Ψ, h1, h2⟩ := h Finset.univ
    exact ⟨Ψ, fun q hq => h1 q fun i _ => hq i, fun i => h2 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Φ, fun _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s his ih =>
    obtain ⟨Ψ, h1, h2⟩ := ih
    have h3 : ∀ q ∈ OnePoint.some '' closedBall (v i) (ρ i), Ψ q = Φ q := fun q hq =>
      h1 q fun j hj => hdisj i j (fun h => his (h ▸ hj)) q hq
    obtain ⟨χ, h4, h5⟩ := exists_sphere_linear_on_radii_disc (hρ i) (hρ' i)
      ((image_congr h3).trans (hΦ i))
    refine ⟨χ, fun q hq => ?_, fun j hj z hz t ht => ?_⟩
    · rw [h4 q (hq i (Finset.mem_insert_self i s)), h1 q fun j hj =>
        hq j (Finset.mem_insert_of_mem hj)]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [h5 z hz t ht, h3]
        have h6 := hin j z hz 1 (right_mem_Icc.2 zero_le_one)
        rw [Complex.ofReal_one, one_mul] at h6
        exact mem_image_of_mem _ h6
      · rw [h4, h2 j hj z hz t ht]
        exact hdisj j i (fun h => his (h ▸ hj)) _ (mem_image_of_mem _ (hin j z hz t ht))

end SphereCone

end FurtherNotions.PlanarIsotopy
