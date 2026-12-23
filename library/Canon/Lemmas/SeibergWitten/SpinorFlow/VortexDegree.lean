/-
The degree of vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.SectionDegree
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexEnd
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff

/-!
# The degree of vortices

The critical points of the functional of Chern, Simons and Dirac are graded by the spectral flow to
a large constant spinor.

## Main result

* `SeibergWitten.SpinorFlow.exists_flow_one`
-/

open Complex Filter Manifold Manifold3 Set Topology
open InstantonFloer.Closed (OrientedFrame)
open MonopoleFloer (conjugateField)
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (orbitSpinor)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

section Vacuum

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {X : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e} {κ : ℝ} {m : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field Y}

/-- The vacuum of a vortex set, cut off near the orbits. -/
theorem exists_smooth_vacuum
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hm : IsVortexSet he X v T κ m g η x) : ∃ a : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a ∧
      (∀ y, imQ (v y) * a y = a y * imQ (direction he X y)) ∧
      ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → a y = x.2 y := by
  let F (i : ι) (p : ℝ × ℂ) : ℝ := (T i).cutoff ((8 / 3 : ℝ) * p.2)
  have hF (i : ι) (t : ℝ) (z : ℂ) : F i (t + (T i).period, z) = F i (t, z) := rfl
  have hF0 (i : ι) (p : ℝ × ℂ) (hp : (T i).radius / 4 ≤ ‖p.2‖) : F i p = 0 := by
    refine (T i).cutoff_eq_zero ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hF1 (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 8) : F i p = 1 := by
    refine (T i).cutoff_eq_one ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  let χ (y : Y) : ℝ := 1 - ∑ i, (T i).extend (F i) y
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ :=
    contMDiff_const.sub (contMDiff_finsetSum fun i _ => (T i).contMDiff_extend he
      ((T i).contDiff_cutoff.comp (contDiff_const.mul contDiff_snd)) (hF i)
        (by linarith [(T i).radius_pos]) (hF0 i))
  have hχ0 (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius / 8) : χ (T i p) = 0 := by
    simp only [χ]
    rw [sum_extend_apply hd (hF i) (by linarith [(T i).radius_pos]), hF1 i p hp, sub_self]
  have hχ1 (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) : χ y = 1 := by
    refine (sub_eq_self).2 (Finset.sum_eq_zero fun i _ => ?_)
    by_cases h : y ∈ (T i).image (T i).radius
    · obtain ⟨p, hp, rfl⟩ := h
      rw [(T i).extend_apply (hF i) hp]
      exact hF0 i p (le_of_not_gt fun h => hy i ⟨p, h, rfl⟩)
    · exact (T i).extend_eq_zero h
  refine ⟨fun y => χ y • x.2 y, fun y => ?_, fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ ⋃ i, (T i).orbit
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      have hp0 : p.2 = 0 := hp
      have hp8 : ‖p.2‖ < (T i).radius / 8 := by
        rw [hp0, norm_zero]
        linarith [(T i).radius_pos]
      refine contMDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
      filter_upwards [((T i).isOpen_image he (by linarith [(T i).radius_pos])).mem_nhds
        ⟨p, hp8, rfl⟩] with y' hy'
      obtain ⟨q, hq, rfl⟩ := hy'
      show χ (T i q) • x.2 (T i q) = 0
      rw [hχ0 i q hq, zero_smul]
    · have ho : IsOpen (⋃ i, (T i).orbit)ᶜ := by
        refine (isClosed_iUnion_of_finite fun i => ?_).isOpen_compl
        have h1 : (T i).orbit = T i '' {p | ‖p.2‖ ≤ 0} := by simp [LinearTube.orbit]
        rw [h1]
        exact (T i).isClosed_image_le (T i).radius_pos
      exact hχ.contMDiffAt.smul (hm.isVacuum.contMDiffOn_spinor.contMDiffAt (ho.mem_nhds hy))
  · by_cases hy : y ∈ ⋃ i, (T i).orbit
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      have hp0 : p.2 = 0 := hp
      have h1 : χ (T i p) = 0 := hχ0 i p (by
        rw [hp0, norm_zero]
        linarith [(T i).radius_pos])
      simp only [h1, zero_smul, mul_zero, zero_mul]
    · simp only [mul_smul_comm, smul_mul_assoc, hm.isVacuum.imQ_mul y hy]
  · simp only [hχ1 y hy, one_smul]

omit [Fintype ι] in
/-- A section of the second line bundle which has the value one in the tubes, after the field is
turned. -/
theorem exists_smooth_star [Finite ι] [CompactSpace Y] {f : (y : Y) → TangentSpace (𝓡 3) y}
    (hT : ∀ i, (T i).IsAdapted he X v 0) {h : Y → ℍ[ℝ]} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (h1 : ∀ y, Quaternion.normSq (h y) = 1)
    (hX : ∀ y, imQ (direction he X y) = star (h y) * imQ (direction he f y) * h y) :
    ∃ b : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b ∧
      (∀ y, imQ (v y) * b y = -(b y * imQ (direction he f y))) ∧
      ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → b (T i p) = star (h (T i p)) := by
  have h2 (i : ι) : (T i).radius / 2 < (T i).radius := half_lt_self (T i).radius_pos
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    (s := (⋃ i, (T i).image (T i).radius)ᶜ) (t := ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 2})
    (isOpen_iUnion fun i => (T i).isOpen_image he le_rfl).isClosed_compl
    (isClosed_iUnion_of_finite fun i => (T i).isClosed_image_le (h2 i))
    (disjoint_compl_left_iff_subset.2 (iUnion_mono fun i => image_mono fun p hp =>
      lt_of_le_of_lt hp (h2 i)))
  refine ⟨fun y => χ y • star (h y), fun y => χ.contMDiff.contMDiffAt.smul
    (contMDiff_star_quaternion hh).contMDiffAt, fun y => ?_, fun i p hp => ?_⟩
  · by_cases hy : y ∈ ⋃ i, (T i).image (T i).radius
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      simp only [mul_smul_comm, smul_mul_assoc, (imQ_mul_star (hT i) h1 hX hi).2, smul_neg]
    · have h3 : χ y = 0 := hχ0 hy
      simp only [h3, zero_smul, mul_zero, zero_mul, neg_zero]
  · have h3 : χ (T i p) = 1 := hχ1 (mem_iUnion.2 ⟨i, p, hp, rfl⟩)
    simp only [h3, one_smul]

end Vacuum

/-- **The degree of vortices.** The flow from a pair near vortices along closed orbits to a large
constant spinor depends only on the vacuum and the orbits. -/
theorem exists_flow_one (D : SliceDatum) {o : Manifold.Orientation (𝓡 3) D.Slice}
    (ho : ∀ y, ((D.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    {c₀ : MonopoleFloer.Field D.Slice} (hq : D.perturbation = fun _ => c₀)
    {X : (y : D.Slice) → TangentSpace (𝓡 3) y}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
    (hX0 : ∀ y, X y ≠ 0) {h : D.Slice → ℍ[ℝ]} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (h1 : ∀ y, Quaternion.normSq (h y) = 1) (hhX : ∀ y, imQ (direction D.isLocalFrameOn X y) =
      star (h y) * imQ (direction D.isLocalFrameOn D.field y) * h y) {v : D.Slice → Fin 3 → ℝ}
    {ι : Type*} [Fintype ι] {T : ι → LinearTube D.frame}
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {κ : ℝ} (hκ : 0 < κ) {m : ι → ℕ} {g : ι → ℂ → ℝ} {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    {x : MonopoleFloer.Field D.Slice} (hm : IsVortexSet D.isLocalFrameOn X v T κ m g η x)
    {Φ : ι → ℝ → ℂ →L[ℝ] ℂ} (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t)
    (hN : ∀ i, ∀ k ∈ Finset.Icc 1 (m i), ∀ z, Φ i (k * (T i).period) z = z → z = 0) :
    ∃ k : ℤ, ∀ C, ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w, IsApproximate T κ (fun i => realConnection (g i))
      (fun i z => z ^ m i * Real.exp (g i z)) x η C ρ
        (conjugateField D.isLocalFrameOn D.field h w) →
      ∀ᶠ t : ℝ in atTop, D.flow w (0, fun _ => (t : ℍ[ℝ])) = k := by
  let e : OrientedFrame o := ⟨D.frame, D.isLocalFrameOn, ho⟩
  have hs1 (y : D.Slice) : h y * star (h y) = 1 := by
    rw [Quaternion.self_mul_star, h1, Quaternion.coe_one]
  have hs2 (y : D.Slice) : star (h y) * h y = 1 := by
    rw [Quaternion.star_mul_self, h1, Quaternion.coe_one]
  obtain ⟨a, ha, hav, hax⟩ := exists_smooth_vacuum hd hm
  obtain ⟨b, hb, hbv, hbT⟩ := exists_smooth_star hm.isAdapted hh h1 hhX
  have ha' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => a y * star (h y) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) ha (contMDiff_star_quaternion hh)
  let σ (y : D.Slice) : ℍ[ℝ] := a y * star (h y) + b y
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ := ha'.add hb
  let n : ℤ := -∑ i, ∑ k ∈ Finset.Icc 1 (m i), conleyZehnderIndex (Φ i) (k * (T i).period)
  refine ⟨⌊n + (spinorDegree e σ - spinorDegree e fun _ => 1)⌋, fun C => ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := exists_path_flow D hq hX hX0 hh h1 hhX hd hκ hm hΦ0 hΦ hN e rfl C
  refine ⟨ρ₀, fun ρ hρ w hw => ?_⟩
  have h2 (y : D.Slice) : imQ (v y) * (a y * star (h y)) =
      a y * star (h y) * imQ (direction D.isLocalFrameOn D.field y) := by
    rw [← mul_assoc, hav, hhX, mul_assoc, mul_assoc _ (h y), hs1, mul_one, mul_assoc]
  obtain ⟨φ, hφ, hφ1, hφ0, hφs, hws, hflow⟩ := hρ₀ ρ hρ w hw (fun y => a y * star (h y)) b
    ha'.continuous hb.continuous h2 hbv hbT fun y hy => by
      rw [mul_assoc, hs2, mul_one, hax y hy, sub_self, norm_zero]
      exact one_pos
  -- the degree of the spinor does not depend on the pair
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h3 (y : D.Slice) : σ y ≠ 0 := fun h0 =>
    hφ0 1 (right_mem_Icc.2 zero_le_one) y ((hφ1 y).trans h0)
  have h4 (r : ℝ × D.Slice) (hr : ((σ r.2).re, (!₂[(σ r.2).imI, (σ r.2).imJ, (σ r.2).imK] :
      EuclideanSpace ℝ (Fin 3))) = 0) : False := by
    have h5 := congrArg Prod.snd hr
    refine h3 r.2 (QuaternionAlgebra.ext (congrArg Prod.fst hr) ?_ ?_ ?_)
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h5
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h5
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h5
  have hdeg := eq_spinorDegree_sub e (c := fun r => σ r.2) (n := 0) (φ := φ) (φ' := fun _ => σ)
    (hσ.continuous.comp continuous_snd) ⟨∅, 1, isCompact_empty, empty_subset _,
      fun r _ hr => (h4 r hr).elim, one_pos, fun _ _ _ _ => by simp [SignedZeros.count]⟩ one_pos
    (fun r hr => absurd hr (h3 r.2)) hφ (hσ.continuous.comp continuous_snd) hφ1 (fun _ => rfl) hφ0
    (fun _ _ => h3) hφs hσ
  obtain ⟨t₀, ht₀⟩ := exists_forall_flow_eq D e rfl hq (x := (w.1, φ 0)) (y := (0, fun _ => 1))
    ⟨hws.1, hφs⟩ ⟨contMDiff_const, contMDiff_const⟩ (hφ0 0 h01) fun _ => one_ne_zero
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have h5 := ht₀ (max t₀ 1) (le_max_left _ _) t ht
  have h6 := hflow (max t₀ 1) (le_max_right _ _)
  have h7 : (t • fun _ : D.Slice => (1 : ℍ[ℝ])) = fun _ => (t : ℍ[ℝ]) := by
    funext y
    exact (Algebra.algebraMap_eq_smul_one (A := ℍ[ℝ]) t).symm
  rw [h7] at h5
  have h8 := SliceDatum.flow_add (D := D) (y := (w.1, max t₀ 1 • φ 0))
    (z := (0, fun _ => (t : ℍ[ℝ]))) hws
    ⟨hws.1, (max t₀ 1 • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφs⟩
    ⟨contMDiff_const, contMDiff_const⟩
  have h9 : (D.flow w (0, fun _ => (t : ℍ[ℝ])) : ℝ) =
      n + (spinorDegree e σ - spinorDegree e fun _ => 1) := by
    rw [← h8, h6, Int.cast_add, h5]
    rw [Int.cast_zero] at hdeg
    simp only [n]
    linarith
  rw [← h9, Int.floor_intCast]

end SeibergWitten.SpinorFlow
