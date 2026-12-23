/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.InwardSpeed
import Canon.Lemmas.Manifold.Orientation.CollarCompare
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushes of a manifold that follow given lines

A manifold with boundary can be pushed inwards.  If over a part of the boundary lines that run
inwards are given, by a collar of this part, then the push can be changed so that it follows them.

## Main definitions

* `Manifold.IsBoundaryPush`: smooth pushes with positive speed at the boundary.

## Main results

* `Manifold.IsBoundaryPush.exists_follow`: a push that follows given lines.
* `Manifold.exists_isBoundaryPush_follow`: a push that follows the lines of several collars.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

variable {m : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

variable (m) in
/-- The maps `Ψ (t, ·)`, `t ∈ [0, ∞)`, **push the manifold inwards**: they are the identity at time
zero and move the points of the boundary inwards with positive speed. -/
structure IsBoundaryPush (Ψ : EuclideanHalfSpace 1 × W → W) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ Ψ
  zero : ∀ x, Ψ (halfLineMk 0, x) = x
  normalSpeed_pos : ∀ x ∈ (𝓡∂ (m + 1)).boundary W, 0 < normalSpeed (m + 1) Ψ x

/-- Slower time is smooth. -/
theorem contMDiff_slow {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {a : N → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (h0 : ∀ x, 0 ≤ a x) :
    ContMDiff ((𝓡∂ 1).prod I) (𝓡∂ 1) ∞
      fun p : EuclideanHalfSpace 1 × N => halfLineMk (a p.2 * halfLineCoord p.1) :=
  contMDiff_halfLineMk_comp ((ha.comp contMDiff_snd).mul
    (contMDiff_halfLineCoord.comp contMDiff_fst)) fun _ =>
      mul_nonneg (h0 _) (halfLineCoord_nonneg _)

/-- In slower time the speed is smaller. -/
theorem mfderiv_slow {f : EuclideanHalfSpace 1 → W}
    (hf : MDifferentiableAt (𝓡∂ 1) (𝓡∂ (m + 1)) f (halfLineMk 0)) {μ : ℝ} (hμ : 0 ≤ μ) :
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1)) (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1))
      (fun t => f (halfLineMk (μ * halfLineCoord t))) (halfLineMk 0) (EuclideanSpace.single 0 1)) =
    μ * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1)) (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) f (halfLineMk 0)
      (EuclideanSpace.single 0 1)) := by
  set S : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun t => halfLineMk (μ * halfLineCoord t)
  have hS : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ S := contMDiff_halfLineMk_comp
    (contMDiff_const.mul contMDiff_halfLineCoord) fun _ => mul_nonneg hμ (halfLineCoord_nonneg _)
  have hSd := hS.mdifferentiableAt (x := halfLineMk 0) (by simp)
  have h0 : S (halfLineMk 0) = halfLineMk 0 := by simp [S]
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡∂ 1) (𝓡∂ 1) S (halfLineMk 0)
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) f (halfLineMk 0)
  have hA : A (EuclideanSpace.single 0 1) = μ • EuclideanSpace.single 0 1 := by
    have h₁ := (hasMFDerivAt_halfLineCoord (S (halfLineMk 0))).comp _ hSd.hasMFDerivAt
    have h₂ := (hasMFDerivAt_halfLineCoord (halfLineMk 0)).const_smul μ
    have h₃ : halfLineCoord ∘ S = μ • halfLineCoord := funext fun t =>
      halfLineCoord_mk_of_nonneg (mul_nonneg hμ (halfLineCoord_nonneg t))
    rw [h₃] at h₁
    ext i
    rw [Subsingleton.elim i 0]
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => D (EuclideanSpace.single 0 1))
      (hasMFDerivAt_unique h₁ h₂)
  have hc : (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (f ∘ S) (halfLineMk 0) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) = L.comp A := by
    have key : ∀ y, y = halfLineMk 0 → (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) f y :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) = L := by
      rintro _ rfl
      rfl
    exact (mfderiv_comp_of_eq hf hSd h0).trans
      (congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) => D.comp A)
        (key _ h0))
  have h := congrArg (fun D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) =>
    D (EuclideanSpace.single 0 1) 0) hc
  simp only [ContinuousLinearMap.comp_apply, hA, map_smul, PiLp.smul_apply, smul_eq_mul] at h
  exact h

theorem IsBoundaryPush.normalSpeed_slow {Ψ : EuclideanHalfSpace 1 × W → W}
    (hΨ : IsBoundaryPush m Ψ) (a : W → ℝ) {x : W} (h0 : 0 ≤ a x) : normalSpeed (m + 1)
      (fun p => Ψ (halfLineMk (a p.2 * halfLineCoord p.1), p.2)) x =
        a x * normalSpeed (m + 1) Ψ x :=
  mfderiv_slow (f := fun t => Ψ (t, x)) (μ := a x)
    ((hΨ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)) h0

section Shift

variable {P : Type*} [Nonempty P] {g : EuclideanHalfSpace 1 × P → W}

open scoped Classical in
/-- The push along the lines of the collar `g` with the speed `a`. -/
def shift (g : EuclideanHalfSpace 1 × P → W) (a : W → ℝ) (p : EuclideanHalfSpace 1 × W) : W :=
  if p.2 ∈ range g then
    g (halfLineMk (halfLineCoord (invFun g p.2).1 + a p.2 * halfLineCoord p.1), (invFun g p.2).2)
  else p.2

omit [TopologicalSpace W] in
theorem shift_apply (hgi : Injective g) (a : W → ℝ) (t u : EuclideanHalfSpace 1) (q : P) :
    shift g a (t, g (u, q)) =
      g (halfLineMk (halfLineCoord u + a (g (u, q)) * halfLineCoord t), q) := by
  rw [shift, if_pos (mem_range_self _), leftInverse_invFun hgi]

omit [TopologicalSpace W] in
theorem shift_eq_self (hgi : Injective g) {a : W → ℝ} {p : EuclideanHalfSpace 1 × W}
    (h : a p.2 = 0) : shift g a p = p.2 := by
  by_cases hp : p.2 ∈ range g
  · obtain ⟨⟨u, q⟩, hq⟩ := hp
    obtain ⟨t, w⟩ := p
    obtain rfl : g (u, q) = w := hq
    rw [shift_apply hgi, h, zero_mul, add_zero, halfLineMk_coord]
  · exact if_neg hp

variable [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]

theorem contMDiff_shift (hg : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ g)
    (hgi : Injective g) {a : W → ℝ} (ha : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ a) (h0 : ∀ x, 0 ≤ a x)
    (hs : ∀ᶠ x in 𝓝ˢ (range g)ᶜ, a x = 0) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ (shift g a) := by
  rintro ⟨t, w⟩
  by_cases hw : w ∈ range g
  · obtain ⟨y, rfl⟩ := hw
    have hi := contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hg (leftInverse_invFun hgi) y
    have hi' : ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡 m)) ∞
        (fun p : EuclideanHalfSpace 1 × W => invFun g p.2) (t, g y) :=
      ContMDiffAt.comp (t, g y) hi contMDiffAt_snd
    have h₁ : ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ 1) ∞ (fun p : EuclideanHalfSpace 1 × W =>
        halfLineMk (halfLineCoord (invFun g p.2).1 + a p.2 * halfLineCoord p.1)) (t, g y) := by
      refine contMDiffAt_iff_halfLineCoord_comp.2 (ContMDiffAt.congr_of_eventuallyEq ?_
        (Eventually.of_forall fun p => halfLineCoord_mk_of_nonneg (add_nonneg
          (halfLineCoord_nonneg _) (mul_nonneg (h0 _) (halfLineCoord_nonneg _)))))
      exact ((contMDiff_halfLineCoord.contMDiffAt.comp _ hi'.fst)).add
        (((ha.comp contMDiff_snd).mul (contMDiff_halfLineCoord.comp contMDiff_fst)).contMDiffAt)
    refine (hg.contMDiff.contMDiffAt.comp (t, g y) (h₁.prodMk hi'.snd)).congr_of_eventuallyEq ?_
    filter_upwards [(hg.isOpen_range.preimage continuous_snd).mem_nhds
      (show (t, g y) ∈ Prod.snd ⁻¹' range g from mem_range_self y)] with p hp
    exact if_pos hp
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hn := hs.filter_mono (nhds_le_nhdsSet hw)
    filter_upwards [continuousAt_snd.eventually hn] with p hp
    exact shift_eq_self hgi hp

variable [IsManifold (𝓡∂ (m + 1)) ∞ W] [IsManifold (𝓡 m) ∞ P]

/-- The push along given lines moves the points of the boundary inwards. -/
theorem normalSpeed_shift_pos (hg : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ g)
    (hgi : Injective g) {a : W → ℝ} {x : W} (hx : x ∈ (𝓡∂ (m + 1)).boundary W) (hr : x ∈ range g)
    (h0 : 0 < a x) : 0 < normalSpeed (m + 1) (shift g a) x := by
  obtain ⟨⟨u, q⟩, rfl⟩ := hr
  have hu : halfLineCoord u = 0 := by
    have h : (u, q) ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary (EuclideanHalfSpace 1 × P) :=
      (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hg (u, q))).2 hx
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    exact (mem_boundary_euclideanHalfSpace_iff _).1 h.1
  obtain rfl : u = halfLineMk 0 := by rw [← hu, halfLineMk_coord]
  have hd := (hg (halfLineMk 0, q)).mdifferentiableAt (by simp)
  obtain ⟨-, -, hpos⟩ := mfderiv_halfLine_prod_apply (hg (halfLineMk 0, q)) hx rfl
  have hf : MDifferentiableAt (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => g (t, q)) (halfLineMk 0) :=
    (hg.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hs : (fun t => shift g a (t, g (halfLineMk 0, q))) =
      fun t => g (halfLineMk (a (g (halfLineMk 0, q)) * halfLineCoord t), q) := funext fun t => by
    rw [shift_apply hgi, halfLineCoord_mk_of_nonneg le_rfl, zero_add]
  have hι : MDifferentiableAt (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 m)) (fun t : EuclideanHalfSpace 1 => (t, q))
      (halfLineMk 0) := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hp := mfderiv_comp (I := 𝓡∂ 1) (I' := (𝓡∂ 1).prod (𝓡 m)) (I'' := 𝓡∂ (m + 1)) (halfLineMk 0)
    hd hι
  rw [mfderiv_prod_left] at hp
  have h₁ := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) =>
    L (EuclideanSpace.single 0 1) 0) hp
  unfold normalSpeed
  rw [hs]
  refine (mul_pos h0 ?_).trans_eq (mfderiv_slow hf h0.le).symm
  exact hpos.trans_eq h₁.symm

/-- **A push that follows given lines.**  Let `g` be a collar of a part of the boundary.  A push can
be changed so that it moves the points `g (0, q)`, for `q` near a compact set, along the lines of
`g`, and so that points whose way misses the image of `g` move as before. -/
theorem IsBoundaryPush.exists_follow [T2Space W] [CompactSpace W] {Ψ : EuclideanHalfSpace 1 × W → W}
    (hΨ : IsBoundaryPush m Ψ) (hg : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ g)
    (hgi : Injective g) {K : Set P} (hK : IsCompact K) :
    ∃ Ψ' : EuclideanHalfSpace 1 × W → W, IsBoundaryPush m Ψ' ∧
      (∃ N, IsOpen N ∧ K ⊆ N ∧ ∀ q ∈ N, ∀ t, Ψ' (t, g (halfLineMk 0, q)) = g (t, q)) ∧
      ∀ t, ∀ x ∉ range g, Ψ (t, x) ∉ range g → Ψ' (t, x) = Ψ (t, x) := by
  have hc := hg.contMDiff.continuous
  have hKc : IsClosed (g '' ({halfLineMk 0} ×ˢ K)) :=
    ((isCompact_singleton.prod hK).image hc).isClosed
  obtain ⟨a, ha0, ha1, haI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (m + 1)) (n := ⊤)
    hg.isOpen_range.isClosed_compl hKc
    (disjoint_compl_left_iff_subset.2 (image_subset_range _ _))
  set Φ : EuclideanHalfSpace 1 × W → W := fun p =>
    Ψ (halfLineMk ((1 - a p.2) * halfLineCoord p.1), p.2) with hΦ
  have ha : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ a := a.contMDiff
  have hΦs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) ∞ Φ := hΨ.contMDiff.comp
    ((contMDiff_slow (contMDiff_const.sub ha) fun x => sub_nonneg.2 (haI x).2).prodMk contMDiff_snd)
  have hz : ∀ μ : ℝ, halfLineMk (μ * halfLineCoord (halfLineMk 0)) = halfLineMk 0 := fun μ => by
    rw [halfLineCoord_mk_of_nonneg le_rfl, mul_zero]
  have hΦ0 : ∀ x, Φ (halfLineMk 0, x) = x := fun x => by rw [hΦ]; simp only [hz, hΨ.zero]
  have hout : ∀ x ∉ range g, a x = 0 := fun x hx => (subset_of_mem_nhdsSet ha0) hx
  have hS := contMDiff_shift hg hgi ha (fun x => (haI x).1) ha0
  have hS0 : ∀ x, shift g a (halfLineMk 0, x) = x := fun x => by
    by_cases hx : x ∈ range g
    · obtain ⟨⟨u, q⟩, rfl⟩ := hx
      rw [shift_apply hgi, halfLineCoord_mk_of_nonneg le_rfl, mul_zero, add_zero, halfLineMk_coord]
    · exact shift_eq_self hgi (hout x hx)
  refine ⟨fun p => shift g a (p.1, Φ p), ⟨hS.comp (contMDiff_fst.prodMk hΦs), fun x => ?_,
    fun x hx => ?_⟩, ?_, fun t x hx hx' => ?_⟩
  · show shift g a (halfLineMk 0, Φ (halfLineMk 0, x)) = x
    rw [hΦ0, hS0]
  · have hΦx := hΨ.normalSpeed_slow (fun x => 1 - a x) (sub_nonneg.2 (haI x).2)
    rw [normalSpeed_comp hΦs hS hΦ0 hS0, hΦx]
    have hpos := hΨ.normalSpeed_pos x hx
    rcases (haI x).1.eq_or_lt with h | h
    · have hc : (fun t => shift g a (t, x)) = fun _ => x := funext fun t => shift_eq_self hgi h.symm
      have h0 : normalSpeed (m + 1) (shift g a) x = 0 := by
        unfold normalSpeed
        rw [hc, mfderiv_const]
        rfl
      rw [h0, ← h, sub_zero, one_mul, zero_add]
      exact hpos
    · exact add_pos_of_pos_of_nonneg (normalSpeed_shift_pos hg hgi hx
        (by_contra fun hr => h.ne' (hout x hr)) h) (mul_nonneg (sub_nonneg.2 (haI x).2) hpos.le)
  · refine ⟨interior {q | a (g (halfLineMk 0, q)) = 1}, isOpen_interior, fun q hq => ?_,
      fun q hq t => ?_⟩
    · refine mem_interior_iff_mem_nhds.2 ?_
      have hm := mem_image_of_mem g (mk_mem_prod (mem_singleton (halfLineMk 0)) hq)
      have h₁ : ∀ᶠ x in 𝓝 (g (halfLineMk 0, q)), a x = 1 := ha1.filter_mono (nhds_le_nhdsSet hm)
      exact (hc.comp (Continuous.prodMk_right (halfLineMk 0))).continuousAt.eventually h₁
    · have h₁ : a (g (halfLineMk 0, q)) = 1 :=
        interior_subset (s := {q | a (g (halfLineMk 0, q)) = 1}) hq
      have h₂ : Φ (t, g (halfLineMk 0, q)) = g (halfLineMk 0, q) := by
        simp only [hΦ, h₁, sub_self, zero_mul, hΨ.zero]
      show shift g a (t, Φ (t, g (halfLineMk 0, q))) = g (t, q)
      rw [h₂, shift_apply hgi, h₁, halfLineCoord_mk_of_nonneg le_rfl, zero_add, one_mul,
        halfLineMk_coord]
  · show shift g a (t, Φ (t, x)) = Ψ (t, x)
    have : Φ (t, x) = Ψ (t, x) := by
      simp only [hΦ, hout x hx, sub_zero, one_mul, halfLineMk_coord]
    rw [this]
    exact shift_eq_self hgi (hout _ hx')

/-- **A push that follows the lines of finitely many collars** of parts of the boundary, with
disjoint images, near given compact sets. -/
theorem exists_isBoundaryPush_follow [T2Space W] [CompactSpace W] {ι : Type*} [Finite ι]
    {g : ι → EuclideanHalfSpace 1 × P → W}
    (hg : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (g i))
    (hgi : ∀ i, Injective (g i)) (hd : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    {K : ι → Set P} (hK : ∀ i, IsCompact (K i)) :
    ∃ Ψ : EuclideanHalfSpace 1 × W → W, IsBoundaryPush m Ψ ∧ ∀ i, ∃ N, IsOpen N ∧ K i ⊆ N ∧
      ∀ q ∈ N, ∀ t, Ψ (t, g i (halfLineMk 0, q)) = g i (t, q) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ Ψ : EuclideanHalfSpace 1 × W → W, IsBoundaryPush m Ψ ∧
      ∀ i ∈ s, ∃ N, IsOpen N ∧ K i ⊆ N ∧ ∀ q ∈ N, ∀ t, Ψ (t, g i (halfLineMk 0, q)) = g i (t, q) by
    obtain ⟨Ψ, hΨ, h⟩ := h Finset.univ
    exact ⟨Ψ, hΨ, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨Ψ, hΨ, hΨ0, -, hs⟩ := exists_contMDiff_normalSpeed_pos (n := m + 1) (M := W)
    exact ⟨Ψ, ⟨hΨ, hΨ0, hs⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s his ih =>
    obtain ⟨Ψ, hΨ, h⟩ := ih
    obtain ⟨Ψ', hΨ', hN, hf⟩ := hΨ.exists_follow (hg i) (hgi i) (hK i)
    refine ⟨Ψ', hΨ', fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact hN
    · obtain ⟨N, hNo, hKN, hN⟩ := h j hj
      have hne : j ≠ i := fun e => his (e ▸ hj)
      have hji : ∀ p, g j p ∉ range (g i) := fun p => disjoint_left.1 (hd hne) (mem_range_self p)
      exact ⟨N, hNo, hKN, fun q hq t =>
        (hf t _ (hji _) (hN q hq t ▸ hji _)).trans (hN q hq t)⟩

end Shift

end Manifold

end
