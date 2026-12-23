/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallChartRescale
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.WallPosition
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Fibred.ClosedPictureRegular

/-!
# Good junctions of a chain of local families

A family of germs of tangles is cut by the fragmentation into a chain of families each of which
moves only over the unit disc of a wall chart, or only off the wall.  Here the junctions of such
a chain, the germs at which one family ends and the next begins, are put in good position with
respect to the wall: one small family of diffeomorphisms `Ψ v` of the thickened surface carries
all the junctions to good position at once
(`Skein.KRel.exists_diffeomorph_family_isCoreGood_chain`); every piece of the chain is replaced
by its image under `Ψ 1`, which moves only over the disc of radius `2` of the same wall chart,
respectively only off the wall; and the two ends of the chain, which were in good position, are
joined to their images by the families `v ↦ Ψ v ∘ g`, in good position at all times.

## Main statements

* `Skein.KRel.IsTangleGermFamily.comp_diffeomorph`: a diffeomorphism fixing the points over the
  boundary carries families of germs of tangles to families of germs of tangles.
* `Skein.KRel.coreTrace`, `Skein.KRel.IsTangleGermFamily.isCompact_coreTrace`: the points of the
  cores of a family over a closed set form a compact set.
* `Skein.KRel.exists_chain_local_isCoreGood`: the chain with junctions in good position.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-! ### Germs and families under one diffeomorphism -/

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The transversals of the image of a germ under a map are the images of the transversals. -/
theorem sumElim_comp {n m : ℕ} (Φ : S × ℝ → S × ℝ) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) (p : ℝ × ℝ) :
    Sum.elim (fun i q => Φ (c i q)) (fun j q => Φ (a j q)) k p = Φ (Sum.elim c a k p) := by
  cases k <;> rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A diffeomorphism of the thickened surface which fixes the points over the boundary carries a
family of germs of tangles to a family of germs of tangles. -/
theorem IsTangleGermFamily.comp_diffeomorph {X : Set S} {n m : ℕ}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A)
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ))
    (hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x) :
    IsTangleGermFamily I X (fun u i q => Φ (C u i q)) (fun u j q => Φ (A u j q)) := by
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Φ q.2 := Φ.contMDiff.comp contMDiff_snd
  refine ⟨fun i => Φ.contMDiff.comp (h.contMDiff i), fun j => Φ.contMDiff.comp_contMDiffOn
    (h.contMDiffOn j), fun u hu => ?_⟩
  exact ((h.isTangleGerm hu).isTangleGermFamily_diffeomorph (Ψ := fun _ => Φ) hΦ
    fun _ x hx => hfix x hx).isTangleGerm (left_mem_Icc.2 zero_le_one)

/-! ### The trace of the cores of a family over a closed set -/

/-- The points of the cores of a family, at the times of `[0, 1]`, which lie over the set `D` of
the surface. -/
def coreTrace {n m : ℕ} (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (D : Set S) : Set (S × ℝ) :=
  (⋃ k : Fin n ⊕ Fin m, (fun q : ℝ × ℝ => core (C q.1) (A q.1) k q.2) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩ Prod.fst ⁻¹' D

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The trace of the cores of a family of germs of tangles over a closed set is compact. -/
theorem IsTangleGermFamily.isCompact_coreTrace {X : Set S} {n m : ℕ}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) {D : Set S} (hD : IsClosed D) :
    IsCompact (coreTrace C A D) := by
  refine (isCompact_iUnion fun k => ?_).inter_right (hD.preimage continuous_fst)
  refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
  rcases k with i | j
  · have h1 : Continuous fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    exact ((h.contMDiff i).continuous.comp h1).continuousOn
  · have h1 : Continuous fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    exact (h.contMDiffOn j).continuousOn.comp h1.continuousOn
      fun q hq => ⟨mem_univ _, hq.2, mem_univ _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A point of a core of a family which lies over `D` is in the trace over `D`. -/
theorem IsTangleGermFamily.mem_coreTrace {X : Set S} {n m : ℕ}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) {D : Set S} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hD : (core (C u) (A u) k s).1 ∈ D) : core (C u) (A u) k s ∈ coreTrace C A D := by
  refine ⟨mem_iUnion.2 ⟨k, ?_⟩, hD⟩
  rcases k with i | j
  · refine ⟨(u, Int.fract s), ⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have hper := (h.isTangleGerm hu).closed.2.1 i
    have h1 := apply_add_int_of_periodic hper ⌊s⌋ (Int.fract s) 0
    rw [Int.fract_add_floor] at h1
    exact h1.symm
  · exact ⟨(u, s), ⟨hu, hs⟩, rfl⟩

/-! ### Good junctions -/

/-- **Good junctions.**  A chain of local families of germs of tangles between two germs
with cores in good position with respect to a wall curve is replaced by a chain of the same kind
all of whose junctions have cores in good position; the new chain begins and ends with a family
whose cores are in good position at all times (the small motion which puts the junctions in
good position, and its inverse). -/
theorem exists_chain_local_isCoreGood [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W X : Set S} (hW : IsWallCurve I W) {n m : ℕ}
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (hchain : IsChain (fun K L => IsTangleGermFamily I X K L ∧
      ((∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e K L) ∨ IsOffWallFamily W K L))
      c c' a a')
    (h0 : IsCoreGood o W c a) (h1 : IsCoreGood o W c' a') :
    IsChain (fun K L => IsTangleGermFamily I X K L ∧
      IsCoreGood o W (K 0) (L 0) ∧ IsCoreGood o W (K 1) (L 1) ∧
      ((∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e K L) ∨ IsOffWallFamily W K L ∨
        ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (K u) (L u)))
      c c' a a' := by
  obtain ⟨N, K, L, hK0, hL0, hKN, hLN, hstep⟩ := hchain
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact ⟨0, K, L, hK0, hL0, hKN, hLN, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the junctions are germs of tangles
  have hgerm : ∀ k ≤ N, IsTangleGerm I X (K k 0) (L k 0) := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · exact (hstep k hlt).2.2.1.isTangleGerm h01
    · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hjN : j < N := by omega
      have hs := hstep j hjN
      rw [hj, ← hs.1, ← hs.2.1]
      exact hs.2.2.1.isTangleGerm h11
  -- every piece moves over a closed set with an open neighbourhood which decides its kind
  have hpiece : ∀ k, k < N → ∃ D V : Set S, IsClosed D ∧ IsOpen V ∧ D ⊆ V ∧
      IsLocalTangleFamilyOn D (K k) (L k) ∧
      ∀ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ) (D' : Set S),
        IsCompact D' → D' ⊆ V → IsLocalTangleFamilyOn D' K' L' →
        ((∃ e ψ, IsWallChart o W e ψ ∧ IsLocalTangleFamily e K' L') ∨
          IsOffWallFamily W K' L') := by
    intro k hk
    rcases (hstep k hk).2.2.2 with ⟨e, ψ, hψ, hloc⟩ | ⟨D, hD, hDW, hloc⟩
    · have hsymm : Continuous e.symm := hψ.isFibreChart.continuous_symm
      refine ⟨e.symm '' Metric.closedBall 0 1, e.symm '' Metric.ball 0 2,
        ((isCompact_closedBall 0 1).image hsymm).isClosed,
        hψ.isFibreChart.isOpen_symm_image Metric.isOpen_ball,
        image_mono (Metric.closedBall_subset_ball one_lt_two), hloc,
        fun K' L' D' _ hD'V hloc' => Or.inl ?_⟩
      obtain ⟨e', ψ', hψ', he'⟩ := hψ.exists_rescale (r := 2) two_pos
      refine ⟨e', ψ', hψ', hloc'.mono (hD'V.trans ?_)⟩
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨(2 : ℝ)⁻¹ • v, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        rw [mem_ball_zero_iff] at hv
        linarith
      · rw [he', smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]
    · refine ⟨D, Wᶜ, hD, hW.isClosed.isOpen_compl, fun x hx hxW =>
        (disjoint_left.1 hDW hx hxW), hloc, fun K' L' D' hD' hD'V hloc' => Or.inr ?_⟩
      exact ⟨D', hD'.isClosed, disjoint_left.2 fun x hx hxW => hD'V hx hxW, hloc'⟩
  choose! D V hDc hVo hDV hloc hkind using hpiece
  -- the ambient family
  have hKc : ∀ k : Fin N, IsCompact (coreTrace (K k) (L k) (D k)) := fun k =>
    (hstep k k.2).2.2.1.isCompact_coreTrace (hDc k k.2)
  have hUo : ∀ k : Fin N, IsOpen (Prod.fst ⁻¹' V k : Set (S × ℝ)) := fun k =>
    (hVo k k.2).preimage continuous_fst
  have hKU : ∀ k : Fin N, coreTrace (K k) (L k) (D k) ⊆ Prod.fst ⁻¹' V k := fun k x hx =>
    hDV k k.2 hx.2
  obtain ⟨Ψ, hΨ, hΨ0, hfix, hΨK, hgood, hkeep0, hkeepN⟩ :=
    exists_diffeomorph_family_isCoreGood_chain o hW.isClosed (hW.exists_isWallChart hE o)
      (c := fun k => K k 0) (a := fun k => L k 0) (N := N) hgerm
      (by rw [hK0, hL0]; exact h0) (by rw [hKN, hLN]; exact h1) hKc hUo hKU
  -- the new chain: the motion of the first junction, the moved pieces, the motion back
  classical
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ → ℝ → Fin n → ℝ × ℝ → S × ℝ, K' = fun k u i q =>
      if k = 0 then Ψ u (K 0 0 i q) else if k ≤ N then Ψ 1 (K (k - 1) u i q)
      else if k = N + 1 then Ψ (1 - u) (K N 0 i q) else K N 0 i q := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ → ℝ → Fin m → ℝ × ℝ → S × ℝ, L' = fun k u i q =>
      if k = 0 then Ψ u (L 0 0 i q) else if k ≤ N then Ψ 1 (L (k - 1) u i q)
      else if k = N + 1 then Ψ (1 - u) (L N 0 i q) else L N 0 i q := ⟨_, rfl⟩
  have hK'0 : K' 0 = fun u i q => Ψ u (K 0 0 i q) := by
    rw [hK']
    funext u i q
    simp
  have hL'0 : L' 0 = fun u i q => Ψ u (L 0 0 i q) := by
    rw [hL']
    funext u i q
    simp
  have hK's : ∀ j, j < N → K' (j + 1) = fun u i q => Ψ 1 (K j u i q) := by
    intro j hj
    rw [hK']
    funext u i q
    have h2 : j + 1 ≤ N := hj
    simp [h2]
  have hL's : ∀ j, j < N → L' (j + 1) = fun u i q => Ψ 1 (L j u i q) := by
    intro j hj
    rw [hL']
    funext u i q
    have h2 : j + 1 ≤ N := hj
    simp [h2]
  have hK'N1 : K' (N + 1) = fun u i q => Ψ (1 - u) (K N 0 i q) := by
    rw [hK']
    funext u i q
    simp
  have hL'N1 : L' (N + 1) = fun u i q => Ψ (1 - u) (L N 0 i q) := by
    rw [hL']
    funext u i q
    simp
  have hK'N2 : K' (N + 2) = fun _ => K N 0 := by
    rw [hK']
    funext u i q
    simp
  have hL'N2 : L' (N + 2) = fun _ => L N 0 := by
    rw [hL']
    funext u i q
    simp
  refine ⟨N + 2, K', L', ?_, ?_, ?_, ?_, fun k hk => ?_⟩
  · rw [hK'0, ← hK0]
    funext i q
    exact hΨ0 _
  · rw [hL'0, ← hL0]
    funext i q
    exact hΨ0 _
  · rw [hK'N2, hKN]
  · rw [hL'N2, hLN]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · -- the motion of the first junction
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inr (Or.inr ?_)⟩
    · rw [hK'0, hK's 0 hNpos]
    · rw [hL'0, hL's 0 hNpos]
    · rw [hK'0, hL'0]
      exact (hgerm 0 (Nat.zero_le N)).isTangleGermFamily_diffeomorph hΨ hfix
    · rw [hK'0, hL'0]
      exact hkeep0 0 h01
    · rw [hK'0, hL'0]
      exact hkeep0 1 h11
    · rw [hK'0, hL'0]
      exact hkeep0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases Nat.lt_or_ge j N with hjN | hjN
  · -- a moved piece
    have hs := hstep j hjN
    have hend : K' (j + 1 + 1) 0 = fun i q => Ψ 1 (K (j + 1) 0 i q) := by
      rcases Nat.lt_or_ge (j + 1) N with hj1 | hj1
      · rw [hK's (j + 1) hj1]
      · have hjeq : j + 1 = N := by omega
        rw [hjeq, hK'N1]
        funext i q
        change Ψ (1 - 0) (K N 0 i q) = Ψ 1 (K N 0 i q)
        rw [sub_zero]
    have hendL : L' (j + 1 + 1) 0 = fun i q => Ψ 1 (L (j + 1) 0 i q) := by
      rcases Nat.lt_or_ge (j + 1) N with hj1 | hj1
      · rw [hL's (j + 1) hj1]
      · have hjeq : j + 1 = N := by omega
        rw [hjeq, hL'N1]
        funext i q
        change Ψ (1 - 0) (L N 0 i q) = Ψ 1 (L N 0 i q)
        rw [sub_zero]
    have hkind' := hkind j hjN (fun u i q => Ψ 1 (K j u i q)) (fun u i q => Ψ 1 (L j u i q))
      (Prod.fst '' (Ψ 1 '' coreTrace (K j) (L j) (D j)))
      (((hKc ⟨j, hjN⟩).image (Ψ 1).continuous).image continuous_fst)
      (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact hΨK 1 h11 ⟨j, hjN⟩ ⟨x, hx, rfl⟩)
      (by
        intro k s hs'
        rcases hloc j hjN k s hs' with hst | hmv
        · left
          intro u hu t
          rw [sumElim_comp, sumElim_comp, hst u hu t]
        · right
          intro u hu
          rw [core_comp]
          exact ⟨_, ⟨_, hs.2.2.1.mem_coreTrace hu hs' (hmv u hu), rfl⟩, rfl⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hend, hK's j hjN]
      change (fun i q => Ψ 1 (K j 1 i q)) = fun i q => Ψ 1 (K (j + 1) 0 i q)
      rw [hs.1]
    · rw [hendL, hL's j hjN]
      change (fun i q => Ψ 1 (L j 1 i q)) = fun i q => Ψ 1 (L (j + 1) 0 i q)
      rw [hs.2.1]
    · rw [hK's j hjN, hL's j hjN]
      exact hs.2.2.1.comp_diffeomorph (Ψ 1) fun x hx => hfix 1 x hx
    · rw [hK's j hjN, hL's j hjN]
      exact hgood j hjN.le
    · rw [hK's j hjN, hL's j hjN]
      change IsCoreGood o W (fun i q => Ψ 1 (K j 1 i q)) (fun i q => Ψ 1 (L j 1 i q))
      rw [hs.1, hs.2.1]
      exact hgood (j + 1) hjN
    · rw [hK's j hjN, hL's j hjN]
      rcases hkind' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · -- the motion back of the last junction
    have hjeq : j = N := by omega
    subst hjeq
    have hfam := ((hgerm j le_rfl).isTangleGermFamily_diffeomorph hΨ hfix).comp
      (τ := fun u => 1 - u) (contDiff_const.sub contDiff_id)
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, Or.inr (Or.inr ?_)⟩
    · rw [hK'N1, hK'N2]
      funext i q
      change Ψ (1 - 1) (K j 0 i q) = K j 0 i q
      rw [sub_self]
      exact hΨ0 _
    · rw [hL'N1, hL'N2]
      funext i q
      change Ψ (1 - 1) (L j 0 i q) = L j 0 i q
      rw [sub_self]
      exact hΨ0 _
    · rw [hK'N1, hL'N1]
      exact hfam
    · rw [hK'N1, hL'N1]
      exact hkeepN (1 - 0) ⟨by norm_num, by norm_num⟩
    · rw [hK'N1, hL'N1]
      exact hkeepN (1 - 1) ⟨by norm_num, by norm_num⟩
    · rw [hK'N1, hL'N1]
      exact fun u hu => hkeepN (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

end Skein.KRel
