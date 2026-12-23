import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SmoothBall
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.DiscCut
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# Competitors without circles that bound discs in a sheet

In a piece whose spheres bound balls, a competitor transversal to a sheet gives one of no smaller
Euler characteristic, transversal to it, none of whose circles on the sheet bounds a disc there.
A circle that does is cut away; if that leaves a sphere, the ball it bounds is emptied, which
costs at most the two gained.

## Main results

* `Canon.Sutured.Piece.IsSignedLevel.exists_dropSphere`
* `Canon.Sutured.Piece.IsCompetitor.exists_swap`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {k g : N → ℝ}

/-- A signed level with one sphere component, emptied in the ball that the sphere bounds, is a
competitor cut out of it by an open set, of Euler characteristic at most two less. -/
theorem IsSignedLevel.exists_dropSphere (hN : IsOrientableManifold 3 N)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hk : P.IsSignedLevel k) {x : N}
    (hx : x ∈ P.side ∩ k ⁻¹' {0})
    (ex : connectedComponentIn (P.side ∩ k ⁻¹' {0}) x ≃ₜ sphere (0 : E3) 1)
    (huniq : ∀ y ∈ P.side ∩ k ⁻¹' {0},
      Nonempty (connectedComponentIn (P.side ∩ k ⁻¹' {0}) y ≃ₜ sphere (0 : E3) 1) →
        connectedComponentIn (P.side ∩ k ⁻¹' {0}) y = connectedComponentIn (P.side ∩ k ⁻¹' {0}) x)
    {a : ℤ} (ha : HasEulerChar ↥(P.side ∩ k ⁻¹' {0}) a) :
    ∃ g, P.IsCompetitor g ∧ a - 2 ≤ eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) ∧
      ∃ O, IsOpen O ∧ P.side ∩ g ⁻¹' {0} = P.side ∩ k ⁻¹' {0} ∩ O ∧
        ∀ y ∈ P.side ∩ g ⁻¹' {0}, g =ᶠ[𝓝 y] k := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  set T := P.side ∩ k ⁻¹' {0}
  obtain ⟨hK2, hKe⟩ := hk.sphere_component hN hx ex
  obtain ⟨Ok, hOk, hOkK⟩ :=
    exists_isOpen_inter_eq_connectedComponentIn hk.isCompact (hk.finite_components hN) x
  set K := connectedComponentIn T x
  have hpos : IsOpen {y | 0 < P.height y} := isOpen_lt continuous_const P.continuous_height
  have hlevel : {y | y ∈ Ok ∩ {y | 0 < P.height y} ∧ k y = 0} = K := by
    rw [← hOkK]
    ext y
    exact ⟨fun h => ⟨⟨le_of_lt (show 0 < P.height y from h.1.2), h.2⟩, h.1.1⟩, fun h =>
      ⟨⟨h.2, h.1.1.lt_of_ne' (hKe y (hOkK ▸ h))⟩, h.1.2⟩⟩
  obtain ⟨Φ, -, -, hΦ, hΦS, hΦB⟩ := hb _ k (hOk.inter hpos) hk.contMDiff.contMDiffOn
    (fun y hy h0 => hk.regular y hy.2.le h0) (fun y hy => hy.1.2) (by rw [hlevel]; exact ⟨ex⟩)
  rw [hlevel] at hΦS
  set B := Φ.symm '' closedBall 0 1
  have hΦc : Continuous Φ.symm := by simpa [hΦ, ← continuousOn_univ] using Φ.continuousOn_symm
  have hΦi : Injective Φ.symm := fun p q h =>
    Φ.symm.injOn (show p ∈ Φ.symm.source by simp [hΦ]) (show q ∈ Φ.symm.source by simp [hΦ]) h
  have hBc : IsCompact B := (isCompact_closedBall _ _).image hΦc
  have himgo : ∀ r, IsOpen (Φ.symm '' ball 0 r) := fun r =>
    Φ.isOpen_image_symm_of_subset_target isOpen_ball (by simp [hΦ])
  -- an open set whose trace on the level is that of the ball
  set OB := (Φ.symm '' ball 0 1 ∪ Ok) ∩ {y | 0 < P.height y}
  have hOB : IsOpen OB := ((himgo 1).union hOk).inter hpos
  have hBOB : B ⊆ OB := fun y hy => ⟨by
    have hy' : y ∈ Φ.symm '' (ball 0 1 ∪ sphere 0 1) := by rwa [ball_union_sphere]
    rw [image_union, ← hΦS] at hy'
    exact hy'.imp id fun h => (hOkK.superset h).2, hΦB hy⟩
  have hTOB : T ∩ OB = T ∩ B := by
    refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩) (inter_subset_inter_right _ hBOB)
    rcases hy.2.1 with h | h
    · exact image_mono ball_subset_closedBall h
    · exact image_mono sphere_subset_closedBall (hΦS.subset (hOkK.subset ⟨hy.1, h⟩))
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall (0 : E3) 1).exists_thickening_subset_open
    (hOB.preimage hΦc) (image_subset_iff.1 hBOB)
  rw [thickening_closedBall hδ zero_le_one] at hδsub
  set W := Φ.symm '' ball 0 (δ + 1)
  have hBW : B ⊆ W := image_mono (closedBall_subset_ball (by linarith))
  have hWT : ∀ y ∈ W, k y = 0 → y ∈ B := by
    rintro _ ⟨p, hp, rfl⟩ h0
    exact (hTOB.subset
      ⟨⟨le_of_lt (show 0 < P.height (Φ.symm p) from (hδsub hp).2), h0⟩, hδsub hp⟩).2
  -- the sign beside the ball
  set A : Set E3 := (fun q : ℝ × E3 => q.1 • q.2) '' (Ioo 1 (δ + 1) ×ˢ sphere (0 : E3) 1)
  have hA : ∀ p ∈ ball (0 : E3) (δ + 1), p ∉ closedBall (0 : E3) 1 → p ∈ A := fun p hp hp' => by
    rw [mem_closedBall_zero_iff, not_le] at hp'
    exact ⟨(‖p‖, ‖p‖⁻¹ • p), ⟨⟨hp', mem_ball_zero_iff.1 hp⟩, by simp [norm_smul,
      (zero_lt_one.trans hp').ne']⟩, smul_inv_smul₀ (zero_lt_one.trans hp').ne' p⟩
  have hAne : ∀ p ∈ A, k (Φ.symm p) ≠ 0 := by
    rintro _ ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩ h0
    have hn : ‖r • u‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
        Real.norm_of_nonneg (by linarith [hr.1])]
    obtain ⟨q, hq, hqe⟩ := hWT _ ⟨_, mem_ball_zero_iff.2 (hn.trans_lt hr.2), rfl⟩ h0
    rw [hΦi hqe, mem_closedBall_zero_iff, hn] at hq
    linarith [hr.1]
  have hApre : IsPreconnected A := (isPreconnected_Ioo.prod (isPreconnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)).image _ (by fun_prop)
  obtain ⟨σ, hσ0, hσA⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ p ∈ A, 0 < σ * k (Φ.symm p) := by
    have hp₀ : ((δ / 2 + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ A :=
      ⟨(δ / 2 + 1, _), ⟨⟨by linarith, by linarith⟩, by simp⟩, rfl⟩
    refine ⟨k (Φ.symm ((δ / 2 + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))),
      hAne _ hp₀, fun p hp => ?_⟩
    by_contra hle
    obtain ⟨q, hq, hq0⟩ := hApre.intermediate_value hp hp₀
      (f := fun p => k (Φ.symm ((δ / 2 + 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) *
        k (Φ.symm p)) ((continuous_const.mul (hk.contMDiff.continuous.comp hΦc)).continuousOn)
      ⟨not_lt.1 hle, mul_self_nonneg _⟩
    exact hAne q hq ((mul_eq_zero.1 hq0).resolve_left (hAne _ hp₀))
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (himgo (δ + 1)).isClosed_compl hBc.isClosed (disjoint_compl_left_iff_subset.2 hBW)
  set g : N → ℝ := fun y => k y + f y * (σ - k y)
  have hout : ∀ y ∉ W, g =ᶠ[𝓝 y] k := fun y hy => (hf0.filter_mono (nhds_le_nhdsSet hy)).mono
    fun z hz => by simp [g, hz]
  have hzero : ∀ y, g y = 0 → y ∉ W ∧ k y = 0 := fun y h0 => by
    by_cases hyW : y ∈ W
    · exfalso
      obtain ⟨p, hp, rfl⟩ := hyW
      by_cases hpB : p ∈ closedBall (0 : E3) 1
      · refine hσ0 ?_
        have hf : f (Φ.symm p) = 1 := hf1.self_of_nhdsSet _ (mem_image_of_mem _ hpB)
        simpa [g, hf] using h0
      · obtain ⟨h1, h2⟩ := hf01 (Φ.symm p)
        have hs := hσA p (hA p hp hpB)
        have hsum : σ * g (Φ.symm p) =
            (1 - f (Φ.symm p)) * (σ * k (Φ.symm p)) + f (Φ.symm p) * σ ^ 2 := by
          simp only [g]; ring
        rw [h0, mul_zero] at hsum
        rcases h2.lt_or_eq with h | h
        · nlinarith [mul_pos (sub_pos.2 h) hs, mul_nonneg h1 (sq_nonneg σ)]
        · rw [h] at hsum
          nlinarith [pow_two_pos_of_ne_zero hσ0]
    · exact ⟨hyW, (hout y hyW).eq_of_nhds ▸ h0⟩
  have hedge : ∀ y, P.height y = 0 → g =ᶠ[𝓝 y] k := fun y hy => hout y fun ⟨p, hp, hpy⟩ =>
    ((hpy ▸ (hδsub hp).2 : 0 < P.height y)).ne' hy
  have hgs : P.IsSignedLevel g :=
    { contMDiff := hk.contMDiff.add (f.contMDiff.mul (contMDiff_const.sub hk.contMDiff))
      regular := fun y hy h0 => by
        rw [(hout y (hzero y h0).1).mfderiv_eq]
        exact hk.regular y hy (hzero y h0).2
      transverse := fun y hy h0 => by
        rw [Filter.EventuallyEq.mfderiv_eq ((hedge y hy).mono fun z hz =>
          show (P.height z, g z) = (P.height z, k z) by rw [hz])]
        exact hk.transverse y hy (hzero y h0).2
      zero_iff := fun y hy => by rw [(hedge y hy).eq_of_nhds]; exact hk.zero_iff y hy
      pos_iff := fun y hy => by rw [(hedge y hy).eq_of_nhds]; exact hk.pos_iff y hy }
  have hT' : P.side ∩ g ⁻¹' {0} = T ∩ Bᶜ := by
    ext y
    refine ⟨fun h => ⟨⟨h.1, (hzero y h.2).2⟩, fun hB => (hzero y h.2).1 (hBW hB)⟩, fun h =>
      ⟨h.1.1, ?_⟩⟩
    show g y = 0
    rw [(hout y fun hW => h.2 (hWT y hW h.1.2)).eq_of_nhds]
    exact h.1.2
  have hBo : IsOpen Bᶜ := hBc.isClosed.isOpen_compl
  have hrest : IsCompact (T ∩ Bᶜ) := hT' ▸ hgs.isCompact
  have hfree : ∀ {O : Set N}, IsOpen O → IsCompact (T ∩ O) → (∀ y ∈ T ∩ O, y ∉ K) →
      SphereFree (T ∩ O) := fun {O} hO hOc hOK y hy => ⟨fun ey => by
    rw [(isClopenPart_inter hO hOc).connectedComponentIn_eq hy] at ey
    exact hOK y hy ((huniq y hy.1 ⟨ey⟩).subset (mem_connectedComponentIn hy.1))⟩
  have hKB : K ⊆ B := hΦS.subset.trans (image_mono sphere_subset_closedBall)
  have hgc : P.IsCompetitor g := hgs.isCompetitor (hT' ▸ hfree hBo hrest fun y hy hK =>
    hy.2 (hKB hK))
  refine ⟨g, hgc, ?_, Bᶜ, hBo, hT', fun y hy => hout y (hzero y hy.2).1⟩
  -- the Euler characteristic of what is lost
  have hOBc : IsCompact (T ∩ OB) := hTOB ▸ hk.isCompact.inter_right hBc.isClosed
  have hmid : IsEmpty ↥(T ∩ (OB ∩ Bᶜ)) := isEmpty_coe_sort.2
    (eq_empty_of_forall_notMem fun y hy => hy.2.2 (hTOB.subset ⟨hy.1, hy.2.1⟩).2)
  obtain ⟨u, v, hu, hv, huv⟩ := ha.exists_split hOB hBo
    (fun y _ => (em (y ∈ B)).imp (fun h => hBOB h) id) hasEulerChar_of_isEmpty
  rw [hT', hv.eulerCharacteristic_eq]
  have hKc : IsClosed K := hΦS ▸ ((isCompact_sphere _ _).image hΦc).isClosed
  have hLc : IsCompact (T ∩ (OB ∩ Kᶜ)) := by
    rw [show T ∩ (OB ∩ Kᶜ) = T ∩ OB ∩ Okᶜ by
      ext y
      simp only [← hOkK, mem_inter_iff, mem_compl_iff]
      tauto]
    exact hOBc.inter_right hOk.isClosed_compl
  have hKOB : T ∩ OB ∩ Ok = K := Subset.antisymm
    (fun y hy => hOkK.subset ⟨hy.1.1, hy.2⟩) fun y hy =>
      ⟨⟨(hOkK.superset hy).1, hBOB (hKB hy)⟩, (hOkK.superset hy).2⟩
  have hmid' : IsEmpty ↥(T ∩ OB ∩ (Ok ∩ Kᶜ)) := isEmpty_coe_sort.2
    (eq_empty_of_forall_notMem fun y hy => hy.2.2 (hKOB.subset ⟨hy.1, hy.2.1⟩))
  obtain ⟨p, q, hp, hq, hpq⟩ := hu.exists_split hOk hKc.isOpen_compl
    (fun y _ => (em (y ∈ K)).imp (fun h => (hOkK.superset h).2) id) hasEulerChar_of_isEmpty
  obtain rfl := hp.unique (hKOB.symm ▸ hK2)
  have hq0 := hk.hasEulerChar_le_zero hN (hOB.inter hKc.isOpen_compl) hLc
    (fun y hy => hy.2.1.2.ne') (hfree (hOB.inter hKc.isOpen_compl) hLc fun y hy => hy.2.2)
    (show HasEulerChar ↥(T ∩ (OB ∩ Kᶜ)) q by rw [← inter_assoc]; exact hq)
  omega

/-- **Swapping discs.** A competitor transversal to a sheet gives one of no smaller Euler
characteristic, transversal to it, in which no circle on the sheet bounds a disc in the sheet. -/
theorem IsCompetitor.exists_swap (hN : IsOrientableManifold 3 N)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hφ : P.IsSheet φ)
    (hg : P.IsCompetitor g)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x)) :
    ∃ g', P.IsCompetitor g' ∧
      (∀ x ∈ P.sheet φ, g' x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g' y)) x)) ∧
      eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) ≤ eulerCharacteristic ↥(P.side ∩ g' ⁻¹' {0}) ∧
      ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
        ∃ z ∈ sphere (0 : ℂ) 1, g' (D z) ≠ 0 := by
  induction hn : (connectedComponentIn (P.sheet φ ∩ g ⁻¹' {0}) ''
    (P.sheet φ ∩ g ⁻¹' {0})).ncard using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  subst hn
  by_cases hdisc : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
      ∃ z ∈ sphere (0 : ℂ) 1, g (D z) ≠ 0
  · exact ⟨g, hg, htr, le_rfl, hdisc⟩
  push Not at hdisc
  obtain ⟨D, hD, hDs, hD0⟩ := hdisc
  obtain ⟨k, hk, hktr, hcount, ⟨a, ha, hka⟩, huniq⟩ := hg.exists_discCut hN hφ htr hD hDs hD0
  rw [ha.eulerCharacteristic_eq]
  by_cases hs : SphereFree (P.side ∩ k ⁻¹' {0})
  · obtain ⟨g', hg', htr', hle, hd⟩ := ih _ hcount (hk.isCompetitor hs) hktr rfl
    rw [hka.eulerCharacteristic_eq] at hle
    exact ⟨g', hg', htr', by omega, hd⟩
  simp only [SphereFree, not_forall, not_isEmpty_iff] at hs
  obtain ⟨x, hx, ⟨ex⟩⟩ := hs
  obtain ⟨g₁, hg₁, hle₁, O, hO, hT, hev⟩ := hk.exists_dropSphere hN hb hx ex
    (fun y hy ey => huniq y hy x hx ey ⟨ex⟩) hka
  have hside : ∀ y ∈ P.sheet φ, y ∈ P.side := fun y hy => hy.1
  have htr₁ : ∀ y ∈ P.sheet φ, g₁ y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((φ z).im, g₁ z)) y) := fun y hy h0 => by
    have h := hev y ⟨hside y hy, h0⟩
    rw [Filter.EventuallyEq.mfderiv_eq (h.mono fun z hz =>
      show ((φ z).im, g₁ z) = ((φ z).im, k z) by rw [hz])]
    exact hktr y hy (h.eq_of_nhds ▸ h0)
  have hC : P.sheet φ ∩ g₁ ⁻¹' {0} = P.sheet φ ∩ k ⁻¹' {0} ∩ O := by
    ext y
    refine ⟨fun h => ?_, fun h => ⟨h.1.1, (hT.superset ⟨⟨hside y h.1.1, h.1.2⟩, h.2⟩).2⟩⟩
    have := hT.subset ⟨hside y h.1, h.2⟩
    exact ⟨⟨h.1, this.1.2⟩, this.2⟩
  have hpart := isClopenPart_inter hO (hC ▸ hφ.isCompact_sheet.inter_right
    (isClosed_singleton.preimage hg₁.contMDiff.continuous))
  have hcount₁ : (connectedComponentIn (P.sheet φ ∩ g₁ ⁻¹' {0}) ''
      (P.sheet φ ∩ g₁ ⁻¹' {0})).ncard <
      (connectedComponentIn (P.sheet φ ∩ g ⁻¹' {0}) '' (P.sheet φ ∩ g ⁻¹' {0})).ncard := by
    refine lt_of_le_of_lt (ncard_le_ncard ?_ (hk.finite_crossing hφ hktr)) hcount
    rw [hC]
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.1, (hpart.connectedComponentIn_eq hy).symm⟩
  obtain ⟨g', hg', htr', hle, hd⟩ := ih _ hcount₁ hg₁ htr₁ rfl
  exact ⟨g', hg', htr', by omega, hd⟩

end Canon.Sutured.Piece

end
