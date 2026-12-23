import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# A radius about the filled sutures

About the filled sutures the squared distance in tube coordinates, scaled, is a radius which is
large elsewhere. Where it is at most five an angle and its value on the suture below are both on one
side of one half, or both rise along a vector that fixes height and suture function.

## Main definitions

* `Canon.Sutured.Piece.squareRadius`
* `Canon.Sutured.Piece.IsAngleRadius`

## Main results

* `Canon.Sutured.Piece.exists_angleRadius`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The squared distance from the sutures in height and suture function, in units of `w`. -/
def squareRadius (P : Piece N) (w : ℝ) (y : N) : ℝ :=
  (P.height y ^ 2 + P.sign y ^ 2) / w ^ 2

theorem contMDiff_squareRadius (P : Piece N) (w : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.squareRadius w) :=
  (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const (w ^ 2)).contMDiff.comp
    (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign)

/-- The function `ρ` is, on the open set `A` that holds all points at which it is at most five, the
radius in units of `w`; `μ` is one on `A`, and where it is not zero and `ρ` is above four so is the
radius. On `A` the angle `L` and its value below are in `(-1/2, 3/2)`, and off the sets `O p` of
the crossings `X` on one side of one half. -/
structure IsAngleRadius (P : Piece N) (π : N → N) (e : N → ℝ × ℝ → N) (ε : ℝ) (V W : Set N)
    (L : N → ℝ) (X : Set N) (O : N → Set N) (w : ℝ) (ρ μ : N → ℝ) (A : Set N) : Prop where
  pos : 0 < w
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ
  contMDiff_cutoff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ
  isOpen : IsOpen A
  subset : A ⊆ V ∩ W
  mem_of_le : ∀ y, ρ y ≤ 5 → y ∈ A
  eqOn : EqOn ρ (P.squareRadius w) A
  cutoff_eq_one : ∀ y ∈ A, μ y = 1
  cutoff : ∀ y, μ y ≠ 0 → y ∈ V ∩ W ∧ (4 < ρ y → 4 < P.squareRadius w y)
  eventually_cutoff : ∀ y, y ∉ V ∩ W → μ =ᶠ[𝓝 y] 0
  square : ∀ p ∈ P.filled, ∀ c : ℝ × ℝ, c.1 ^ 2 + c.2 ^ 2 ≤ 5 * w ^ 2 → ‖c‖ < ε ∧ e p c ∈ A
  mem_Ioo : ∀ y ∈ A, L y ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) ∧ L (π y) ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)
  good : ∀ y ∈ A, 0 < (L (π y) - 1 / 2) * (L y - 1 / 2) ∨ ∃ p ∈ X, y ∈ O p ∧ π y ∈ O p ∧
    ∃ v : TangentSpace (𝓡 3) y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y v = (0 : ℝ) ∧
      (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L y v ∧
      (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) y v

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N}
  {π : N → N} {e : N → ℝ × ℝ → N} {ε : ℝ} {V : Set N}

/-- There is such a radius. -/
theorem exists_angleRadius (hT : P.IsFilledTube π e ε V) {L : N → ℝ}
    (hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ L) {W : Set N} (hW : IsOpen W) (hfW : P.filled ⊆ W)
    (hrange : ∀ p ∈ P.filled, L p ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)) {X : Set N}
    (hX : ∀ p ∈ P.filled, L p = 1 / 2 → p ∈ X) (hXf : X ⊆ P.filled)
    (htr : ∀ p ∈ X, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, L y)) p))
    {O : N → Set N} (hO : ∀ p ∈ X, IsOpen (O p) ∧ p ∈ O p) :
    ∃ w ρ μ A, P.IsAngleRadius π e ε V W L X O w ρ μ A := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.sign := P.contMDiff_sign
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => L (π z) := hL.comp hT.contMDiff
  have hK : IsCompact P.filled := P.isCompact_sutures.of_isClosed_subset P.isClosed_filled
    P.filled_subset
  -- about each crossing a field along which both rise
  have hloc : ∀ p ∈ X, ∃ E : Set N, IsOpen E ∧ p ∈ E ∧ E ⊆ O p ∩ π ⁻¹' O p ∧
      ∀ y ∈ E, ∃ v : TangentSpace (𝓡 3) y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y v = (0 : ℝ) ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L y v ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) y v := by
    intro p hp
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun y => (P.height y, P.sign y, L y) :=
      hh.prodMk_space (hs.prodMk_space hL)
    obtain ⟨B, Z, hB, hpB, -, hZs, hZ⟩ := exists_local_field_mfderiv_eq isOpen_univ hG.contMDiffOn
      (mem_univ p) (htr p hp) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
    have hZc : ∀ y ∈ B, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (Z y) = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y (Z y) = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L y (Z y) = (1 : ℝ) := fun y hy => by
      have h1 := (mfderiv_pair_apply (hh.mdifferentiableAt (by simp))
        ((hs.prodMk_space hL).mdifferentiableAt (by simp)) (Z y)).symm.trans (hZ y hy)
      have h2 := (mfderiv_pair_apply (hs.mdifferentiableAt (by simp))
        (hL.mdifferentiableAt (by simp)) (Z y)).symm.trans (congrArg Prod.snd h1)
      exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    have hπp : π p = p := hT.apply_filled p (hXf hp)
    have hqp : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) p (Z p) = (1 : ℝ) := by
      rw [show (fun z => L (π z)) = L ∘ π from rfl, mfderiv_comp p (hL.mdifferentiableAt (by simp))
        (hT.contMDiff.mdifferentiableAt (by simp))]
      obtain ⟨h1, h2, h3⟩ := hZc p hpB
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L (π p)
      show D (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) π p (Z p)) = 1
      rw [hT.mfderiv_apply p (hXf hp) (Z p) h1 h2]
      show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L (π p) (Z p)) = 1
      rw [hπp]
      exact h3
    refine ⟨O p ∩ π ⁻¹' O p ∩
        (B ∩ {y | (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) y (Z y)}),
      ((hO p hp).1.inter ((hO p hp).1.preimage hT.contMDiff.continuous)).inter
        ((continuousOn_mfderiv_apply hB hq.contMDiffOn hZs).isOpen_inter_preimage hB isOpen_Ioi),
      ⟨⟨(hO p hp).2, by rw [mem_preimage, hπp]; exact (hO p hp).2⟩, hpB, ?_⟩,
      inter_subset_left, fun y hy => ⟨Z y, (hZc y hy.2.1).1, (hZc y hy.2.1).2.1, ?_, hy.2.2⟩⟩
    · show (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => L (π z)) p (Z p)
      rw [hqp]
      exact one_pos
    · rw [(hZc y hy.2.1).2.2]
      exact one_pos
  choose! E hE hpE hEO hEv using hloc
  -- the open set
  set V' : Set N := V ∩ W ∩ L ⁻¹' Ioo (-(1 / 2) : ℝ) (3 / 2) ∩
    (fun z => L (π z)) ⁻¹' Ioo (-(1 / 2) : ℝ) (3 / 2) ∩
    ({y | 0 < (L (π y) - 1 / 2) * (L y - 1 / 2)} ∪ ⋃ p ∈ X, E p)
  have hV' : IsOpen V' := (((hT.isOpen.inter hW).inter (isOpen_Ioo.preimage hL.continuous)).inter
    (isOpen_Ioo.preimage hq.continuous)).inter ((isOpen_lt continuous_const
      ((hq.continuous.sub continuous_const).mul (hL.continuous.sub continuous_const))).union
        (isOpen_biUnion hE))
  have hfV' : P.filled ⊆ V' := fun p hp => by
    refine ⟨⟨⟨⟨hT.filled_subset hp, hfW hp⟩, hrange p hp⟩,
      by rw [mem_preimage, hT.apply_filled p hp]; exact hrange p hp⟩, ?_⟩
    by_cases h : L p = 1 / 2
    · exact .inr (mem_biUnion (hX p hp h) (hpE p (hX p hp h)))
    · refine .inl ?_
      rw [mem_ofPred, hT.apply_filled p hp]
      exact mul_self_pos.2 (sub_ne_zero.2 h)
  have he0 : ∀ p ∈ P.filled, e p (0, 0) = p := fun p hp => by
    have h := hT.inv_apply p (hT.filled_subset hp)
    rwa [hT.apply_filled p hp, (P.filled_subset hp).1, (P.filled_subset hp).2] at h
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (P := fun c p => e p c ∈ V')
      (x₀ := ((0 : ℝ), (0 : ℝ))) fun p hp =>
      ((hT.continuous_inv.comp continuous_swap).tendsto (((0 : ℝ), (0 : ℝ)), p)).eventually_mem
        (hV'.mem_nhds (by
          show e p (0, 0) ∈ V'
          rw [he0 p hp]
          exact hfV' hp)))
  set w : ℝ := min η ε / 3
  have hw : 0 < w := div_pos (lt_min hη hT.pos) three_pos
  have hsq : ∀ c : ℝ × ℝ, c.1 ^ 2 + c.2 ^ 2 ≤ 5 * w ^ 2 → ‖c‖ < η ∧ ‖c‖ < ε := fun c hc => by
    have h1 : ‖c‖ < min η ε := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, show min η ε = 3 * w by
        simp only [w]; ring]
      refine max_lt (abs_lt_of_sq_lt_sq ?_ (by positivity)) (abs_lt_of_sq_lt_sq ?_ (by positivity))
        <;> nlinarith [sq_nonneg c.1, sq_nonneg c.2]
    exact lt_min_iff.1 h1
  have hsquare : ∀ p ∈ P.filled, ∀ c : ℝ × ℝ, c.1 ^ 2 + c.2 ^ 2 ≤ 5 * w ^ 2 →
      ‖c‖ < ε ∧ e p c ∈ V' ∧ P.squareRadius w (e p c) ≤ 5 := fun p hp c hc => by
    obtain ⟨h1, h2⟩ := hsq c hc
    obtain ⟨-, h3, h4, -⟩ := hT.apply_inv p hp c h2
    refine ⟨h2, hηP (y := c) (by rwa [dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero])
      p hp, ?_⟩
    rw [squareRadius, h3, h4, div_le_iff₀ (by positivity)]
    exact hc
  set S : Set (ℝ × ℝ) := {c | c.1 ^ 2 + c.2 ^ 2 ≤ 5 * w ^ 2}
  have hSc : IsCompact S := (isCompact_closedBall (0 : ℝ × ℝ) η).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const)
    fun c hc => mem_closedBall_zero_iff.2 (hsq c hc).1.le
  set K : Set N := uncurry e '' P.filled ×ˢ S
  have hKc : IsCompact K := (hK.prod hSc).image hT.continuous_inv
  have hKV : K ⊆ V' := by
    rintro _ ⟨⟨p, c⟩, ⟨hp, hc⟩, rfl⟩
    exact (hsquare p hp c hc).2.1
  have hVK : ∀ y ∈ V, P.squareRadius w y ≤ 5 → y ∈ K := fun y hy hr => by
    refine ⟨(π y, (P.height y, P.sign y)), ⟨hT.mapsTo hy, ?_⟩, hT.inv_apply y hy⟩
    rw [squareRadius, div_le_iff₀ (by positivity)] at hr
    exact hr
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨μ, hμ0, hμ1, hμmem⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hV'.isClosed_compl hKc.isClosed (disjoint_left.2 fun x hx hx' => hx (hKV hx'))
  obtain ⟨U₁, hU₁, hKU₁, hU₁μ⟩ := mem_nhdsSet_iff_exists.1 hμ1
  let ρ : N → ℝ := fun y => μ y * P.squareRadius w y + (1 - μ y) * 10
  have hμV : ∀ y, μ y ≠ 0 → y ∈ V' := fun y hy => by_contra fun h =>
    hy (Eventually.self_of_nhds (p := fun z => μ z = 0) (mem_nhdsSet_iff_forall.1 hμ0 y h))
  have hle : ∀ y, ρ y ≤ 5 → y ∈ K := fun y hy => by
    have h0 := (hμmem y).1
    have h1 := (hμmem y).2
    rcases h0.eq_or_lt with h | h
    · simp only [ρ, ← h] at hy
      linarith
    refine hVK y (hμV y h.ne').1.1.1.1 (le_of_not_gt fun hr => ?_)
    have : μ y * 5 + (1 - μ y) * 5 < ρ y := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left hr h) (mul_le_mul_of_nonneg_left (by norm_num) (by linarith))
    linarith
  refine ⟨w, ρ, μ, V' ∩ U₁, hw, (μ.contMDiff.mul (P.contMDiff_squareRadius w)).add
      ((contMDiff_const.sub μ.contMDiff).mul contMDiff_const), μ.contMDiff, hV'.inter hU₁,
    fun y hy => hy.1.1.1.1, fun y hy => ⟨hKV (hle y hy), hKU₁ (hle y hy)⟩,
    fun y hy => ?_, fun y hy => hU₁μ hy.2, fun y hy => ?_, fun y hy => ?_,
    fun p hp c hc => ?_, fun y hy => ⟨hy.1.1.1.2, hy.1.1.2⟩, fun y hy => ?_⟩
  · simp [ρ, show μ y = 1 from hU₁μ hy.2]
  · have hy' := hμV y hy
    refine ⟨hy'.1.1.1, fun h4 => lt_of_not_ge fun hr => ?_⟩
    have h1 : μ y = 1 := hU₁μ (hKU₁ (hVK y hy'.1.1.1.1 (by linarith)))
    simp only [ρ, h1] at h4
    linarith
  · by_cases hy' : y ∈ V'
    · exact absurd hy'.1.1.1 hy
    · exact mem_nhdsSet_iff_forall.1 hμ0 y hy'
  · obtain ⟨h1, h2, h3⟩ := hsquare p hp c hc
    exact ⟨h1, h2, hKU₁ (hVK _ h2.1.1.1.1 h3)⟩
  · rcases hy.1.2 with h | h
    · exact .inl h
    · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 h
      exact .inr ⟨p, hp, (hEO p hp hyp).1, (hEO p hp hyp).2, hEv p hp y hyp⟩

end Canon.Sutured.Piece

end
