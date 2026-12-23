/-
A closed surface less open discs completes the surface less their centres by circles.
-/
import Canon.Lemmas.Surface.CircleNormal

/-!
# Discs in place of punctures

Let disjoint planes be embedded in a compact space.  What is left of the space after removing their
open unit discs is a completion by circles of the space less their centres, with collars which at
positive height are the planes in polar coordinates.

## Main results

* `Surface.exists_isCircleCompletion_compl_balls`
-/

open Set Function Metric Topology TopologicalSpace Jordan
open scoped NNReal

noncomputable section

namespace Surface

/-- The plane with the closed unit disc shrunk to the origin. -/
def shrinkDisc (z : ℂ) : ℂ := (min 1 (2 - 2 / max 1 ‖z‖) : ℝ) * z

/-- Shrinking the disc is continuous. -/
theorem continuous_shrinkDisc : Continuous shrinkDisc := by
  have h : ∀ z : ℂ, max 1 ‖z‖ ≠ 0 := fun z => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have h1 : Continuous fun z : ℂ => (min 1 (2 - 2 / max 1 ‖z‖) : ℝ) :=
    continuous_const.min (continuous_const.sub (continuous_const.div (by fun_prop) h))
  unfold shrinkDisc
  fun_prop

/-- Far off nothing is moved. -/
theorem shrinkDisc_of_ge {z : ℂ} (h : 2 ≤ ‖z‖) : shrinkDisc z = z := by
  have h1 : 2 / ‖z‖ ≤ 1 := (div_le_one (by linarith)).2 h
  rw [shrinkDisc, max_eq_right (by linarith), min_eq_left (by linarith)]
  simp

/-- The raised collar shrinks to polar coordinates. -/
theorem shrinkDisc_rimPoint_raise (u : Circle) (y : ℝ≥0) :
    shrinkDisc (rimPoint (u, raise 1 y)) = rimPoint (u, y) := by
  have hr : ((raise 1 y : ℝ≥0) : ℝ) = max (y : ℝ) (1 + y / 2) := by
    rw [raise]
    push_cast
    rfl
  rcases le_total 2 (y : ℝ) with h | h
  · have h1 : ((raise 1 y : ℝ≥0) : ℝ) = y := by
      rw [hr]
      exact max_eq_left (by linarith)
    rw [show raise 1 y = y from NNReal.coe_injective h1, shrinkDisc_of_ge]
    rwa [norm_rimPoint]
  · have h1 : ((raise 1 y : ℝ≥0) : ℝ) = 1 + y / 2 := by
      rw [hr]
      exact max_eq_right (by linarith)
    have h0 : (0 : ℝ) ≤ y := y.2
    have h2 : (2 : ℝ) - 2 / (1 + y / 2) = y / (1 + y / 2) := by
      field_simp
      ring
    rw [shrinkDisc, norm_rimPoint]
    simp only [rimPoint, h1]
    rw [max_eq_right (by linarith), h2, min_eq_right ((div_le_one (by linarith)).2 (by linarith)),
      ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith)]

/-- The raised collar embeds the half-open annulus as the complement of the open unit disc. -/
theorem isEmbedding_rimPoint_raise {κ : Type*} [TopologicalSpace κ] :
    IsEmbedding fun p : κ × Circle × ℝ≥0 => (p.1, rimPoint (p.2.1, raise 1 p.2.2)) := by
  have h1 : ∀ y : ℝ≥0, raise 1 y ≠ 0 := fun y =>
    (zero_lt_one.trans_le (le_raise 1 y)).ne'
  have h0 : ∀ p : κ × Circle × ℝ≥0, rimPoint (p.2.1, raise 1 p.2.2) ≠ 0 := fun p => by
    rw [← norm_ne_zero_iff, norm_rimPoint]
    exact NNReal.coe_ne_zero.2 (h1 _)
  let f : κ × Circle × ℝ≥0 → {p : κ × ℂ // p.2 ≠ 0} := fun p =>
    ⟨(p.1, rimPoint (p.2.1, raise 1 p.2.2)), h0 p⟩
  let g : {p : κ × ℂ // p.2 ≠ 0} → κ × Circle × ℝ≥0 := fun p =>
    (p.1.1, dir p.1.2, ‖shrinkDisc p.1.2‖₊)
  have hf : Continuous f := by
    have h2 := continuous_raise
    have h3 := continuous_rimPoint
    refine Continuous.subtype_mk (continuous_fst.prodMk (h3.comp (continuous_snd.fst.prodMk
      (h2.comp (continuous_const.prodMk continuous_snd.snd))))) _
  have hg : Continuous g := by
    refine continuous_subtype_val.fst.prodMk (Continuous.prodMk ?_
      (continuous_shrinkDisc.comp continuous_subtype_val.snd).nnnorm)
    exact continuousOn_dir.comp_continuous continuous_subtype_val.snd fun p => p.2
  have hgf : LeftInverse g f := fun p => by
    refine Prod.ext rfl (Prod.ext (dir_rimPoint (h1 _)) (NNReal.coe_injective ?_))
    show ‖shrinkDisc (rimPoint (p.2.1, raise 1 p.2.2))‖ = _
    rw [shrinkDisc_rimPoint_raise, norm_rimPoint]
  exact IsEmbedding.subtypeVal.comp (hgf.isEmbedding hg hf)

/-- **Discs in place of punctures.**  A compact space less the open unit discs of disjoint planes
completes the space less their centres by circles, with the planes as collars. -/
theorem exists_isCircleCompletion_compl_balls {M κ : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [TopologicalSpace κ] [Finite κ] {Λ : κ × ℂ → M} (hΛ : IsOpenEmbedding Λ)
    {U : Opens M} (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x) {Q : Set M}
    (hQ : ∀ x, x ∈ Q ↔ ∀ k z, ‖z‖ < 1 → Λ (k, z) ≠ x) :
    ∃ (j : U → Q) (c : κ × Circle × ℝ≥0 → Q), IsCircleCompletion j c ∧
      (∀ k u, (c (k, u, 0) : M) = Λ (k, u)) ∧
        ∀ (w : U) k u y, Λ (k, rimPoint (u, y)) = w → c (k, u, y) = j w := by
  have hQΛ : ∀ p : κ × ℂ, Λ p ∈ Q ↔ 1 ≤ ‖p.2‖ := fun p => by
    rw [hQ]
    exact ⟨fun h => not_lt.1 fun h' => h _ _ h' rfl, fun h k z hz he => by
      rw [← hΛ.injective he] at h
      exact h.not_gt hz⟩
  -- the raised collars
  have hr1 : ∀ p : κ × Circle × ℝ≥0, Λ (p.1, rimPoint (p.2.1, raise 1 p.2.2)) ∈ Q := fun p => by
    rw [hQΛ, norm_rimPoint]
    exact NNReal.coe_le_coe.2 (le_raise 1 p.2.2)
  let c : κ × Circle × ℝ≥0 → Q := fun p => ⟨Λ (p.1, rimPoint (p.2.1, raise 1 p.2.2)), hr1 p⟩
  have hcr : ∀ x : Q, x ∈ range c ↔ (x : M) ∈ range Λ := fun x => by
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨⟨k, z⟩, hz⟩
      have h1 : 1 ≤ ‖z‖₊ := (hQΛ (k, z)).1 (hz ▸ x.2)
      obtain ⟨y, hy⟩ := exists_raise_eq h1
      refine ⟨(k, dir z, y), Subtype.ext ?_⟩
      show Λ (k, rimPoint (dir z, raise 1 y)) = x
      rw [hy, rimPoint_dir (nnnorm_pos.1 (zero_lt_one.trans_le h1)), hz]
  have hc : IsOpenEmbedding c := by
    have h1 : Continuous c :=
      (hΛ.continuous.comp isEmbedding_rimPoint_raise.continuous).subtype_mk _
    refine ⟨IsEmbedding.of_comp h1 continuous_subtype_val
      (hΛ.isEmbedding.comp isEmbedding_rimPoint_raise), ?_⟩
    rw [show range c = Subtype.val ⁻¹' range Λ from Set.ext hcr]
    exact hΛ.isOpen_range.preimage continuous_subtype_val
  -- the discs shrunk to the centres
  have hq := continuous_extendThrough (T := Unit) hΛ (g := fun _ p => (p.1, shrinkDisc p.2))
    (continuous_snd.fst.prodMk (continuous_shrinkDisc.comp continuous_snd.snd))
    (isCompact_univ.prod (isCompact_closedBall 0 2)) fun _ p hp => Prod.ext rfl
      (shrinkDisc_of_ge (not_lt.1 fun h => hp ⟨trivial, mem_closedBall_zero_iff.2 h.le⟩))
  let q : Q → M := fun x => extendThrough Λ (fun p => (p.1, shrinkDisc p.2)) x
  have hqc : Continuous q := hq.comp (f := fun x : Q => ((), (x : M))) (by fun_prop)
  have hqΛ : ∀ p, q (c p) = Λ (p.1, rimPoint p.2) := fun p => by
    refine (extendThrough_apply hΛ.injective _ _).trans ?_
    rw [shrinkDisc_rimPoint_raise]
  have hqn : ∀ x : Q, (x : M) ∉ range Λ → q x = x := fun x hx => extendThrough_of_notMem _ hx
  -- off the circles this is a homeomorphism
  have hqi : ∀ x y, q x ∈ U → q x = q y → x = y := fun x y hx h => by
    by_cases hxr : (x : M) ∈ range Λ <;> by_cases hyr : (y : M) ∈ range Λ
    · obtain ⟨p, rfl⟩ := (hcr x).2 hxr
      obtain ⟨p', rfl⟩ := (hcr y).2 hyr
      rw [hqΛ, hqΛ] at h
      have h1 := Prod.ext_iff.1 (hΛ.injective h)
      have h2 : p.2.2 ≠ 0 := fun h0 => (hU _).1 hx p.1 (by
        rw [hqΛ, show rimPoint p.2 = 0 from norm_eq_zero.1 (by
          rw [norm_rimPoint, h0, NNReal.coe_zero])])
      rw [show p = p' from Prod.ext h1.1 (eq_of_rimPoint_eq h1.2 h2)]
    · obtain ⟨p, rfl⟩ := (hcr x).2 hxr
      exact absurd ⟨_, (hqΛ p).symm.trans (h.trans (hqn y hyr))⟩ hyr
    · obtain ⟨p', rfl⟩ := (hcr y).2 hyr
      exact absurd ⟨_, (hqΛ p').symm.trans (h.symm.trans (hqn x hxr))⟩ hxr
    · exact Subtype.ext (by rw [← hqn x hxr, h, hqn y hyr])
  have hqs : ∀ w ∈ U, ∃ x, q x = w := fun w hw => by
    by_cases hwr : w ∈ range Λ
    · obtain ⟨⟨k, z⟩, rfl⟩ := hwr
      have hz : z ≠ 0 := fun h => (hU _).1 hw k (by rw [h])
      exact ⟨c (k, dir z, ‖z‖₊), by rw [hqΛ, rimPoint_dir hz]⟩
    · have hwQ : w ∈ Q := (hQ w).2 fun k z _ h => hwr ⟨_, h⟩
      exact ⟨⟨w, hwQ⟩, hqn _ hwr⟩
  have hQc : CompactSpace Q := by
    refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
    rw [← isOpen_compl_iff, show Qᶜ = Λ '' (univ ×ˢ ball 0 1) from ?_]
    · exact hΛ.isOpenMap _ (isOpen_univ.prod isOpen_ball)
    · ext x
      rw [mem_compl_iff, hQ]
      push Not
      exact ⟨fun ⟨k, z, hz, h⟩ => ⟨(k, z), ⟨trivial, mem_ball_zero_iff.2 hz⟩, h⟩,
        fun ⟨⟨k, z⟩, hz, h⟩ => ⟨k, z, mem_ball_zero_iff.1 hz.2, h⟩⟩
  have hb : Bijective ((U : Set M).restrictPreimage q) :=
    ⟨fun x y h => Subtype.ext (hqi x y x.2 (congrArg Subtype.val h)), fun w =>
      (hqs w w.2).elim fun x hx => ⟨⟨x, (hx ▸ w.2 : q x ∈ U)⟩, Subtype.ext hx⟩⟩
  let e : {x : Q // q x ∈ U} ≃ₜ U := (Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed
    hqc.restrictPreimage (hqc.isClosedMap.restrictPreimage U)
  have he : ∀ w, q (e.symm w).1 = w := fun w => congrArg Subtype.val (e.apply_symm_apply w)
  refine ⟨fun w => (e.symm w).1, c, ⟨(U.2.preimage hqc).isOpenEmbedding_subtypeVal.comp
    e.symm.isOpenEmbedding, hc, fun x => ?_⟩, fun k u => ?_, fun w k u y h => ?_⟩
  · constructor
    · rintro ⟨w, rfl⟩ k u h
      refine (hU _).1 w.2 k ?_
      have h1 : q (c (k, u, 0)) = w := (congrArg q h).trans (he w)
      rw [← h1, hqΛ]
      simp [rimPoint]
    · intro h
      have hx : q x ∈ U := (hU _).2 fun k hk => by
        have hxr : (x : M) ∈ range Λ := by
          by_contra hn
          exact hn ⟨_, hk.trans (hqn x hn)⟩
        obtain ⟨p, rfl⟩ := (hcr x).2 hxr
        rw [hqΛ] at hk
        have h1 : ‖rimPoint p.2‖ = 0 := norm_eq_zero.2 (Prod.ext_iff.1 (hΛ.injective hk)).2.symm
        rw [norm_rimPoint, NNReal.coe_eq_zero] at h1
        exact h p.1 p.2.1 (by rw [← h1])
      exact ⟨e ⟨x, hx⟩, by simp⟩
  · show Λ (k, rimPoint (u, raise 1 0)) = Λ (k, u)
    rw [raise_zero]
    simp [rimPoint]
  · have h1 : q (c (k, u, y)) = w := (hqΛ _).trans h
    exact hqi _ _ (h1 ▸ w.2) (h1.trans (he w).symm)

end Surface
