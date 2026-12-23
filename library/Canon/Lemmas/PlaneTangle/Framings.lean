/-
Drawings with normal vectors.
-/
import Canon.Lemmas.PlaneTangle.Words

/-!
# Drawings with normal vectors

Every drawing of the slices of a word of cups and caps is the curve of a framed tangle that draws
the word.

## Main results

* `PlaneTangle.exists_draws_of_isDrawing`.
-/

open Set Filter Topology HigherBord ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves
  Autonomous.WordCat FurtherNotions.PlanarIsotopy
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b : List Bool} {X : Empty → Colour} {w : List (Slice Empty)} {v : Empty → ℂ}
  {S : Set ℂ} {A B : Set ℝ} {r s t : ℝ} {n : ℂ → ℂ} {q : ℂ}

/-- The vector of length one in the direction in which the linear function `L` grows. -/
def grad (L : ℂ →L[ℝ] ℝ) : ℂ :=
  dir ((InnerProductSpace.toDual ℝ ℂ).symm L)

theorem inner_grad (L : ℂ →L[ℝ] ℝ) (v : ℂ) : ⟪grad L, v⟫ = ‖L‖⁻¹ * L v := by
  rw [grad, dir, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
    LinearIsometryEquiv.norm_map]

theorem norm_grad {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) : ‖grad L‖ = 1 := by
  rw [grad, dir, norm_smul, LinearIsometryEquiv.norm_map, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hL)]

theorem grad_smul {c : ℝ} (hc : 0 < c) (L : ℂ →L[ℝ] ℝ) : grad (c • L) = grad L := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_grad, inner_grad, norm_smul, Real.norm_of_nonneg hc.le]
  simp only [smul_apply, smul_eq_mul]
  field_simp

/-- At the point `q` the set `S` has a smooth equation, and near `q` the vectors `n` have length one
and point in the directions in which it grows. -/
def IsNormalAt (S : Set ℂ) (n : ℂ → ℂ) (q : ℂ) : Prop :=
  ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧ (∀ᶠ z in 𝓝 q, z ∈ S ↔ G z = 0) ∧ fderiv ℝ G q ≠ 0 ∧
    ∀ᶠ z in 𝓝[S] q, n z = grad (fderiv ℝ G z)

/-- **Normal vectors of a drawing** that point to the regions with given shadings. -/
theorem exists_normals (hD : IsDrawing X v s t r A w B S) {H : ℂ → Bool}
    (hH : ∀ q ∈ S, ∀ᶠ q' in 𝓝[S] q, H q' = H q) : ∃ n : ℂ → ℂ, ∀ q ∈ S, IsNormalAt S n q ∧
      ∀ μ, 0 < ⟪n q, μ⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), (IsShadedAt false S (q + ε • μ) ↔ H q = true) := by
  have key : ∀ q, ∃ F : ℂ → ℝ, q ∈ S → ContDiff ℝ ∞ F ∧ fderiv ℝ F q ≠ 0 ∧
      ∀ᶠ z in 𝓝 q, (z ∈ S ↔ F z = 0) ∧ (0 < F z ↔ z ∉ S ∧ (IsShadedAt false S z ↔ H q = true)) := by
    intro q
    obtain ⟨f, hf, hf0, hfS⟩ := hD.exists_contDiff (σ := false) (q := q) (fun _ _ i => i.elim)
      fun i => i.elim
    cases h : H q with
    | true =>
      refine ⟨f, fun hq => ⟨hf, hf0 hq, hfS.mono fun z hz => ⟨hz.1, ?_⟩⟩⟩
      by_cases hzS : z ∈ S
      · simp [hzS, hz.1.1 hzS]
      · simp [hzS, hz.2 hzS]
    | false =>
      refine ⟨fun z => -f z, fun hq => ⟨hf.neg, ?_, hfS.mono fun z hz => ⟨by simp [hz.1], ?_⟩⟩⟩
      · rw [fderiv_fun_neg]
        exact neg_ne_zero.2 (hf0 hq)
      · by_cases hzS : z ∈ S
        · simp [hzS, hz.1.1 hzS]
        · have h1 : f z ≠ 0 := fun h => hzS (hz.1.2 h)
          simp only [hzS, hz.2 hzS, neg_pos, not_false_eq_true, true_and, Bool.false_eq_true,
            iff_false, not_lt]
          exact ⟨le_of_lt, fun h => lt_of_le_of_ne h h1⟩
  choose F hF using key
  refine ⟨fun q => grad (fderiv ℝ (F q) q), fun q hq => ⟨?_, fun μ hμ => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hF q hq
    refine ⟨F q, h1, h3.mono fun z hz => hz.1, h2, ?_⟩
    have h4 : ∀ᶠ z in 𝓝 q, fderiv ℝ (F q) z ≠ 0 :=
      (h1.continuous_fderiv (by simp)).continuousAt.eventually_ne h2
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h3.eventually_nhds,
      nhdsWithin_le_nhds h4, hH q hq] with z hz h5 h6 h7
    obtain ⟨h8, h9, h10⟩ := hF z hz
    obtain ⟨c, hc, h11⟩ := exists_fderiv_eq_smul (h1.differentiable (by simp) z)
      (h8.differentiable (by simp) z) (h5.self_of_nhds.1.1 hz) (h10.self_of_nhds.1.1 hz) h6 h9 (by
      filter_upwards [h5, h10] with u h12 h13 h14
      rw [h13.2, h7]
      exact h12.2.1 h14)
    rw [h11, grad_smul hc]
  · obtain ⟨h1, h2, h3⟩ := hF q hq
    have h4 : 0 < fderiv ℝ (F q) q μ := by
      rw [inner_grad] at hμ
      exact pos_of_mul_pos_right hμ (by positivity)
    filter_upwards [(tendsto_add_smul q μ).eventually h3,
      eventually_pos (h1.differentiable (by simp) q) (h3.self_of_nhds.1.1 hq) h4] with ε h5 h6
    exact (h5.2.1 h6).2

/-- The vectors of length one in the direction of growth depend continuously on the function. -/
theorem continuousAt_grad {L : ℂ →L[ℝ] ℝ} (hL : L ≠ 0) : ContinuousAt grad L := by
  have h : Continuous (InnerProductSpace.toDual ℝ ℂ).symm := LinearIsometryEquiv.continuous _
  refine (h.norm.continuousAt.inv₀ ?_).smul h.continuousAt
  rwa [norm_ne_zero_iff, Ne, LinearIsometryEquiv.map_eq_zero_iff]

/-- The vectors of length one along a curve. -/
theorem IsNormalAt.norm_eq (h : IsNormalAt S n q) (hq : q ∈ S) : ‖n q‖ = 1 := by
  obtain ⟨G, -, -, h1, h2⟩ := h
  rw [h2.self_of_nhdsWithin hq, norm_grad h1]

/-- A curve with its normal vectors that does not move. -/
theorem IsNormalAt.isFramedAt (h : IsNormalAt S n q) (hq : q ∈ S) (u : ℝ) :
    IsFramedAt {y : ℂ × ℝ | y.1 ∈ S} (fun y (_ : Fin (0 + 1)) => n y.1) (q, u) := by
  obtain ⟨G, hG, h1, h2, h3⟩ := id h
  have h4 := h3.self_of_nhdsWithin hq
  have hd : HasFDerivAt (fun y : ℂ × ℝ => G y.1) ((fderiv ℝ G q).comp (.fst ℝ ℂ ℝ)) (q, u) :=
    (hG.differentiable (by simp) q).hasFDerivAt.comp (q, u) hasFDerivAt_fst
  have h5 : IsLocalEquation {y : ℂ × ℝ | y.1 ∈ S} (q, u) fun y (_ : Fin 1) => G y.1 := by
    refine isLocalEquation (hG.comp contDiff_fst) ((continuous_fst.tendsto (q, u)).eventually h1)
      fun h => h2 (ContinuousLinearMap.ext fun v => ?_)
    have := DFunLike.congr_fun (hd.fderiv.symm.trans h) (v, 0)
    simpa using this
  have h6 : ∀ e, fderiv ℝ (fun (y : ℂ × ℝ) (_ : Fin 1) => G y.1) (q, u) e =
      fun _ => fderiv ℝ G q e.1 := fun e => by
    rw [(hasFDerivAt_pi.2 fun _ => hd).fderiv]
    rfl
  refine ⟨⟨hq, 1, _, by simp, h5, fun _ _ => trivial, fun r _ => ⟨(0, r), ?_, rfl⟩⟩,
    continuousWithinAt_pi.2 fun _ => ?_, ?_, fun _ e he => ?_⟩
  · rw [h6]
    exact funext fun _ => map_zero _
  · have h8 : ContinuousWithinAt n S q :=
      ((continuousAt_grad h2).comp
        (hG.continuous_fderiv (by simp)).continuousAt).continuousWithinAt.congr_of_eventuallyEq
          h3 h4
    exact h8.comp (f := Prod.fst) (x := (q, u)) continuous_fst.continuousWithinAt fun _ h => h
  · have h7 : LinearIndependent ℝ fun _ : Fin 1 => n q :=
      .of_subsingleton 0 (norm_ne_zero_iff.1 (h.norm_eq hq ▸ one_ne_zero))
    exact h7
  · have h7 : fderiv ℝ G q e = 0 := congrFun ((h6 _).symm.trans (he 1 _ h5)) 0
    rw [h4, inner_grad, h7, mul_zero]

/-- Along a vertical line the normal vectors are horizontal. -/
theorem IsNormalAt.eq_of_vertical (h : IsNormalAt S n q) (hq : q ∈ S) {ν : ℂ}
    (hν : ν = Complex.I ∨ ν = -Complex.I) (hS : ∀ ε > (0 : ℝ), q + ε • ν ∈ S) :
    ∃ x : Bool, n q = (bif x then 1 else -1 : ℝ) := by
  have h1 := h.norm_eq hq
  obtain ⟨G, hG, h2, h3, h4⟩ := h
  have h5 : fderiv ℝ G q ν = 0 := by
    have h6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G (q + ε • ν) = 0 := by
      filter_upwards [(tendsto_add_smul q ν).eventually h2, self_mem_nhdsWithin] with ε h7 h8
      exact h7.1 (hS ε h8)
    have h7 := h2.self_of_nhds.1 hq
    have hd := hG.differentiable (by simp) q
    rcases lt_trichotomy (fderiv ℝ G q ν) 0 with h8 | h8 | h8
    · have h9 := eventually_pos (G := fun z => -G z) (v := ν) hd.neg (by rw [h7, neg_zero]) (by
        rw [fderiv_fun_neg]
        exact neg_pos.2 h8)
      obtain ⟨ε, h10, h11⟩ := (h6.and h9).exists
      rw [h10, neg_zero] at h11
      exact absurd h11 (lt_irrefl _)
    · exact h8
    · obtain ⟨ε, h10, h11⟩ := (h6.and (eventually_pos hd h7 h8)).exists
      exact absurd h10 h11.ne'
  have h6 : (n q).im = 0 := by
    have h7 : ⟪n q, ν⟫ = 0 := by rw [h4.self_of_nhdsWithin hq, inner_grad, h5, mul_zero]
    rcases hν with rfl | rfl <;> simpa [Complex.inner] using h7
  have h7 : n q = ((n q).re : ℂ) := Complex.ext rfl h6
  rw [h7, Complex.norm_real, Real.norm_eq_abs] at h1
  rcases eq_or_eq_neg_of_abs_eq h1 with h8 | h8
  · exact ⟨true, h8 ▸ h7⟩
  · exact ⟨false, h8 ▸ h7⟩

/-- Vertical lines with horizontal normal vectors in the directions of the letters of a word. -/
theorem hasEnds_of_getElem? {u : Set ℝ} (hA : A.Finite) (hAa : A.ncard = a.length)
    (hS : ∀ z : ℂ, z.im ∈ u → (z ∈ S ↔ z.re ∈ A)) (hn : ∀ z ∈ S, z.im ∈ u →
      ∃ x, a[leftCount S z]? = some x ∧ n z = (bif x then 1 else -1 : ℝ)) : HasEnds S n u a := by
  have h1 : hA.toFinset.sort.length = a.length := by
    rw [Finset.length_sort, ← ncard_eq_toFinset_card A hA, hAa]
  have h2 := List.map_fst_zip h1.le
  have h3 : (hA.toFinset.sort.zip a).Pairwise (·.1 < ·.1) := by
    rw [← List.pairwise_map (f := Prod.fst) (R := (· < ·)), h2]
    exact (Finset.sortedLT_sort _).pairwise
  have h4 : ∀ x : ℝ, x ∈ A ↔ ∃ p ∈ hA.toFinset.sort.zip a, x = p.1 := fun x => by
    have h5 : x ∈ A ↔ x ∈ (hA.toFinset.sort.zip a).map Prod.fst := by
      rw [h2, Finset.mem_sort, Finite.mem_toFinset]
    rw [h5, List.mem_map]
    simp only [eq_comm]
  refine ⟨_, List.map_snd_zip h1.ge, h3, fun z hz => ⟨(hS z hz).trans (h4 _),
    fun p hp hzp => ⟨1, one_pos, ?_⟩⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨x, hx, hnx⟩ := hn z ((hS z hz).2 ((h4 _).2 ⟨_, hp, hzp⟩)) hz
  rw [leftCount_eq_of_pairwise h3 (fun x => (hS ⟨x, z.im⟩ hz).trans (h4 x)) hk hzp] at hx
  rw [hnx, List.getElem_zip, (List.getElem?_eq_some_iff.1 hx).2]

/-- **Normal vectors of a drawing of a word** in the directions of its strands. -/
theorem exists_normals_side {z : ℕ → ℂ} {χ : List (Slab strandSig)} (h : IsPath a χ b)
    (hD : IsDrawing X v s t r A (χ.map slice) B S) (hz : HasEvents X v (χ.map slice) S z) :
    ∃ n : ℂ → ℂ, ∀ q ∈ S, IsNormalAt S n q ∧
      ((∀ k < (χ.map slice).length, (z k).im ≠ q.im) → (n q).re ≠ 0 →
        side a χ (storey z (χ.map slice).length q.im) (leftCount S q) =
          (decide (0 < (n q).re) ^^ (leftCount S q).bodd)) := by
  classical
  -- the shadings of the regions to which the normal vectors shall point
  obtain ⟨H, hH, hHF⟩ := exists_isPlaneColouring (d := nofun) (e := nofun)
    (F := fun k t p => if p then side a χ k t else false) hD hz (fun k hk => by
      simp only [if_false]
      refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      cases (χ.map slice)[k] with
      | disc _ i => exact i.elim
      | _ => trivial) (by
    simpa using ((reads_iff_map (d := nofun)).2 ⟨h, rfl⟩).isStrandColouring nofun)
  obtain ⟨n, hn⟩ := exists_normals hD (H := H) fun q hq => by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hH.eventually_eq q fun i => i.elim)]
      with q' h1 h2 using h2 (iff_of_true h1 hq)
  refine ⟨n, fun q hq => ⟨(hn q hq).1, fun hqz hν => ?_⟩⟩
  have h1 := side_eq (h := fun q => decide (IsShadedAt false S q)) hq (hD.finite_level q.im)
    (fun q' hq' h => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, isShadedAt_iff hD hz hq' (by rwa [h])]) hν
    fun μ hμ => ((hn q hq).2 μ hμ).mono fun ε h => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, h]
  rw [← h1, hHF q hqz, rowColour_eq rfl rfl (iff_true_intro hq), if_pos trivial]

/-- **Every drawing of the slices of a word** is the curve of a framed tangle that draws the
word. -/
theorem exists_draws_of_isDrawing {χ : List (Slab strandSig)} (h : IsPath a χ b)
    (hD : IsDrawing X v 0 1 (1 / 2) A (χ.map slice) B S) (hA : A.ncard = a.length) :
    ∃ M : FramedCurves 0 a b, pic M = S ∧ (∀ z ∈ S, ‖nor M z‖ = 1) ∧ Draws M χ := by
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  obtain ⟨n, hn⟩ := exists_normals_side h hD hz
  have hχ := (reads_iff_map (d := nofun)).2 ⟨h, rfl⟩
  have hB : B.ncard = b.length := ((hχ.runs nofun).eq (hA ▸ hD.runs)).symm
  -- the strands at the heights of no event
  have hrow : ∀ q ∈ S, (∀ k < (χ.map slice).length, (z k).im ≠ q.im) → ∀ x : Bool,
      n q = (bif x then 1 else -1 : ℝ) →
        (row a χ (storey z (χ.map slice).length q.im))[leftCount S q]? = some x := by
    intro q hq hqz x hx
    have h1 : leftCount S q < (row a χ (storey z (χ.map slice).length q.im)).length := by
      rw [(hχ.runs_take nofun storey_le).eq (hA ▸ hD.runs_take hz hqz)]
      exact leftCount_lt_ncard (hD.finite_level q.im) hq
    have h2 := (hn q hq).2 hqz (by rw [hx]; cases x <;> simp)
    rw [side, Bool.xor_left_inj, List.getD_eq_getElem _ _ h1] at h2
    rw [List.getElem?_eq_getElem h1, h2, hx]
    cases x <;> norm_num
  have hA' : A.Finite := (hD.finite_level 0).subset fun x hx => (hD.below ⟨x, 0⟩ le_rfl).2 hx
  have hB' : B.Finite := (hD.finite_level 1).subset fun x hx => (hD.above ⟨x, 1⟩ le_rfl).2 hx
  have h0 : ∀ k < (χ.map slice).length, 0 < (z k).im := fun k hk => (hz.event k hk).lt_im hD.below
  have h1 : ∀ k < (χ.map slice).length, (z k).im < 1 := fun k hk => (hz.event k hk).im_lt hD.above
  have hT : IsMovie a b {y : ℂ × ℝ | y.1 ∈ S} fun y => n y.1 := by
    refine ⟨hD.isClosed.preimage continuous_fst, fun y hy => hD.abs_re_lt _ hy,
      fun y hy => (hn _ hy).1.isFramedAt hy y.2,
      fun _ => hasEnds_of_getElem? hA' hA hD.below fun q hq hq0 => ?_,
      fun _ => hasEnds_of_getElem? hB' hB hD.above fun q hq hq1 => ?_⟩
    · replace hq0 : q.im ≤ 0 := hq0
      obtain ⟨x, hx⟩ := (hn q hq).1.eq_of_vertical hq (.inr rfl) fun ε hε =>
        (hD.below _ (by simp; linarith)).2 (by simpa using (hD.below q hq0).1 hq)
      have h2 := hrow q hq (fun k hk => (hq0.trans_lt (h0 k hk)).ne') x hx
      rw [storey_eq hz.im_lt (Nat.zero_le _) fun i hi =>
        iff_of_false (hq0.trans_lt (h0 i hi)).not_gt (Nat.not_lt_zero i)] at h2
      exact ⟨x, h2, hx⟩
    · replace hq1 : 1 ≤ q.im := hq1
      obtain ⟨x, hx⟩ := (hn q hq).1.eq_of_vertical hq (.inl rfl) fun ε hε =>
        (hD.above _ (by simp; linarith)).2 (by simpa using (hD.above q hq1).1 hq)
      have h2 := hrow q hq (fun k hk => ((h1 k hk).trans_le hq1).ne) x hx
      rw [storey_eq hz.im_lt le_rfl fun i hi => iff_of_true ((h1 i hi).trans_le hq1) hi,
        List.length_map, row_length h] at h2
      exact ⟨x, h2, hx⟩
  have hM : pic (hT.isFamily.curves 0) = S := (hT.shows_curves 0).1
  have hnor : ∀ q ∈ S, nor (hT.isFamily.curves 0) q = n q := fun q hq => by
    rw [hT.nor_curves (u := 0) hq, dir, (hn q hq).1.norm_eq hq, inv_one, one_smul]
  refine ⟨hT.isFamily.curves 0, hM, fun q hq => by rw [hnor q hq, (hn q hq).1.norm_eq hq],
    draws_of_side h (hM.symm ▸ hD) (hM.symm ▸ hz) fun q hq hqz => ?_⟩
  have h2 := re_nor_ne_zero hq (hM.symm ▸ hz.regular q (hM ▸ hq) fun k hk h => hqz k hk (by rw [h]))
  rw [hM] at hq ⊢
  rw [hnor q hq] at h2 ⊢
  exact (hn q hq).2 hqz h2

end PlaneTangle
