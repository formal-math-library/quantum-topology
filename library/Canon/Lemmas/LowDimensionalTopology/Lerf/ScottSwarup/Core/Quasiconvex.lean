/-
Finitely generated Fuchsian groups without parabolics are quasiconvex.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.CrossingAxes
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.ParabolaModel
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.GroupTheory.Finiteness

/-!
# Finitely generated subgroups of Fuchsian groups are quasiconvex

Let `B` be a finitely generated group of matrices of determinant one that acts properly on the
hyperbolic plane and has no parabolics or elliptics.  The translates of finitely many segments
make a connected invariant set `X`, and up to `B` finitely many components of the complement
touch it.  The stabiliser of a component is commutative, as two matrices of it with crossing
axes would give curves that meet, one inside the component and one inside `X`.  So the frontier of
a component is in a band about one axis, and so is every segment between its points.

## Main results

* `LowDimensionalTopology.Lerf.exists_dist_orbit_le_of_mem_segment`
-/

open Set Filter Topology Matrix
open scoped MatrixGroups UpperHalfPlane Pointwise

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- A path from `z` to `M • z` in a set that all powers of `M` keep extends to a curve in the set
that `M` shifts along itself. -/
theorem exists_periodic_curve {S : Set ℍ} {M : SL(2, ℝ)} {z : ℍ}
    (hS : ∀ (n : ℤ), ∀ w ∈ S, M ^ n • w ∈ S) (h : JoinedIn S z (M • z)) :
    ∃ γ : ℝ → ℍ, Continuous γ ∧ (∀ t, γ (t + 1) = M • γ t) ∧ ∀ t, γ t ∈ S := by
  obtain ⟨p, hp⟩ := h
  set γ : ℝ → ℍ := fun t => M ^ ⌊t⌋ • p.extend (Int.fract t) with hγ
  have hcell : ∀ n : ℤ, EqOn γ (fun t => M ^ n • p.extend (t - n)) (Icc (n : ℝ) (n + 1)) := by
    intro n t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · have hn : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨ht.1, hlt⟩
      simp only [hγ, Int.fract, hn]
    · simp [hγ, _root_.zpow_add_one, mul_smul]
  have hsmul : ∀ Z : SL(2, ℝ), Continuous fun w : ℍ => Z • w := fun Z =>
    (isometry_smul ℍ Z).continuous
  refine ⟨γ, ?_, fun t => ?_, fun t => hS _ _ ?_⟩
  · refine LocallyFinite.continuous (f := fun n : ℤ => Icc (n : ℝ) (n + 1)) ?_ ?_
      (fun _ => isClosed_Icc) fun n => ((hsmul _).comp (p.continuous_extend.comp
        (continuous_id.sub continuous_const))).continuousOn.congr (hcell n)
    · intro x
      refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
        (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset ?_⟩
      rintro n ⟨y, hy, hy'⟩
      have h1 := Int.floor_le x
      have h2 := Int.lt_floor_add_one x
      have e1 : ((⌊x⌋ - 2 : ℤ) : ℝ) ≤ n := by push_cast; linarith [hy.2, hy'.1]
      have e2 : ((n : ℤ) : ℝ) ≤ (⌊x⌋ + 2 : ℤ) := by push_cast; linarith [hy.1, hy'.2]
      exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
    · exact iUnion_eq_univ_iff.2 fun t =>
        ⟨⌊t⌋, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  · simp only [hγ, Int.floor_add_one, Int.fract_add_one]
    rw [← mul_smul, ← _root_.zpow_one_add, add_comm]
  · rw [p.extend_apply ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
    exact hp _

/-- The band of slope at most `C` about the imaginary axis is convex in the model. -/
theorem abs_axisCoord_re_le_of_mem_segment {C : ℝ} {x y z : ℍ}
    (h : parabolaPoint x ∈ segment ℝ (parabolaPoint y) (parabolaPoint z))
    (hy : |(axisCoord y).re| ≤ C) (hz : |(axisCoord z).re| ≤ C) : |(axisCoord x).re| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hy
  have key : ∀ w : ℍ, |(axisCoord w).re| ≤ C ↔
      (1 + C ^ 2) * (parabolaPoint w).1 ^ 2 ≤ C ^ 2 * (parabolaPoint w).2 := fun w => by
    have h1 : |(axisCoord w).re| ≤ C ↔ w.re ^ 2 ≤ (C * w.im) ^ 2 := by
      simp [axisCoord, abs_div, abs_of_pos w.im_pos, div_le_iff₀ w.im_pos, sq_le_sq,
        abs_mul, abs_of_nonneg hC]
    rw [h1]; simp only [parabolaPoint]; constructor <;> intro <;> linarith
  obtain ⟨a, b, ha, hb, hab, h⟩ := h
  rw [key] at hy hz ⊢
  obtain rfl : b = 1 - a := by linarith
  rw [← h]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((parabolaPoint y).1 - (parabolaPoint z).1)),
    mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hz hb, sq_nonneg C]

/-- A bounded part of a band is bounded. -/
theorem exists_dist_le_of_axisCoord_le (P : SL(2, ℝ)) (o : ℍ) (C L : ℝ) :
    ∃ r, ∀ z : ℍ, |(axisCoord (P⁻¹ • z)).re| ≤ C → (axisCoord (P⁻¹ • z)).im ∈ Icc 0 L →
      dist z o ≤ r := by
  set f : ℝ × ℝ → ℍ := fun c => P • ofParabolaPoint
    (√(Real.exp c.2) * c.1 / √(c.1 ^ 2 + 1), Real.exp c.2) with hf
  have hmem : ∀ c : ℝ × ℝ,
      (√(Real.exp c.2) * c.1 / √(c.1 ^ 2 + 1)) ^ 2 < Real.exp c.2 := fun c => by
    rw [div_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (by positivity),
      div_lt_iff₀ (by positivity)]
    nlinarith [Real.exp_pos c.2, sq_nonneg c.1]
  have hc : Continuous f := (isometry_smul ℍ P).continuous.comp
    (continuousOn_ofParabolaPoint.comp_continuous
      ((Continuous.div (by fun_prop) (by fun_prop) fun c => by positivity).prodMk (by fun_prop))
      hmem)
  obtain ⟨r, hr⟩ := ((isCompact_Icc (a := -C) (b := C)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := L))).image hc |>.isBounded.subset_closedBall o
  refine ⟨r, fun z h1 h2 => hr ⟨((axisCoord (P⁻¹ • z)).re, (axisCoord (P⁻¹ • z)).im),
    ⟨abs_le.1 h1, h2⟩, ?_⟩⟩
  suffices ∀ w : ℍ, (√(Real.exp (axisCoord w).im) * (axisCoord w).re /
      √((axisCoord w).re ^ 2 + 1), Real.exp (axisCoord w).im) = parabolaPoint w by
    rw [hf]; dsimp only
    rw [this, ofParabolaPoint_parabolaPoint, smul_inv_smul]
  intro w
  have hN : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
    simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hpos : 0 < w.re ^ 2 + w.im ^ 2 := by nlinarith [w.im_pos]
  simp only [axisCoord, parabolaPoint, hN, Real.exp_log hpos]
  rw [show (w.re / w.im) ^ 2 + 1 = (w.re ^ 2 + w.im ^ 2) / w.im ^ 2 by
    have := w.im_pos.ne'; field_simp, Real.sqrt_div hpos.le, Real.sqrt_sq w.im_pos.le]
  refine Prod.ext ?_ rfl
  have := Real.sqrt_pos.2 hpos
  have := w.im_pos.ne'
  field_simp

variable {B : Subgroup SL(2, ℝ)}

/-- A connected invariant set near the orbit, made of translates of finitely many segments. -/
theorem exists_carrier (hfg : B.FG) (o : ℍ)
    (hfin : ∀ r : ℝ, {M : SL(2, ℝ) | M ∈ B ∧ dist (M • o) o ≤ r}.Finite) :
    ∃ X K : Set ℍ, IsClosed X ∧ IsCompact K ∧ o ∈ X ∧ X = ⋃ b ∈ B, b • K ∧
      (∀ b ∈ B, b • X = X) ∧ (∀ b ∈ B, JoinedIn X o (b • o)) ∧
      ∀ z, ∃ U ∈ 𝓝 z, ∃ F : Set (ℝ × ℝ × ℝ), F.Finite ∧ (∀ l ∈ F, l ≠ 0) ∧
        ∀ x ∈ X ∩ U, ∃ l ∈ F, lineEqn l x = 0 := by
  classical
  obtain ⟨S, hS⟩ := hfg
  set T : Finset SL(2, ℝ) := insert 1 (S ∪ S.image fun s => s⁻¹)
  set K : Set ℍ := ⋃ s ∈ T, linePath o (s • o) '' Icc 0 1 with hK
  have hKc : IsCompact K := T.isCompact_biUnion fun s _ =>
    isCompact_Icc.image_of_continuousOn (continuousOn_linePath _ _)
  set X : Set ℍ := ⋃ b ∈ B, b • K with hX
  have hoK : o ∈ K := mem_biUnion (Finset.mem_insert_self 1 _)
    ⟨0, ⟨le_rfl, zero_le_one⟩, linePath_zero _ _⟩
  have hsub : ∀ b ∈ B, b • K ⊆ X := fun b hb => subset_biUnion_of_mem (u := fun b => b • K) hb
  obtain ⟨D, hD⟩ := hKc.isBounded.subset_closedBall o
  have hnear : ∀ z : ℍ, {b | b ∈ B ∧ (b • K ∩ Metric.ball z 1).Nonempty}.Finite := fun z =>
    (hfin (D + 1 + dist z o)).subset <| by
      rintro b ⟨hb, w, ⟨k, hk, rfl⟩, hw⟩
      refine ⟨hb, ?_⟩
      have h1 : dist (b • o) (b • k) ≤ D := by
        rw [dist_smul, dist_comm]; exact hD hk
      linarith [dist_triangle4 (b • o) (b • k) z o, Metric.mem_ball.1 hw]
  refine ⟨X, K, ?_, hKc, ?_, rfl, fun b hb => ?_, ?_, fun z => ?_⟩
  · show IsClosed (⋃ b ∈ (B : Set SL(2, ℝ)), b • K)
    rw [biUnion_eq_iUnion]
    refine LocallyFinite.isClosed_iUnion (fun z => ⟨Metric.ball z 1,
      Metric.ball_mem_nhds z one_pos, ?_⟩) fun b => (hKc.smul b.1).isClosed
    exact ((hnear z).preimage Subtype.val_injective.injOn).subset fun b hb => ⟨b.2, hb⟩
  · exact hsub 1 B.one_mem (by rwa [one_smul])
  · simp only [hX, smul_set_iUnion₂, smul_smul]
    refine Subset.antisymm (iUnion₂_subset fun c hc => hsub _ (B.mul_mem hb hc))
      (iUnion₂_subset fun c hc => ?_)
    have h := subset_biUnion_of_mem (u := fun d => (b * d) • K) (B.mul_mem (B.inv_mem hb) hc)
    simpa [mul_inv_cancel_left] using h
  · have hjoin : ∀ b ∈ B, ∀ s ∈ T, JoinedIn X (b • o) ((b * s) • o) := fun b hb s hs => by
      have hc : ContinuousOn (fun t => b • linePath o (s • o) t) (Icc 0 1) :=
        (isometry_smul ℍ b).continuous.comp_continuousOn (continuousOn_linePath _ _)
      refine JoinedIn.ofLine hc (by simp [linePath_zero]) (by simp [linePath_one, mul_smul]) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hsub b hb (smul_mem_smul_set (mem_biUnion hs ⟨t, ht, rfl⟩))
    intro b hb
    rw [← hS] at hb
    induction hb using Subgroup.closure_induction_right with
    | one => rw [one_smul]; exact JoinedIn.refl (hsub 1 B.one_mem (by rwa [one_smul]))
    | mul_right x hx y hy ih =>
      exact ih.trans (hjoin x (hS ▸ hx) y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)))
    | mul_inv_cancel x hx y hy ih =>
      exact ih.trans (hjoin x (hS ▸ hx) y⁻¹ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))))
  · have hline : ∀ s : SL(2, ℝ), ∃ l : ℝ × ℝ × ℝ, l ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        lineEqn l (linePath o (s • o) t) = 0 := fun s => exists_lineEqn_linePath_eq_zero _ _
    choose l hl hl' using hline
    choose m hm hm' using fun (b : SL(2, ℝ)) (s : SL(2, ℝ)) =>
      exists_lineEqn_smul b⁻¹ (hl s)
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos,
      (fun p : SL(2, ℝ) × SL(2, ℝ) => m p.1 p.2) '' ({b | b ∈ B ∧
        (b • K ∩ Metric.ball z 1).Nonempty} ×ˢ (T : Set SL(2, ℝ))),
      ((hnear z).prod T.finite_toSet).image _, by rintro _ ⟨p, -, rfl⟩; exact hm _ _, ?_⟩
    rintro x ⟨hx, hxU⟩
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
    obtain ⟨k, hk, rfl⟩ := hxb
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_iUnion₂.1 hk
    refine ⟨m b s, ⟨(b, s), ⟨⟨hb, _, smul_mem_smul_set hk, hxU⟩, hs⟩, rfl⟩, hm' b s _ ?_⟩
    rw [inv_smul_smul]
    exact hl' s t ht

/-- **Quasiconvexity.**  In a finitely generated group of matrices of determinant one without
parabolics or elliptics, acting properly, the straight segments between orbit points stay within
a bounded distance of the orbit. -/
theorem exists_dist_orbit_le_of_mem_segment (hfg : B.FG)
    (hB : ∀ M ∈ B, M = 1 ∨ M = -1 ∨ 2 < |(M : Mat₂).trace|) (o : ℍ)
    (hfin : ∀ r : ℝ, {M : SL(2, ℝ) | M ∈ B ∧ dist (M • o) o ≤ r}.Finite) :
    ∃ R, ∀ a ∈ B, ∀ b ∈ B, ∀ x : ℍ,
      parabolaPoint x ∈ segment ℝ (parabolaPoint (a • o)) (parabolaPoint (b • o)) →
        ∃ c ∈ B, dist x (c • o) ≤ R := by
  obtain ⟨X, K, hXc, hKc, hoX, hXK, hXinv, hjoin, hloc⟩ := exists_carrier hfg o hfin
  have hclift : ∀ b ∈ B, ∀ x, x ∈ Xᶜ →
      b • connectedComponentIn Xᶜ x = connectedComponentIn Xᶜ (b • x) := fun b hb x hx => by
    have h := (Homeomorph.smul b).image_connectedComponentIn hx
    have hcompl : (Homeomorph.smul b) '' Xᶜ = Xᶜ := by
      rw [image_compl_eq (Homeomorph.smul b).bijective]
      exact congrArg _ (hXinv b hb)
    rw [hcompl] at h
    exact h
  -- the components that touch the compact piece
  set 𝒞 : Set (Set ℍ) := {W | (∃ x ∈ Xᶜ, W = connectedComponentIn Xᶜ x) ∧
    (closure W ∩ K).Nonempty} with h𝒞
  have h𝒞f : 𝒞.Finite := by
    choose V hV hVf using fun z => finite_components_nhds hXc (hloc z)
    obtain ⟨t, -, ht⟩ := hKc.elim_nhds_subcover (fun z => interior (V z))
      fun z _ => interior_mem_nhds.2 (hV z)
    refine (t.finite_toSet.biUnion fun z _ => hVf z).subset ?_
    rintro W ⟨hW, k, hkW, hkK⟩
    obtain ⟨z, hz, hkz⟩ := mem_iUnion₂.1 (ht hkK)
    obtain ⟨w, hw⟩ := mem_closure_iff.1 hkW _ isOpen_interior hkz
    exact mem_biUnion hz ⟨hW, w, hw.2, interior_subset hw.1⟩
  -- one component at a time
  have hone : ∀ W ∈ 𝒞, ∃ R, ∀ p ∈ frontier W, ∀ q ∈ frontier W, ∀ x : ℍ,
      parabolaPoint x ∈ segment ℝ (parabolaPoint p) (parabolaPoint q) →
        ∃ c ∈ B, dist x (c • o) ≤ R := by
    rintro W ⟨⟨x₀, hx₀, hWx⟩, -⟩
    have hWo : IsOpen W := hWx ▸ hXc.isOpen_compl.connectedComponentIn
    have hWX : W ⊆ Xᶜ := hWx ▸ connectedComponentIn_subset _ _
    have hfr : frontier W ⊆ X := fun c hc => by
      by_contra hcX
      rw [hWo.frontier_eq] at hc
      obtain ⟨w, hw⟩ := mem_closure_iff.1 hc.1 _ hXc.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hcX)
      refine hc.2 (hWx ▸ ?_)
      rw [connectedComponentIn_eq (hWx ▸ hw.2 : w ∈ connectedComponentIn Xᶜ x₀),
        ← connectedComponentIn_eq hw.1]
      exact mem_connectedComponentIn hcX
    -- representatives of the translates of `W` that touch the compact piece
    set 𝒟 := {W' ∈ 𝒞 | ∃ b ∈ B, b • W' = W}
    choose rep hrep hrepW using fun (W' : Set ℍ) (h : W' ∈ 𝒟) => h.2
    obtain ⟨K', hK'c, hK'⟩ : ∃ K' : Set ℍ, IsCompact K' ∧ ∀ c ∈ frontier W,
        ∃ a ∈ B, a • W = W ∧ a⁻¹ • c ∈ K' := by
      have hfin𝒟 : Finite 𝒟 := (h𝒞f.subset fun _ h => h.1).to_subtype
      refine ⟨⋃ W' : 𝒟, rep W'.1 W'.2 • K, isCompact_iUnion fun _ => hKc.smul _, fun c hc => ?_⟩
      obtain ⟨b, hb, hcb⟩ := mem_iUnion₂.1 (hXK ▸ hfr hc)
      obtain ⟨k, hk, rfl⟩ := hcb
      have hW' : b⁻¹ • W ∈ 𝒟 := by
        refine ⟨⟨⟨b⁻¹ • x₀, fun hx => hx₀ ?_, hWx ▸ hclift _ (B.inv_mem hb) _ hx₀⟩, k, ?_, hk⟩,
          b, hb, smul_inv_smul _ _⟩
        · simpa using (hXinv b hb).le (smul_mem_smul_set hx)
        · rw [closure_smul, mem_inv_smul_set_iff]
          exact frontier_subset_closure hc
      refine ⟨b * (rep _ hW')⁻¹, B.mul_mem hb (B.inv_mem (hrep _ hW')), ?_,
        mem_iUnion.2 ⟨⟨_, hW'⟩, ?_⟩⟩
      · rw [mul_smul, inv_smul_eq_iff.2 (hrepW _ hW').symm, smul_inv_smul]
      · rw [_root_.mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
        exact smul_mem_smul_set hk
    by_cases htriv : ∀ a ∈ B, a • W = W → a = 1 ∨ a = -1
    · -- the frontier is compact
      have hsub : frontier W ⊆ K' := fun c hc => by
        obtain ⟨a, ha, haW, hak⟩ := hK' c hc
        rcases htriv a ha haW with rfl | rfl
        · simpa using hak
        · rwa [inv_eq_of_mul_eq_one_right (show (-1 : SL(2, ℝ)) * -1 = 1 by simp),
            Teichmuller.neg_one_smul_eq] at hak
      obtain ⟨ε, hε, hεK⟩ := hK'c.exists_forall_le' (a := (0 : ℝ))
        (f := fun z : ℍ => (parabolaPoint z).2 - (parabolaPoint z).1 ^ 2)
        (by have := continuous_parabolaPoint; fun_prop)
        fun z _ => sub_pos.2 (parabolaPoint_mem z)
      obtain ⟨M, hM⟩ := (hK'c.image (continuous_snd.comp continuous_parabolaPoint)).bddAbove
      -- a compact convex part of the region which contains the compact piece
      set H : Set (ℝ × ℝ) := {p | p.1 ^ 2 + ε ≤ p.2 ∧ p.2 ≤ M} with hHdef
      have hHK : ∀ z ∈ K', parabolaPoint z ∈ H := fun z hz =>
        ⟨by linarith [hεK z hz], hM ⟨z, hz, rfl⟩⟩
      have hHcv : Convex ℝ H := by
        intro p hp q hq a b ha hb hab
        simp only [hHdef, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hp hq ⊢
        obtain rfl : b = 1 - a := by linarith
        constructor <;> nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1))]
      have hHc : IsCompact H := by
        refine ((isCompact_Icc (a := -(|M| + 1)) (b := |M| + 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := M))).of_isClosed_subset
          ((isClosed_le (by fun_prop) continuous_snd).inter
            (isClosed_le continuous_snd continuous_const)) fun p hp => ?_
        have h1 : p.1 ^ 2 ≤ M := by linarith [hp.1, hp.2]
        refine ⟨⟨?_, ?_⟩, by nlinarith [hp.1], hp.2⟩ <;> nlinarith [le_abs_self M]
      obtain ⟨r, hr⟩ := (hHc.image_of_continuousOn (continuousOn_ofParabolaPoint.mono
        fun p hp => show p.1 ^ 2 < p.2 by linarith [hp.1])).isBounded.subset_closedBall o
      refine ⟨r, fun p hp q hq x hx => ⟨1, B.one_mem, ?_⟩⟩
      rw [one_smul]
      exact hr ⟨parabolaPoint x, hHcv.segment_subset (hHK p (hsub hp)) (hHK q (hsub hq)) hx,
        ofParabolaPoint_parabolaPoint x⟩
    push Not at htriv
    obtain ⟨g, hg, hgW, hg1, hg2⟩ := htriv
    -- the stabiliser is commutative
    have hcomm : ∀ a ∈ B, a • W = W → g * a = a * g := by
      intro a ha haW
      by_contra hne
      set A : Subgroup SL(2, ℝ) :=
        { carrier := {a | a ∈ B ∧ a • W = W}
          mul_mem' := fun {x y} hx hy => ⟨B.mul_mem hx.1 hy.1, by rw [mul_smul, hy.2, hx.2]⟩
          one_mem' := ⟨B.one_mem, one_smul _ _⟩
          inv_mem' := fun {x} hx => ⟨B.inv_mem hx.1, inv_smul_eq_iff.2 hx.2.symm⟩ }
      obtain ⟨M, hM, N, hN, hmeet⟩ := exists_forall_periodic_meet (B := A)
        (fun M hM => hB M hM.1) (g := g) (h := a) ⟨hg, hgW⟩ ⟨ha, haW⟩ hne
      have hpc : IsPathConnected W := hWo.isConnected_iff_isPathConnected.1
        (hWx ▸ isConnected_connectedComponentIn_iff.2 hx₀)
      have hw : x₀ ∈ W := hWx ▸ mem_connectedComponentIn hx₀
      obtain ⟨γ, hγc, hγ, hγW⟩ := exists_periodic_curve (S := W) (M := M) (z := x₀)
        (fun n w hwn => (A.zpow_mem hM n).2 ▸ smul_mem_smul_set hwn)
        (hpc.joinedIn _ hw _ (hM.2 ▸ smul_mem_smul_set hw))
      obtain ⟨η, hηc, hη, hηX⟩ := exists_periodic_curve (S := X) (M := N) (z := o)
        (fun n w hwn => (hXinv _ (B.zpow_mem hN.1 n)).le (smul_mem_smul_set hwn))
        (hjoin N hN.1)
      obtain ⟨s, t, hst⟩ := hmeet γ η hγc hηc hγ hη
      exact hWX (hγW s) (hst ▸ hηX t)
    obtain ⟨P, hP, L, hL, hPg⟩ := exists_invariant_axis_ratio
      ((hB g hg).resolve_left hg1 |>.resolve_left hg2)
    obtain ⟨C, hC⟩ := (hK'c.image (Complex.continuous_re.comp
      (continuous_axisCoord.comp (isometry_smul ℍ P⁻¹).continuous))).isBounded.exists_norm_le
    obtain ⟨r, hr⟩ := exists_dist_le_of_axisCoord_le P o C L
    refine ⟨r, fun p hp q hq x hx => ?_⟩
    have hband : ∀ c ∈ frontier W, |(axisCoord (P⁻¹ • c)).re| ≤ C := fun c hc => by
      obtain ⟨a, ha, haW, hak⟩ := hK' c hc
      have h := hP a⁻¹ ?_ c
      · rw [← h, ← Real.norm_eq_abs]
        exact hC _ ⟨_, hak, rfl⟩
      · exact (Commute.inv_right (hcomm a ha haW)).eq
    have hxC : |(axisCoord (P⁻¹ • x)).re| ≤ C :=
      abs_axisCoord_re_le_of_mem_segment (smul_mem_segment P⁻¹ hx) (hband p hp) (hband q hq)
    have hshift : ∀ (n : ℤ) (z : ℍ),
        (axisCoord (P⁻¹ • g ^ n • z)).im = (axisCoord (P⁻¹ • z)).im + n * L := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih => intro z; rw [_root_.zpow_add_one, mul_smul, ih, hPg]; push_cast; ring
      | pred k ih =>
        intro z
        have := hPg (g⁻¹ • z)
        rw [smul_inv_smul] at this
        rw [_root_.zpow_sub_one, mul_smul, ih]; push_cast at this ⊢; linarith
    set n : ℤ := -⌊(axisCoord (P⁻¹ • x)).im / L⌋
    refine ⟨(g ^ n)⁻¹, B.inv_mem (B.zpow_mem hg n), ?_⟩
    rw [← dist_smul (g ^ n), smul_inv_smul]
    refine hr _ ?_ ?_
    · rwa [hP (g ^ n) (Commute.self_zpow g n).eq]
    · rw [hshift]
      have h1 := Int.floor_le ((axisCoord (P⁻¹ • x)).im / L)
      have h2 := Int.lt_floor_add_one ((axisCoord (P⁻¹ • x)).im / L)
      rw [le_div_iff₀ hL] at h1
      rw [div_lt_iff₀ hL] at h2
      simp only [n, Int.cast_neg, neg_mul]
      constructor <;> nlinarith
  -- assemble
  classical
  choose R hR using hone
  obtain ⟨R₁, hR₁⟩ := (h𝒞f.image fun W => if h : W ∈ 𝒞 then R W h else 0).bddAbove
  obtain ⟨R₂, hR₂⟩ := hKc.isBounded.subset_closedBall o
  refine ⟨max R₁ R₂, fun a ha b hb x hx => ?_⟩
  by_cases hxX : x ∈ X
  · obtain ⟨c, hc, k, hk, rfl⟩ := mem_iUnion₂.1 (hXK ▸ hxX)
    exact ⟨c, hc, by rw [dist_smul]; exact (hR₂ hk).trans (le_max_right _ _)⟩
  -- cut the segment down to the component of `x`
  obtain ⟨t, ht, htx⟩ := segment_eq_image_lineMap ℝ (parabolaPoint (a • o))
    (parabolaPoint (b • o)) ▸ hx
  set σ := linePath (a • o) (b • o)
  have hσx : σ t = x := by
    show ofParabolaPoint _ = x; rw [htx, ofParabolaPoint_parabolaPoint]
  have hσc : ContinuousOn σ (Icc 0 1) := continuousOn_linePath _ _
  have hmemX : ∀ c ∈ B, c • o ∈ X := fun c hc => (hXinv c hc).le (smul_mem_smul_set hoX)
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ σ ⁻¹' X) :=
    isCompact_Icc.of_isClosed_subset (hσc.preimage_isClosed_of_isClosed isClosed_Icc hXc)
      inter_subset_left
  obtain ⟨t₀, ⟨⟨⟨ht₀, ht₀X⟩, ht₀t⟩, hmax⟩⟩ := (hS.inter_right isClosed_Iic).exists_isGreatest
    ⟨0, ⟨left_mem_Icc.2 zero_le_one, by simpa [σ, linePath_zero] using hmemX a ha⟩, ht.1⟩
    (s := (Icc (0 : ℝ) 1 ∩ σ ⁻¹' X) ∩ Iic t)
  obtain ⟨t₁, ⟨⟨⟨ht₁, ht₁X⟩, htt₁⟩, hmin⟩⟩ := (hS.inter_right isClosed_Ici).exists_isLeast
    ⟨1, ⟨right_mem_Icc.2 zero_le_one, by simpa [σ, linePath_one] using hmemX b hb⟩, ht.2⟩
    (s := (Icc (0 : ℝ) 1 ∩ σ ⁻¹' X) ∩ Ici t)
  have h0 : t₀ < t := lt_of_le_of_ne ht₀t fun h => hxX (by rw [← hσx, ← h]; exact ht₀X)
  have h1 : t < t₁ := lt_of_le_of_ne htt₁ fun h => hxX (by rw [← hσx, h]; exact ht₁X)
  set W := connectedComponentIn Xᶜ x with hW
  have hsubI : Icc t₀ t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht₀.1 ht₁.2
  have hIW : σ '' Ioo t₀ t₁ ⊆ W := by
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_Ioo.image _ (hσc.mono (Ioo_subset_Icc_self.trans hsubI)))
      ⟨t, ⟨h0, h1⟩, hσx⟩ ?_
    rintro _ ⟨s, hs, rfl⟩ hsX
    have hs' := hsubI (Ioo_subset_Icc_self hs)
    rcases le_total s t with h | h
    · exact absurd (hmax ⟨⟨hs', hsX⟩, h⟩) (not_le.2 hs.1)
    · exact absurd (hmin ⟨⟨hs', hsX⟩, h⟩) (not_le.2 hs.2)
  have hends : σ '' Icc t₀ t₁ ⊆ closure W := by
    rw [← closure_Ioo (h0.trans h1).ne]
    refine Subset.trans ?_ (closure_mono hIW)
    exact ContinuousOn.image_closure (by rw [closure_Ioo (h0.trans h1).ne]; exact hσc.mono hsubI)
  have hfrW : ∀ s ∈ Icc t₀ t₁, σ s ∈ X → σ s ∈ frontier W := fun s hs hsX => by
    rw [(hXc.isOpen_compl.connectedComponentIn).frontier_eq]
    exact ⟨hends ⟨s, hs, rfl⟩, fun h => connectedComponentIn_subset _ _ h hsX⟩
  have hp := hfrW t₀ (left_mem_Icc.2 (h0.trans h1).le) ht₀X
  have hq := hfrW t₁ (right_mem_Icc.2 (h0.trans h1).le) ht₁X
  obtain ⟨c, hc, k, hk, hck⟩ := mem_iUnion₂.1 (hXK ▸ ht₀X)
  have hcx : c⁻¹ • x ∈ Xᶜ := fun h => hxX (by simpa using (hXinv c hc).le (smul_mem_smul_set h))
  have hW' : c⁻¹ • W ∈ 𝒞 := by
    refine ⟨⟨c⁻¹ • x, hcx, hclift _ (B.inv_mem hc) _ hxX⟩, k, ?_, hk⟩
    rw [closure_smul, mem_inv_smul_set_iff, show c • k = σ t₀ from hck]
    exact frontier_subset_closure hp
  have hfr : ∀ w ∈ frontier W, c⁻¹ • w ∈ frontier (c⁻¹ • W) := fun w hw =>
    ((Homeomorph.smul c⁻¹).image_frontier W).le ⟨w, hw, rfl⟩
  have hxseg : parabolaPoint x ∈ segment ℝ (parabolaPoint (σ t₀)) (parabolaPoint (σ t₁)) := by
    rw [parabolaPoint_linePath ht₀, parabolaPoint_linePath ht₁, ← htx,
      ← image_segment ℝ (AffineMap.lineMap (parabolaPoint (a • o)) (parabolaPoint (b • o))) t₀ t₁,
      segment_eq_Icc (h0.trans h1).le]
    exact mem_image_of_mem _ ⟨h0.le, h1.le⟩
  obtain ⟨d, hd, hdx⟩ := hR _ hW' _ (hfr _ hp) _ (hfr _ hq) (c⁻¹ • x)
    (smul_mem_segment c⁻¹ hxseg)
  refine ⟨c * d, B.mul_mem hc hd, le_trans (le_trans ?_ (hR₁ ⟨_, hW', rfl⟩)) (le_max_left _ _)⟩
  rw [mul_smul, ← dist_smul c⁻¹, inv_smul_smul]; dsimp only; rw [dif_pos hW']
  exact hdx

end LowDimensionalTopology.Lerf
