/-
Isotopies along which balls in a manifold grow.
-/
import Canon.Lemmas.Manifold.EquationCollar
import Canon.Lemmas.Manifold.EquationSystem.Exists
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Manifold.CompactIsotopy

/-!
# Balls grow along a submanifold

Disjoint balls in a closed manifold meet a submanifold of codimension two in rays, except near their
centres.  Then there is an isotopy which keeps the submanifold and carries smaller balls to sets
which contain the balls.  It is the flow of a field along which the square of the distance from the
centre grows with speed one.

## Main result

* `Manifold.IsEquation.exists_isotopy_grow`
-/

open Metric Set Function
open scoped ContDiff Manifold Topology

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Finite ι] {β : ι → V → M}

omit [I.Boundaryless] in
/-- The square of the distance from the centres of disjoint balls extends to a smooth function which
is greater than one off these balls. -/
private theorem exists_norm_sq (hβ : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ (β i))
    (hi : ∀ i, InjOn (β i) (closedBall 0 2)) {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hβU : ∀ i, β i '' closedBall 0 1 ⊆ U i) (hd : Pairwise (Disjoint on U)) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ i, ∀ q ∈ closedBall (0 : V) 1, ∀ᶠ y in 𝓝 q, F (β i y) = ‖y‖ ^ 2) ∧
        ∀ x, F x ≤ 1 → ∃ i, x ∈ β i '' closedBall 0 1 := by
  have hi' (i : ι) : InjOn (β i) (ball 0 2) := (hi i).mono ball_subset_closedBall
  let N (i : ι) (x : M) : ℝ := ‖invFunOn (β i) (ball 0 2) x‖ ^ 2
  have hN {i : ι} {q : V} (hq : q ∈ ball 0 2) : N i (β i q) = ‖q‖ ^ 2 := by
    simp only [N, (hi' i).leftInvOn_invFunOn hq]
  have hc (i : ι) : Continuous (β i) := (hβ i).contMDiff.continuous
  have hG (i : ι) : IsOpen (U i ∩ β i '' ball 0 2) := (hU i).inter ((hβ i).isOpenMap _ isOpen_ball)
  choose C hC hβC hCG using fun i => exists_compact_between
    ((isCompact_closedBall (0 : V) 1).image (hc i)) (hG i)
    (subset_inter (hβU i) (image_mono (closedBall_subset_ball one_lt_two)))
  have hUC {i j : ι} {x : M} (hx : x ∈ U i) (hx' : x ∈ C j) : i = j :=
    hd.eq (not_disjoint_iff.2 ⟨x, hx, (hCG j hx').1⟩)
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) I
    (t := fun x => {v : ℝ | (∀ i, x ∈ C i → v = N i x) ∧
      ((∀ i, x ∉ β i '' closedBall 0 1) → 1 < v)})
    (fun x v hv w hw a b ha hb hab => ⟨fun i hi => by
        rw [hv.1 i hi, hw.1 i hi, ← add_smul, hab, one_smul],
      fun h => convex_Ioi (1 : ℝ) (hv.2 h) (hw.2 h) ha hb hab⟩) fun x => by
    by_cases hx : ∃ i, x ∈ C i
    · obtain ⟨i, hxi⟩ := hx
      refine ⟨_, (hG i).mem_nhds (hCG i hxi), N i, ?_, ?_⟩
      · rintro _ ⟨-, q, hq, rfl⟩
        exact ((contDiff_norm_sq ℝ).contMDiff.contMDiffAt.comp _ (isLocalDiffeomorphAt_invFunOn
          isOpen_ball (hi' i) hq (hβ i q)).contMDiffAt).contMDiffWithinAt
      · rintro _ ⟨hy, q, hq, rfl⟩
        refine ⟨fun j hj => by rw [hUC hy hj], fun h => ?_⟩
        rw [hN hq]
        have h1 : 1 < ‖q‖ := by
          by_contra! h1
          exact h i ⟨q, mem_closedBall_zero_iff.2 h1, rfl⟩
        nlinarith
    · exact ⟨(⋃ i, C i)ᶜ, (isClosed_iUnion_of_finite fun i =>
        (hC i).isClosed).isOpen_compl.mem_nhds (by simpa using hx), fun _ => 2,
          contMDiffOn_const, fun y hy => ⟨fun i hi => (hy (mem_iUnion_of_mem i hi)).elim,
            fun _ => one_lt_two⟩⟩
  refine ⟨F, F.contMDiff, fun i q hq => ?_, fun x hx => ?_⟩
  · filter_upwards [(hc i).continuousAt.eventually_mem (isOpen_interior.mem_nhds
      (hβC i ⟨q, hq, rfl⟩)), isOpen_ball.mem_nhds (closedBall_subset_ball one_lt_two hq)] with y hy
      hy'
    rw [(hF _).1 i (interior_subset hy), hN hy']
  · by_contra! h
    exact ((hF x).2 h).not_ge hx

omit [FiniteDimensional ℝ V] [I.Boundaryless] [CompactSpace M] in
/-- Across the spheres in a ball there are fields along which the square of the distance from the
centre grows with speed one, and which multiply the equation of the submanifold by a factor. -/
private theorem exists_local_field {S : Set M} {f : M → ℂ} (hf : IsEquation I S f) {b : V → M}
    (hb : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ b) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {q : V}
    (hq : q ≠ 0) (hFq : ∀ᶠ y in 𝓝 q, F (b y) = ‖y‖ ^ 2) {r : ℝ} (hr : r < 1)
    (hS : b q ∈ S → ∀ c ∈ Icc r 1, b (c • q) ∈ S) :
    ∃ O, IsOpen O ∧ b q ∈ O ∧ ∃ Y : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) O ∧
        ∀ x ∈ O, mfderiv I 𝓘(ℝ, ℝ) F x (Y x) = 1 ∧ IsScaledAt Y f x := by
  have hbd : MDifferentiableAt 𝓘(ℝ, V) I b q := (hb.contMDiff q).mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt I 𝓘(ℝ, ℝ) F (b q) := (hF _).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt I 𝓘(ℝ, ℂ) f (b q) := (hf.contMDiff _).mdifferentiableAt (by simp)
  let DF : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) F (b q)
  let Df : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) f (b q)
  let v : E := mfderiv 𝓘(ℝ, V) I b q q
  have h1 : DF v = 2 * ‖q‖ ^ 2 := by
    have h2 : fderiv ℝ (F ∘ b) q q = DF v := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply q hFd hbd q
    have h3 : fderiv ℝ (F ∘ b) q = fderiv ℝ (fun y => ‖y‖ ^ 2) q :=
      Filter.EventuallyEq.fderiv_eq hFq
    rw [← h2, h3, (hasStrictFDerivAt_norm_sq q).hasFDerivAt.fderiv]
    simp
  have h0 : DF v ≠ 0 := by
    rw [h1]
    positivity
  by_cases hqS : b q ∈ S
  · have h2 : Df v = 0 := by
      have h3 : HasDerivAt (fun c : ℝ => f (b (c • q))) (Df v) 1 := by
        have h4 : HasFDerivAt (f ∘ b) (fderiv ℝ (f ∘ b) q) ((1 : ℝ) • q) := by
          rw [one_smul]
          exact (hfd.comp q hbd).differentiableAt.hasFDerivAt
        have h5 := h4.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const q)
        rw [one_smul, ← mfderiv_eq_fderiv] at h5
        exact h5.congr_deriv (mfderiv_comp_apply q hfd hbd q)
      refine (uniqueDiffOn_Icc hr 1 (right_mem_Icc.2 hr.le)).eq_deriv _ h3.hasDerivWithinAt
        ((hasDerivWithinAt_const _ _ (0 : ℂ)).congr (fun c hc => (hf.eq_zero_iff _).2 (hS hqS c hc))
          ((hf.eq_zero_iff _).2 (hS hqS 1 (right_mem_Icc.2 hr.le))))
    obtain ⟨A, hA, Y, hY, hYA⟩ := exists_local_levelField isOpen_univ hf.contMDiff.contMDiffOn hF
      (mem_univ (b q)) fun a c => by
        obtain ⟨u, hu⟩ : ∃ u : E, Df u = c := hf.surjective _ hqS c
        refine ⟨u + ((a - DF u) / DF v) • v, (map_add DF _ _).trans ?_, (map_add Df _ _).trans ?_⟩
        · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0, add_sub_cancel]
        · rw [map_smul, h2, smul_zero, add_zero]
          exact hu
    refine ⟨interior A, isOpen_interior, mem_interior_iff_mem_nhds.2 hA, Y,
      hY.mono interior_subset, fun x hx => ⟨(hYA x (interior_subset hx)).2.1, 0, ?_⟩⟩
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact ⟨contMDiffAt_const, by simp [(hYA y (interior_subset hy)).2.2]⟩
  · obtain ⟨A, hA, Y, hY, hYA⟩ := exists_local_field_mfderiv_eq_one hF (x₀ := b q) fun h =>
      h0 (congrArg (fun L : E →L[ℝ] ℝ => L v) h)
    refine ⟨interior A ∩ Sᶜ, isOpen_interior.inter hf.isClosed.isOpen_compl,
      ⟨mem_interior_iff_mem_nhds.2 hA, hqS⟩, Y, hY.mono (inter_subset_left.trans interior_subset),
      fun x hx => ⟨hYA x (interior_subset hx.1), .of_ne_zero ?_ (.of_forall hf.contMDiff)
        fun h => hx.2 ((hf.eq_zero_iff x).1 h)⟩⟩
    filter_upwards [isOpen_interior.mem_nhds hx.1] with y hy
    exact hY.contMDiffAt (mem_interior_iff_mem_nhds.1 hy)

/-- **Balls grow along a submanifold** `S` of codimension two which meets them, near their spheres,
in rays: an isotopy which keeps `S` and its equation carries smaller balls to sets which contain the
closed balls. -/
theorem IsEquation.exists_isotopy_grow {S : Set M} {f : M → ℂ} (hf : IsEquation I S f)
    (hβ : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ (β i))
    (hi : ∀ i, InjOn (β i) (closedBall 0 2))
    (hd : Pairwise fun i j => Disjoint (β i '' closedBall 0 1) (β j '' closedBall 0 1))
    {O : Set M} (hO : IsOpen O) (hβO : ∀ i, β i '' closedBall 0 1 ⊆ O) {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) (hs : s < 1) (hS : ∀ i q (c : ℝ), 0 < c → r ≤ ‖q‖ → ‖q‖ ≤ 1 → r ≤ ‖c • q‖ →
      ‖c • q‖ ≤ 1 → β i q ∈ S → β i (c • q) ∈ S) :
    ∃ θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I θ ∧
      (∀ t x, (x ∉ O ∨ ∃ i, x ∈ β i '' closedBall 0 r) → θ t x = x) ∧
      (∀ t x, (θ t x ∈ S ↔ x ∈ S) ∧ IsConformalAt I (f ∘ θ t) f x) ∧
        ∀ i, β i '' closedBall 0 1 ⊆ θ 1 '' (β i '' ball 0 s) := by
  have hc (i : ι) : Continuous (β i) := (hβ i).contMDiff.continuous
  have hK (a : ℝ) (i : ι) : IsCompact (β i '' closedBall 0 a) :=
    (isCompact_closedBall (0 : V) a).image (hc i)
  obtain ⟨U, hU, hUd⟩ : ∃ U : ι → Set M, (∀ i, U i ∈ 𝓝ˢ (β i '' closedBall 0 1)) ∧
      Pairwise (Disjoint on U) := Pairwise.exists_mem_filter_of_disjoint fun i j hij =>
    (SeparatedNhds.of_isCompact_isCompact (hK 1 i) (hK 1 j) (hd hij)).disjoint_nhdsSet
  have hUd' : Pairwise (Disjoint on fun i => interior (U i)) := fun i j hij =>
    (hUd hij).mono interior_subset interior_subset
  have hβU (i : ι) : β i '' closedBall 0 1 ⊆ interior (U i) :=
    subset_interior_iff_mem_nhdsSet.2 (hU i)
  obtain ⟨F, hF, hFβ, hF1⟩ := exists_norm_sq hβ hi (fun i => isOpen_interior) hβU hUd'
  have hFβ' {i : ι} {q : V} (hq : q ∈ closedBall 0 1) : F (β i q) = ‖q‖ ^ 2 :=
    (hFβ i q hq).self_of_nhds
  obtain ⟨s₀, hrs₀, hs₀⟩ := exists_between hrs
  have hs0 : 0 < s₀ := hr.trans hrs₀
  let B : Set M := F ⁻¹' Icc (s₀ ^ 2) 1
  have hB : IsClosed B := isClosed_Icc.preimage hF.continuous
  let C : Set M := Oᶜ ∪ ⋃ i, β i '' closedBall 0 r
  have hC : IsClosed C := hO.isClosed_compl.union
    (isClosed_iUnion_of_finite fun i => (hK r i).isClosed)
  -- the field
  obtain ⟨W, hW, hW1⟩ := exists_field_isScaledAt (I := I) (M := M)
    (t := fun x => {w | (x ∈ C → w = 0) ∧ (x ∈ B → mfderiv I 𝓘(ℝ, ℝ) F x w = 1)})
    (P := fun _ => {f}) (fun x v hv w hw a b _ _ hab =>
      ⟨fun hx => by rw [hv.1 hx, hw.1 hx, smul_zero, smul_zero, add_zero],
        fun hx => by rw [map_add, map_smul, map_smul, hv.2 hx, hw.2 hx, ← add_smul, hab,
          one_smul]⟩) fun p => by
      by_cases hp : p ∈ B
      · obtain ⟨i, q, hq, rfl⟩ := hF1 p hp.2
        have h1 : s₀ ^ 2 ≤ ‖q‖ ^ 2 := (hFβ' hq).symm ▸ hp.1
        have h2 : s₀ ≤ ‖q‖ := by
          by_contra! h2
          nlinarith [norm_nonneg q]
        have h3 : 0 < ‖q‖ := hs0.trans_le h2
        have h4 : β i q ∉ C := by
          rintro (h4 | h4)
          · exact h4 (hβO i ⟨q, hq, rfl⟩)
          · obtain ⟨j, q', hq', h5⟩ := mem_iUnion.1 h4
            have h6 : q' ∈ closedBall (0 : V) 1 := closedBall_subset_closedBall (by linarith) hq'
            have h7 := (hFβ' h6).symm.trans ((congrArg F h5).trans (hFβ' hq))
            have h8 := mem_closedBall_zero_iff.1 hq'
            nlinarith [norm_nonneg q']
        rw [mem_closedBall_zero_iff] at hq
        obtain ⟨A, hA, hqA, Y, hY, hYA⟩ := exists_local_field hf (hβ i) hF (norm_pos_iff.1 h3)
          (hFβ i q (mem_closedBall_zero_iff.2 hq)) (r := r / ‖q‖) ((div_lt_one h3).2 (by linarith))
          fun hqS c hc => by
            have h5 : 0 < c := (div_pos hr h3).trans_le hc.1
            have h6 : ‖c • q‖ = c * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg h5.le]
            refine hS i q c h5 (by linarith) hq ?_ ?_ hqS
            · rw [h6]
              exact (div_le_iff₀ h3).1 hc.1
            · rw [h6]
              nlinarith [hc.2]
        refine ⟨A ∩ Cᶜ, (hA.inter hC.isOpen_compl).mem_nhds ⟨hqA, h4⟩, Y,
          hY.mono inter_subset_left, fun x hx => ⟨⟨fun h => (hx.2 h).elim, fun _ =>
            (hYA x hx.1).1⟩, ?_⟩⟩
        rintro _ rfl
        exact (hYA x hx.1).2
      · exact ⟨Bᶜ, hB.isOpen_compl.mem_nhds hp, fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn, fun x hx =>
            ⟨⟨fun _ => rfl, fun h => (hx h).elim⟩, fun g _ => ⟨0, .of_forall fun y =>
              ⟨contMDiffAt_const, (map_zero _).trans (zero_mul _).symm⟩⟩⟩⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘW, hΘg, -, -, hΘu⟩ := exists_contMDiff_flow hW isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  have hΘi (t : ℝ) (x : M) : Θ (-t) (Θ t x) = x := by rw [← hΘg, neg_add_cancel, hΘ0]
  have hΘi' (t : ℝ) (x : M) : Θ t (Θ (-t) x) = x := by rw [← hΘg, add_neg_cancel, hΘ0]
  have hΘt (t : ℝ) : ContMDiff I I ∞ (Θ t) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let θ (t : ℝ) : M ≃ₘ^∞⟮I, I⟯ M := ⟨⟨Θ t, Θ (-t), hΘi t, hΘi' t⟩, hΘt t, hΘt (-t)⟩
  refine ⟨θ, ⟨hΘ, Diffeomorph.ext hΘ0, univ, isCompact_univ, fun _ x hx => (hx (mem_univ x)).elim⟩,
    fun t x hx => ?_, fun t x => ?_, fun i => ?_⟩
  · have h1 : W x = 0 := (hW1 x).1.1 (hx.imp id fun h => mem_iUnion.2 h)
    exact (hΘu (fun _ => x) (-(|t| + 1)) (|t| + 1) ⟨by linarith [abs_nonneg t], by positivity⟩
      ((isMIntegralCurve_const h1).isMIntegralCurveOn _) t
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).symm
  · have h1 := (hf.isEquationSystem (ι := Unit) fun _ => isOpen_univ).isConformalAt_of_curves
      (X := W) (J := I) (Φ := fun p : ℝ × M => Θ p.1 p.2) (g := fun _ => 1) hf.isClosed
      (fun _ _ => mem_iUnion.2 ⟨(), mem_univ _⟩) hΘ contMDiff_const (fun p _ _ => (hW1 _).2 f rfl)
      (fun p => by simpa only [one_smul] using hΘW p.2 p.1) t x
    simp only [hΘ0] at h1
    exact ⟨h1.1, h1.2 () () (mem_univ _) (mem_univ _)⟩
  · -- the flow goes back into the smaller ball
    intro x hx
    have hs1 : s₀ ^ 2 < 1 := by nlinarith
    have hs2 : 0 < s₀ ^ 2 := by positivity
    have hd (t : ℝ) : HasDerivAt (fun t => F (Θ t x)) (mfderiv I 𝓘(ℝ, ℝ) F (Θ t x) (W (Θ t x))) t :=
      hasDerivAt_comp_of_hasMFDerivAt (hF.mdifferentiableAt (by simp)) (hΘW x t)
    have hd' (t : ℝ) := (hd (-t)).comp t (hasDerivAt_neg t)
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, F (Θ (-t) x) ≤ 1 - (1 - s₀ ^ 2) * t := by
      refine image_le_of_deriv_right_lt_deriv_boundary
        (fun t _ => (hd' t).continuousAt.continuousWithinAt)
        (fun t _ => (hd' t).hasDerivWithinAt) ?_
        (fun t => ((hasDerivAt_id t).const_mul (1 - s₀ ^ 2)).const_sub 1) fun t ht h2 => ?_
      · obtain ⟨q, hq, rfl⟩ := hx
        have := mem_closedBall_zero_iff.1 hq
        simp only [Function.comp_apply, neg_zero, hΘ0, hFβ' hq]
        nlinarith [norm_nonneg q]
      · have h4 : F (Θ (-t) x) = 1 - (1 - s₀ ^ 2) * t := h2
        rw [(hW1 (Θ (-t) x)).1.2 ⟨by rw [h4]; nlinarith [ht.1, ht.2], by rw [h4]; nlinarith [ht.1]⟩]
        show (1 : ℝ) * -1 < -((1 - s₀ ^ 2) * 1)
        linarith
    have h2 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ j, Θ (-t) x ∈ β j '' closedBall 0 1 := fun t ht =>
      hF1 _ ((h1 t ht).trans (by nlinarith [ht.1]))
    have h3 : (fun t => Θ (-t) x) '' Icc (0 : ℝ) 1 ⊆ interior (U i) := by
      refine IsPreconnected.subset_left_of_subset_union isOpen_interior
        (isOpen_biUnion fun (j : ι) (_ : j ≠ i) => isOpen_interior (s := U j))
        (disjoint_iUnion₂_right.2 fun j hj => hUd' (Ne.symm hj)) ?_
        ⟨x, ⟨0, by simp, by simp [hΘ0]⟩, hβU i hx⟩ (isPreconnected_Icc.image _ (hΘ.continuous.comp
          (continuous_neg.prodMk continuous_const)).continuousOn)
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨j, hj⟩ := h2 t ht
      obtain rfl | hij := eq_or_ne j i
      · exact .inl (hβU j hj)
      · exact .inr (mem_biUnion hij (hβU j hj))
    obtain ⟨j, q, hq, hqx⟩ := h2 1 (right_mem_Icc.2 zero_le_one)
    obtain rfl := hUd'.eq (not_disjoint_iff.2 ⟨_, h3 ⟨1, by simp, rfl⟩, hβU j ⟨q, hq, hqx⟩⟩)
    have h4 := h1 1 (right_mem_Icc.2 zero_le_one)
    rw [← hqx, hFβ' hq] at h4
    refine ⟨_, ⟨q, mem_ball_zero_iff.2 ?_, hqx⟩, hΘi' 1 x⟩
    nlinarith [norm_nonneg q]

end Manifold
