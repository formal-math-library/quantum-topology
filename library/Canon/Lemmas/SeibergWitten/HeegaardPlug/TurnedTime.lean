/-
Functions that grow along fields with turned handles, off some closed pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DisjointBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSetExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentSaddles

/-!
# Functions that grow along fields with turned handles

The time of a plug grows along its field. It is the phase of the winding, so it is a function off
one closed page. In the handles of an aligned field we change it, so that it grows along the bent
lines of all fields with turned handles.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_rising_of_hasTurnedHandles`: the functions.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- The time of a plug as a function off some closed pages. -/
private theorem PlugField.exists_time_off_screen {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) (hT : 0 < T) : ∃ τ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ ∧
      ∀ x ∉ interior F.screen, F.winding x ≠ 0 ∧ ∀ y : TangentSpace (𝓡 3) x,
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) τ x y) = T / (2 * π) *
          ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x y) / F.winding x).im := by
  have hsub : F.slab (3 / 2) (3 / 2) ⊆ interior F.screen := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    by_cases h0 : F.winding x = 0
    · obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h0
      have h1 := F.short.isOpen_image F.isFrame (half_le_self F.short.radius_pos.le)
      refine mem_of_superset (h1.mem_nhds ⟨(t, 0), ?_, rfl⟩) ?_
      · simpa using F.short.radius_pos
      · rintro _ ⟨p, hp : ‖p.2‖ < _, rfl⟩
        exact .inr ⟨p, hp.le, rfl⟩
    · obtain ⟨h, t, ht, he⟩ := F.exists_winding_eq hT hx h0
      refine mem_of_superset (F.slab_mem_nhds hT (s := 11 / 8) (t := 13 / 8) he ?_)
        fun y hy => .inl (.inl hy)
      rw [show (h + t * I : ℂ).im = t by simp, ht.2.antisymm ht.1]
      norm_num
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    (F.isCompact_slab (3 / 2) (3 / 2)).isClosed isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hsub)
  -- a phase of the winding off the page at the time `3 / 2`
  set k : ℂ := -exp (-(2 * π / T * ((3 / 2 : ℝ) * I))) with hk
  have hk0 : k ≠ 0 := neg_ne_zero.2 (exp_ne_zero _)
  have hkx {x : M} (hx : x ∉ F.slab (3 / 2) (3 / 2)) : k * F.winding x ∈ slitPlane := by
    rw [mem_slitPlane_iff_not_le_zero]
    intro h
    obtain ⟨r, hr, h1⟩ : ∃ r : ℝ, 0 ≤ r ∧ -(k * F.winding x) = r := by
      obtain ⟨h1, h2⟩ := Complex.le_def.1 h
      exact ⟨-(k * F.winding x).re, neg_nonneg.2 h1, Complex.ext rfl (by
        rw [neg_im, h2, zero_im, neg_zero, ofReal_im])⟩
    refine hx (mem_iUnion₂.2 ⟨3 / 2, ⟨le_rfl, le_rfl⟩, r, hr, ?_⟩)
    rw [← h1, hk, neg_mul (exp _), neg_neg, mul_right_comm, ← exp_add, neg_add_cancel, exp_zero,
      one_mul]
  let f (z : ℂ) : ℝ := T / (2 * π) * (log (k * z)).im
  refine ⟨fun x => χ x * f (F.winding x), fun x => ?_, fun x hx => ?_⟩
  · by_cases hxs : x ∈ F.slab (3 / 2) (3 / 2)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hxs] with y hy
      rw [hy, zero_mul]
    · have h1 : ContDiffAt ℝ ∞ f (F.winding x) :=
        contDiffAt_const.mul (imCLM.contDiff.contDiffAt.comp _ (((contDiffAt_log (n := ∞)
          (hkx hxs)).restrict_scalars ℝ).comp _ (contDiffAt_const.mul contDiffAt_id)))
      exact χ.contMDiff.contMDiffAt.mul (h1.contMDiffAt.comp x F.contMDiff_winding.contMDiffAt)
  · have hxs : x ∉ F.slab (3 / 2) (3 / 2) := fun h => hx (hsub h)
    refine ⟨fun h => hxs (mem_iUnion₂.2 ⟨3 / 2, ⟨le_rfl, le_rfl⟩, 0, le_rfl, by simp [h]⟩),
      fun y => ?_⟩
    have h1 : (fun x => χ x * f (F.winding x)) =ᶠ[𝓝 x] fun x => f (F.winding x) := by
      filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
      rw [hy, one_mul]
    have h2 := (((hasDerivAt_id (F.winding x)).const_mul k).clog (hkx hxs)).hasFDerivAt
    replace h2 := ((imCLM.hasFDerivAt.comp (F.winding x) (h2.restrictScalars ℝ)).const_mul
      (T / (2 * π))).hasMFDerivAt.comp x (F.contMDiff_winding.mdifferentiableAt
        (by simp)).hasMFDerivAt
    rw [h1.mfderiv_eq]
    refine (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A y) h2.mfderiv).trans ?_
    refine congrArg (fun z : ℂ => T / (2 * π) * z.im) ?_
    refine (congrArg ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x y) * ·)
      (mul_div_mul_left 1 (F.winding x) hk0)).trans ?_
    rw [mul_one_div]

/-- **A function that grows along all fields with turned handles** everywhere but on some closed
pages. It grows along all fields with the same lines, too. -/
theorem IsThinning.exists_rising_of_hasTurnedHandles {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
    (ht : (F 0).HasTime) (hd : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x) (H : Handle w d)
    {l C B : ℝ} (hl : H.core < l) (hB : H.core < B) (hC : C < B) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ (n : ℕ) (A : Set M) (P : Fin g ⊕ Fin g → ℂ → S)
      (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℝ) (N : AlignedField (F n) A H P ν ε δ μ B),
      N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) → ∃ τ : M → ℝ,
        ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ ∧ ∀ E G : ExactField o, N.HasTurnedHandles l C 1 E →
          extDeriv (𝓡 3) E.form = extDeriv (𝓡 3) G.form →
            ∀ x ∉ interior (F n).screen, G.field x ≠ 0 → 0 < G.gradient τ x ⬝ᵥ G.field x := by
  have hB0 : 0 < B := H.core_pos.trans hB
  set f := Sum.elim (F 0).lower (F 0).upper
  by_cases hinj : Function.Injective fun j => f j 0
  swap
  · refine .of_forall fun μ n A P ν ε δ N hN => (hinj fun i j hij => ?_).elim
    have h0 : spacePoint 0 ∈ ball 0 B := by
      rw [isBoundedLinearMap_spacePoint.map_zero]
      exact mem_ball_self hB0
    have h1 (j) : f j 0 ∈ (N.handle j).target := by
      obtain ⟨l, α, -, -, h⟩ := hN j
      have h1 := (h 0 h0).2
      rw [Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero] at h1
      exact h1 ▸ (N.handle j).map_source ((N.isScaled j).source_eq ▸ h0)
    by_contra hne
    replace hij : f i 0 = f j 0 := hij
    exact disjoint_left.1 (N.disjoint hne) (.inl (h1 i)) (.inl (hij ▸ h1 j))
  have hσ (j : Fin g ⊕ Fin g) : (zeroSign j : ℝ) * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have hdisj : Pairwise fun i j => Disjoint (f i).target (f j).target := fun i j hij =>
    ((F 0).isFlatZero i).disjoint_target ((F 0).isFlatZero j) (F 0).scale_pos
      (left_ne_zero_of_mul_eq_one (hσ i)) (hinj.ne hij)
  obtain ⟨h, e, r, C', -, -, hH⟩ := H.exists_isRise hl C
  obtain ⟨K, -, K', hK', hfun⟩ := PlugField.exists_handle_functions hD ht hd hdisj (A := univ)
    (fun _ => univ_mem) hH B
  filter_upwards [hfun, self_mem_nhdsWithin] with μ hfun hμ n A P ν ε δ N hN
  obtain ⟨u, v, -, hv, -, -, hpos, hh⟩ := hfun _ (F n) A P ν ε δ N hN
  obtain ⟨τ, hτ, hτW⟩ := (F n).exists_time_off_screen (by linarith [hD.lt])
  refine ⟨fun x => τ x + v x, hτ.add hv, fun E G hE hEG x hx hGx => ?_⟩
  obtain ⟨hW, hτx⟩ := hτW x hx
  rw [hF.winding_eq n] at hW hτx
  rw [ExactField.gradient_dotProduct]
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) (fun x => τ x + v x) x
  have h1 (y : TangentSpace (𝓡 3) x) : D y = T / (2 * π) *
      ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (F 0).winding x y) / (F 0).winding x).im +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) v x y) := by
    rw [← hτx]
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A y)
      (mfderiv_add (hτ.mdifferentiable (by simp) x) (hv.mdifferentiable (by simp) x))
  -- only the lines matter
  have key (G' : ExactField o) (h2 : extDeriv (𝓡 3) E.form x = extDeriv (𝓡 3) G'.form x)
      (h3 : G'.field x ≠ 0 → 0 < D (G'.vector (G'.field x) x)) :
      0 < D (G.vector (G.field x) x) := by
    obtain ⟨k, hk, h4⟩ := ExactField.exists_vector_eq_smul_vector (F := G') (N := G) (x := x)
      ((congrFun hEG x).symm.trans h2)
    rw [h4]
    refine (mul_pos hk (h3 fun h5 => hGx ?_)).trans_eq (map_smul D k _).symm
    have h6 := congrArg (G.coord x) h4
    rwa [G.coord_vector, h5, ← G'.coord_symm_apply, map_zero, smul_zero, map_zero] at h6
  by_cases hx' : ∃ j, x ∈ N.handle j '' closedBall 0 H.core
  · obtain ⟨j, p, hp, rfl⟩ := hx'
    refine key N.toExactField ?_ fun hNx => ?_
    · rw [hE.extDeriv_form_eq hl hB hC j (mem_closedBall_zero_iff.1 hp), sub_self, zero_smul,
        zero_add, one_smul]
    have hpB : p ∈ ball 0 B := closedBall_subset_ball hB hp
    have h2 := (N.isScaled j).field_apply p hpB
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [H.field_zero, smul_zero] at h2
      exact hNx h2
    have h3 := (N.isScaled j).mfderiv_vector hpB (H.field p)
    have h4 := (h1 _).trans (hh j p hpB (H.vector (H.field p) p)).2
    have h5 := hH.rise_pos p hp0
    let V : EuclideanSpace ℝ (Fin 3) := N.vector (H.field p) (N.handle j p)
    have h6 : N.vector (N.field (N.handle j p)) (N.handle j p) = zeroSign j • V := by
      rw [h2, ← N.coord_symm_apply, map_smul, N.coord_symm_apply]
      rfl
    have h7 : D (μ • V) = zeroSign j * (K' * fderiv ℝ h p (H.vector (H.field p) p)) :=
      (congrArg D h3).symm.trans h4
    rw [map_smul, smul_eq_mul] at h7
    refine (mul_pos_iff_of_pos_left (show 0 < μ from hμ)).1 ((mul_pos hK' h5.1).trans_eq ?_)
    rw [h6, map_smul, smul_eq_mul]
    linear_combination -zeroSign j * h7 - K' * fderiv ℝ h p (H.vector (H.field p) p) * hσ j
  by_cases hx'' : ∃ j, x ∈ N.handle j '' H.shell l C
  · obtain ⟨j, p, hp, rfl⟩ := hx''
    refine key E rfl fun _ => ?_
    have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt hC)
    obtain ⟨y, hy, k, hk, h2⟩ := hE.exists_vector_eq j p hp
    have h3 := (h1 _).trans (hh j p hpB y).2
    rw [h2]
    refine (mul_pos (mul_pos hk hK') (hH.shell_le p hp y hy).1).trans_eq ?_
    refine Eq.trans ?_ (map_smul D _ _).symm
    linear_combination -(zeroSign j * k) * h3 - K' * k * fderiv ℝ h p y * hσ j
  · refine key (F 0).toExactField (extDeriv_congr_of_eventuallyEq ?_) fun h3 =>
      ((hpos x h3).2 hW).trans_eq (h1 _).symm
    filter_upwards [N.eventually_form_eq hB (not_exists.1 hx'),
      (isClosed_iUnion_of_finite (N.isClosed_handle_image (H.isCompact_shell l C) fun p hp =>
        mem_ball_zero_iff.2 (hp.1.trans_lt hC))).isOpen_compl.mem_nhds (by simpa using hx'')]
      with y hy hy'
    rw [hE.form_eq y fun j hj => hy' (mem_iUnion.2 ⟨j, hj⟩), hy, sub_self, zero_smul, zero_add,
      one_smul, hF.form_eq]

end SeibergWitten.HeegaardPlug
