import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Analysis.SmallFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Displacement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Ends
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.OfAvoids
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths of nice surfaces

An isotopy between nice surfaces, relative to the ends, may be displaced by a small polynomial
field so that every surface on the way is nice.

## Main results

* `LinkCobordism.exists_isotopy_forall_isNice`.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff NNReal

namespace Canon

/-- Finitely many families of systems are avoided together. -/
theorem SurfaceDegeneration.dimH_setOf_excluded_lt {X : Type*} [MetricSpace X] {d : ENNReal}
    (bad : ∀ {k : ℕ}, SurfaceDegeneration k → Set X)
    (h : ∀ {k : ℕ} (D : SurfaceDegeneration k), D.IsExcludedInPaths → dimH (bad D) < d) :
    dimH {a | ∃ (k : ℕ) (D : SurfaceDegeneration k), D.IsExcludedInPaths ∧ a ∈ bad D} < d := by
  have h2 : ∀ f : Bool → Set X, (∀ b, dimH (f b) < d) → dimH (⋃ b, f b) < d := fun f hf => by
    rw [show (⋃ b, f b) = f true ∪ f false by ext; simp [or_comm], dimH_union]
    exact max_lt (hf _) (hf _)
  refine lt_of_le_of_lt (dimH_mono (t := bad flatHessian ∪ bad blindCritical ∪
    bad criticalOverCritical ∪ (⋃ b, bad (flatCritical b)) ∪
    (⋃ b, bad (flatVerticalCritical b)) ∪ (⋃ b, bad (degenerateVerticalCritical b)) ∪
    (⋃ b, bad (overVerticalCritical b)) ∪ (⋃ b, bad (overDegenerateCritical b)) ∪
    (⋃ b, bad (verticalOverCritical b)) ∪ (⋃ b, bad (stoppedSlice b)) ∪
    (⋃ b, ⋃ c, bad (flatCrossCap b c)) ∪
    ⋃ b, ⋃ b', ⋃ pos, bad (osculatingSlices b b' pos)) ?_) ?_
  · rintro a ⟨k, D, hD, ha⟩
    simp only [mem_union, mem_iUnion, or_assoc]
    cases hD with
    | flatHessian => exact .inl ha
    | blindCritical => exact .inr (.inl ha)
    | criticalOverCritical => exact .inr (.inr (.inl ha))
    | flatCritical b => exact .inr (.inr (.inr (.inl ⟨b, ha⟩)))
    | flatVerticalCritical b => exact .inr (.inr (.inr (.inr (.inl ⟨b, ha⟩))))
    | degenerateVerticalCritical b => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b, ha⟩)))))
    | overVerticalCritical b => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ha⟩))))))
    | overDegenerateCritical b =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ha⟩)))))))
    | verticalOverCritical b =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ha⟩))))))))
    | stoppedSlice b =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ha⟩)))))))))
    | flatCrossCap b c =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, c, ha⟩))))))))))
    | osculatingSlices b b' pos =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨b, b', pos, ha⟩))))))))))
  · simp only [dimH_union, max_lt_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h _ .flatHessian, h _ .blindCritical⟩, h _ .criticalOverCritical⟩,
      h2 _ fun b => h _ (.flatCritical b)⟩, h2 _ fun b => h _ (.flatVerticalCritical b)⟩,
      h2 _ fun b => h _ (.degenerateVerticalCritical b)⟩,
      h2 _ fun b => h _ (.overVerticalCritical b)⟩,
      h2 _ fun b => h _ (.overDegenerateCritical b)⟩,
      h2 _ fun b => h _ (.verticalOverCritical b)⟩, h2 _ fun b => h _ (.stoppedSlice b)⟩,
      h2 _ fun b => h2 _ fun c => h _ (.flatCrossCap b c)⟩,
      h2 _ fun b => h2 _ fun b' => h2 _ fun pos => h _ (.osculatingSlices b b' pos)⟩

/-- A weight that is positive on a box of times and a ball, is supported in a larger one and
vanishes at the ends. -/
theorem exists_pathWeight (R : ℝ) :
    ∃ w : ℝ × SpaceTime → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      (∀ s p, p.2 = 0 ∨ p.2 = 1 → w (s, p) = 0) ∧ (∀ s ∉ Ioo (0 : ℝ) 1, ∀ p, w (s, p) = 0) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ p : SpaceTime, p.2 ∈ Ioo (0 : ℝ) 1 → ‖p‖ ≤ R → w (s, p) ≠ 0 := by
  let c : ContDiffBump (0 : SpaceTime) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  let φ : ℝ → ℝ := fun s => expNegInvGlue s * expNegInvGlue (1 - s)
  have hφ : ContDiff ℝ ∞ φ :=
    expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hφ0 : ∀ s ∉ Ioo (0 : ℝ) 1, φ s = 0 := fun s hs => by
    simp only [mem_Ioo, not_and_or, not_lt] at hs
    rcases hs with hs | hs
    · simp [φ, expNegInvGlue.zero_of_nonpos hs]
    · simp [φ, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hs)]
  refine ⟨fun q => φ q.1 * (q.2.2 * (1 - q.2.2)) * c q.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hφ.comp contDiff_fst).mul ((contDiff_snd.comp contDiff_snd).mul
      (contDiff_const.sub (contDiff_snd.comp contDiff_snd)))).mul (c.contDiff.comp contDiff_snd)
  · refine HasCompactSupport.intro (isCompact_Icc.prod
      (isCompact_closedBall (0 : SpaceTime) c.rOut) : IsCompact (Icc (0 : ℝ) 1 ×ˢ _)) fun q hq => ?_
    by_cases hs : q.1 ∈ Ioo (0 : ℝ) 1
    · have hp : q.2 ∉ Function.support c := fun hp => hq ⟨Ioo_subset_Icc_self hs,
        Metric.ball_subset_closedBall (c.support_eq ▸ hp)⟩
      simp [Function.notMem_support.1 hp]
    · simp [hφ0 _ hs]
  · rintro s p (h | h) <;> simp [h]
  · exact fun s hs p => by simp [hφ0 s hs]
  · intro s hs p hp hR
    have h1 : c p = 1 := c.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hR.trans (le_max_left R 1))
    have h2 := mul_pos (expNegInvGlue.pos_of_pos hs.1) (expNegInvGlue.pos_of_pos (sub_pos.2 hs.2))
    simp [h1, φ, h2.ne', hp.1.ne', (sub_pos.2 hp.2).ne']

/-- Close to the zero coefficients the weighted field, as a displacement of the parameters with
the points, has small derivative. -/
theorem eventually_norm_fderiv_displacement_le {n : ℕ} {w : ℝ × SpaceTime → ℝ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ∀ᶠ a : JetCoefficients SpaceTime n in 𝓝 0, ∀ q : ℝ × SpaceTime,
      ‖fderiv ℝ (fun r : ℝ × SpaceTime => ((0 : ℝ), w r • polyField a r.2)) q‖₊ ≤ 1 / 2 :=
  eventually_nnnorm_fderiv_le
    (X := fun (a : JetCoefficients SpaceTime n) (r : ℝ × SpaceTime) =>
      ((0 : ℝ), w r • polyField a r.2))
    (contDiff_const.prodMk ((hw.comp contDiff_snd).smul
      ((contDiff_polyField n).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))))
    (funext fun r => by simp [polyField]) (K := tsupport w) hc
    (fun a q hq => by simp [image_eq_zero_of_notMem_tsupport hq]) (by norm_num)

namespace LinkCobordism

variable {L₀ L₁ : Link} {S S' : LinkCobordism L₀ L₁}

/-- For some small coefficients no excluded system occurs along the displaced isotopy. -/
theorem exists_small_coefficients {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2)
    (hG : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (F q.1).symm q.2)
    {w : ℝ × SpaceTime → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) {ι : Type*}
    [Fintype ι] (θ : ι → SurfaceChart S.carrier)
    (hw0 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ p ∈ S.carrier, p.2 ∈ Ioo (0 : ℝ) 1 → w (s, F s p) ≠ 0) :
    ∃ a : JetCoefficients SpaceTime 2,
      (∀ q : ℝ × SpaceTime,
        ‖fderiv ℝ (fun r : ℝ × SpaceTime => ((0 : ℝ), w r • polyField a r.2)) q‖₊ ≤ 1 / 2) ∧
      ∀ {k : ℕ} (D : SurfaceDegeneration k), D.IsExcludedInPaths → ∀ s ∈ Ioo (0 : ℝ) 1,
        ¬ ∃ (i : Fin k → ι) (u : Fin k → ℝ × ℝ) (z : Fin D.numUnknowns → ℝ),
          (∀ l, u l ∈ (θ (i l)).dom) ∧ Injective (fun l => (θ (i l)).toFun (u l)) ∧
          ∀ r, D.eqs z r (fun l => surfaceJet fun y =>
            F s ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y)) +
              w (s, F s ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y))) •
                polyField a (F s ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y)))) = 0 := by
  let bad : ∀ {k : ℕ}, SurfaceDegeneration k → Set (JetCoefficients SpaceTime 2) := fun {k} D =>
    {a | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ (i : Fin k → ι) (u : Fin k → ℝ × ℝ)
      (z : Fin D.numUnknowns → ℝ), (∀ l, u l ∈ (θ (i l)).dom) ∧
      Injective (fun l => (θ (i l)).toFun (u l)) ∧
      ∀ r, D.eqs z r (fun l => surfaceJet fun y =>
        F s ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y)) +
          w (s, F s ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y))) •
            polyField a (F s ((θ (i l)).toFun (bendPlane (u l) (D.shape z l) y)))) = 0}
  have hsmall := SurfaceDegeneration.dimH_setOf_excluded_lt bad
    (d := (finrank ℝ (JetCoefficients SpaceTime 2) : ENNReal)) fun {k} D hD =>
      D.dimH_setOf_occursIn_lt hD.numUnknowns_lt.1 isOpen_Ioo θ
        (Φ := fun q : ℝ × SpaceTime => F q.1 q.2) hF (fun s _ => (F s).injective)
        (fun s _ p => LeftInverse.injective fun v => EndFixed.fderiv_symm_fderiv (e := F s)
          ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
          ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) p v)
        hw hw0 (by rw [finrank_self]; exact hD.numUnknowns_lt.2)
  obtain ⟨a, hbad, ha⟩ := (dense_compl_of_dimH_lt_finrank hsmall).exists_mem_open
    isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 (eventually_norm_fderiv_displacement_le hw hc)⟩
  exact ⟨a, interior_subset ha, fun {k} D hD s hs h => hbad ⟨k, D, hD, s, hs, h⟩⟩

/-- Nice surfaces that are isotopic relative to the ends are joined by an isotopy relative to the
ends through nice surfaces. -/
theorem exists_isotopy_forall_isNice (h : S.IsIsotopicRelBoundary S') (hS : S.IsNice)
    (hS' : S'.IsNice) :
    ∃ F : ℝ → SpaceTime ≃ SpaceTime,
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => F q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (F q.1).symm q.2) ∧
      F 0 = Equiv.refl SpaceTime ∧
      (∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1)) ∧
      (∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) ∧
      F 1 '' S.carrier = S'.carrier ∧
      (∀ p u v, S.IsPositiveFrame p u v →
        S'.IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ (he : ContDiff ℝ ∞ (F s)) (he' : ContDiff ℝ ∞ (F s).symm)
        (hends : ∀ x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1))
        (hslab : ∀ p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1),
        (S.map (F s) he he' hends hslab).IsNice := by
  obtain ⟨F, hF, hG, hF0, hends, hslab, himg, hpos⟩ := h
  obtain ⟨n, θ, hθ⟩ := S.exists_surfaceCharts
  obtain ⟨R, hR⟩ := ((isCompact_Icc.prod S.isCompact).image
    (hF.continuous : Continuous fun q : ℝ × SpaceTime => F q.1 q.2) :
    IsCompact ((fun q : ℝ × SpaceTime => F q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ S.carrier))
    ).isBounded.exists_norm_le
  obtain ⟨w, hw, hwc, hwends, hwout, hwne⟩ := exists_pathWeight R
  obtain ⟨a, hasmall, havoid⟩ := exists_small_coefficients (S := S) hF hG hw hwc θ
    fun s hs p hp hi => hwne s hs _ ((snd_mem_Ioo_iff (hends s) (hslab s) p).2 hi)
      (hR _ ⟨(s, p), ⟨Ioo_subset_Icc_self hs, hp⟩, rfl⟩)
  let X : ℝ × SpaceTime → ℝ × SpaceTime := fun r => (0, w r • polyField a r.2)
  have hP : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => polyField a q.2 := by
    have h := (contDiff_polyField (E := SpaceTime) 2).comp
      ((contDiff_const (c := a)).prodMk (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := SpaceTime) (n := ∞)))
    exact h
  have hX : ContDiff ℝ ∞ X := contDiff_const.prodMk (hw.smul hP)
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hmul⟩ := exists_displacement_isotopy (X := X) hX hasmall
  have hfst : ∀ τ r, (T τ r).1 = r.1 := fun τ r => by
    obtain ⟨c, hc⟩ := hmul τ
    simp [hc, X]
  have hfstU : ∀ τ r, (U τ r).1 = r.1 := fun τ r => by rw [← hfst τ (U τ r), hTU]
  let e : ℝ → ℝ → SpaceTime ≃ SpaceTime := fun τ s =>
    { toFun := fun q => (T τ (s, q)).2
      invFun := fun q => (U τ (s, q)).2
      left_inv := fun q => by
        show (U τ (s, (T τ (s, q)).2)).2 = q
        rw [show (s, (T τ (s, q)).2) = T τ (s, q) from Prod.ext (hfst τ (s, q)).symm rfl, hUT]
      right_inv := fun q => by
        show (T τ (s, (U τ (s, q)).2)).2 = q
        rw [show (s, (U τ (s, q)).2) = U τ (s, q) from Prod.ext (hfstU τ (s, q)).symm rfl, hTU] }
  have he1 : ∀ s q, e 1 s q = q + w (s, q) • polyField a q := fun s q => by
    show (T 1 (s, q)).2 = _
    simp [hT1, X]
  have hfix : ∀ s x, e 1 s (x, 0) = (x, 0) ∧ e 1 s (x, 1) = (x, 1) := fun s x => by
    simp [he1, hwends]
  have hkeep : ∀ s p, (e 1 s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by
    refine mem_slab_iff_of_ends_fixed (T := fun τ q => e τ s q) ?_ (fun τ => (e τ s).injective)
      (fun q => by show (T 0 (s, q)).2 = q; rw [hT0]) (fun τ x => ?_) 1 p
    · exact continuous_snd.comp (hT.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    · obtain ⟨c, hc⟩ := hmul τ
      exact ⟨by show (T τ (s, (x, 0))).2 = _; simp [hc, X, hwends],
        by show (T τ (s, (x, 1))).2 = _; simp [hc, X, hwends]⟩
  have hid : ∀ s ∉ Ioo (0 : ℝ) 1, e 1 s = Equiv.refl SpaceTime := fun s hs =>
    Equiv.ext fun q => by simp [he1, hwout s hs]
  refine ⟨fun s => (F s).trans (e 1 s), ?_, ?_, ?_, fun s x => ?_, fun s p =>
    (hkeep s _).trans (hslab s p), ?_, ?_, fun s hs he he' hends' hslab' => ?_⟩
  · show ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (T 1 (q.1, F q.1 q.2)).2
    exact (hT.comp (contDiff_const.prodMk (contDiff_fst.prodMk hF))).snd
  · show ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (F q.1).symm (U 1 (q.1, q.2)).2
    exact hG.comp (contDiff_fst.prodMk (hU.comp (contDiff_const.prodMk contDiff_id)).snd)
  · show (F 0).trans (e 1 0) = _
    rw [hid 0 (by simp), hF0, Equiv.refl_trans]
  · simp [(hends s x).1, (hends s x).2, (hfix s x).1, (hfix s x).2]
  · show (F 1).trans (e 1 1) '' S.carrier = _
    rw [hid 1 (by simp), Equiv.trans_refl, himg]
  · have h1 : (F 1).trans (e 1 1) = F 1 := by rw [hid 1 (by simp), Equiv.trans_refl]
    simp only [h1]
    exact hpos
  by_cases hi : s ∈ Ioo (0 : ℝ) 1
  · have hint := snd_mem_Ioo_iff hends' hslab'
    have hd := he.differentiable (by simp)
    have hd' := he'.differentiable (by simp)
    refine isNice_of_forall_not_occursIn (ι := Fin n)
      (θ := fun i => (θ i).map _ he he' hint) (fun {k} D hD hocc => ?_) ?_
      (hS.generic_zero.map_end (Or.inl rfl) hd hd' hslab' (fun x => (hends' x).1) rfl)
      (hS.generic_one.map_end (Or.inr rfl) hd hd' hslab' (fun x => (hends' x).2) rfl)
    · obtain ⟨i, u, z, hu, hinj, hz⟩ := hocc
      refine havoid D hD s hi ⟨i, u, z, hu, fun l l' hll => hinj ?_, fun r => ?_⟩
      · exact congrArg ((F s).trans (e 1 s)) hll
      · simpa [SurfaceChart.map, he1] using hz r
    · rintro _ ⟨p, hp, rfl⟩ hpi
      obtain ⟨i, hi⟩ := hθ p hp ((hint p).1 hpi)
      exact ⟨i, by simpa [SurfaceChart.map] using hi⟩
  · rcases (show s = 0 ∨ s = 1 by
      simp only [mem_Ioo, not_and_or, not_lt] at hi
      exact hi.imp (fun h => le_antisymm h hs.1) (fun h => le_antisymm hs.2 h)) with rfl | rfl
    · refine hS.congr ?_
      show ((F 0).trans (e 1 0)) '' S.carrier = _
      rw [hid 0 (by simp), hF0]
      simp
    · refine hS'.congr ?_
      show ((F 1).trans (e 1 1)) '' S.carrier = _
      rw [hid 1 (by simp), Equiv.trans_refl, himg]

end LinkCobordism

end Canon
