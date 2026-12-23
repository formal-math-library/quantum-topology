import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreCollarFields
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldContinuous
import Canon.Other.Proofs.Manifold.Triangulation.Smooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Edges on graphs in tubes

A subcomplex of a smooth triangulation which is made of the graphs of Lipschitz sections of
disjoint tubes has no triangle. The time in a tube is strictly monotone along each of its edges,
with a derivative that has no zero inside, and the section has a strict derivative there.

## Main results

* `Canon.ShiftedTube.exists_edge_time`
* `Canon.ShiftedTube.offWeight_tube_eq_zero_iff`
* `Canon.ShiftedTube.card_le_two_of_subset`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A point between two vertices is in the segment they span. -/
theorem lineMap_single_mem_closedSimplex {V : Type*} [Fintype V] [DecidableEq V] {a b : V} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (Pi.single a 1 : V → ℝ) (Pi.single b 1) x ∈ closedSimplex {a, b} := by
  rw [AffineMap.lineMap_apply_module]
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 hx.2) (by by_cases h : v = a <;> simp [h]))
      (mul_nonneg hx.1 (by by_cases h : v = b <;> simp [h]))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hv.1, hv.2]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] {ι : Type*} [Finite ι]

namespace ShiftedTube

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
theorem continuous_tube (S : ShiftedTube M) : Continuous S.tube :=
  continuous_iff_continuousAt.2 fun p => (S.tube_localDiffeomorph p).contMDiffAt.continuousAt

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- The curve in the tube runs round with period one. -/
theorem periodic_tube_curve (S : ShiftedTube M) :
    Periodic (fun t => S.tube (t, S.curve t)) 1 := fun t => by
  simp only [← S.family_zero, S.family_periodic, S.tube_periodic]

variable {T : SmoothTriangulation 3 M} {C : Finset (Fin T.numVertices)} {S : ι → ShiftedTube M}

/-- Along an edge of a subcomplex made of graphs in disjoint tubes the time in the tube is strictly
monotone and less than a turn, and inside it has a derivative without zero, at times at which the
section has a strict derivative. -/
theorem exists_edge_time
    (hdisj : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q → i = j)
    (hC : T.simplex C = ⋃ i, range fun t => (S i).tube (t, (S i).curve t))
    {a b : Fin T.numVertices} (hab : a ≠ b) (he : {a, b} ∈ T.complex.faces)
    (haC : a ∈ C) (hbC : b ∈ C) :
    ∃ (i : ι) (τ : ℝ → ℝ), Continuous τ ∧ InjOn τ (Icc 0 1) ∧ |τ 1 - τ 0| < 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (S i).tube (τ x, (S i).curve (τ x)) =
        T.extend (AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x)) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∃ (d : ℝ) (σ : ℂ), 0 < d * (τ 1 - τ 0) ∧
        HasStrictDerivAt (S i).curve σ (τ x) ∧
        (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex {a, b})
            (AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x)
            (Pi.single b 1 - Pi.single a 1 : Fin T.numVertices → ℝ) : (EuclideanSpace ℝ (Fin 3))) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube (τ x, (S i).curve (τ x)) (d, d • σ) := by
  classical
  set line : ℝ → Fin T.numVertices → ℝ :=
    fun x => AffineMap.lineMap (Pi.single a 1 : Fin T.numVertices → ℝ) (Pi.single b 1) x with hline
  set t : Finset (Fin T.numVertices) := {a, b} with ht
  have hlt : MapsTo line (Icc 0 1) (closedSimplex t) := fun x hx =>
    lineMap_single_mem_closedSimplex hx
  have hreal : ∀ x ∈ Icc (0 : ℝ) 1, line x ∈ geometricRealization T.complex := fun x hx =>
    mem_iUnion₂.2 ⟨t, he, hlt hx⟩
  set γ : ℝ → M := T.extend ∘ line with hγ
  have hlinec : ContDiff ℝ 1 line := by
    simp only [hline, AffineMap.lineMap_apply_module]
    fun_prop
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (T.contMDiffOn t he).continuousOn.comp hlinec.continuous.continuousOn hlt
  have hγi : InjOn γ (Icc 0 1) := fun x hx y hy h => by
    have h' : (⟨line x, hreal x hx⟩ : geometricRealization T.complex) = ⟨line y, hreal y hy⟩ :=
      T.homeo.injective (by simpa only [← T.extend_apply] using! h)
    exact AffineMap.lineMap_injective ℝ (fun h => hab
      (by simpa [Pi.single_apply] using congrFun h a)) (congrArg Subtype.val h')
  let G : ι → ℝ → M := fun i t => (S i).tube (t, (S i).curve t)
  have hG : ∀ i, Continuous (G i) := fun i =>
    (S i).continuous_tube.comp (continuous_id.prodMk (S i).exists_lipschitz.choose_spec.continuous)
  have hcurve : ∀ i t, ‖((t, (S i).curve t) : ℝ × ℂ).2‖ < 1 := fun i t =>
    ((S i).norm_curve_le t).trans_lt (by norm_num)
  have hγC : ∀ x ∈ Icc (0 : ℝ) 1, ∃ i, γ x ∈ range (G i) := fun x hx => by
    have hxC : γ x ∈ T.simplex C := ⟨⟨line x, hreal x hx⟩,
      closedSimplex_mono (by simp [ht, Finset.insert_subset_iff, haC, hbC]) (hlt hx),
      (T.extend_apply _).symm⟩
    rw [hC] at hxC
    exact mem_iUnion.1 hxC
  have hclosed : ∀ i, IsClosed (range (G i)) := fun i => by
    rw [← (S i).periodic_tube_curve.image_Icc one_pos 0]
    exact (isCompact_Icc.image (hG i)).isClosed
  -- the whole edge runs in one tube
  obtain ⟨i, hi⟩ := hγC 0 (left_mem_Icc.2 zero_le_one)
  have hall : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ range (G i) := by
    by_contra! hout
    obtain ⟨x, hx, hout⟩ := hout
    have hcover : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' range (G i) ∪ γ ⁻¹' ⋃ j : {j // j ≠ i}, range (G j) :=
      fun y hy => by
        obtain ⟨j, hj⟩ := hγC y hy
        by_cases h : j = i
        exacts [Or.inl (h ▸ hj), Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)]
    obtain ⟨_, -, ⟨s, hs⟩, hy⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc.image γ hγc)
      (range (G i)) (⋃ j : {j // j ≠ i}, range (G j)) (hclosed i)
      (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j) (image_subset_iff.2 hcover)
      ⟨_, mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), hi⟩
      ⟨_, mem_image_of_mem γ hx, (hcover hx).resolve_left hout⟩
    obtain ⟨⟨j, hj⟩, s', hs'⟩ := mem_iUnion.1 hy
    exact hj (hdisj j i _ _ (hcurve j s') (hcurve i s) (hs'.trans hs.symm))
  -- the time is a lift
  have hper := (S i).periodic_tube_curve
  have hlift : Continuous hper.lift := continuous_quot_lift _ (hG i)
  have hlifti : Injective hper.lift := by
    rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨-, k, hk⟩ := (S i).tube_eq_imp _ _ (hcurve i x) (hcurve i y) h
    exact Quotient.sound (QuotientAddGroup.leftRel_apply.2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp at hk ⊢; linarith⟩))
  have hemb := hlift.isClosedEmbedding hlifti
  have hmem : ∀ x : unitInterval, γ x ∈ range hper.lift := fun x => by
    obtain ⟨s, hs⟩ := hall x x.2
    exact ⟨(s : AddCircle (1 : ℝ)), hs⟩
  let γ' : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun x => hemb.isEmbedding.toHomeomorph.symm ⟨γ x, hmem x⟩,
      hemb.isEmbedding.toHomeomorph.symm.continuous.comp
        ((hγc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _)⟩
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (γ' 0)
  let τ₀ := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath γ' s₀ hs₀.symm
  set τ : ℝ → ℝ := IccExtend zero_le_one τ₀ with hτ
  have hτc : Continuous τ := τ₀.continuous.Icc_extend'
  have hval : ∀ x ∈ Icc (0 : ℝ) 1, G i (τ x) = γ x := fun x hx => by
    have h := congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts γ' s₀ hs₀.symm) ⟨x, hx⟩
    simp only [hτ, IccExtend_of_mem _ _ hx]
    show hper.lift ((τ₀ ⟨x, hx⟩ : ℝ) : AddCircle (1 : ℝ)) = γ x
    rw [show ((τ₀ ⟨x, hx⟩ : ℝ) : AddCircle (1 : ℝ)) = γ' ⟨x, hx⟩ from h]
    exact congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hτi : InjOn τ (Icc 0 1) := fun x hx y hy h =>
    hγi hx hy ((hval x hx).symm.trans (h ▸ hval y hy))
  have hlen : |τ 1 - τ 0| < 1 := by
    by_contra! h
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, k ≠ 0 ∧ τ 0 + k ∈ uIcc (τ 0) (τ 1) := by
      rcases le_abs.1 h with h | h
      · exact ⟨1, one_ne_zero, mem_uIcc.2 (Or.inl ⟨by simp, by simp; linarith⟩)⟩
      · exact ⟨-1, by simp, mem_uIcc.2 (Or.inr ⟨by simp; linarith, by simp⟩)⟩
    obtain ⟨x, hx, hxk⟩ := intermediate_value_uIcc hτc.continuousOn hk'
    rw [uIcc_of_le zero_le_one] at hx
    have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
    have hx0 : x = 0 := hγi hx h0 (by
      rw [← hval x hx, ← hval 0 h0, hxk]
      simpa using (hper.int_mul k) (τ 0))
    rw [hx0] at hxk
    exact hk (Int.cast_eq_zero.1 (by linarith : (k : ℝ) = 0))
  refine ⟨i, τ, hτc, hτi, hlen, hval, fun x hx => ?_⟩
  -- inside the edge the time is continuously differentiable
  have hx' := Ioo_subset_Icc_self hx
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  let p : ℝ → ℝ × ℂ := fun y => (τ y, (S i).curve (τ y))
  have hpc : Continuous p := hτc.prodMk ((S i).exists_lipschitz.choose_spec.continuous.comp hτc)
  obtain ⟨Φ, hΦ₀, hΦ⟩ := (S i).tube_localDiffeomorph (p x)
  have hext : MDifferentiableWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex t)
      (line x) := (T.contMDiffOn t he _ (hlt hx')).mdifferentiableWithinAt one_ne_zero
  have hγC1 : ContMDiffAt 𝓘(ℝ) (𝓡 3) 1 γ x :=
    ((T.contMDiffOn t he _ (hlt hx')).comp x (hlinec.contMDiff x).contMDiffWithinAt hlt).contMDiffAt
      hnhds
  have heq : p =ᶠ[𝓝 x] Φ.symm ∘ γ := by
    filter_upwards [hpc.continuousAt.eventually (Φ.open_source.mem_nhds hΦ₀), hnhds] with y hy hyI
    exact ((congrArg Φ.symm ((hΦ hy).symm.trans (hval y hyI))).symm.trans (Φ.left_inv hy)).symm
  have htgt : γ x ∈ Φ.target := by
    rw [← hval x hx', show G i (τ x) = Φ (p x) from hΦ hΦ₀]
    exact Φ.map_source hΦ₀
  have hΦs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) 1 Φ.symm (γ x) :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt)).of_le (by simp)
  have hpC1 : ContDiffAt ℝ 1 p x :=
    (contMDiffAt_iff_contDiffAt.1 (hΦs.comp x hγC1)).congr_of_eventuallyEq heq
  set v : ℝ × ℂ := deriv p x
  have hp : HasStrictDerivAt p v x := hpC1.hasStrictDerivAt one_ne_zero
  have hp1 : HasStrictDerivAt τ v.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasStrictFDerivAt.comp_hasStrictDerivAt x hp
  have hp2 : HasStrictDerivAt (fun y => (S i).curve (τ y)) v.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasStrictFDerivAt.comp_hasStrictDerivAt x hp
  -- the differential of the edge
  have hγd : (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex t)
      (line x) (Pi.single b 1 - Pi.single a 1) : (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube (p x) v := by
    have hl : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, Fin T.numVertices → ℝ) line (Icc 0 1) x
        (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single b (1 : ℝ) - Pi.single a 1)) :=
      (AffineMap.hasDerivAt_lineMap (a := (Pi.single a 1 : Fin T.numVertices → ℝ))
        (b := Pi.single b 1)
        ).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have h1 := (hext.hasMFDerivWithinAt.comp x hl hlt).hasMFDerivAt hnhds
    have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) γ x
        ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube (p x)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ v)) := by
      refine ((((S i).tube_localDiffeomorph (p x)).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp x hp.hasDerivAt.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
          ?_
      filter_upwards [hnhds] with y hy
      exact (hval y hy).symm
    have := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
    exact ((congrArg _ (one_smul ℝ _).symm).trans this).trans (congrArg _ (one_smul ℝ v))
  have hv1 : v.1 ≠ 0 := fun h0 => by
    obtain ⟨K, hK⟩ := (S i).exists_lipschitz
    have hv2 : HasDerivAt (fun y => (S i).curve (τ y)) 0 x := by
      have ho := hasDerivAt_iff_isLittleO.1 hp1.hasDerivAt
      simp only [h0, smul_zero, sub_zero] at ho
      refine hasDerivAt_iff_isLittleO.2 ?_
      simp only [smul_zero, sub_zero]
      refine (Asymptotics.IsBigO.of_bound (K : ℝ) (Eventually.of_forall fun y =>
        ?_)).trans_isLittleO
        ho
      simpa [dist_eq_norm] using hK.dist_le_mul (τ y) (τ x)
    have hv : v = 0 := Prod.ext h0 (hp2.hasDerivAt.unique hv2)
    rw [hv] at hγd
    replace hγd := hγd.trans (map_zero _)
    let w : Fin T.numVertices → ℝ := Pi.single b 1 - Pi.single a 1
    have := T.injective_mfderivWithin t he _ (hlt hx') w (by simp [w]) (fun c hc => by
      simp only [ht, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [w, hc.1, hc.2]) hγd
    simpa [w, Pi.single_apply, hab] using congrFun this a
  refine ⟨v.1, (v.1)⁻¹ • v.2, ?_, ?_, hγd.trans ?_⟩
  · have hmon := hτc.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hτi
    have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
    have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
    have hd := hp1.hasDerivAt.deriv
    rw [← derivWithin_of_mem_nhds hnhds] at hd
    rcases hmon with hm | hm
    · exact mul_pos (lt_of_le_of_ne (hd ▸ hm.monotoneOn.derivWithin_nonneg) hv1.symm)
        (sub_pos.2 (hm h0 h1 one_pos))
    · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (hd ▸ hm.antitoneOn.derivWithin_nonpos) hv1)
        (sub_neg.2 (hm h0 h1 one_pos))
  · have hinv := hp1.to_localInverse hv1
    have hright := hp1.eventually_right_inverse hv1
    have hleft := (hp1.eventually_left_inverse hv1).self_of_nhds
    have hcomp := HasStrictDerivAt.scomp (τ x) (hleft.symm ▸ hp2) hinv
    exact hcomp.congr_of_eventuallyEq (hright.mono fun y hy => congrArg (S i).curve hy)
  · congr 1
    exact Prod.ext rfl (by simp [hv1])

omit [T2Space M] [Nonempty M] [Finite ι] in
/-- If graphs in disjoint tubes make up the zero set of a weight, then in each tube that set is the
graph. -/
theorem offWeight_tube_eq_zero_iff {D : Finset (Fin T.numVertices)}
    (hdisj : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q → i = j)
    (hO : ∀ q, T.offWeight D q = 0 ↔ ∃ i t, (S i).tube (t, (S i).curve t) = q) (i : ι) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < 1) : T.offWeight D ((S i).tube p) = 0 ↔ p.2 = (S i).curve p.1 := by
  refine (hO _).trans ⟨?_, fun h => ⟨i, p.1, by rw [← h]⟩⟩
  rintro ⟨j, t, e⟩
  have ht : ‖((t, (S j).curve t) : ℝ × ℂ).2‖ < 1 := ((S j).norm_curve_le t).trans_lt (by norm_num)
  obtain rfl := hdisj _ _ _ _ ht hp e
  obtain ⟨h, k, hk⟩ := (S j).tube_eq_imp _ _ ht hp e
  have hper : Periodic (S j).curve 1 := fun s => by
    simp only [← (S j).family_zero, (S j).family_periodic]
  rw [h, hk]
  simpa using (hper.int_mul k t).symm

omit [T2Space M] [Finite ι] in
/-- A face spanned in graphs in disjoint tubes is an edge or a vertex. -/
theorem card_le_two_of_subset
    (hdisj : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q → i = j)
    (hO : ∀ q, T.offWeight Cᶜ q = 0 ↔ ∃ i t, (S i).tube (t, (S i).curve t) = q)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) (hsC : s ⊆ C) : s.card ≤ 2 := by
  classical
  by_contra! hcard
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  set y₀ := simplexBarycentre s
  have hy₀ : y₀ ∈ closedSimplex s :=
    ⟨⟨fun v => by simp only [y₀, simplexBarycentre]; split_ifs <;> positivity,
      by simp [y₀, simplexBarycentre, Finset.sum_ite_mem, hne.card_pos.ne']⟩,
      fun v hv => by simp [y₀, simplexBarycentre, hv]⟩
  have hzero : ∀ y ∈ closedSimplex s, T.offWeight Cᶜ (T.extend y) = 0 := fun y hy => by
    have hy' : y ∈ geometricRealization T.complex := mem_iUnion₂.2 ⟨s, hs, hy⟩
    rw [show y = ((⟨y, hy'⟩ : geometricRealization T.complex) : Fin T.numVertices → ℝ) from rfl,
      T.extend_apply]
    simp only [SmoothTriangulation.offWeight, Homeomorph.symm_apply_apply]
    exact Finset.sum_eq_zero fun v hv => hy.2 v fun hvs => Finset.mem_compl.1 hv (hsC hvs)
  obtain ⟨i, t₀, hq₀⟩ := (hO _).1 (hzero y₀ hy₀)
  obtain ⟨V, P, hV, hqV, hP, hPinj, -, hgraph, -⟩ :=
    (S i).exists_tube_inverse (fun p hp => offWeight_tube_eq_zero_iff hdisj hO i hp) t₀
  rw [hq₀] at hqV hPinj
  obtain ⟨K, hK⟩ := (S i).exists_lipschitz
  -- the differential in the coordinates
  set d := mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex s) y₀
  set dP := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P (T.extend y₀)
  let L : (Fin T.numVertices → ℝ) →L[ℝ] ℝ × ℂ := dP.comp d
  have hL : ∀ w : Fin T.numVertices → ℝ, ∑ v, w v = 0 → (∀ v ∉ s, w v = 0) →
      ‖(L w).2‖ ≤ K * |(L w).1| ∧ (L w = 0 → w = 0) := fun w hw0 hws => by
    refine ⟨?_, fun h => T.injective_mfderivWithin s hs _ hy₀ w hw0 hws
      (hPinj (h.trans (map_zero _).symm))⟩
    let g : ℝ → ℝ × ℂ := fun r => P (T.extend (y₀ + r • w))
    have hl : ∀ᶠ r in 𝓝 (0 : ℝ), y₀ + r • w ∈ closedSimplex s := by
      have hc : ∀ v, ∀ᶠ r in 𝓝 (0 : ℝ), 0 ≤ y₀ v + r * w v := fun v => by
        by_cases hv : v ∈ s
        · have hpos : 0 < y₀ v := by simp [y₀, simplexBarycentre, hv, hne.card_pos]
          filter_upwards [((by fun_prop : Continuous fun r : ℝ => y₀ v + r * w v).tendsto'
            0 (y₀ v) (by simp)).eventually (lt_mem_nhds hpos)] with r hr using le_of_lt hr
        · exact Eventually.of_forall fun r => by simp [hws v hv, hy₀.2 v hv]
      filter_upwards [eventually_all.2 hc] with r hr
      exact ⟨⟨hr, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hy₀.1.2, hw0]⟩,
        fun v hv => by simp [hws v hv, hy₀.2 v hv]⟩
    have hline : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, Fin T.numVertices → ℝ) (fun r : ℝ => y₀ + r • w)
        {r | y₀ + r • w ∈ closedSimplex s} 0 (ContinuousLinearMap.toSpanSingleton ℝ w) := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀
      simp only [one_smul, id_eq] at h
      exact h.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hy0 : y₀ + (0 : ℝ) • w = y₀ := by simp
    have hext : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 3) T.extend (closedSimplex s)
        (y₀ + (0 : ℝ) • w) d := by
      rw [hy0]
      exact ((T.contMDiffOn s hs).mdifferentiableOn one_ne_zero y₀ hy₀).hasMFDerivWithinAt
    have hPd := ((hP.contMDiffAt (hV.mem_nhds hqV)).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have hcomp : HasMFDerivWithinAt 𝓘(ℝ) (𝓡 3) (fun r : ℝ => T.extend (y₀ + r • w))
        {r | y₀ + r • w ∈ closedSimplex s} 0
        (d.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) :=
      HasMFDerivWithinAt.comp (g := T.extend) (0 : ℝ) hext hline fun r hr => hr
    have hg : HasDerivAt g (L w) 0 := by
      have h := (HasMFDerivAt.comp (g := P) (g' := dP) (0 : ℝ) (by rw [hy0]; exact hPd)
        (hcomp.hasMFDerivAt hl))
      have h' : HasFDerivAt g (L.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1 h
      simpa using h'.hasDerivAt
    have h1 : HasDerivAt (fun r => (g r).1) (L w).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hg
    have h2 : HasDerivAt (fun r => (g r).2) (L w).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hg
    have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), T.extend (y₀ + r • w) ∈ V :=
      (hcomp.hasMFDerivAt hl).continuousAt.eventually (by simpa using hV.mem_nhds hqV)
    have hbound : ∀ᶠ r in 𝓝 (0 : ℝ), ‖(g r).2 - (g 0).2‖ ≤ K * ‖(g r).1 - (g 0).1‖ := by
      filter_upwards [hl, hmem] with r hr hrV
      rw [hgraph _ hrV (hzero _ hr), hgraph _ (by simpa using hqV) (by simpa using hzero _ hy₀)]
      exact hK.norm_sub_le _ _
    have hs1 := (hasDerivAt_iff_tendsto_slope.1 h1).norm.const_mul (K : ℝ)
    refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h2).norm
      (by simpa [Real.norm_eq_abs] using hs1) ?_
    filter_upwards [hbound.filter_mono nhdsWithin_le_nhds] with r hr
    simp only [slope_def_module, norm_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs] at hr ⊢
    nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg (r - 0)⁻¹)]
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hcard
  let w₁ : Fin T.numVertices → ℝ := Pi.single a 1 - Pi.single c 1
  let w₂ : Fin T.numVertices → ℝ := Pi.single b 1 - Pi.single c 1
  set α := (L w₁).1
  set β := (L w₂).1
  have h0 : ∀ v ∉ s, w₁ v = 0 ∧ w₂ v = 0 := fun v hv => by
    simp [w₁, w₂, show v ≠ a from fun h => hv (h ▸ ha), show v ≠ b from fun h => hv (h ▸ hb),
      show v ≠ c from fun h => hv (h ▸ hc)]
  obtain ⟨hw, hinj⟩ := hL (β • w₁ - α • w₂)
    (by simp [w₁, w₂, Finset.sum_sub_distrib, ← Finset.mul_sum]) fun v hv => by
      simp [(h0 v hv).1, (h0 v hv).2]
  have hfst : (L (β • w₁ - α • w₂)).1 = 0 := by
    simp only [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    ring
  rw [hfst, abs_zero, mul_zero] at hw
  have hz := congrFun (hinj (Prod.ext hfst (norm_le_zero_iff.1 hw))) a
  have hβ : β = 0 := by simpa [w₁, w₂, hab, hac] using hz
  obtain ⟨hw₂, hinj₂⟩ := hL w₂ (by simp [w₂]) fun v hv => (h0 v hv).2
  rw [show (L w₂).1 = 0 from hβ, abs_zero, mul_zero] at hw₂
  simpa [w₂, hbc] using congrFun (hinj₂ (Prod.ext hβ (norm_le_zero_iff.1 hw₂))) b

end ShiftedTube

end Canon

end
