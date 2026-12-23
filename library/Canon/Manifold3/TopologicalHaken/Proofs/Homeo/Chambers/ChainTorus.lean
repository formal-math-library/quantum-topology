/-
A surface filled by a chain of annuli is a torus.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusChain
import Mathlib.Topology.Order.IntermediateValue

/-!
# The torus of a chain of annuli

The strip `Circle × ℝ` goes onto a space filled by a chain of annuli, band by band, with the angle
following the real coordinate.  So a loop along which the angle does not turn is a power of the
core, and the core and the curve generate the group.

## Main results

* `LowDimensionalTopology.Chambers.AnnulusChain.exists_strip`: the map of the strip.
* `LowDimensionalTopology.Chambers.AnnulusChain.exists_core_generator`.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

open scoped unitInterval

/-- A sequence on the integers is determined by a start and invertible steps. -/
theorem exists_int_recursion {α : Type*} (a : α) (f : ℤ → α ≃ α) :
    ∃ ψ : ℤ → α, ψ 0 = a ∧ ∀ i, ψ (i + 1) = f i (ψ i) := by
  let p : ℕ → α := fun n => Nat.rec a (fun k x => f k x) n
  let q : ℕ → α := fun n => Nat.rec a (fun k x => (f (Int.negSucc k)).symm x) n
  refine ⟨fun i => match i with | .ofNat n => p n | .negSucc n => q (n + 1), rfl, fun i => ?_⟩
  rcases i with n | n
  · rfl
  · cases n with
    | zero => exact ((f (Int.negSucc 0)).apply_symm_apply a).symm
    | succ n => exact ((f (Int.negSucc (n + 1))).apply_symm_apply (q (n + 1))).symm

namespace AnnulusChain

variable {T : Type} [TopologicalSpace T] [T2Space T] {κ : Type*} {kind : κ → Bool}
  {j : κ → C(Circle × I, T)} (C : AnnulusChain kind j) (hj : ∀ k, Injective (j k))
include hj

/-- Along one annulus the curve has a height that runs from one side to the other. -/
theorem exists_height (i : ℤ) :
    ∃ h : C(ℝ, I), (∀ s ∈ Icc (i : ℝ) (i + 1), ∃ w, j (C.index i) (w, h s) = C.curve s) ∧
      h i = sideHeight (C.side i) ∧ h (i + 1 : ℤ) = sideHeight (!C.side i) := by
  have hle : (i : ℝ) ≤ i + 1 := by linarith
  have hemb := ((j (C.index i)).continuous.isClosedEmbedding (hj _)).isEmbedding
  choose p hp using fun s : Icc (i : ℝ) (i + 1) => C.curve_mem i s s.2.1 s.2.2
  have hpc : Continuous p :=
    hemb.continuous_iff.2 ((C.curve.continuous.comp continuous_subtype_val).congr
      fun s => (hp s).symm)
  refine ⟨⟨IccExtend hle fun s => (p s).2, (continuous_snd.comp hpc).Icc_extend'⟩,
    fun s hs => ⟨(p ⟨s, hs⟩).1, ?_⟩, ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, IccExtend_of_mem hle _ hs]
    exact hp ⟨s, hs⟩
  · obtain ⟨w, hw⟩ := C.curve_intCast i
    simp only [ContinuousMap.coe_mk, IccExtend_of_mem hle _ (left_mem_Icc.2 hle)]
    exact congrArg Prod.snd (hj _ ((hp ⟨_, left_mem_Icc.2 hle⟩).trans hw.symm))
  · have hr : ((i + 1 : ℤ) : ℝ) ∈ Icc (i : ℝ) (i + 1) := by
      push_cast
      exact right_mem_Icc.2 hle
    obtain ⟨w, hw⟩ : C.curve (i + 1 : ℤ) ∈
        range fun z => j (C.index i) (z, sideHeight !C.side i) := by
      rw [C.rim_eq]
      exact C.curve_intCast _
    simp only [ContinuousMap.coe_mk, IccExtend_of_mem hle _ hr]
    exact congrArg Prod.snd (hj _ ((hp ⟨_, hr⟩).trans hw.symm))

/-- A common rim is carried from one annulus to the next by a homeomorphism. -/
theorem exists_rimShift (i : ℤ) :
    ∃ r : Circle ≃ₜ Circle, ∀ w, j (C.index (i + 1)) (r w, sideHeight (C.side (i + 1))) =
      j (C.index i) (w, sideHeight !C.side i) := by
  have hemb : ∀ k (t : I), IsEmbedding fun z : Circle => j k (z, t) := fun k t =>
    (((j k).continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
      fun z z' h => congrArg Prod.fst (hj k h)).isEmbedding
  let A := (hemb (C.index i) (sideHeight !C.side i)).toHomeomorph
  let B := (hemb (C.index (i + 1)) (sideHeight (C.side (i + 1)))).toHomeomorph
  refine ⟨(A.trans (Homeomorph.setCongr (C.rim_eq i))).trans B.symm, fun w => ?_⟩
  exact congrArg Subtype.val (B.apply_symm_apply (Homeomorph.setCongr (C.rim_eq i) (A w)))

variable (hcover : ∀ y, ∃ k p, j k p = y)
include hcover

/-- **The strip over a chain**: each level goes injectively onto the points whose angle is that
of the level, the level nought onto the rim at the start. -/
theorem exists_strip :
    ∃ G : C(Circle × ℝ, T),
      (∀ z z' s, G (z, s) = G (z', s) → z = z') ∧
      (∀ x s, C.angle x = Circle.exp (Real.pi / C.len * s) → ∃ z, G (z, s) = x) ∧
      ∀ z, G (z, 0) = j (C.index 0) (z, sideHeight (C.side 0)) := by
  choose h hw h0 h1 using C.exists_height hj
  choose r hr using C.exists_rimShift hj
  obtain ⟨ψ, hψ0, hψ⟩ := exists_int_recursion (Homeomorph.refl Circle) fun i =>
    { toFun := fun φ => φ.trans (r i)
      invFun := fun φ => φ.trans (r i).symm
      left_inv := fun φ => Homeomorph.ext fun z => (r i).symm_apply_apply _
      right_inv := fun φ => Homeomorph.ext fun z => (r i).apply_symm_apply _ }
  let f : ℤ → Circle × ℝ → T := fun i p => j (C.index i) (ψ i p.1, h i p.2)
  let G : Circle × ℝ → T := fun p => f ⌊p.2⌋ p
  have hG : ∀ (i : ℤ) (p : Circle × ℝ), (i : ℝ) ≤ p.2 → p.2 ≤ i + 1 → G p = f i p := by
    intro i ⟨z, s⟩ (hs0 : (i : ℝ) ≤ s) (hs1 : s ≤ i + 1)
    rcases hs1.lt_or_eq with hs1 | hs1
    · simp only [G, Int.floor_eq_iff.2 ⟨hs0, hs1⟩]
    · obtain rfl : s = ((i + 1 : ℤ) : ℝ) := by rw [hs1]; push_cast; rfl
      simp only [G, f, Int.floor_intCast, h0, h1, hψ]
      exact hr i (ψ i z)
  have hGc : Continuous G := by
    have hlf : LocallyFinite fun i : ℤ => {p : Circle × ℝ | p.2 ∈ Icc (i : ℝ) (i + 1)} := by
      refine LocallyFinite.preimage_continuous ?_ continuous_snd
      exact fun s => ⟨Ioo (s - 1) (s + 1), Ioo_mem_nhds (by linarith) (by linarith),
        (Set.finite_Icc (⌊s⌋ - 2) (⌊s⌋ + 2)).subset fun i ⟨y, ⟨h1, h2⟩, h3, h4⟩ => by
          have h5 := Int.floor_le s
          have h6 := Int.lt_floor_add_one s
          have h7 : ((⌊s⌋ - 2 : ℤ) : ℝ) ≤ i := by push_cast; linarith
          have h8 : (i : ℝ) ≤ ((⌊s⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
          exact ⟨Int.cast_le.1 h7, Int.cast_le.1 h8⟩⟩
    refine hlf.continuous (eq_univ_of_forall fun p => mem_iUnion.2
      ⟨⌊p.2⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩)
      (fun i => isClosed_Icc.preimage continuous_snd) fun i => ?_
    exact ((j (C.index i)).continuous.comp (((ψ i).continuous.comp continuous_fst).prodMk
      ((h i).continuous.comp continuous_snd))).continuousOn.congr
        fun p hp => hG i p hp.1 hp.2
  refine ⟨⟨G, hGc⟩, fun z z' s he => ?_, fun x s hx => ?_, fun z => ?_⟩
  · exact (ψ ⌊s⌋).injective (congrArg Prod.fst (hj _ he))
  · obtain ⟨k, ⟨w, t⟩, rfl⟩ := hcover x
    obtain ⟨i', rfl⟩ := C.surjective k
    have hle : (i' : ℝ) ≤ i' + 1 := by linarith
    -- the height is reached by the curve
    obtain ⟨s', hs', ht⟩ : ∃ s' ∈ Icc (i' : ℝ) (i' + 1), h i' s' = t := by
      have hiv := intermediate_value_uIcc (a := (i' : ℝ)) (b := (i' + 1 : ℤ))
        (f := fun s => (h i' s : ℝ)) (by fun_prop)
      have hmem : (t : ℝ) ∈ uIcc (h i' i' : ℝ) (h i' (i' + 1 : ℤ)) := by
        rw [h0, h1, mem_uIcc]
        cases C.side i' <;> simp [sideHeight, t.2.1, t.2.2]
      obtain ⟨s', hs', ht⟩ := hiv hmem
      push_cast at hs'
      rw [uIcc_of_le hle] at hs'
      exact ⟨s', hs', Subtype.ext ht⟩
    obtain ⟨w', hw'⟩ := hw i' s' hs'
    have ha : C.angle (j (C.index i') (w, t)) = Circle.exp (Real.pi / C.len * s') := by
      rw [← C.angle_curve, ← hw', ht]
      exact C.angle_core _ _ _ _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hx.symm.trans ha)
    set P : ℤ := ((2 * C.len : ℕ) : ℤ) with hP
    have hs : s = s' + (m * P : ℤ) := by
      have : (C.len : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.len_pos.ne'
      rw [hP]
      push_cast
      field_simp at hm
      linear_combination hm
    set i := i' + m * P
    have hidx : C.index i = C.index i' := (C.index_eq_iff _ _).2 ⟨m, by simp [i, P, mul_comm]⟩
    have hsi : s ∈ Icc (i : ℝ) (i + 1) := by
      rw [hs]
      push_cast [i]
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hper : C.curve s = C.curve s' := by
      rw [hs]
      push_cast
      have := (show Periodic C.curve (P : ℝ) from fun u => by
        rw [hP, Int.cast_natCast]
        exact C.curve_add_period u).int_mul m s'
      exact this
    obtain ⟨w'', hw''⟩ := hw i s hsi
    rw [hper, ← hw', hidx] at hw''
    refine ⟨(ψ i).symm w, ?_⟩
    show G ((ψ i).symm w, s) = _
    rw [hG i ((ψ i).symm w, s) hsi.1 hsi.2]
    simp only [f, (ψ i).apply_symm_apply, hidx]
    rw [show h i s = h i' s' from congrArg Prod.snd (hj _ hw''), ht]
  · show G (z, 0) = _
    rw [hG 0 (z, 0) (by simp) (by simp)]
    simp only [f, hψ0, Homeomorph.refl_apply, id_eq]
    rw [← h0 0, Int.cast_zero]

/-- **A loop along which the angle does not turn is a power of the core**, the core being the
rim at the start, once round. -/
theorem exists_core_generator :
    ∃ (a : ℝ) (g : Path (C.curve 0) (C.curve 0)),
      (∀ u, g u = j (C.index 0) (Circle.exp (a + u * (2 * Real.pi)), sideHeight (C.side 0))) ∧
      C.degree (FundamentalGroup.fromPath (qmk g)) = 1 ∧
      ∀ x, C.degree x = 1 → x ∈ Subgroup.zpowers (FundamentalGroup.fromPath (qmk g)) := by
  obtain ⟨G, hinj, hsurj, hG0⟩ := C.exists_strip hj hcover
  obtain ⟨c₀, hc₀⟩ := C.curve_intCast 0
  rw [Int.cast_zero] at hc₀
  obtain ⟨a, rfl⟩ := Circle.exp_surjective c₀
  let ι : C(Circle, T) := G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))
  have hι : ι (Circle.exp a) = C.curve 0 := (hG0 _).trans hc₀
  let g : Path (C.curve 0) (C.curve 0) :=
    ((Circle.loop a 1).map ι.continuous).cast hι.symm hι.symm
  have hg : ∀ u, g u = j (C.index 0)
      (Circle.exp (a + u * (2 * Real.pi)), sideHeight (C.side 0)) := fun u => by
    show G (Circle.exp (a + ((1 : ℤ) : ℝ) * u * (2 * Real.pi)), 0) = _
    rw [hG0, Int.cast_one, one_mul]
  refine ⟨a, g, hg, C.degree_core (k := C.index 0) (t := sideHeight (C.side 0))
    fun u => ⟨_, (hg u).symm⟩, fun x hx => ?_⟩
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x)
  -- the level along the loop
  have hlen : (C.len : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.len_pos.ne'
  let α : C(I, Circle) := C.angle.comp γ.toContinuousMap
  have hα0 : α 0 = Circle.exp 0 := by
    show C.angle (γ 0) = _
    rw [γ.source, C.angle_curve, mul_zero]
  let Λ := Circle.isCoveringMap_exp.liftPath α 0 hα0
  have hΛ : ∀ t, Circle.exp (Λ t) = C.angle (γ t) :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts α 0 hα0)
  have hΛ0 : Λ 0 = 0 := Circle.isCoveringMap_exp.liftPath_zero α 0 hα0
  have hΛ1 : Λ 1 = 0 := by
    have := (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map C.angle.continuous) Λ hΛ 0).1 hx
    simpa [hΛ0] using this
  let θ : C(I, ℝ) := ⟨fun t => C.len / Real.pi * Λ t, by fun_prop⟩
  have hθ : ∀ t, C.angle (γ t) = Circle.exp (Real.pi / C.len * θ t) := fun t => by
    rw [← hΛ]
    congr 1
    show Λ t = Real.pi / C.len * (C.len / Real.pi * Λ t)
    field_simp [Real.pi_ne_zero]
  -- the point at the level
  choose z hz using fun t => hsurj _ _ (hθ t)
  have hzc : Continuous z := by
    have : CompactSpace (range θ) := isCompact_iff_compactSpace.1 (isCompact_range θ.continuous)
    let Φ : Circle × range θ → T × ℝ := fun p => (G (p.1, (p.2 : ℝ)), p.2)
    have hΦ : IsEmbedding Φ := by
      refine ((by fun_prop : Continuous Φ).isClosedEmbedding ?_).isEmbedding
      rintro ⟨w, u⟩ ⟨w', u'⟩ e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain rfl : u = u' := Subtype.ext e2
      exact Prod.ext (hinj _ _ _ e1) rfl
    have hd : Continuous fun t => ((z t, ⟨θ t, mem_range_self t⟩) : Circle × range θ) :=
      hΦ.continuous_iff.2 ((γ.continuous.prodMk θ.continuous).congr fun t =>
        Prod.ext (hz t).symm rfl)
    exact continuous_fst.comp hd
  have hends : ∀ t, γ t = C.curve 0 → Λ t = 0 → z t = Circle.exp a := fun t h1 h2 => by
    refine hinj _ _ 0 ?_
    have h3 := hz t
    rw [show θ t = 0 from show (C.len : ℝ) / Real.pi * Λ t = 0 by rw [h2, mul_zero], h1] at h3
    exact h3.trans hι.symm
  let ζ : Path (Circle.exp a) (Circle.exp a) :=
    ⟨⟨z, hzc⟩, hends 0 γ.source hΛ0, hends 1 γ.target hΛ1⟩
  have hhom : Path.Homotopic ((ζ.map ι.continuous).cast hι.symm hι.symm) γ := by
    refine ⟨⟨⟨⟨fun p => G (z p.2, (p.1 : ℝ) * θ p.2), by fun_prop⟩, fun t => ?_, fun t => ?_⟩,
      fun u t ht => ?_⟩⟩
    · show G (z t, ((0 : I) : ℝ) * θ t) = G (z t, 0)
      simp
    · show G (z t, ((1 : I) : ℝ) * θ t) = γ t
      simpa using hz t
    · show G (z t, (u : ℝ) * θ t) = G (z t, 0)
      have hzero : θ t = 0 := by
        rcases ht with rfl | rfl
        · show (C.len : ℝ) / Real.pi * Λ 0 = 0
          rw [hΛ0, mul_zero]
        · show (C.len : ℝ) / Real.pi * Λ 1 = 0
          rw [hΛ1, mul_zero]
      rw [hzero, mul_zero]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, FundamentalGroup.fromPath (qmk ζ) =
      FundamentalGroup.fromPath (qmk (Circle.loop a 1)) ^ k := by
    refine ⟨(Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (qmk ζ))).toAdd,
      (Circle.fundamentalGroupEquiv _).injective ?_⟩
    rw [map_zpow, Circle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul, smul_eq_mul, mul_one,
      ofAdd_toAdd]
  refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
  have hmap : ∀ δ : Path (Circle.exp a) (Circle.exp a),
      FundamentalGroup.mapOfEq ι hι (FundamentalGroup.fromPath (qmk δ)) =
        FundamentalGroup.fromPath (qmk ((δ.map ι.continuous).cast hι.symm hι.symm)) := fun δ => by
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  rw [← hmap (Circle.loop a 1), ← map_zpow, ← hk, hmap]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hhom)

end AnnulusChain

end LowDimensionalTopology.Chambers

end
