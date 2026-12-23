/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.Teichmuller.Penner.LambdaAnalytic
import Canon.Lemmas.Teichmuller.Penner.VectorContinuity
import Canon.Teichmuller.Decorated

/-!
# Lambda lengths are coordinates on decorated Teichmüller space

The lambda lengths of the edges of an ideal triangulation take every family of positive values at
exactly one decorated point: the vectors built from the numbers give the point, and a point is
determined by its vectors.  The lengths of all closed curves and of all horocycles are continuous
functions of the vectors, so the inverse is continuous.

## Main statements

* `Teichmuller.eq_of_signedLength_eq`: a point is determined by its lambda lengths.
* `Teichmuller.exists_signedLength_eq`: every family of lambda lengths occurs.
* `Teichmuller.exists_continuous_lengthFunction`, `Teichmuller.exists_continuous_horocycleLength`:
  lengths as functions of lambda lengths.
* `Teichmuller.exists_homeomorph_lambdaLength`: Penner's coordinates.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}
  {g k n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

/-- Horocycle vectors with the prescribed lambda lengths are pairwise independent. -/
theorem vecDet_pennerVec_ne_zero (T : FareySet.IdealTriangulation G p cusp ι) {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (B : Developing.BaseFace T) {a b : C} (hab : a ≠ b) :
    vecDet (pennerVec T lam B a) (pennerVec T lam B b) ≠ 0 := by
  have hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b →
      0 < vecDet3 (pennerVec T lam B a) (pennerVec T lam B c) (pennerVec T lam B b) :=
    fun a b c h hc => vecDet3_pennerVec_pos T hlam B h hc
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := T.exists_three
  obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
    by_cases hx : x ≠ a ∧ x ≠ b
    · exact ⟨x, hx⟩
    by_cases hy : y ≠ a ∧ y ≠ b
    · exact ⟨y, hy⟩
    refine ⟨z, ?_, ?_⟩ <;> grind
  rcases sbtw_or_sbtw hab hca.symm hcb.symm with h | h
  · exact (vecDet3_ne_zero (vecDet3_pos_of_sbtw hu h)).1
  · rw [vecDet_swap]
    have h3 := (vecDet3_ne_zero (vecDet3_pos_of_sbtw hu h)).2.2
    exact fun h0 => h3 (by linarith [vecDet_swap (pennerVec T lam B a) (pennerVec T lam B b)])

variable [Finite ι]

/-- **A decorated point is determined by its lambda lengths.** -/
theorem eq_of_signedLength_eq (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp ι) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) {x x' : DecoratedSpace j}
    (h : ∀ e, DecoratedSpace.signedLength x (T₀.edgeSet e) =
      DecoratedSpace.signedLength x' (T₀.edgeSet e)) : x = x' := by
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨Φ, u, hx, hu, hne⟩ := exists_isVectorModel_of_point hS T x
  obtain ⟨Φ', u', hx', hu', hne'⟩ := exists_isVectorModel_of_point hS T x'
  refine hx.eq_of_abs_vecDet_eq hS B hx' (fun a b c _ h => hu a b c h)
    (fun a b c _ h => hu' a b c h) fun a b hab => ?_
  obtain ⟨e, he⟩ := T.isEdge_iff_exists.1 hab
  have hab' : a ≠ b := fun h0 => by
    rw [T.label_eq_none_of_isDiag _ (Sym2.mk_isDiag_iff.2 h0)] at he
    simp at he
  have := h e
  rw [(hx.signedLength_edgeSet hS hne hπ hL he).2, (hx'.signedLength_edgeSet hS hne' hπ hL he).2,
    mul_left_cancel_iff_of_pos two_pos] at this
  exact Real.log_injOn_pos (abs_pos.2 (hne a b hab')) (abs_pos.2 (hne' a b hab')) this

/-- The horocycle vectors of given lambda lengths model a point with these lambda lengths. -/
theorem exists_isVectorModel_pennerVec (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp ι) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (B : Developing.BaseFace T) {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    ∃ (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j), IsVectorModel T j (pennerVec T lam B) Φ x ∧
      ∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = lam e := by
  have := T.isFareyAction
  have hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b := fun a b h => by
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i a b hi
  have hd : ∀ a b i, T.label s(a, b) = some i →
      |vecDet (pennerVec T lam B a) (pennerVec T lam B b)| = lam i :=
    fun a b i h => abs_vecDet_pennerVec T hlam B hin h
  obtain ⟨a₀, b₀, c₀, -, -, -⟩ := T.exists_three
  obtain ⟨v, y, z, hc, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three a₀
  obtain ⟨i₀, -⟩ := Option.isSome_iff_exists.1 hc.2.1
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i₁, h₁⟩ := Finite.exists_min lam
  obtain ⟨i₂, h₂⟩ := Finite.exists_max lam
  obtain ⟨Φ, x, hx⟩ := exists_isVectorModel hS T B
    (fun a b c h hc => vecDet3_pennerVec_pos T hlam B h hc)
    (fun a b i h a' b' h' => (hd a b i h).trans (hd a' b' i h').symm) (hlam i₁)
    (fun a b h => by
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
      rw [hd a b i hi]
      exact h₁ i)
    (fun a b h => by
      obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
      rw [hd a b i hi]
      exact h₂ i)
  refine ⟨Φ, x, hx, fun e => ?_⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq e
  induction s using Sym2.ind with
  | _ a b => ?_
  rw [(hx.signedLength_edgeSet hS (fun a b h => vecDet_pennerVec_ne_zero T hlam B h) hπ hL hs).2,
    mul_div_cancel_left₀ _ two_ne_zero, hd a b e hs, Real.exp_log (hlam e)]

/-- The model of given lambda lengths, at the point that has them. -/
theorem exists_isVectorModel_of_lambdaLength (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp ι) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (B : Developing.BaseFace T)
    {lam : ι → {r : ℝ // 0 < r}} {x : DecoratedSpace j}
    (hlam : ∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = lam e) :
    ∃ Φ : E ≃ₜ ℍ, IsVectorModel T j (pennerVec T (fun e => (lam e : ℝ)) B) Φ x := by
  obtain ⟨Φ, x', hx', hlam'⟩ := exists_isVectorModel_pennerVec hS T hπ hL B
    (lam := fun e => (lam e : ℝ)) (fun e => (lam e).2)
  obtain rfl : x' = x := eq_of_signedLength_eq hS T hπ hL fun e => by
    have h := (hlam' e).trans (hlam e).symm
    linarith [Real.exp_injective h]
  exact ⟨Φ, hx'⟩

/-- **The length of a closed curve is continuous in the lambda lengths.** -/
theorem exists_continuous_lengthFunction (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp ι) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (c : C(Circle, S)) :
    ∃ F : (ι → {r : ℝ // 0 < r}) → ℝ, Continuous F ∧ ∀ (lam : ι → {r : ℝ // 0 < r})
      (x : DecoratedSpace j),
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = lam e) →
        FiniteAreaSpace.lengthFunction c x.forget = F lam := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨l, a, hl, ha⟩ := T.isQuotientCoveringMap.exists_deck_of_closedCurve c
  obtain ⟨c₁, c₂, c₃, h12, -, -⟩ := T.exists_three
  have h12' : a • c₁ ≠ a • c₂ := fun h => h12 (MulAction.injective a h)
  let w : C → (ι → {r : ℝ // 0 < r}) → ℝ × ℝ :=
    fun d lam => pennerVec T (fun e => (lam e : ℝ)) B d
  have hw : ∀ d, Continuous (w d) := fun d => continuous_pennerVec T B d
  have hne : ∀ lam d d', d ≠ d' → vecDet (w d lam) (w d' lam) ≠ 0 :=
    fun lam d d' h => vecDet_pennerVec_ne_zero T (fun e => (lam e).2) B h
  have hdet : ∀ d d', Continuous fun lam => vecDet (w d lam) (w d' lam) := fun d d' => by
    have := hw d
    have := hw d'
    simp only [vecDet]
    fun_prop
  refine ⟨fun lam => 2 * Real.arcosh (max 1 (|vecDet (w (a • c₁) lam) (w c₂ lam) +
    vecDet (w c₁ lam) (w c₂ lam) / vecDet (w (a • c₁) lam) (w (a • c₂) lam) *
      vecDet (w c₁ lam) (w (a • c₂) lam)| / |vecDet (w c₁ lam) (w c₂ lam)| / 2)), ?_,
    fun lam x hlam => ?_⟩
  · refine continuous_const.mul (Real.continuousOn_arcosh.comp_continuous ?_
      fun lam => Set.mem_Ici.2 (le_max_left _ _))
    refine continuous_const.max ((Continuous.div ?_ (hdet _ _).abs fun lam =>
      abs_ne_zero.2 (hne lam _ _ h12)).div_const _)
    exact ((hdet _ _).add (((hdet _ _).div (hdet _ _) fun lam => hne lam _ _ h12').mul
      (hdet _ _))).abs
  · obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS T hπ hL B hlam
    obtain ⟨N, hN⟩ := hx.exists_matrix a
    rw [hx.lengthFunction_eq hl ha hN, abs_trace_eq N (hne lam _ _ h12) (hN c₁) (hN c₂)]

/-- **The lengths of the horocycles are continuous in the lambda lengths.** -/
theorem exists_continuous_horocycleLength (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp ι) (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (q : Puncture j) :
    ∃ F : (ι → {r : ℝ // 0 < r}) → ℝ, Continuous F ∧ ∀ (lam : ι → {r : ℝ // 0 < r})
      (x : DecoratedSpace j),
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = lam e) →
        (x.horocycleLength q : ℝ) = F lam := by
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  obtain ⟨pt, hpt, hrange, -⟩ := T.exists_punctureMap hS
  obtain ⟨c, hc⟩ : q.1 ∈ Set.range pt := by rw [hrange]; exact q.2
  obtain ⟨d, hcd⟩ : ∃ d, c ≠ d := by
    obtain ⟨x, y, -, hxy, -, -⟩ := T.exists_three
    rcases eq_or_ne c x with rfl | h
    · exact ⟨y, hxy⟩
    · exact ⟨x, h⟩
  obtain ⟨a, ha1, ha, -⟩ := exists_stabilizer_forwards hS T hcd
  let w : C → (ι → {r : ℝ // 0 < r}) → ℝ × ℝ :=
    fun d lam => pennerVec T (fun e => (lam e : ℝ)) B d
  have hdet : ∀ d d', Continuous fun lam => vecDet (w d lam) (w d' lam) := fun d d' => by
    have h1 : Continuous (w d) := continuous_pennerVec T B d
    have h2 : Continuous (w d') := continuous_pennerVec T B d'
    simp only [vecDet]
    fun_prop
  have hne : ∀ lam, vecDet (w c lam) (w d lam) ≠ 0 :=
    fun lam => vecDet_pennerVec_ne_zero T (fun e => (lam e).2) B hcd
  refine ⟨fun lam => |vecDet (w d lam) (w (a • d) lam)| / vecDet (w c lam) (w d lam) ^ 2,
    (hdet _ _).abs.div ((hdet _ _).pow 2) fun lam => pow_ne_zero 2 (hne lam),
    fun lam x hlam => ?_⟩
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS T hπ hL B hlam
  exact hx.horocycleLength_eq (hne lam) ha1 ha (hc ▸ hpt c)

omit [TopologicalSpace E] [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] [Finite ι] in
/-- **Penner's lambda-length coordinates.** -/
theorem exists_homeomorph_lambdaLength (hS : Surface.IsPuncturedSurface j g k) {F K : Type*}
    (lam : Surface.IdealTriangulation S F K) :
    Finite K ∧
      (∀ (x : DecoratedSpace j) (e : K), DecoratedSpace.HasSignedLength x (lam.edgeSet e)
          (DecoratedSpace.signedLength x (lam.edgeSet e)) ∧
        ∀ δ, DecoratedSpace.HasSignedLength x (lam.edgeSet e) δ →
          δ = DecoratedSpace.signedLength x (lam.edgeSet e)) ∧
      (∀ e, DecoratedSpace.IsRealAnalytic fun x : DecoratedSpace j =>
        Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e) / 2)) ∧
      ∃ Ψ : DecoratedSpace j ≃ₜ (K → {r : ℝ // 0 < r}),
        ∀ x e, (Ψ x e : ℝ) = Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e) / 2) := by
  have : Finite K := lam.finite_edges
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G', C', X, _, _, _, _, _, _, p', cusp', T, m, lam₀, π', -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts lam
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := T)
  have han : ∀ e, DecoratedSpace.IsRealAnalytic fun x : DecoratedSpace j =>
      Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e) / 2) := fun e =>
    hedge e ▸ isRealAnalytic_lambdaLength hS T hπ hL e
  refine ⟨inferInstance, fun x e => ?_, han, ?_⟩
  · obtain ⟨Φ, u, hx, -, hne⟩ := exists_isVectorModel_of_point hS T x
    obtain ⟨s, hs⟩ := T.exists_label_eq e
    induction s using Sym2.ind with
    | _ a b => ?_
    obtain ⟨h1, h2⟩ := hx.signedLength_edgeSet hS hne hπ hL hs
    rw [← hedge e, h2]
    exact ⟨h1, fun δ h => h.unique hS h1⟩
  let Λ : DecoratedSpace j → K → {r : ℝ // 0 < r} := fun x e =>
    ⟨Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e) / 2), Real.exp_pos _⟩
  have hval : ∀ x e, Real.exp (DecoratedSpace.signedLength x (lam₀.edgeSet e) / 2) = Λ x e :=
    fun x e => by rw [hedge e]
  have hbij : Function.Bijective Λ := by
    refine ⟨fun x y h => eq_of_signedLength_eq hS T hπ hL fun e => ?_, fun v => ?_⟩
    · have h' := (hval x e).trans ((congrArg (fun v => (v e : ℝ)) h).trans (hval y e).symm)
      linarith [Real.exp_injective h']
    · obtain ⟨Φ, x, -, hx⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
        (lam := fun e => (v e : ℝ)) (fun e => (v e).2)
      exact ⟨x, funext fun e => Subtype.ext ((hval x e).symm.trans (hx e))⟩
  let Ψ := Equiv.ofBijective Λ hbij
  have hinv : ∀ v e, Real.exp (DecoratedSpace.signedLength (Ψ.symm v) (lam₀.edgeSet e) / 2) =
      (v e : ℝ) := fun v e => by
    rw [hval]
    exact congrArg (fun v => (v e : ℝ)) (Ψ.apply_symm_apply v)
  refine ⟨⟨Ψ, continuous_pi fun e => (continuous_of_isRealAnalytic (han e)).subtype_mk _, ?_⟩,
    fun x e => rfl⟩
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ (continuous_pi fun q => ?_))
  · refine continuous_induced_rng.2 (continuous_pi fun c => ?_)
    obtain ⟨F, hF, hFv⟩ := exists_continuous_lengthFunction hS T hπ hL c
    exact hF.congr fun v => (hFv v _ (hinv v)).symm
  · obtain ⟨F, hF, hFv⟩ := exists_continuous_horocycleLength hS T hπ hL q
    exact (hF.congr fun v => (hFv v _ (hinv v)).symm).subtype_mk _

end Teichmuller
