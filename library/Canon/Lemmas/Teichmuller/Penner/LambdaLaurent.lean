/-
Lengths of arcs, horocycles and closed curves as Laurent polynomials in lambda lengths.
-/
import Canon.Lemmas.FareySet.CornerInduction
import Canon.Lemmas.Teichmuller.Penner.LambdaSmooth
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The Laurent phenomenon for lambda lengths

In the vector model of an ideal triangulation the determinant of any two horocycle vectors is a
Laurent polynomial in the lambda lengths: across a lifted edge the Plücker relation expresses the
new vector by the old ones with the inverse of one lambda length.  So the lambda lengths of all
arcs, the horocycle lengths and the absolute traces of all closed curves are Laurent polynomials
in the lambda lengths of the triangulation on the positive orthant.

## Main statements

* `Teichmuller.isLaurent_vecDet_pennerVec`: the determinants.
* `Teichmuller.DecoratedSpace.exists_isLaurent_horocycleLength`,
  `Teichmuller.DecoratedSpace.exists_isLaurent_exp_signedLength`,
  `Teichmuller.DecoratedSpace.exists_isLaurent_two_cosh_lengthFunction`: the three kinds of
  lengths.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation
open scoped MatrixGroups ContDiff

noncomputable section

namespace Teichmuller

variable {K : Type*} [Fintype K]

/-- A function that on the positive orthant is a polynomial divided by a monomial. -/
def IsLaurent (f : (K → ℝ) → ℝ) : Prop :=
  ∃ (m : K → ℕ) (P : MvPolynomial K ℝ), ∀ y : K → ℝ, (∀ e, 0 < y e) →
    f y * ∏ e, y e ^ m e = MvPolynomial.eval y P

namespace IsLaurent

variable {f f' : (K → ℝ) → ℝ}

/-- The monomial with given exponents has its value. -/
theorem eval_prod_X_pow (m : K → ℕ) (y : K → ℝ) :
    MvPolynomial.eval y (∏ e, MvPolynomial.X e ^ m e) = ∏ e, y e ^ m e := by
  simp

/-- Constants are Laurent polynomials. -/
theorem const (r : ℝ) : IsLaurent fun _ : K → ℝ => r :=
  ⟨0, MvPolynomial.C r, fun y _ => by simp⟩

/-- The coordinates are Laurent polynomials. -/
theorem coord (i : K) : IsLaurent fun y : K → ℝ => y i :=
  ⟨0, MvPolynomial.X i, fun y _ => by simp⟩

/-- The inverses of the coordinates are Laurent polynomials. -/
theorem inv_coord (i : K) : IsLaurent fun y : K → ℝ => (y i)⁻¹ := by
  classical
  refine ⟨Pi.single i 1, 1, fun y hy => ?_⟩
  simp [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
    (f := fun e => y e ^ (Pi.single i 1 : K → ℕ) e) (fun e _ he => by simp [he]), (hy i).ne']

/-- Only the values on the positive orthant matter. -/
theorem congr (hf : IsLaurent f) (h : ∀ y : K → ℝ, (∀ e, 0 < y e) → f y = f' y) : IsLaurent f' := by
  obtain ⟨m, P, hP⟩ := hf
  exact ⟨m, P, fun y hy => by rw [← h y hy, hP y hy]⟩

/-- Sums of Laurent polynomials are Laurent polynomials. -/
theorem add (hf : IsLaurent f) (hf' : IsLaurent f') : IsLaurent fun y => f y + f' y := by
  obtain ⟨m, P, hP⟩ := hf
  obtain ⟨m', P', hP'⟩ := hf'
  refine ⟨m + m', P * (∏ e, MvPolynomial.X e ^ m' e) + P' * (∏ e, MvPolynomial.X e ^ m e),
    fun y hy => ?_⟩
  simp only [map_add, map_mul, eval_prod_X_pow, ← hP y hy, ← hP' y hy, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib]
  ring

/-- Products of Laurent polynomials are Laurent polynomials. -/
theorem mul (hf : IsLaurent f) (hf' : IsLaurent f') : IsLaurent fun y => f y * f' y := by
  obtain ⟨m, P, hP⟩ := hf
  obtain ⟨m', P', hP'⟩ := hf'
  refine ⟨m + m', P * P', fun y hy => ?_⟩
  simp only [map_mul, ← hP y hy, ← hP' y hy, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- Differences of Laurent polynomials are Laurent polynomials. -/
theorem sub (hf : IsLaurent f) (hf' : IsLaurent f') : IsLaurent fun y => f y - f' y :=
  (hf.add ((const (-1)).mul hf')).congr fun y _ => by ring

/-- A Laurent polynomial is continuous on the orthant. -/
theorem continuousOn (hf : IsLaurent f) : ContinuousOn f {y | ∀ e, 0 < y e} := by
  obtain ⟨m, P, hP⟩ := hf
  have hne : ∀ y : K → ℝ, (∀ e, 0 < y e) → ∏ e, y e ^ m e ≠ 0 := fun y hy =>
    (Finset.prod_pos fun e _ => pow_pos (hy e) _).ne'
  refine ((MvPolynomial.continuous_eval P).continuousOn.div ?_ hne).congr fun y hy => ?_
  · exact (continuous_finsetProd _ fun e _ => (continuous_apply e).pow _).continuousOn
  · exact (eq_div_iff (hne y hy)).2 (hP y hy)

omit [Fintype K] in
/-- A continuous function on the orthant that does not vanish has one sign. -/
theorem exists_sign (hc : ContinuousOn f {y | ∀ e, 0 < y e})
    (hne : ∀ y : K → ℝ, (∀ e, 0 < y e) → f y ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y : K → ℝ, (∀ e, 0 < y e) → f y = σ * |f y| := by
  have hpre : IsPreconnected {y : K → ℝ | ∀ e, 0 < y e} :=
    (show Convex ℝ {y : K → ℝ | ∀ e, 0 < y e} by
      simpa [Set.pi] using convex_pi fun e (_ : e ∈ Set.univ) => convex_Ioi (0 : ℝ)).isPreconnected
  by_cases h : ∃ y : K → ℝ, (∀ e, 0 < y e) ∧ f y < 0
  · obtain ⟨a, ha, ha0⟩ := h
    refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
    rcases (hne y hy).lt_or_gt with h | h
    · rw [abs_of_neg h]
      ring
    · obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value ha hy hc ⟨ha0.le, h.le⟩
      exact absurd hz0 (hne z hz)
  · refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
    rw [abs_of_nonneg (not_lt.1 fun h' => h ⟨y, hy, h'⟩), one_mul]

/-- A nonvanishing Laurent polynomial has a Laurent polynomial as its absolute value. -/
theorem abs (hf : IsLaurent f) (hne : ∀ y : K → ℝ, (∀ e, 0 < y e) → f y ≠ 0) :
    IsLaurent fun y => |f y| := by
  obtain ⟨σ, hσ, h⟩ := exists_sign hf.continuousOn hne
  refine ((const σ).mul hf).congr fun y hy => ?_
  rw [h y hy, ← mul_assoc, abs_mul, abs_abs]
  rcases hσ with rfl | rfl <;> simp

/-- A continuous nonvanishing function with a Laurent polynomial as its absolute value is one. -/
theorem of_abs (hc : ContinuousOn f {y | ∀ e, 0 < y e})
    (hne : ∀ y : K → ℝ, (∀ e, 0 < y e) → f y ≠ 0) (hf : IsLaurent fun y => |f y|) :
    IsLaurent f := by
  obtain ⟨σ, -, h⟩ := exists_sign hc hne
  exact ((const σ).mul hf).congr fun y hy => (h y hy).symm

end IsLaurent

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar}
  {g k n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) K} {π : C × C × C → Fin n × Fin 3}

/-- The determinant along an edge and its inverse are Laurent polynomials. -/
theorem isLaurent_vecDet_pennerVec_edge (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) (B : Developing.BaseFace T) {a b : C}
    (hab : T.IsEdge s(a, b)) :
    IsLaurent (fun z => vecDet (pennerVec T z B a) (pennerVec T z B b)) ∧
      IsLaurent fun z => (vecDet (pennerVec T z B a) (pennerVec T z B b))⁻¹ := by
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 hab
  have habs : ∀ z : K → ℝ, (∀ e, 0 < z e) →
      |vecDet (pennerVec T z B a) (pennerVec T z B b)| = z i := fun z hz =>
    abs_vecDet_pennerVec T hz B (fun a b h => by
      obtain ⟨i', hi'⟩ := T.isEdge_iff_exists.1 h
      exact T.isInnerEdge_of_isOfType hS.isOfType i' a b hi') hi
  have hne : ∀ z : K → ℝ, (∀ e, 0 < z e) →
      vecDet (pennerVec T z B a) (pennerVec T z B b) ≠ 0 := fun z hz =>
    vecDet_pennerVec_ne_zero T hz B hab.ne
  have h1 := IsLaurent.of_abs (contDiffOn_vecDet_pennerVec T B a b).continuousOn hne
    ((IsLaurent.coord i).congr fun z hz => (habs z hz).symm)
  refine ⟨h1, (h1.mul ((IsLaurent.inv_coord i).mul (IsLaurent.inv_coord i))).congr fun z hz => ?_⟩
  refine eq_inv_of_mul_eq_one_left ?_
  have := (hz i).ne'
  rw [← habs z hz] at this ⊢
  field_simp
  rw [sq_abs]

/-- **The determinants of the horocycle vectors are Laurent polynomials.** -/
theorem isLaurent_vecDet_pennerVec (hS : Surface.IsPuncturedSurface j g k)
    (T : FareySet.IdealTriangulation G p cusp K) (B : Developing.BaseFace T) (a b : C) :
    IsLaurent fun z => vecDet (pennerVec T z B a) (pennerVec T z B b) := by
  obtain ⟨⟨c₁, c₂, c₃⟩, hB⟩ := id B
  have hedge := fun {u v : C} (h : T.IsEdge s(u, v)) =>
    isLaurent_vecDet_pennerVec_edge hS T B h
  let P : C → Prop := fun d =>
    IsLaurent (fun z => vecDet (pennerVec T z B c₁) (pennerVec T z B d)) ∧
      IsLaurent fun z => vecDet (pennerVec T z B c₂) (pennerVec T z B d)
  have hself : ∀ u : C, IsLaurent fun z => vecDet (pennerVec T z B u) (pennerVec T z B u) :=
    fun u => (IsLaurent.const 0).congr fun z _ => by simp [vecDet, mul_comm]
  have key : ∀ {v x y : C}, IsCorner T.label v x y → P v ∧ P x ∧ P y := by
    intro v x y h
    refine forall_isCorner T hB (P := fun v x y => P v ∧ P x ∧ P y) ?_ ?_ ?_ h
    · exact ⟨⟨hself _, (hedge (T.isEdge_comm.1 hB.2.1)).1⟩, ⟨(hedge hB.2.1).1, hself _⟩,
        (hedge (T.isEdge_comm.1 hB.2.2.2)).1, (hedge hB.2.2.1).1⟩
    · exact fun v x y _ hP => ⟨hP.2.1, hP.2.2, hP.1⟩
    · intro v x y z hc hc' ⟨hv, hx, _⟩
      have hvx := hedge (T.isEdge_comm.1 hc'.2.1)
      have hvz := hedge hc'.2.2.1
      have hxz := hedge (T.isEdge_comm.1 hc'.2.2.2)
      have hz : ∀ c : C, IsLaurent (fun w => vecDet (pennerVec T w B c) (pennerVec T w B v)) →
          IsLaurent (fun w => vecDet (pennerVec T w B c) (pennerVec T w B x)) →
          IsLaurent fun w => vecDet (pennerVec T w B c) (pennerVec T w B z) := fun c hcv hcx => by
        refine (((hcx.mul hvz.1).sub (hcv.mul hxz.1)).mul hvx.2).congr fun w hw => ?_
        rw [← div_eq_mul_inv,
          div_eq_iff (vecDet_pennerVec_ne_zero T hw B hc.ne_fst_snd)]
        simp only [vecDet]
        ring
      exact ⟨hx, hv, hz c₁ hv.1 hx.1, hz c₂ hv.2 hx.2⟩
  obtain ⟨xa, ya, ha⟩ := exists_isCorner T B a
  obtain ⟨xb, yb, hb⟩ := exists_isCorner T B b
  obtain ⟨ha1, ha2⟩ := (key ha).1
  obtain ⟨hb1, hb2⟩ := (key hb).1
  refine (((ha1.mul hb2).sub (hb1.mul ha2)).mul (hedge hB.2.1).2).congr fun w hw => ?_
  rw [← div_eq_mul_inv, div_eq_iff (vecDet_pennerVec_ne_zero T hw B hB.ne_fst_snd)]
  simp only [vecDet]
  ring

namespace DecoratedSpace

omit [TopologicalSpace X] [Group G] [CircularOrder C] [MulAction G C] [MulAction G X]
  [SimplyConnectedSpace X]

/-- **A horocycle length is a Laurent polynomial in the lambda lengths.** -/
theorem exists_isLaurent_horocycleLength (hS : Surface.IsPuncturedSurface j g k) {F : Type*}
    (T : Surface.IdealTriangulation S F K) (q : Puncture j) :
    ∃ t, IsLaurent t ∧ ∀ x : DecoratedSpace j, (x.horocycleLength q : ℝ) =
      t fun e => Real.exp (signedLength x (T.edgeSet e) / 2) := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', U, m, T₁, π', -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts T
  simp only [← hedge]
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := U)
  obtain ⟨pt, hpt, hrange, -⟩ := U.exists_punctureMap hS
  obtain ⟨c, hc⟩ : q.1 ∈ Set.range pt := by rw [hrange]; exact q.2
  obtain ⟨d, _, hcd⟩ := exists_isCorner U B c
  obtain ⟨a, ha1, ha, -⟩ := exists_stabilizer_forwards hS U hcd.ne_fst_snd
  have hdd : d ≠ a • d := fun h => ha1 (U.eq_one_of_smul_eq a c d hcd.ne_fst_snd
    (MulAction.mem_stabilizer_iff.1 (ha ▸ Subgroup.mem_zpowers a)) h.symm)
  have hinv := (isLaurent_vecDet_pennerVec_edge hS U B hcd.2.1).2
  refine ⟨fun z => |vecDet (pennerVec U z B d) (pennerVec U z B (a • d))| *
    ((vecDet (pennerVec U z B c) (pennerVec U z B d))⁻¹ *
      (vecDet (pennerVec U z B c) (pennerVec U z B d))⁻¹),
    ((isLaurent_vecDet_pennerVec hS U B _ _).abs fun z hz =>
      vecDet_pennerVec_ne_zero U hz B hdd).mul (hinv.mul hinv), fun x => ?_⟩
  obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS U hπ hL B
    (lam := fun e => ⟨Real.exp (signedLength x (T₁.edgeSet e) / 2), Real.exp_pos _⟩) fun e => rfl
  rw [hx.horocycleLength_eq (vecDet_pennerVec_ne_zero U (fun e => Real.exp_pos _) B
    hcd.ne_fst_snd) ha1 ha (hc ▸ hpt c), div_eq_mul_inv, sq, mul_inv]

/-- **A lambda length is a Laurent polynomial in those of a triangulation.** -/
theorem exists_isLaurent_exp_signedLength (hS : Surface.IsPuncturedSurface j g k) {F : Type*}
    (T : Surface.IdealTriangulation S F K) (A : Set S) :
    ∃ t, IsLaurent t ∧ ∀ x : DecoratedSpace j, Real.exp (signedLength x A / 2) =
      t fun e => Real.exp (signedLength x (T.edgeSet e) / 2) := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', U, m, T₁, π', -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts T
  simp only [← hedge]
  by_cases hA : ∃ (x : DecoratedSpace j) (δ : ℝ), HasSignedLength x A δ
  · obtain ⟨x₀, δ, hδ⟩ := hA
    obtain ⟨a, l, c₀, c₁, ha, rfl, hl, h0, h1, hne⟩ := exists_lift_between_cusps hS U hδ
    obtain ⟨B⟩ := Developing.nonempty_baseFace (T := U)
    refine ⟨fun z => |vecDet (pennerVec U z B c₁) (pennerVec U z B c₀)|,
      (isLaurent_vecDet_pennerVec hS U B _ _).abs fun z hz =>
        vecDet_pennerVec_ne_zero U hz B hne.symm, fun x => ?_⟩
    obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS U hπ hL B
      (lam := fun e => ⟨Real.exp (signedLength x (T₁.edgeSet e) / 2), Real.exp_pos _⟩)
      fun e => rfl
    have hd := vecDet_pennerVec_ne_zero U
      (lam := fun e => Real.exp (signedLength x (T₁.edgeSet e) / 2))
      (fun e => Real.exp_pos _) B hne.symm
    rw [(hx.hasSignedLength ha l hl h0 h1 hd).signedLength_eq hS,
      mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2 hd)]
  · refine ⟨fun _ => 1, IsLaurent.const 1, fun x => ?_⟩
    have he : {δ | HasSignedLength x A δ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun δ hδ => hA ⟨x, δ, hδ⟩
    rw [signedLength, he, Real.sSup_empty, zero_div, Real.exp_zero]

/-- **A closed curve gives a Laurent polynomial.** -/
theorem exists_isLaurent_two_cosh_lengthFunction (hS : Surface.IsPuncturedSurface j g k)
    {F : Type*} (T : Surface.IdealTriangulation S F K) (c : C(Circle, S)) :
    ∃ t, IsLaurent t ∧ ∀ x : DecoratedSpace j,
      2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) =
        t fun e => Real.exp (signedLength x (T.edgeSet e) / 2) := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', U, m, T₁, π', -, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts T
  simp only [← hedge]
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := U)
  obtain ⟨⟨c₁, c₂, c₃⟩, hB⟩ := id B
  obtain ⟨l, a, hl, ha⟩ := U.isQuotientCoveringMap.exists_deck_of_closedCurve c
  let w : C' → C' → (K → ℝ) → ℝ := fun d d' z => vecDet (pennerVec U z B d) (pennerVec U z B d')
  let num : (K → ℝ) → ℝ := fun z =>
    w (a • c₁) c₂ z + w c₁ c₂ z * (w (a • c₁) (a • c₂) z)⁻¹ * w c₁ (a • c₂) z
  have hne : ∀ {z : K → ℝ}, (∀ e, 0 < z e) → w c₁ c₂ z ≠ 0 := fun hz =>
    vecDet_pennerVec_ne_zero U hz B hB.ne_fst_snd
  have key : ∀ {z : K → ℝ}, (∀ e, 0 < z e) → ∀ {Φ : X' ≃ₜ ℍ} {x : DecoratedSpace j},
      IsVectorModel U j (pennerVec U z B) Φ x → |num z| * |(w c₁ c₂ z)⁻¹| ≥ 2 ∧
        2 * Real.cosh (FiniteAreaSpace.lengthFunction c x.forget / 2) =
          |num z| * |(w c₁ c₂ z)⁻¹| := fun {z} hz {Φ x} hx => by
    obtain ⟨N, hN⟩ := hx.exists_matrix a
    have e := abs_trace_eq N (hne hz) (hN c₁) (hN c₂)
    have h2 := hx.two_le_abs_trace hN fun d d' h => vecDet_pennerVec_ne_zero U hz B h
    have hnum : |num z| * |(w c₁ c₂ z)⁻¹| = |N 0 0 + N 1 1| := by
      rw [e, abs_inv, ← div_eq_mul_inv]
      simp only [num, w, ← div_eq_mul_inv]
    refine ⟨hnum ▸ h2, ?_⟩
    rw [hx.lengthFunction_eq hl ha hN, mul_div_cancel_left₀ _ two_ne_zero,
      Real.cosh_arcosh (le_max_left _ _), max_eq_right (by linarith), hnum]
    ring
  have hw := fun d d' => isLaurent_vecDet_pennerVec hS U B d d'
  refine ⟨fun z => |num z| * |(w c₁ c₂ z)⁻¹|, (IsLaurent.abs ?_ fun z hz h0 => ?_).mul
    ((isLaurent_vecDet_pennerVec_edge hS U B hB.2.1).2.abs fun z hz => inv_ne_zero (hne hz)),
    fun x => ?_⟩
  · exact (hw _ _).add (((hw _ _).mul (isLaurent_vecDet_pennerVec_edge hS U B
      ((U.isEdge_smul_iff a).2 hB.2.1)).2).mul (hw _ _))
  · obtain ⟨Φ, x, hx, -⟩ := exists_isVectorModel_pennerVec (j := j) hS U hπ hL B hz
    have := (key hz hx).1
    rw [h0, abs_zero, zero_mul] at this
    norm_num at this
  · obtain ⟨Φ, hx⟩ := exists_isVectorModel_of_lambdaLength hS U hπ hL B
      (lam := fun e => ⟨Real.exp (signedLength x (T₁.edgeSet e) / 2), Real.exp_pos _⟩)
      fun e => rfl
    exact (key (fun e => Real.exp_pos _) hx).2

end DecoratedSpace

end Teichmuller
