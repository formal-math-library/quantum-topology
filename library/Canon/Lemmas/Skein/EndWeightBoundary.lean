/-
The end weight of a stated tangle and the boundary relations of the stated skein module.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.EndMatching
import Canon.Lemmas.Skein.ExchangeTriple

/-!
# The end weight and the boundary relations

The end weight `Skein.StatedTangle.endWeight` of a stated tangle of a surface with connected
boundary, and the two boundary relations of the stated skein module.

* A trivial arc at the boundary with consecutive ends splits off as a factor: the union of a
  stated tangle `T` with a trivial arc whose higher end has the label `μ` and whose lower end
  the label `ν` has the end weight `c₀ (ν - μ)` times that of `T`.
* For an exchange of states `(T₁, T₂, T₃)` at two consecutive ends, with the labels `μ`, `ν` on
  the higher and the lower end of `T₁`, the end weights satisfy
  `w T₁ = w T₂ + c₀ (μ - ν) w T₃` when `3 = 0` in the ring of coefficients.

## Main statements

* `Skein.StatedTangle.IsTrivialArcUnion.endWeight_eq`
* `Skein.StatedTangle.IsStateExchange.endWeight_eq`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### The standard pictures -/

/-- The point `(max a 0, b)` of the half-plane. -/
def halfPlanePt (a b : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max a 0, b], by simp⟩

theorem halfPlanePt_val_zero (a b : ℝ) : (halfPlanePt a b).val 0 = max a 0 := rfl

theorem halfPlanePt_val_one (a b : ℝ) : (halfPlanePt a b).val 1 = b := rfl

theorem continuous_halfPlanePt : Continuous fun q : ℝ × ℝ => halfPlanePt q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- A point of the half-plane with first coordinate `0` is a point `(0, b)`. -/
theorem eq_halfPlanePt_zero {x : EuclideanHalfSpace 2} {b : ℝ} (h0 : x.val 0 = 0)
    (h1 : x.val 1 = b) : x = halfPlanePt 0 b :=
  halfPlane_ext (by rw [h0, halfPlanePt_val_zero, max_self]) (by rw [h1, halfPlanePt_val_one])

theorem halfPlanePt_mem_standardHalfDisc {a b : ℝ} (ha : a ≤ 3) (hb : |b| ≤ 3) :
    halfPlanePt a b ∈ standardHalfDisc := by
  intro k
  fin_cases k
  · change |max a 0| ≤ 3
    rw [abs_of_nonneg (le_max_right a 0)]
    exact max_le ha (by norm_num)
  · exact hb

/-- The upper end is the vertical segment of heights `[3/4, 5/4]` over the point `(0, -1)`. -/
theorem upperEnd_eq :
    upperEnd = (fun t : ℝ => (halfPlanePt 0 (-1), t)) '' Icc (3 / 4 : ℝ) (5 / 4) := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨h0, h1, ht⟩
    have ht' := abs_le.1 ht
    exact ⟨t, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
      Prod.ext (eq_halfPlanePt_zero h0 h1).symm rfl⟩
  · rintro ⟨s, ⟨hs1, hs2⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨by rw [halfPlanePt_val_zero, max_self], halfPlanePt_val_one _ _, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      linarith

/-- The lower end is the vertical segment of heights `[-1/4, 1/4]` over the point `(0, 1)`. -/
theorem lowerEnd_eq :
    lowerEnd = (fun t : ℝ => (halfPlanePt 0 1, t)) '' Icc (-(1 / 4) : ℝ) (1 / 4) := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨h0, h1, ht⟩
    exact ⟨t, abs_le.1 ht, Prod.ext (eq_halfPlanePt_zero h0 h1).symm rfl⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨by rw [halfPlanePt_val_zero, max_self], halfPlanePt_val_one _ _, abs_le.2 hs⟩

theorem upperEnd_subset_standardHalfBall : upperEnd ⊆ standardHalfBall := by
  rw [upperEnd_eq]
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
  exact ⟨halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num), by linarith, by linarith⟩

theorem lowerEnd_subset_standardHalfBall : lowerEnd ⊆ standardHalfBall := by
  rw [lowerEnd_eq]
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
  exact ⟨halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num), by linarith, by linarith⟩

/-- The standard cap inside the standard half-ball is the image of a rectangle: the point
`(3/2 + q², capCoord q)` runs through the curve under the cap. -/
theorem endCap_inter_standardHalfBall_eq :
    endCap ∩ standardHalfBall =
      (fun q : ℝ × ℝ => (halfPlanePt (3 / 2 + q.1 ^ 2) (capCoord q.1), q.2)) ''
        (Icc (-√(3 / 2)) (√(3 / 2)) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) := by
  have hval0 : ∀ q : ℝ, (halfPlanePt (3 / 2 + q ^ 2) (capCoord q)).val 0 = 3 / 2 + q ^ 2 :=
    fun q => by rw [halfPlanePt_val_zero, max_eq_left (by positivity)]
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hc, ht⟩, hx, -⟩
    have hc' : x.val 1 ^ 2 = capProfile (x.val 0 - 3 / 2) := by
      have h2 : (1 : ℝ) / 2 - (x.val 0 - 3 / 2) = 2 - x.val 0 := by ring
      rw [capProfile, h2]
      linear_combination hc
    have hδ : 0 ≤ x.val 0 - 3 / 2 := by
      by_contra hneg
      have := capProfile_neg (not_le.1 hneg)
      nlinarith [sq_nonneg (x.val 1)]
    have hx0 : x.val 0 ≤ 3 := (abs_le.1 (hx 0)).2
    have hsq : √(x.val 0 - 3 / 2) ^ 2 = x.val 0 - 3 / 2 := Real.sq_sqrt hδ
    have hle : √(x.val 0 - 3 / 2) ≤ √(3 / 2) := Real.sqrt_le_sqrt (by linarith)
    have hnn : 0 ≤ √(x.val 0 - 3 / 2) := Real.sqrt_nonneg _
    have hcc : 0 ≤ capCoord √(x.val 0 - 3 / 2) := by
      rcases hnn.eq_or_lt with h0 | h0
      · rw [← h0, capCoord_zero]
      · exact (capCoord_pos h0).le
    have hccsq : capCoord √(x.val 0 - 3 / 2) ^ 2 = x.val 1 ^ 2 := by
      rw [capCoord_sq, hsq, hc']
    rcases le_or_gt 0 (x.val 1) with h1 | h1
    · refine ⟨(√(x.val 0 - 3 / 2), t), ⟨⟨by linarith, hle⟩, abs_le.1 ht⟩, ?_⟩
      refine Prod.ext (halfPlane_ext ?_ ?_) rfl
      · rw [hval0, hsq]
        ring
      · rw [halfPlanePt_val_one]
        exact (sq_eq_sq₀ hcc h1).1 hccsq
    · refine ⟨(-√(x.val 0 - 3 / 2), t), ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩, ?_⟩
      refine Prod.ext (halfPlane_ext ?_ ?_) rfl
      · rw [hval0, neg_sq, hsq]
        ring
      · rw [halfPlanePt_val_one, capCoord_neg]
        have : capCoord √(x.val 0 - 3 / 2) = -x.val 1 :=
          (sq_eq_sq₀ hcc (by linarith)).1 (by rw [hccsq, neg_sq])
        rw [this, neg_neg]
  · rintro ⟨⟨q, s⟩, ⟨⟨hq1, hq2⟩, hs⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hq : q ^ 2 ≤ 3 / 2 := (Real.sq_le (by norm_num)).2 ⟨hq1, hq2⟩
    have h1 : capCoord q ^ 2 ≤ 1 := by
      rw [capCoord_sq]
      exact capProfile_le_one _
    refine ⟨⟨?_, abs_le.2 hs⟩, ?_, ?_⟩
    · change (halfPlanePt (3 / 2 + q ^ 2) (capCoord q)).val 1 *
          (halfPlanePt (3 / 2 + q ^ 2) (capCoord q)).val 1 +
        2 * Real.smoothTransition (2 - (halfPlanePt (3 / 2 + q ^ 2) (capCoord q)).val 0) = 1
      rw [hval0, halfPlanePt_val_one, ← sq, capCoord_sq, capProfile]
      have h2 : (2 : ℝ) - (3 / 2 + q ^ 2) = 1 / 2 - q ^ 2 := by ring
      rw [h2]
      ring
    · exact halfPlanePt_mem_standardHalfDisc (by linarith) (abs_le_three_of_sq_le_one h1)
    · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The standard cap inside the standard half-ball is preconnected. -/
theorem isPreconnected_endCap_inter_standardHalfBall :
    IsPreconnected (endCap ∩ standardHalfBall) := by
  rw [endCap_inter_standardHalfBall_eq]
  refine (isPreconnected_Icc.prod isPreconnected_Icc).image _ (Continuous.continuousOn ?_)
  have hc : Continuous fun q : ℝ × ℝ => ((3 / 2 + q.1 ^ 2, capCoord q.1) : ℝ × ℝ) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => 3 / 2 + q.1 ^ 2).prodMk
      (contDiff_capCoord.continuous.comp continuous_fst)
  exact (continuous_halfPlanePt.comp hc).prodMk continuous_snd

/-- The standard cap does not meet the boundary. -/
theorem val_zero_ne_zero_of_mem_endCap {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ endCap) :
    p.1.val 0 ≠ 0 := by
  intro h0
  have hc := hp.1
  rw [h0, sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)] at hc
  nlinarith [mul_self_nonneg (p.1.val 1)]


/-! ### The images of the two standard ends -/

section Ends

variable {S : Type*} (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)

theorem image_upperEnd :
    Prod.map ψ f '' upperEnd =
      (fun t : ℝ => (ψ (halfPlanePt 0 (-1)), f t)) '' Icc (3 / 4 : ℝ) (5 / 4) := by
  rw [upperEnd_eq, image_image]
  rfl

theorem image_lowerEnd :
    Prod.map ψ f '' lowerEnd =
      (fun t : ℝ => (ψ (halfPlanePt 0 1), f t)) '' Icc (-(1 / 4) : ℝ) (1 / 4) := by
  rw [lowerEnd_eq, image_image]
  rfl

variable {ψ f}

theorem mem_image_upperEnd : (ψ (halfPlanePt 0 (-1)), f 1) ∈ Prod.map ψ f '' upperEnd := by
  rw [image_upperEnd]
  exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩

theorem mem_image_lowerEnd : (ψ (halfPlanePt 0 1), f 0) ∈ Prod.map ψ f '' lowerEnd := by
  rw [image_lowerEnd]
  exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩

theorem disjoint_image_upperEnd_lowerEnd (hψ : InjOn ψ standardHalfDisc) :
    Disjoint (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) := by
  rw [image_upperEnd, image_lowerEnd, Set.disjoint_left]
  rintro _ ⟨t, -, rfl⟩ ⟨t', -, he⟩
  have h1 := hψ (halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num))
    (halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num)) (congrArg Prod.fst he)
  have h2 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h1
  simp only [halfPlanePt_val_one] at h2
  norm_num at h2

/-- If a set is the image of the standard cap inside the image of the standard half-ball, then
it contains no point of the image of a vertical segment over the boundary. -/
theorem notMem_of_inter_eq_image_endCap {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hinj : InjOn ψ standardHalfDisc) {B : Set (S × ℝ)}
    (hB : B ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall))
    {b t : ℝ} (hb : |b| ≤ 3) (ht : t ∈ Icc (-3 : ℝ) 3) : (ψ (halfPlanePt 0 b), f t) ∉ B := by
  intro hy
  have hmem : (ψ (halfPlanePt 0 b), f t) ∈ B ∩ Prod.map ψ f '' standardHalfBall :=
    ⟨hy, (halfPlanePt 0 b, t), ⟨halfPlanePt_mem_standardHalfDisc (by norm_num) hb, ht⟩, rfl⟩
  rw [hB] at hmem
  obtain ⟨q, ⟨hqc, hqB⟩, he⟩ := hmem
  have h1 : q.1 = halfPlanePt 0 b :=
    hinj hqB.1 (halfPlanePt_mem_standardHalfDisc (by norm_num) hb) (congrArg Prod.fst he)
  exact val_zero_ne_zero_of_mem_endCap hqc (by rw [h1, halfPlanePt_val_zero, max_self])

variable [TopologicalSpace S]

theorem isConnected_image_upperEnd (hf : Continuous f) :
    IsConnected (Prod.map ψ f '' upperEnd) := by
  rw [image_upperEnd]
  exact (isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous fun t : ℝ =>
    (ψ (halfPlanePt 0 (-1)), f t)).continuousOn

theorem isConnected_image_lowerEnd (hf : Continuous f) :
    IsConnected (Prod.map ψ f '' lowerEnd) := by
  rw [image_lowerEnd]
  exact (isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous fun t : ℝ =>
    (ψ (halfPlanePt 0 1), f t)).continuousOn

theorem isClosed_image_upperEnd [T2Space S] (hf : Continuous f) :
    IsClosed (Prod.map ψ f '' upperEnd) := by
  rw [image_upperEnd]
  exact (isCompact_Icc.image (by fun_prop : Continuous fun t : ℝ =>
    (ψ (halfPlanePt 0 (-1)), f t))).isClosed

theorem isClosed_image_lowerEnd [T2Space S] (hf : Continuous f) :
    IsClosed (Prod.map ψ f '' lowerEnd) := by
  rw [image_lowerEnd]
  exact (isCompact_Icc.image (by fun_prop : Continuous fun t : ℝ =>
    (ψ (halfPlanePt 0 1), f t))).isClosed

end Ends

/-! ### Two more ends -/

section Add

/-- The labels of a state with two more ends are those of the state and of the two ends. -/
theorem setOf_exists_mem_addEnds {M L : Type*} (e₀ : L → Set M) (U V : Set M) (μ ν : L) :
    {p | ∃ l, p ∈ addEnds e₀ U V μ ν l} = U ∪ V ∪ {p | ∃ l, p ∈ e₀ l} := by
  ext p
  simp only [addEnds, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨l, (h | ⟨h, -⟩) | ⟨h, -⟩⟩
    · exact Or.inr ⟨l, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | ⟨l, h⟩)
    · exact ⟨μ, Or.inl (Or.inr ⟨h, rfl⟩)⟩
    · exact ⟨ν, Or.inr ⟨h, rfl⟩⟩
    · exact ⟨l, Or.inl (Or.inl h)⟩

variable {m : ℕ}

/-- The heights of a system of arcs with one more first arc, whose ends have the heights `u` and
`v`. -/
def addHeight (u v : ℝ) (h₀ : Fin m × Bool → ℝ) (e : Fin (m + 1) × Bool) : ℝ :=
  Fin.cases (bif e.2 then v else u) (fun k => h₀ (k, e.2)) e.1

/-- The labels of a system of arcs with one more first arc, whose ends have the labels `μ` and
`ν`. -/
def addLabel (μ ν : ℤˣ) (ε₀ : Fin m × Bool → ℤˣ) (e : Fin (m + 1) × Bool) : ℤˣ :=
  Fin.cases (bif e.2 then ν else μ) (fun k => ε₀ (k, e.2)) e.1

/-- The ends of a system of arcs with one more first arc, whose ends are `U` and `V`. -/
def addPiece {M : Type*} (U V : Set M) (P : Fin m × Bool → Set M) (e : Fin (m + 1) × Bool) :
    Set M :=
  Fin.cases (bif e.2 then V else U) (fun k => P (k, e.2)) e.1

/-- A first arc whose ends are consecutive in the order of the heights splits off. -/
theorem weight_addHeight {R : Type*} [CommRing R] (c₀ : R) (u v : ℝ) (h₀ : Fin m × Bool → ℝ)
    (μ ν : ℤˣ) (ε₀ : Fin m × Bool → ℤˣ) (hb : ∀ e, h₀ e ∉ uIcc u v) :
    EndWeight.weight c₀ (m + 1) (addHeight u v h₀) (addLabel μ ν ε₀) =
      c₀ * ((((μ : ℤ) : R) - ((ν : ℤ) : R)) * ((SignType.sign (v - u) : ℤ) : R)) *
        EndWeight.weight c₀ m h₀ ε₀ :=
  EndWeight.weight_succ c₀ (addHeight u v h₀) (addLabel μ ν ε₀) hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {R : Type*} [CommRing R]
  {n n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **The ends of a tangle with two more ends.**  If the ends of a boundary tangle are those of
another boundary tangle and two more connected closed sets `U` and `V`, disjoint from each other
and from the other tangle, then the ends of its rectangles correspond to `U`, `V` and the ends
of the rectangles of the other tangle. -/
theorem IsTangleParam.exists_addEquiv (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    {U V : Set (S × ℝ)} (hU : IsConnected U) (hUc : IsClosed U) (hV : IsConnected V)
    (hVc : IsClosed V) (hUV : Disjoint U V) (hUa : Disjoint U (bandSystemSet c a))
    (hVa : Disjoint V (bandSystemSet c a))
    (hE : ⋃ e, endSegment a' e = U ∪ V ∪ ⋃ e, endSegment a e) :
    ∃ g : Fin (m + 1) × Bool ≃ Fin m' × Bool, endSegment a' (g (0, false)) = U ∧
      endSegment a' (g (0, true)) = V ∧
      ∀ k b, endSegment a' (g (k.succ, b)) = endSegment a (k, b) := by
  have hsub : ∀ e, endSegment a e ⊆ bandSystemSet c a := fun e p hp =>
    (h.endSegment_subset e hp).1
  have hC : ∀ e, IsConnected (addPiece U V (endSegment a) e) := by
    rintro ⟨i, b⟩
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact hU
      · exact hV
    | succ k => exact ⟨⟨_, endMid_mem a (k, b)⟩, h.isPreconnected_endSegment (k, b)⟩
  have hCcl : ∀ e, IsClosed (addPiece U V (endSegment a) e) := by
    rintro ⟨i, b⟩
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact hUc
      · exact hVc
    | succ k => exact (h.isCompact_endSegment (k, b)).isClosed
  have hCd : Pairwise (Function.onFun Disjoint (addPiece U V (endSegment a))) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ hne
    rw [Function.onFun]
    have h0 : ∀ (b₀ : Bool) (k : Fin m) (b₁ : Bool),
        Disjoint (addPiece U V (endSegment a) (0, b₀))
          (addPiece U V (endSegment a) (k.succ, b₁)) := by
      intro b₀ k b₁
      cases b₀
      · exact hUa.mono_right (hsub (k, b₁))
      · exact hVa.mono_right (hsub (k, b₁))
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero =>
        cases b <;> cases b'
        · exact absurd rfl hne
        · exact hUV
        · exact hUV.symm
        · exact absurd rfl hne
      | succ k' => exact h0 b k' b'
    | succ k =>
      induction i' using Fin.cases with
      | zero => exact (h0 b' k b).symm
      | succ k' =>
        rw [Set.disjoint_left]
        intro p hp hp'
        have hkk : ((k, b) : Fin m × Bool) = (k', b') := h.eq_of_mem_endSegment hp hp'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkk
        exact hne rfl
  have hDd : Pairwise (Function.onFun Disjoint fun e => endSegment a' e) := by
    intro e e' hne
    rw [Function.onFun, Set.disjoint_left]
    exact fun p hp hp' => hne (h'.eq_of_mem_endSegment hp hp')
  have hun : ⋃ e, addPiece U V (endSegment a) e = ⋃ e, endSegment a' e := by
    rw [hE]
    ext p
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨⟨i, b⟩, hp⟩
      induction i using Fin.cases with
      | zero =>
        cases b
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr hp)
      | succ k => exact Or.inr ⟨(k, b), hp⟩
    · rintro ((hp | hp) | ⟨e, hp⟩)
      · exact ⟨(0, false), hp⟩
      · exact ⟨(0, true), hp⟩
      · exact ⟨(e.1.succ, e.2), hp⟩
  obtain ⟨g, hg⟩ := FinitePieces.exists_equiv hC hCcl hCd
    (fun e => ⟨⟨_, endMid_mem a' e⟩, h'.isPreconnected_endSegment e⟩)
    (fun e => (h'.isCompact_endSegment e).isClosed) hDd hun
  exact ⟨g, (hg (0, false)).symm, (hg (0, true)).symm, fun k b => (hg (k.succ, b)).symm⟩

omit [T2Space S] in
/-- The label of an end of a boundary tangle whose state is a state with two more ends. -/
theorem IsTangleParam.label_eq_of_mem_addEnds {L : Type*} (h' : IsTangleParam I X c' a')
    {σ' : Fin m' → Bool → L} {e₀ : L → Set (S × ℝ)} {U V : Set (S × ℝ)} {μ ν : L}
    (hσ' : bandEnds a' σ' = addEnds e₀ U V μ ν) {e : Fin m' × Bool} {p : S × ℝ}
    (hp : p ∈ endSegment a' e) {l : L} (hl : p ∈ addEnds e₀ U V μ ν l) : σ' e.1 e.2 = l := by
  rw [← hσ'] at hl
  obtain ⟨e', hl', s, hs, hp'⟩ := mem_bandEnds_iff.1 hl
  obtain rfl : e' = e := h'.eq_of_mem_endSegment ⟨s, hs, hp'⟩ hp
  exact hl'

omit [T2Space S] in
/-- **The weight of a tangle with two more ends**, read through a correspondence of its ends
with two ends `U ∋ u`, `V ∋ v` and the ends of another tangle: it is the weight of the system
of arcs of the other tangle with one more first arc. -/
theorem IsTangleParam.weight_comp_addEquiv (c₀ : R) (h' : IsTangleParam I X c' a')
    (hX : IsPreconnected X) (σ' : Fin m' → Bool → ℤˣ) (g : Fin (m + 1) × Bool ≃ Fin m' × Bool)
    {u v : S × ℝ} (hu : u ∈ endSegment a' (g (0, false))) (hv : v ∈ endSegment a' (g (0, true)))
    (a : Fin m → ℝ × ℝ → S × ℝ)
    (hseg : ∀ k b, endSegment a' (g (k.succ, b)) = endSegment a (k, b)) {μ ν : ℤˣ}
    {σ : Fin m → Bool → ℤˣ} (hμ : σ' (g (0, false)).1 (g (0, false)).2 = μ)
    (hν : σ' (g (0, true)).1 (g (0, true)).2 = ν)
    (hσ : ∀ k b, σ' (g (k.succ, b)).1 (g (k.succ, b)).2 = σ k b) :
    EndWeight.weight c₀ (m + 1) (endHeight a' ∘ g) ((fun e => σ' e.1 e.2) ∘ g) =
      EndWeight.weight c₀ (m + 1) (addHeight u.2 v.2 (endHeight a))
        (addLabel μ ν (fun e => σ e.1 e.2)) := by
  have hε : ((fun e : Fin m' × Bool => σ' e.1 e.2) ∘ g) = addLabel μ ν (fun e => σ e.1 e.2) := by
    funext ⟨i, b⟩
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact hμ
      · exact hν
    | succ k => exact hσ k b
  rw [hε]
  refine EndWeight.weight_congr_order c₀ _ fun e e' => ?_
  have hpt : ∀ e : Fin (m + 1) × Bool, ∃ p ∈ endSegment a' (g e),
      p.2 = addHeight u.2 v.2 (endHeight a) e := by
    rintro ⟨i, b⟩
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
    | succ k => exact ⟨a k (endParam b, 0), hseg k b ▸ endMid_mem a (k, b), rfl⟩
  by_cases hee : e = e'
  · subst hee
    simp
  · obtain ⟨p, hp, hp2⟩ := hpt e
    obtain ⟨p', hp', hp2'⟩ := hpt e'
    rw [← hp2, ← hp2']
    exact (h'.snd_lt_snd_iff hX (fun hgg => hee (g.injective hgg)) hp hp').symm

end Add

/-! ### The boundary relations -/

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {R : Type*} [CommRing R]

omit [IsManifold I ∞ S] in
/-- If no end lies between the images of the two standard ends, and the boundary is connected,
then no boundary point of the set has a height between the heights `f 0` and `f 1` of the two
ends. -/
theorem NoEndBetween.notMem_uIcc {B : Set (S × ℝ)} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hno : NoEndBetween I B (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd))
    (hX : IsPreconnected (I.boundary S)) (hψ0 : ψ 0 ∈ I.boundary S) (hf : f 0 ≤ f 1)
    {p : S × ℝ} (hp : p ∈ B) (hpb : p.1 ∈ I.boundary S) : p.2 ∉ uIcc (f 1) (f 0) := by
  rw [uIcc_of_ge hf]
  exact hno p hp hpb (by rw [hX.connectedComponentIn hpb, hX.connectedComponentIn hψ0])
    _ mem_image_lowerEnd _ mem_image_upperEnd

variable [T2Space S]

/-- **A trivial arc with consecutive ends splits off.**  Let the boundary of the surface be
connected.  If `T'` is the union of the stated tangle `T` with a trivial arc at the boundary
whose higher end has the label `μ` and whose lower end the label `ν`, then the end weight of
`T'` is `c₀ (ν - μ)` times the end weight of `T`. -/
theorem StatedTangle.IsTrivialArcUnion.endWeight_eq (c₀ : R)
    (hX : IsPreconnected (I.boundary S)) {o : Manifold.Orientation I S} {μ ν : ℤˣ}
    {T T' : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsTrivialArcUnion o μ ν T') :
    T'.endWeight c₀ = c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) * T.endWeight c₀ := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB', he'⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  obtain ⟨n', m', c', a', σ', hpar', hB'', he''⟩ := T'.2
  have hfc : Continuous f := hf.1.continuous
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hf.2 zero_lt_one
  have hψ0 : ψ 0 ∈ I.boundary S := (hψ.2.2.2 0).2 rfl
  have hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a) :=
    hB ▸ hdisj.mono_left (image_mono upperEnd_subset_standardHalfBall)
  have hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a) :=
    hB ▸ hdisj.mono_left (image_mono lowerEnd_subset_standardHalfBall)
  have hE : ⋃ e, endSegment a' e =
      Prod.map ψ f '' upperEnd ∪ Prod.map ψ f '' lowerEnd ∪ ⋃ e, endSegment a e := by
    rw [hpar'.iUnion_endSegment, ← hpar'.setOf_exists_mem_bandEnds σ', ← he'', he',
      setOf_exists_mem_addEnds, he, hpar.setOf_exists_mem_bandEnds σ, hpar.iUnion_endSegment]
  obtain ⟨g, hgU, hgV, hgk⟩ := hpar.exists_addEquiv hpar' (isConnected_image_upperEnd hfc)
    (isClosed_image_upperEnd hfc) (isConnected_image_lowerEnd hfc) (isClosed_image_lowerEnd hfc)
    (disjoint_image_upperEnd_lowerEnd hψ.2.2.1) hU hV hE
  have hσ' : bandEnds a' σ' = addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν := by
    rw [← he'', he', he]
  have hu : (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a' (g (0, false)) :=
    hgU ▸ mem_image_upperEnd
  have hv : (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a' (g (0, true)) :=
    hgV ▸ mem_image_lowerEnd
  have hμ : σ' (g (0, false)).1 (g (0, false)).2 = μ :=
    hpar'.label_eq_of_mem_addEnds hσ' hu (Or.inl (Or.inr ⟨mem_image_upperEnd, rfl⟩))
  have hν : σ' (g (0, true)).1 (g (0, true)).2 = ν :=
    hpar'.label_eq_of_mem_addEnds hσ' hv (Or.inr ⟨mem_image_lowerEnd, rfl⟩)
  have hσk : ∀ k b, σ' (g (k.succ, b)).1 (g (k.succ, b)).2 = σ k b := fun k b =>
    hpar'.label_eq_of_mem_addEnds hσ' (hgk k b ▸ endMid_mem a (k, b))
      (Or.inl (Or.inl (mem_bandEnds_iff.2 ⟨(k, b), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩)))
  have hsubT : ∀ k : Fin m, a k '' bandRect ⊆ bandSystemSet c' a' := by
    intro k y hy
    rw [← hB'', hB', hB]
    exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, hy⟩))
  have key : ∀ k : Fin m, (g (k.succ, false)).1 = (g (k.succ, true)).1 := by
    intro k
    have hJ : Joined (bandSystemSet c' a') (a k (endParam false, 0))
        (a k (endParam true, 0)) :=
      Joined.of_isPreconnected (hpar.isPreconnected_strip k le_rfl le_rfl) (hsubT k)
        ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩
    exact (hpar'.joined_endSegment_iff (hgk k false ▸ endMid_mem a (k, false))
      (hgk k true ▸ endMid_mem a (k, true))).1 hJ
  have hg : ∀ i j : Fin (m + 1), i ≠ j → (g (i, false)).1 = (g (i, true)).1 ∨
      (g (j, false)).1 = (g (j, true)).1 := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ k => exact Or.inr (key k)
    | succ k => exact Or.inl (key k)
  have hb : ∀ e : Fin m × Bool, endHeight a e ∉ uIcc (f 1) (f 0) := fun e =>
    hno.notMem_uIcc hX hψ0 hf01.le (hB ▸ (hpar.endSegment_subset e (endMid_mem a e)).1)
      (hpar.end_mem e)
  have hs : SignType.sign ((ψ (halfPlanePt 0 1), f 0).2 - (ψ (halfPlanePt 0 (-1)), f 1).2) =
      -1 := sign_neg (sub_neg.2 hf01)
  rw [T'.endWeight_eq c₀ hX hpar' hB'' he'', T.endWeight_eq c₀ hX hpar hB he,
    ← EndWeight.weight_comp_equiv c₀ (endHeight a') (fun e => σ' e.1 e.2) g hg,
    hpar'.weight_comp_addEquiv c₀ hX σ' g hu hv a hgk hμ hν hσk,
    weight_addHeight c₀ _ _ _ _ _ _ hb, hs]
  simp only [SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
  ring

/-- **The end weights of an exchange of states.**  Let the boundary of the surface be connected
and let `3 = 0` in the ring of coefficients.  For an exchange of states `(T₁, T₂, T₃)` at two
consecutive ends, where `T₁` has the label `μ` on the higher and the label `ν` on the lower of
the two ends, `T₂` has the two labels exchanged and `T₃` has a cap in place of the two strands,
the end weight of `T₁` is that of `T₂` plus `c₀ (μ - ν)` times that of `T₃`. -/
theorem StatedTangle.IsStateExchange.endWeight_eq (c₀ : R) (h3 : (3 : R) = 0)
    (hX : IsPreconnected (I.boundary S)) {o : Manifold.Orientation I S} {μ ν : ℤˣ}
    {T₁ T₂ T₃ : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) :
    T₁.endWeight c₀ =
      T₂.endWeight c₀ + c₀ * (((μ : ℤ) : R) - ((ν : ℤ) : R)) * T₃.endWeight c₀ := by
  obtain ⟨ψ, f, hψ, hf, h1B, h3B, hout, hB21, hno, he1, he2⟩ := h
  obtain ⟨n₃, m, c₃, a₃, σ₃, hpar₃, hB₃, he₃⟩ := T₃.2
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hpar₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨σ₂, he₂⟩ := T₂.exists_labels_of_bands_eq hpar₁ (hB21.trans hB₁)
  have hfc : Continuous f := hf.1.continuous
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hf.2 zero_lt_one
  have hψ0 : ψ 0 ∈ I.boundary S := (hψ.2.2.2 0).2 rfl
  have hcapB : ∀ y ∈ T₃.1.1, y ∈ Prod.map ψ f '' standardHalfBall →
      y ∈ Prod.map ψ f '' (endCap ∩ standardHalfBall) := fun y hy hyB => h3B ▸ ⟨hy, hyB⟩
  -- the two ends do not meet the third tangle
  have hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_upperEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_lowerEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the ends of the first tangle
  have hE : ⋃ e, endSegment a₁ e =
      Prod.map ψ f '' upperEnd ∪ Prod.map ψ f '' lowerEnd ∪ ⋃ e, endSegment a₃ e := by
    rw [hpar₁.iUnion_endSegment, ← hpar₁.setOf_exists_mem_bandEnds σ₁, ← he₁, he1,
      setOf_exists_mem_addEnds, he₃, hpar₃.setOf_exists_mem_bandEnds σ₃, hpar₃.iUnion_endSegment]
  obtain ⟨g, hgU, hgV, hgk⟩ := hpar₃.exists_addEquiv hpar₁ (isConnected_image_upperEnd hfc)
    (isClosed_image_upperEnd hfc) (isConnected_image_lowerEnd hfc) (isClosed_image_lowerEnd hfc)
    (disjoint_image_upperEnd_lowerEnd hψ.2.2.1) hU hV hE
  have hσ1 : bandEnds a₁ σ₁ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν := by
    rw [← he₁, he1, he₃]
  have hσ2 : bandEnds a₁ σ₂ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) ν μ := by
    rw [← he₂, he2, he₃]
  have hu : (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a₁ (g (0, false)) :=
    hgU ▸ mem_image_upperEnd
  have hv : (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a₁ (g (0, true)) :=
    hgV ▸ mem_image_lowerEnd
  have hmidk : ∀ k b, a₃ k (endParam b, 0) ∈ endSegment a₁ (g (k.succ, b)) := fun k b =>
    hgk k b ▸ endMid_mem a₃ (k, b)
  have hmemk : ∀ (k : Fin m) (b : Bool) (μ' ν' : ℤˣ), a₃ k (endParam b, 0) ∈
      addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ' ν'
        (σ₃ k b) := fun k b _ _ =>
    Or.inl (Or.inl (mem_bandEnds_iff.2 ⟨(k, b), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩))
  have hμ1 : σ₁ (g (0, false)).1 (g (0, false)).2 = μ :=
    hpar₁.label_eq_of_mem_addEnds hσ1 hu (Or.inl (Or.inr ⟨mem_image_upperEnd, rfl⟩))
  have hν1 : σ₁ (g (0, true)).1 (g (0, true)).2 = ν :=
    hpar₁.label_eq_of_mem_addEnds hσ1 hv (Or.inr ⟨mem_image_lowerEnd, rfl⟩)
  have hk1 : ∀ k b, σ₁ (g (k.succ, b)).1 (g (k.succ, b)).2 = σ₃ k b := fun k b =>
    hpar₁.label_eq_of_mem_addEnds hσ1 (hmidk k b) (hmemk k b μ ν)
  have hμ2 : σ₂ (g (0, false)).1 (g (0, false)).2 = ν :=
    hpar₁.label_eq_of_mem_addEnds hσ2 hu (Or.inl (Or.inr ⟨mem_image_upperEnd, rfl⟩))
  have hν2 : σ₂ (g (0, true)).1 (g (0, true)).2 = μ :=
    hpar₁.label_eq_of_mem_addEnds hσ2 hv (Or.inr ⟨mem_image_lowerEnd, rfl⟩)
  have hk2 : ∀ k b, σ₂ (g (k.succ, b)).1 (g (k.succ, b)).2 = σ₃ k b := fun k b =>
    hpar₁.label_eq_of_mem_addEnds hσ2 (hmidk k b) (hmemk k b ν μ)
  -- the weights of the system of the third tangle with one more arc
  have hb : ∀ e : Fin m × Bool, endHeight a₃ e ∉ uIcc (f 1) (f 0) := fun e =>
    hno.notMem_uIcc hX hψ0 hf01.le (hB₃ ▸ (hpar₃.endSegment_subset e (endMid_mem a₃ e)).1)
      (hpar₃.end_mem e)
  have hs : SignType.sign ((ψ (halfPlanePt 0 1), f 0).2 - (ψ (halfPlanePt 0 (-1)), f 1).2) =
      -1 := sign_neg (sub_neg.2 hf01)
  have W1 : EndWeight.weight c₀ (m + 1) (endHeight a₁ ∘ g) ((fun e => σ₁ e.1 e.2) ∘ g) =
      c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) * T₃.endWeight c₀ := by
    rw [hpar₁.weight_comp_addEquiv c₀ hX σ₁ g hu hv a₃ hgk hμ1 hν1 hk1,
      weight_addHeight c₀ _ _ _ _ _ _ hb, hs, T₃.endWeight_eq c₀ hX hpar₃ hB₃ he₃]
    simp only [SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
    ring
  have W2 : EndWeight.weight c₀ (m + 1) (endHeight a₁ ∘ g) ((fun e => σ₂ e.1 e.2) ∘ g) =
      c₀ * (((μ : ℤ) : R) - ((ν : ℤ) : R)) * T₃.endWeight c₀ := by
    rw [hpar₁.weight_comp_addEquiv c₀ hX σ₂ g hu hv a₃ hgk hμ2 hν2 hk2,
      weight_addHeight c₀ _ _ _ _ _ _ hb, hs, T₃.endWeight_eq c₀ hX hpar₃ hB₃ he₃]
    simp only [SignType.coe_neg_one, Int.cast_neg, Int.cast_one]
    ring
  -- the arcs of the third tangle, but at most one, are arcs of the first
  have hCpre : IsPreconnected (Prod.map ψ f '' (endCap ∩ standardHalfBall)) :=
    isPreconnected_endCap_inter_standardHalfBall.image _
      ((hψ.1.continuous.prodMap hfc).continuousOn)
  have hC3 : Prod.map ψ f '' (endCap ∩ standardHalfBall) ⊆ bandSystemSet c₃ a₃ := by
    rw [← hB₃, ← h3B]
    exact inter_subset_left
  have hone : ∀ k k' : Fin m,
      (a₃ k '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty →
      (a₃ k' '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty → k = k' := by
    rintro k k' ⟨y, hy, hyC⟩ ⟨y', hy', hyC'⟩
    have hj : Joined (bandSystemSet c₃ a₃) y y' := Joined.of_isPreconnected hCpre hC3 hyC hyC'
    obtain ⟨p, hp, hpe⟩ := hpar₃.mem_arc_of_joined hy hj
    obtain ⟨p', hp', hpe'⟩ := hy'
    exact (hpar₃.1.2.2.2.1 k k' p hp p' hp' (hpe.trans hpe'.symm)).1
  have hresp : ∀ k : Fin m,
      ¬ (a₃ k '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty →
      (g (k.succ, false)).1 = (g (k.succ, true)).1 := by
    intro k hk
    have hsub : a₃ k '' bandRect ⊆ bandSystemSet c₁ a₁ := by
      intro y hy
      have hy3 : y ∈ T₃.1.1 := hB₃ ▸ Or.inr (mem_iUnion.2 ⟨k, hy⟩)
      have hyB : y ∉ Prod.map ψ f '' standardHalfBall := fun hyB =>
        hk ⟨y, hy, hcapB y hy3 hyB⟩
      have hy1 : y ∈ T₁.1.1 \ Prod.map ψ f '' standardHalfBall := hout ▸ ⟨hy3, hyB⟩
      exact hB₁ ▸ hy1.1
    have hJ : Joined (bandSystemSet c₁ a₁) (a₃ k (endParam false, 0))
        (a₃ k (endParam true, 0)) :=
      Joined.of_isPreconnected (hpar₃.isPreconnected_strip k le_rfl le_rfl) hsub
        ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩
    exact (hpar₁.joined_endSegment_iff (hmidk k false) (hmidk k true)).1 hJ
  obtain ⟨kc, hkc⟩ : ∃ kc : Option (Fin m), ∀ k : Fin m, some k ≠ kc →
      (g (k.succ, false)).1 = (g (k.succ, true)).1 := by
    by_cases hex : ∃ k, (a₃ k '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hex
      exact ⟨some k₀, fun k hk => hresp k fun hkC => hk (congrArg some (hone k k₀ hkC hk₀))⟩
    · exact ⟨none, fun k _ => hresp k fun hkC => hex ⟨k, hkC⟩⟩
  -- a bijection that respects the first arc respects all arcs but at most one
  have hall : ∀ G : Fin (m + 1) × Bool ≃ Fin m₁ × Bool,
      (G (0, false)).1 = (G (0, true)).1 →
      (∀ k : Fin m, some k ≠ kc → (G (k.succ, false)).1 = (G (k.succ, true)).1) →
      ∀ i j : Fin (m + 1), i ≠ j → (G (i, false)).1 = (G (i, true)).1 ∨
        (G (j, false)).1 = (G (j, true)).1 := by
    intro G hG0 hGk i j hij
    by_contra hcon
    rw [not_or] at hcon
    have hexc : ∀ i : Fin (m + 1), ¬ (G (i, false)).1 = (G (i, true)).1 →
        ∃ k : Fin m, i = k.succ ∧ some k = kc := by
      intro i hi
      induction i using Fin.cases with
      | zero => exact absurd hG0 hi
      | succ k => exact ⟨k, rfl, by_contra fun hk => hi (hGk k hk)⟩
    obtain ⟨k, rfl, hk⟩ := hexc i hcon.1
    obtain ⟨k', rfl, hk'⟩ := hexc j hcon.2
    exact hij (congrArg Fin.succ (Option.some_injective _ (hk.trans hk'.symm)))
  rw [T₁.endWeight_eq c₀ hX hpar₁ hB₁ he₁, T₂.endWeight_eq c₀ hX hpar₁ (hB21.trans hB₁) he₂]
  by_cases hA : (g (0, false)).1 = (g (0, true)).1
  · -- the two strands belong to one arc
    have hg := hall g hA hkc
    rw [← EndWeight.weight_comp_equiv c₀ (endHeight a₁) (fun e => σ₁ e.1 e.2) g hg,
      ← EndWeight.weight_comp_equiv c₀ (endHeight a₁) (fun e => σ₂ e.1 e.2) g hg, W1, W2]
    linear_combination (c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) * T₃.endWeight c₀) * h3
  · -- the two strands belong to two different arcs
    obtain ⟨eU, heU⟩ : ∃ eU, g (0, false) = eU := ⟨_, rfl⟩
    obtain ⟨eV, heV⟩ : ∃ eV, g (0, true) = eV := ⟨_, rfl⟩
    rw [heU] at hμ1 hμ2
    rw [heV] at hν1 hν2
    rw [heU, heV] at hA
    have hne : eU ≠ eV := fun h => hA (congrArg Prod.fst h)
    have hnotU : ∀ (k : Fin m) (b : Bool), g (k.succ, b) ≠ eU := fun k b h =>
      Fin.succ_ne_zero k (congrArg Prod.fst (g.injective (h.trans heU.symm)))
    have hnotV : ∀ (k : Fin m) (b : Bool), g (k.succ, b) ≠ eV := fun k b h =>
      Fin.succ_ne_zero k (congrArg Prod.fst (g.injective (h.trans heV.symm)))
    -- the labels of the second tangle
    have hσt : (fun e : Fin m₁ × Bool => σ₂ e.1 e.2) =
        (fun e : Fin m₁ × Bool => σ₁ e.1 e.2) ∘ Equiv.swap eU eV := by
      funext e
      obtain ⟨⟨i, b⟩, rfl⟩ := g.surjective e
      rw [Function.comp_apply]
      induction i using Fin.cases with
      | zero =>
        cases b
        · rw [heU, Equiv.swap_apply_left]
          exact hμ2.trans hν1.symm
        · rw [heV, Equiv.swap_apply_right]
          exact hν2.trans hμ1.symm
      | succ k =>
        rw [Equiv.swap_apply_of_ne_of_ne (hnotU k b) (hnotV k b)]
        exact (hk2 k b).trans (hk1 k b).symm
    have key := EndWeight.weight_add_swap_add_swap c₀ (endHeight a₁) (fun e => σ₁ e.1 e.2) hA
      (!eU.2) eV.2
    rw [Bool.not_not] at key
    -- the second tangle: the two heights exchanged
    have hT2 : EndWeight.weight c₀ m₁ (endHeight a₁) (fun e => σ₂ e.1 e.2) =
        -EndWeight.weight c₀ m₁ (endHeight a₁ ∘ Equiv.swap eU eV)
          ((fun e : Fin m₁ × Bool => σ₁ e.1 e.2) ∘ Equiv.swap eU eV) := by
      have h1 := EndWeight.weight_comp_perm_heights c₀ (endHeight a₁ ∘ Equiv.swap eU eV)
        ((fun e : Fin m₁ × Bool => σ₁ e.1 e.2) ∘ Equiv.swap eU eV) (Equiv.swap eU eV)
      have h2 : (endHeight a₁ ∘ Equiv.swap eU eV) ∘ Equiv.swap eU eV = endHeight a₁ := by
        funext e
        simp
      rw [h2, Equiv.Perm.sign_swap hne] at h1
      rw [hσt, h1]
      simp
    -- the cap: the other pairing of the four ends
    have hY : EndWeight.weight c₀ m₁ (endHeight a₁ ∘ Equiv.swap eU (eV.1, !eV.2))
        ((fun e : Fin m₁ × Bool => σ₁ e.1 e.2) ∘ Equiv.swap eU (eV.1, !eV.2)) =
        c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) * T₃.endWeight c₀ := by
      have hVV : eV ≠ (eV.1, !eV.2) := fun h => by
        have := congrArg Prod.snd h
        simp at this
      have hG0 : ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (0, false)).1 =
          ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (0, true)).1 := by
        rw [Equiv.trans_apply, Equiv.trans_apply, heU, heV, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hne.symm hVV]
      have hGk : ∀ k : Fin m, some k ≠ kc →
          ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (k.succ, false)).1 =
            ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (k.succ, true)).1 := by
        intro k hk
        have h12 := hkc k hk
        have hne12 : g (k.succ, false) ≠ g (k.succ, true) := fun h => by
          have := congrArg Prod.snd (g.injective h)
          simp at this
        have hfix : ∀ b : Bool, g (k.succ, b) ≠ (eV.1, !eV.2) := by
          intro b hb'
          -- the other end of the arc would be the lower standard end
          have hother : g (k.succ, !b) = eV := by
            have h1 : (g (k.succ, !b)).1 = eV.1 := by
              have : (g (k.succ, !b)).1 = (g (k.succ, b)).1 := by
                cases b
                · exact h12.symm
                · exact h12
              rw [this, hb']
            have h2 : (g (k.succ, !b)).2 = eV.2 := by
              have hdiff : g (k.succ, !b) ≠ g (k.succ, b) := fun h => by
                have := congrArg Prod.snd (g.injective h)
                simp at this
              by_contra hcon
              apply hdiff
              rw [hb']
              refine Prod.ext h1 ?_
              revert hcon
              generalize (g (k.succ, !b)).2 = x
              generalize eV.2 = y
              cases x <;> cases y <;> simp
            exact Prod.ext h1 h2
          exact hnotV k (!b) hother
        rw [Equiv.trans_apply, Equiv.trans_apply,
          Equiv.swap_apply_of_ne_of_ne (hnotU k false) (hfix false),
          Equiv.swap_apply_of_ne_of_ne (hnotU k true) (hfix true)]
        exact h12
      have h1 := EndWeight.weight_comp_equiv c₀ (endHeight a₁ ∘ Equiv.swap eU (eV.1, !eV.2))
        ((fun e : Fin m₁ × Bool => σ₁ e.1 e.2) ∘ Equiv.swap eU (eV.1, !eV.2))
        (g.trans (Equiv.swap eU (eV.1, !eV.2))) (hall _ hG0 hGk)
      have h2 : (endHeight a₁ ∘ Equiv.swap eU (eV.1, !eV.2)) ∘
          (g.trans (Equiv.swap eU (eV.1, !eV.2))) = endHeight a₁ ∘ g := by
        funext e
        simp
      have h3' : ((fun e : Fin m₁ × Bool => σ₁ e.1 e.2) ∘ Equiv.swap eU (eV.1, !eV.2)) ∘
          (g.trans (Equiv.swap eU (eV.1, !eV.2))) = (fun e : Fin m₁ × Bool => σ₁ e.1 e.2) ∘ g := by
        funext e
        simp
      rw [h2, h3'] at h1
      rw [← h1, W1]
    rw [hT2]
    rw [hY] at key
    linear_combination key

end Relations

end Skein
