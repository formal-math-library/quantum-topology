import Canon.Lemmas.Skein.Wall.CapWindows
import Canon.Lemmas.Skein.Wall.RealisationUnique

/-!
# The lines of an exchange of states

In the standard pictures of an exchange of states at the boundary of a surface the bands consist of
vertical segments over two straight lines, or over the line of the cap.

## Main definitions and results

* `Published3.Links.Tangles.strandLines`, `Published3.Links.Tangles.capLine`: the lines.
* `Published3.Links.Tangles.StandsOver`: bands which stand over a line.
* `Published3.Links.Tangles.standsOver_strandLines`, `Published3.Links.Tangles.standsOver_capLine`:
  the bands of the tangles of an exchange of states.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Skein Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The height of the middle line of the standard pictures of an exchange of states over a point of
the half-plane. -/
def exchangeHeight (y : EuclideanHalfSpace 2) : ℝ :=
  (1 - y.1 1) / 2 * Real.smoothTransition (1 - y.1 0)

/-- The transversal of the standard pictures over a point of the half-plane. -/
def exchangeFibre (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) (y : EuclideanHalfSpace 2) (s : ℝ) :
    F × ℝ :=
  (ψ y, f (exchangeHeight y + s / 4))

/-- The part `x₀ ≤ 5 / 2` of the half-ball of the standard pictures. -/
def exchangeZone (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) : Set (F × ℝ) :=
  Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})

/-- The lines under the two standard strands. -/
def strandLines : Set (EuclideanHalfSpace 2) :=
  {y | y.1 0 ≤ 5 / 2 ∧ y.1 1 ^ 2 = 1}

/-- The line under the standard cap. -/
def capLine : Set (EuclideanHalfSpace 2) :=
  {y | y.1 0 ≤ 5 / 2 ∧ y.1 1 ^ 2 + 2 * Real.smoothTransition (2 - y.1 0) = 1}

/-- In the part `x₀ ≤ 5 / 2` of the half-ball the bands `(c, a)` are the transversals of the
standard pictures over the points of `Y`. -/
structure StandsOver (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ) (Y : Set (EuclideanHalfSpace 2)) : Prop where
  exchangeFibre_of_mem : ∀ x, ∀ t ∈ coreDom (n := n) (m := m) x, core c a x t ∈ exchangeZone ψ f →
    ∃ y ∈ Y, ∀ s ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (t, s) = exchangeFibre ψ f y s
  exists_exchangeFibre : ∀ y ∈ Y, ∃ x, ∃ t ∈ coreDom (n := n) (m := m) x, ∀ s ∈ Icc (-1 : ℝ) 1,
    Sum.elim c a x (t, s) = exchangeFibre ψ f y s

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The upper strand stands over the line `x₁ = -1`. -/
theorem upperStrand_eq_exchangeFibre {v : ℝ} (hv : 0 ≤ v) (s : ℝ) :
    upperStrand ψ f (v, s) = exchangeFibre ψ f (halfPlanePt v (-1)) s := by
  refine Prod.ext rfl (congrArg f ?_)
  show Real.smoothTransition (1 - v) + s / 4 = exchangeHeight _ + s / 4
  rw [exchangeHeight, halfPlanePt_val_zero, halfPlanePt_val_one, max_eq_left hv]
  ring

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The lower strand stands over the line `x₁ = 1`. -/
theorem lowerStrand_eq_exchangeFibre (v s : ℝ) :
    lowerStrand ψ f (v, s) = exchangeFibre ψ f (halfPlanePt v 1) s := by
  refine Prod.ext rfl (congrArg f ?_)
  show s / 4 = exchangeHeight _ + s / 4
  rw [exchangeHeight, halfPlanePt_val_one]
  ring

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- **The standard strands** stand over two lines. -/
theorem standsOver_strandLines {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) : StandsOver ψ f c a strandLines where
  exchangeFibre_of_mem x t ht hmem := by
    rw [exchangeZone, image_halfBall_le_eq] at hmem
    obtain ⟨z, ⟨hz, hz52⟩, he⟩ := hmem
    have hv : z.1.1 ∈ Icc (0 : ℝ) (5 / 2) := ⟨hz.1, hz52⟩
    have hmem : ∀ b : ℝ, b ^ 2 = 1 → halfPlanePt z.1.1 b ∈ strandLines := fun b hb =>
      ⟨by rw [halfPlanePt_val_zero, max_eq_left hz.1]; exact hz52, hb⟩
    rcases x with i | j
    · exact absurd he.symm (h.closed_ne_halfChart i t (by simp) hz hz52)
    · rcases h.eq_of_eq_halfChart (p := (t, 0)) ⟨ht, by norm_num⟩ hz hz52 he.symm with
        ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
      · refine ⟨_, hmem (-1) (by norm_num), fun s hs => ?_⟩
        obtain rfl : t = _ := h1
        exact (h.upper' hv hs).trans (upperStrand_eq_exchangeFibre hz.1 s)
      · refine ⟨_, hmem 1 (by norm_num), fun s hs => ?_⟩
        obtain rfl : t = _ := h1
        exact (h.lower' hv hs).trans (lowerStrand_eq_exchangeFibre _ s)
  exists_exchangeFibre y hy := by
    have hv : y.1 0 ∈ Icc (0 : ℝ) (5 / 2) := ⟨y.2, hy.1⟩
    have hy' : ∀ b, y.1 1 = b → y = halfPlanePt (y.1 0) b := fun b hb =>
      halfPlane_ext (max_eq_left y.2).symm hb
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hy.2.trans (one_pow 2).symm) with h1 | h1
    · refine ⟨.inr jl, _, (h.fromEnd_lower_mem hv (s := 0) (by norm_num)).1, fun s hs => ?_⟩
      refine (h.lower' hv hs).trans ?_
      rw [lowerStrand_eq_exchangeFibre, ← hy' 1 h1]
    · refine ⟨.inr ju, _, (h.fromEnd_upper_mem hv (s := 0) (by norm_num)).1, fun s hs => ?_⟩
      refine (h.upper' hv hs).trans ?_
      rw [upperStrand_eq_exchangeFibre y.2, ← hy' (-1) h1]

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The middle lines of the standard pictures have heights between `0` and `1`. -/
theorem exchangeHeight_mem {y : EuclideanHalfSpace 2} (hy : |y.1 1| ≤ 1) :
    exchangeHeight y ∈ Icc (0 : ℝ) 1 := by
  have h1 := abs_le.1 hy
  have h2 := Real.smoothTransition.nonneg (1 - y.1 0)
  have h3 := Real.smoothTransition.le_one (1 - y.1 0)
  constructor <;> rw [exchangeHeight] <;> nlinarith

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The transversals of the standard pictures lie in the half-ball. -/
theorem exchangeFibre_mem_exchangeZone {y : EuclideanHalfSpace 2} (h0 : y.1 0 ≤ 5 / 2)
    (h1 : |y.1 1| ≤ 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    exchangeFibre ψ f y s ∈ exchangeZone ψ f := by
  have h2 := exchangeHeight_mem h1
  refine ⟨(y, exchangeHeight y + s / 4), ⟨⟨Fin.forall_fin_two.2 ⟨?_, h1.trans (by norm_num)⟩, ?_⟩,
    h0⟩, rfl⟩
  · rw [abs_of_nonneg y.2]
    linarith
  · constructor <;> linarith [h2.1, h2.2, hs.1, hs.2]

/-- **The standard cap** stands over its line. -/
theorem standsOver_capLine (hψ : Injective ψ) {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) {T₃ : StatedSurfaceTangle (𝓡∂ 2) F}
    (h₃ : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall)) {q : ℝ → ℝ} {n₃ m₃ : ℕ}
    {c₃ : Fin n₃ → ℝ × ℝ → F × ℝ} {a₃ : Fin m₃ → ℝ × ℝ → F × ℝ} {σ₃ : Fin m₃ → Bool → ℤˣ}
    {hp₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c₃ a₃} (hT₃ : T₃ = StatedTangle.ofParam hp₃ σ₃)
    (hcov : ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
      ∃ p, ∃ y ∈ Icc 0 (capPieceLen ju jl eu el μu μl p), ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ x (s, t) = capPieceMap ju jl eu el μu μl ψ f q c a p (y, t))
    (htr : ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      Sum.elim c₃ a₃ x (s, t) ∈ exchangeZone ψ f → Sum.elim c₃ a₃ x (s, t') ∈ exchangeZone ψ f) :
    StandsOver ψ f c₃ a₃ capLine := by
  have i0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hinj : Injective (Prod.map ψ f) :=
    hψ.prodMap (strictMono_of_deriv_pos h.height.2).injective
  have hB : bandSystemSet c₃ a₃ = T₃.1.1 := by rw [hT₃]; rfl
  -- the cap is flat
  have hflat : ∀ y ∈ capLine, |y.1 1| ≤ 1 ∧ exchangeHeight y = 0 := by
    intro y hy
    have h1 := Real.smoothTransition.nonneg (2 - y.1 0)
    have h2 := hy.2
    refine ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith), ?_⟩
    have h3 : 1 < y.1 0 := by
      by_contra! h4
      rw [Real.smoothTransition.one_of_one_le (by linarith)] at h2
      nlinarith [sq_nonneg (y.1 1)]
    rw [exchangeHeight, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  -- a point of the third tangle over a point of the half-disc
  have hcap : ∀ y : EuclideanHalfSpace 2, y.1 0 ≤ 5 / 2 → |y.1 1| ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      (ψ y, f t) ∈ T₃.1.1 → y ∈ capLine := by
    intro y h0 h1 t ht hy
    have hb : ((y, t) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall :=
      ⟨Fin.forall_fin_two.2 ⟨by rw [abs_of_nonneg y.2]; linarith, h1.trans (by norm_num)⟩,
        by constructor <;> linarith [ht.1, ht.2]⟩
    obtain ⟨p, hp, e⟩ := h₃.subset ⟨hy, (y, t), hb, rfl⟩
    obtain rfl : p = (y, t) := hinj e
    exact ⟨h0, by rw [sq]; exact hp.1.1⟩
  have hst : ∀ x, ∀ t ∈ coreDom (n := n₃) (m := m₃) x, core c₃ a₃ x t ∈ exchangeZone ψ f →
      ∃ y ∈ capLine, ∀ s ∈ Icc (-1 : ℝ) 1, Sum.elim c₃ a₃ x (t, s) = exchangeFibre ψ f y s := by
    intro x t ht hmem
    have hcore : core c₃ a₃ x t = Sum.elim c₃ a₃ x (t, 0) := by cases x <;> rfl
    have hx : core c₃ a₃ x t ∈ T₃.1.1 := by
      rw [← hB, hcore]
      exact mem_bandSystemSet_iff_elim.2 ⟨x, t, ht, 0, i0, rfl⟩
    obtain ⟨p, y, hy, he⟩ := hcov x t ht
    have h0 := hcore.trans (he 0 i0)
    rcases p with _ | k
    · set Q := q ((μu + μl) * (y - 1 / (8 * μu)))
      have e : ∀ s, capPieceMap (n := n) ju jl eu el μu μl ψ f q c a none (y, s) =
          (ψ (halfPlanePt (3 / 2 + Q ^ 2) (capCoord Q)), f (s / 4)) := fun s => rfl
      have hQ : halfPlanePt (3 / 2 + Q ^ 2) (capCoord Q) ∈ capLine := by
        obtain ⟨p, hp, hpe⟩ := hmem
        have e1 := congrArg Prod.fst (hpe.trans (h0.trans (e 0)))
        refine ⟨(congrArg (fun p : EuclideanHalfSpace 2 => p.1 0) (hψ e1)).symm.trans_le hp.2, ?_⟩
        rw [halfPlanePt_val_zero, halfPlanePt_val_one, max_eq_left (by positivity), capCoord_sq,
          capProfile]
        ring_nf
      refine ⟨_, hQ, fun s hs => ((he s hs).trans (e s)).trans ?_⟩
      rw [exchangeFibre, (hflat _ hQ).2, zero_add]
    · have hk := h.capPieceStart_add_mem k hy
      have e : core c a k (capPieceStart ju jl eu el μu μl k + y) = core c₃ a₃ x t := by
        rw [h0]
        cases k <;> rfl
      obtain ⟨y', hy', hs'⟩ := (standsOver_strandLines h).exchangeFibre_of_mem k _ hk (e ▸ hmem)
      have hy1 : |y'.1 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact hy'.2.le)
      refine ⟨y', hcap y' hy'.1 hy1 _ (exchangeHeight_mem hy1) ?_, fun s hs =>
        (he s hs).trans (hs' s hs)⟩
      have := (hs' 0 i0).symm.trans (h0.symm)
      rw [exchangeFibre, zero_div, add_zero] at this
      exact this ▸ hx
  refine ⟨hst, fun y hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := hflat y hy
  have hz := exchangeFibre_mem_exchangeZone (ψ := ψ) (f := f) hy.1 hy1 i0
  have hmem : exchangeFibre ψ f y 0 ∈ T₃.1.1 := by
    refine (h₃.symm.subset ⟨(y, 0), ⟨⟨by rw [← sq]; exact hy.2, by norm_num⟩, ?_⟩, ?_⟩).1
    · exact ⟨Fin.forall_fin_two.2 ⟨by rw [abs_of_nonneg y.2]; linarith [hy.1],
        hy1.trans (by norm_num)⟩, by norm_num⟩
    · rw [exchangeFibre, hy2]
      norm_num
  rw [← hB] at hmem
  obtain ⟨x, t, ht, s, hs, e⟩ := mem_bandSystemSet_iff_elim.1 hmem
  obtain ⟨y', hy', he⟩ := hst x t ht (by
    have := htr x t ht s hs 0 i0 (e ▸ hz)
    cases x <;> exact this)
  obtain rfl : y' = y := hψ (congrArg Prod.fst ((he s hs).symm.trans e))
  exact ⟨x, t, ht, he⟩

end Published3.Links.Tangles
