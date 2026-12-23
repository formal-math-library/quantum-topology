/-
The numbers of turns of the three tangles of a skein triple.
-/
import Canon.Lemmas.Skein.ArcTurns

/-!
# The number of turns and the skein relation

Let `(T₊, T₀, T∞)` be a skein triple of boundary tangles each of which has two ends over the
point `x` and no other ends, and let `g` be a continuous function without zeros on the surface.
Then the numbers of turns of the three arcs with respect to `g` add up to a multiple of three.

The arc of `T₊` passes through the ball of the crossing twice, once or not at all.  If it does
not, the three arcs coincide.  If it passes once, the other strand lies on a closed component,
and the arcs of the two smoothings run round this component in the two opposite directions, so
that the sum of their numbers of turns is twice that of `T₊`.  If it passes twice, one of the
two smoothings cuts out the piece of the arc between the two passages, and the other runs
through it backwards; the sum of the numbers of turns of the second one and of `T₊` is twice
that of the first one.

## Main statements

* `Skein.crossingRibbon`: the two ribbons of the standard crossing, as one family.
* `Skein.LogJoined.of_two_strands`, `Skein.LogJoined.of_strand_annulus`: the chains of pieces
  of a smoothing.
* `Skein.IsTangleParam.exists_arcStrand`, `Skein.IsTangleParam.exists_annulusStrand`: the piece
  of a rectangle, respectively of an annulus, which is a strand of the crossing.
* `Skein.StatedTangle.IsSkeinTriple.isArcTurns_add`: the sum of the three numbers of turns is a
  multiple of three.
-/

open scoped Manifold ContDiff Real
open Set

noncomputable section

namespace Skein

/-! ### The two ribbons of the crossing -/

/-- The two ribbons of the standard crossing, as one family: the upper ribbon for `false` and
the lower ribbon for `true`. -/
def crossingRibbon (β : Bool) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  bif β then underRibbon else overRibbon

/-- The ribbons of the crossing are continuous. -/
theorem continuous_crossingRibbon (β : Bool) : Continuous (crossingRibbon β) := by
  have := Real.smoothTransition.continuous
  cases β
  · change Continuous overRibbon
    unfold overRibbon hill
    fun_prop
  · change Continuous underRibbon
    unfold underRibbon hill
    fun_prop

/-- The rectangle `[-3, 3] × [-1, 1]` of each ribbon lies in the standard ball. -/
theorem crossingRibbon_mem_standardBall (β : Bool) {p : ℝ × ℝ}
    (hp : p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : crossingRibbon β p ∈ standardBall := by
  cases β
  · exact overRibbon_mem_standardBall hp
  · exact underRibbon_mem_standardBall hp

/-- The parametrisation of the upper ribbon is injective. -/
theorem overRibbon_injective : Function.Injective overRibbon := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [overRibbon_apply_zero, overRibbon_apply_two] at h0 h2
  rw [h0] at h2
  exact Prod.ext h0 (by linarith)

/-- The parametrisation of the lower ribbon is injective. -/
theorem underRibbon_injective : Function.Injective underRibbon := by
  intro p q h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [underRibbon_apply_one, underRibbon_apply_two] at h1 h2
  rw [h1] at h2
  exact Prod.ext h1 (by linarith)

/-- The upper and the lower ribbon of the standard crossing are disjoint. -/
theorem overRibbon_ne_underRibbon {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1)
    (hq : q.2 ∈ Icc (-1 : ℝ) 1) : overRibbon p ≠ underRibbon q := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [overRibbon_apply_zero, overRibbon_apply_one, overRibbon_apply_two,
    underRibbon_apply_zero, underRibbon_apply_one, underRibbon_apply_two] at h0 h1 h2
  rw [h0, ← h1, hill_zero] at h2
  linarith [hp.1, hq.2]

/-- The ribbons of the crossing are injective. -/
theorem crossingRibbon_injective (β : Bool) : Function.Injective (crossingRibbon β) := by
  cases β
  · exact overRibbon_injective
  · exact underRibbon_injective

/-- The two ribbons of the crossing are disjoint. -/
theorem crossingRibbon_ne_not (β : Bool) {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1)
    (hq : q.2 ∈ Icc (-1 : ℝ) 1) : crossingRibbon β p ≠ crossingRibbon (!β) q := by
  cases β
  · exact overRibbon_ne_underRibbon hp hq
  · exact (overRibbon_ne_underRibbon hq hp).symm

/-- Inside the standard ball the standard crossing is the union of the rectangles
`[-3, 3] × [-1, 1]` of its two ribbons. -/
theorem ribbonCrossing_inter_standardBall_eq_iUnion :
    ribbonCrossing ∩ standardBall =
      ⋃ β, crossingRibbon β '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [ribbonCrossing_inter_standardBall]
  ext p
  simp only [mem_union, mem_iUnion, Bool.exists_bool]
  rfl

/-- The two ends of each ribbon of the crossing lie on the `0`-smoothing. -/
theorem crossingRibbon_end_mem_zero (β : Bool) {x s : ℝ} (hx : x = 3 ∨ x = -3)
    (hs : s ∈ Icc (-1 : ℝ) 1) : crossingRibbon β (x, s) ∈ ribbonASmoothing ∩ standardBall := by
  cases β
  · exact overRibbon_end_mem_zero hx hs
  · exact underRibbon_end_mem_zero hx hs

/-- The two ends of each ribbon of the crossing lie on the `∞`-smoothing. -/
theorem crossingRibbon_end_mem_infty (β : Bool) {x s : ℝ} (hx : x = 3 ∨ x = -3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossingRibbon β (x, s) ∈ ribbonBSmoothing ∩ standardBall := by
  cases β
  · exact overRibbon_end_mem_infty hx hs
  · exact underRibbon_end_mem_infty hx hs

/-- The `0`-smoothing joins the end `x` of each ribbon of the crossing to the end `-x` of the
other ribbon. -/
theorem exists_isPreconnected_zeroSmoothing_crossingRibbon (β : Bool) {x : ℝ}
    (hx : x = 3 ∨ x = -3) :
    ∃ Z ⊆ ribbonASmoothing ∩ standardBall, IsPreconnected Z ∧ crossingRibbon β (x, 0) ∈ Z ∧
      crossingRibbon (!β) (-x, 0) ∈ Z := by
  cases β
  · exact exists_isPreconnected_ribbonASmoothing hx
  · have hx' : -x = 3 ∨ -x = -3 := by rcases hx with rfl | rfl <;> norm_num
    obtain ⟨Z, hZ, hZc, h1, h2⟩ := exists_isPreconnected_ribbonASmoothing hx'
    rw [neg_neg] at h2
    exact ⟨Z, hZ, hZc, h2, h1⟩

/-- The `∞`-smoothing joins the end `x` of each ribbon of the crossing to the end `x` of the
other ribbon. -/
theorem exists_isPreconnected_inftySmoothing_crossingRibbon (β : Bool) {x : ℝ}
    (hx : x = 3 ∨ x = -3) :
    ∃ Z ⊆ ribbonBSmoothing ∩ standardBall, IsPreconnected Z ∧ crossingRibbon β (x, 0) ∈ Z ∧
      crossingRibbon (!β) (x, 0) ∈ Z := by
  cases β
  · exact exists_isPreconnected_ribbonBSmoothing hx
  · obtain ⟨Z, hZ, hZc, h1, h2⟩ := exists_isPreconnected_ribbonBSmoothing hx
    exact ⟨Z, hZ, hZc, h2, h1⟩

/-! ### The chains of pieces of a smoothing -/

section Chains

variable {Y : Type*} [TopologicalSpace Y] {G : Y → ℂ} {B : Set Y} {y₀ y₁ : Y} {P Q : ℝ → Y}
  {lF lG : ℝ → ℂ} {xF xG ς : ℝ} {d₁ d₂ d₃ W : ℂ}

/-- **A smoothing of a crossing of two strands of one arc.**  The arc runs from `y₀` to the end
`P xF` of the first strand, from its other end `P (-xF)` to the end `Q xG` of the second strand,
and from its other end `Q (-xG)` to `y₁`; the smoothing joins each end `P x` of the first strand
to the end `Q (ς x)` of the second.  Then `y₀` and `y₁` are joined: directly through the
smoothing if `ς xF = -xG`, and through the smoothing, backwards along the middle piece of the
arc and through the smoothing again if `ς xF = xG`. -/
theorem LogJoined.of_two_strands (hxG : xG = 3 ∨ xG = -3) (hς : ς * xF = xG ∨ ς * xF = -xG)
    (h₁ : LogJoined G B y₀ (P xF) d₁) (h₂ : LogJoined G B (P (-xF)) (Q xG) d₂)
    (h₃ : LogJoined G B (Q (-xG)) y₁ d₃)
    (hm : ∀ x : ℝ, x = xF ∨ x = -xF → LogJoined G B (P x) (Q (ς * x)) (lG (ς * x) - lF x)) :
    ∃ δ : ℂ, LogJoined G B y₀ y₁ δ ∧
      (ς * xF = -xG → δ = d₁ + (lG (-xG) - lF xF) + d₃) ∧
      (ς * xF = xG → δ = d₁ + (lG xG - lF xF) - d₂ + (lG (-xG) - lF (-xF)) + d₃) := by
  have hne : xG ≠ -xG := by rcases hxG with rfl | rfl <;> norm_num
  have e1 := hm xF (Or.inl rfl)
  rcases hς with h | h
  · have e2 := hm (-xF) (Or.inr rfl)
    have h' : ς * -xF = -xG := by rw [mul_neg, h]
    rw [h] at e1
    rw [h'] at e2
    exact ⟨_, (((h₁.trans e1).trans h₂.symm).trans e2).trans h₃,
      fun hh => absurd (h.symm.trans hh) hne, fun _ => by ring⟩
  · rw [h] at e1
    exact ⟨_, (h₁.trans e1).trans h₃, fun _ => rfl, fun hh => absurd (hh.symm.trans h) hne⟩

/-- **A smoothing of a crossing of a strand of an arc with a strand of a closed component.**  The
arc runs from `y₀` to the end `P xF` of its strand and from the other end `P (-xF)` to `y₁`; the
closed component runs outside the crossing from the end `Q (-xG)` of its strand to the end
`Q xG`; the smoothing joins each end `P x` of the first strand to the end `Q (ς x)` of the
second.  Then `y₀` and `y₁` are joined, round the closed component in one of its two
directions. -/
theorem LogJoined.of_strand_annulus (hxG : xG = 3 ∨ xG = -3)
    (hς : ς * xF = xG ∨ ς * xF = -xG) (h₁ : LogJoined G B y₀ (P xF) d₁)
    (h₃ : LogJoined G B (P (-xF)) y₁ d₃) (hW : LogJoined G B (Q (-xG)) (Q xG) W)
    (hm : ∀ x : ℝ, x = xF ∨ x = -xF → LogJoined G B (P x) (Q (ς * x)) (lG (ς * x) - lF x)) :
    ∃ δ : ℂ, LogJoined G B y₀ y₁ δ ∧
      (ς * xF = xG → δ = d₁ + (lG xG - lF xF) - W - (lG (-xG) - lF (-xF)) + d₃) ∧
      (ς * xF = -xG → δ = d₁ + (lG (-xG) - lF xF) + W - (lG xG - lF (-xF)) + d₃) := by
  have hne : xG ≠ -xG := by rcases hxG with rfl | rfl <;> norm_num
  have e1 := hm xF (Or.inl rfl)
  have e2 := hm (-xF) (Or.inr rfl)
  rcases hς with h | h
  · have h' : ς * -xF = -xG := by rw [mul_neg, h]
    rw [h] at e1
    rw [h'] at e2
    exact ⟨_, (((h₁.trans e1).trans hW.symm).trans e2.symm).trans h₃, fun _ => by ring,
      fun hh => absurd (h.symm.trans hh) hne⟩
  · have h' : ς * -xF = xG := by rw [mul_neg, h, neg_neg]
    rw [h] at e1
    rw [h'] at e2
    exact ⟨_, (((h₁.trans e1).trans hW).trans e2.symm).trans h₃,
      fun hh => absurd (hh.symm.trans h) hne, fun _ => by ring⟩

end Chains

/-! ### The strands of the crossing on the components of the tangle -/

/-- The parameters `t₀ + cc * t`, `-3 ≤ t ≤ 3`, of a strand form an interval `[lo, hi]`, and the
strand is run through from `lo` to `hi` as `t` runs from `x` to `-x`, where `x` is `3` or
`-3`. -/
theorem exists_strandBounds {t₀ cc : ℝ} (hcc : cc ≠ 0) :
    ∃ lo hi x : ℝ, lo < hi ∧ (x = 3 ∨ x = -3) ∧ lo = t₀ + cc * x ∧ hi = t₀ + cc * -x ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, t₀ + cc * t ∈ Icc lo hi) ∧
      (∀ t ∈ Ioo (-3 : ℝ) 3, t₀ + cc * t ∈ Ioo lo hi) ∧
      (∀ u ∈ Icc lo hi, ∃ t ∈ Icc (-3 : ℝ) 3, u = t₀ + cc * t) ∧
      ∀ u ∈ Ioo lo hi, ∃ t ∈ Ioo (-3 : ℝ) 3, u = t₀ + cc * t := by
  have hdiv : ∀ u : ℝ, u = t₀ + cc * ((u - t₀) / cc) := fun u => by
    rw [mul_div_cancel₀ _ hcc]
    ring
  rcases lt_or_gt_of_ne hcc with hc | hc
  · refine ⟨t₀ + cc * 3, t₀ + cc * -3, 3, by linarith, Or.inl rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro t ht
      constructor <;> nlinarith [ht.1, ht.2]
    · intro t ht
      constructor <;> nlinarith [ht.1, ht.2]
    · intro u hu
      have h := hdiv u
      refine ⟨(u - t₀) / cc, ⟨?_, ?_⟩, h⟩
      · by_contra hlt
        rw [not_le] at hlt
        nlinarith [hu.1, hu.2]
      · by_contra hlt
        rw [not_le] at hlt
        nlinarith [hu.1, hu.2]
    · intro u hu
      have h := hdiv u
      refine ⟨(u - t₀) / cc, ⟨?_, ?_⟩, h⟩
      · by_contra hlt
        rw [not_lt] at hlt
        nlinarith [hu.1, hu.2]
      · by_contra hlt
        rw [not_lt] at hlt
        nlinarith [hu.1, hu.2]
  · refine ⟨t₀ + cc * -3, t₀ + cc * 3, -3, by linarith, Or.inr rfl, rfl, by norm_num,
      ?_, ?_, ?_, ?_⟩
    · intro t ht
      constructor <;> nlinarith [ht.1, ht.2]
    · intro t ht
      constructor <;> nlinarith [ht.1, ht.2]
    · intro u hu
      have h := hdiv u
      refine ⟨(u - t₀) / cc, ⟨?_, ?_⟩, h⟩
      · by_contra hlt
        rw [not_le] at hlt
        nlinarith [hu.1, hu.2]
      · by_contra hlt
        rw [not_le] at hlt
        nlinarith [hu.1, hu.2]
    · intro u hu
      have h := hdiv u
      refine ⟨(u - t₀) / cc, ⟨?_, ?_⟩, h⟩
      · by_contra hlt
        rw [not_lt] at hlt
        nlinarith [hu.1, hu.2]
      · by_contra hlt
        rw [not_lt] at hlt
        nlinarith [hu.1, hu.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

section Strands

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {g : S → ℂ}

/-- **A strand of the crossing on a rectangle.**  Let the strand `σ` be, through `φ`, a
lengthwise piece of the rectangle `a j`.  Then its middle line is the piece `lo ≤ t ≤ hi` of
the middle line of the rectangle, run through from the end `σ (x, 0)` to the end `σ (-x, 0)`,
where `x` is `3` or `-3`; the other points of the middle line of the rectangle do not lie on the
strand away from its two ends; and a continuous logarithm of `g` along the middle line of the
rectangle changes between `lo` and `hi` as every continuous logarithm along the strand does. -/
theorem IsTangleParam.exists_arcStrand (hpar : IsTangleParam I X c a) {j : Fin m}
    {t₀ cc e : ℝ} (hcc : cc ≠ 0) (he : |e| = 1)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 ≤ t₀ + cc * t ∧ t₀ + cc * t ≤ 1 ∧ a j (t₀ + cc * t, e * s) = φ (σ (t, s))) :
    ∃ lo hi x : ℝ, 0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧ (x = 3 ∨ x = -3) ∧
      a j (lo, 0) = φ (σ (x, 0)) ∧ a j (hi, 0) = φ (σ (-x, 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        a j (t, 0) = φ (σ (t', s')) → t ∈ Ioo lo hi) ∧
      (∀ t ∈ Icc lo hi, ∃ t' ∈ Icc (-3 : ℝ) 3, a j (t, 0) = φ (σ (t', 0))) ∧
      ∀ l lσ : ℝ → ℂ, ContinuousOn l (Icc 0 1) → ContinuousOn lσ (Icc (-3) 3) →
        (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (l t) = g (a j (t, 0)).1) →
        (∀ t ∈ Icc (-3 : ℝ) 3, Complex.exp (lσ t) = g (φ (σ (t, 0))).1) →
        l hi - l lo = lσ (-x) - lσ x := by
  obtain ⟨lo, hi, x, hlohi, hx, rfl, rfl, -, hIoo, hsurj, -⟩ :=
    exists_strandBounds (t₀ := t₀) hcc
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hnx3 : -x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hpt : ∀ t ∈ Icc (-3 : ℝ) 3, a j (t₀ + cc * t, 0) = φ (σ (t, 0)) := by
    intro t ht
    have := (hσ t ht 0 h0).2.2
    rwa [mul_zero] at this
  have hmem : ∀ t ∈ Icc (-3 : ℝ) 3, t₀ + cc * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(hσ t ht 0 h0).1, (hσ t ht 0 h0).2.1⟩
  refine ⟨t₀ + cc * x, t₀ + cc * -x, x, (hmem x hx3).1, hlohi, (hmem (-x) hnx3).2, hx,
    hpt x hx3, hpt (-x) hnx3, ?_, ?_, ?_⟩
  · intro t ht t' ht' s' hs' heq
    have ht'' : t' ∈ Icc (-3 : ℝ) 3 := ⟨ht'.1.le, ht'.2.le⟩
    obtain ⟨h1, h2, h3⟩ := hσ t' ht'' s' hs'
    have hes : e * s' ∈ Icc (-1 : ℝ) 1 := by
      have : |e * s'| ≤ 1 := by
        rw [abs_mul, he, one_mul]
        exact abs_le.mpr hs'
      exact abs_le.mp this
    have hpp := (hpar.1.2.2.2.1 j j (t, 0) ⟨ht, h0⟩ (t₀ + cc * t', e * s') ⟨⟨h1, h2⟩, hes⟩
      (heq.trans h3.symm)).2
    have ht1 : t = t₀ + cc * t' := congrArg Prod.fst hpp
    rw [ht1]
    exact hIoo t' ht'
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := hsurj t ht
    exact ⟨t', ht', hpt t' ht'⟩
  · intro l lσ hl hlσ hexp hexpσ
    have hc : ContinuousOn (fun t => l (t₀ + cc * t)) (Icc (-3 : ℝ) 3) :=
      hl.comp (by fun_prop) hmem
    exact Complex.log_sub_log_eq_of_isPreconnected isPreconnected_Icc hc hlσ
      (fun t ht => by rw [hexp _ (hmem t ht), hexpσ t ht, hpt t ht]) hx3 hnx3

/-- **A strand of the crossing on an annulus.**  Let the strand `σ` be, through `φ`, a
lengthwise piece of the annulus `c i`, on which `φ ∘ σ` is injective.  Then the middle line of
the annulus has a piece `hi ≤ u ≤ lo + 1` which runs from the end `σ (-x, 0)` of the strand to
its end `σ (x, 0)`, where `x` is `3` or `-3`, and which does not meet the strand away from its
two ends. -/
theorem IsTangleParam.exists_annulusStrand (hpar : IsTangleParam I X c a) {i : Fin n}
    {t₀ cc e : ℝ} (hcc : cc ≠ 0) (he : |e| = 1)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c i (t₀ + cc * t, e * s) = φ (σ (t, s)))
    (hinj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3,
      φ (σ (t, 0)) = φ (σ (t', 0)) → t = t') :
    ∃ lo hi x : ℝ, hi ≤ lo + 1 ∧ (x = 3 ∨ x = -3) ∧ c i (lo + 1, 0) = φ (σ (x, 0)) ∧
      c i (hi, 0) = φ (σ (-x, 0)) ∧
      ∀ u ∈ Icc hi (lo + 1), ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        c i (u, 0) ≠ φ (σ (t', s')) := by
  obtain ⟨lo, hi, x, hlohi, hx, rfl, rfl, -, hIoo, -, hsurj⟩ :=
    exists_strandBounds (t₀ := t₀) hcc
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hnx3 : -x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  have hpt : ∀ t ∈ Icc (-3 : ℝ) 3, c i (t₀ + cc * t, 0) = φ (σ (t, 0)) := by
    intro t ht
    have := hσ t ht 0 h0
    rwa [mul_zero] at this
  have hper : ∀ u : ℝ, c i (u + 1, 0) = c i (u, 0) := fun u => hpar.1.1.2.1 i u 0
  refine ⟨t₀ + cc * x, t₀ + cc * -x, x, ?_, hx, (hper _).trans (hpt x hx3), hpt (-x) hnx3, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, ht, htu⟩ := hsurj (t₀ + cc * x + 1) ⟨by linarith, hlt⟩
    have h1 : c i (t₀ + cc * x + 1, 0) = φ (σ (t, 0)) := by
      rw [htu]
      exact hpt t ⟨ht.1.le, ht.2.le⟩
    have h2 : φ (σ (t, 0)) = φ (σ (x, 0)) := by rw [← h1, hper, hpt x hx3]
    have h3 := hinj t ⟨ht.1.le, ht.2.le⟩ x hx3 h2
    rcases hx with rfl | rfl
    · exact absurd h3 ht.2.ne
    · exact absurd h3 ht.1.ne'
  · intro u hu t' ht' s' hs' heq
    have hes : |e * s'| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.mpr hs'
    have h3 := hσ t' ⟨ht'.1.le, ht'.2.le⟩ s' hs'
    obtain ⟨-, -, k, hk⟩ := hpar.1.1.2.2.2.1 i i u 0 (t₀ + cc * t') (e * s') (by simp) hes
      (heq.trans h3.symm)
    have hm := hIoo t' ht'
    rw [hk] at hm
    have hk1 : (k : ℝ) < 0 := by linarith [hm.2, hu.1]
    have hk2 : (-1 : ℝ) < k := by linarith [hm.1, hu.2]
    have hk1' : k < 0 := by exact_mod_cast hk1
    have hk2' : -1 < k := by exact_mod_cast hk2
    omega

end Strands

/-! ### The skein triple -/

section Triple

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] {g : S → ℂ} {x : S}

/-- **The numbers of turns of a skein triple add up to a multiple of three.**  Let
`(T₊, T₀, T∞)` be a skein triple of boundary tangles whose arcs over the point `x` make `Np`,
`N0` and `Ni` turns with respect to a continuous function `g` without zeros.  Then
`Np + N0 + Ni` is a multiple of three. -/
theorem StatedTangle.IsSkeinTriple.isArcTurns_add {o : Manifold.Orientation I S}
    {Tp T0 Ti : StatedTangle I X L} (h : StatedTangle.IsSkeinTriple o Tp T0 Ti)
    (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0) {Np N0 Ni : ℤ} (hNp : Tp.IsArcTurns g x Np)
    (hN0 : T0.IsArcTurns g x N0) (hNi : Ti.IsArcTurns g x Ni) :
    ∃ k : ℤ, Np + N0 + Ni = 3 * k := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hpar, hB, hover, hunder⟩, hp, h0, hi, hout0, houti, he0, hei⟩ := h
  obtain ⟨e, -, -, -, hF, -⟩ := id hNp
  have hF0 : T0.HasTwoEnds x e := (StatedTangle.hasTwoEnds_congr he0).1 hF
  have hFi : Ti.HasTwoEnds x e := (StatedTangle.hasTwoEnds_congr hei).1 hF
  obtain ⟨j, b, hj, hb0, hb1⟩ := hF.exists_arc hpar hB
  obtain ⟨l, hl, hlexp⟩ := hpar.exists_coreLog hg hg0 j
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- it is enough to join the two ends in the two smoothings
  suffices key : ∃ δ0 δi : ℂ,
      LogJoined (fun p => g p.1) T0.1.1 (a j (0, 0)) (a j (1, 0)) δ0 ∧
      LogJoined (fun p => g p.1) Ti.1.1 (a j (0, 0)) (a j (1, 0)) δi ∧
      (l 1 - l 0 + δ0 + δi = 3 * (l 1 - l 0) ∨ l 1 - l 0 + δ0 + δi = 3 * δ0 ∨
        l 1 - l 0 + δ0 + δi = 3 * δi) by
    obtain ⟨δ0, δi, hJ0, hJi, hsum⟩ := key
    have hJp : LogJoined (fun p => g p.1) Tp.1.1 (a j (0, 0)) (a j (1, 0)) (l 1 - l 0) := by
      refine hpar.logJoined_core j le_rfl zero_le_one le_rfl (fun t ht => ?_) hl hlexp
      rw [hB]
      exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨ht, hz⟩, rfl⟩)
    have ep := hNp.eq_of_core hF hb0 hb1 hJp
    have e0 := hN0.eq_of_core hF0 hb0 hb1 hJ0
    have ei := hNi.eq_of_core hFi hb0 hb1 hJi
    have hs : (bif b then -1 else 1 : ℂ) * (2 * π * Complex.I) ≠ 0 :=
      mul_ne_zero (by cases b <;> simp) Complex.two_pi_I_ne_zero
    have fin : ∀ (N : ℤ) (δ : ℂ), δ = (bif b then -1 else 1) * (N * (2 * π * Complex.I)) →
        l 1 - l 0 + δ0 + δi = 3 * δ → ∃ k : ℤ, Np + N0 + Ni = 3 * k := by
      intro N δ hδ hsum'
      refine ⟨N, ?_⟩
      have hc : (bif b then -1 else 1 : ℂ) * (2 * π * Complex.I) * ((Np + N0 + Ni : ℤ) : ℂ) =
          (bif b then -1 else 1 : ℂ) * (2 * π * Complex.I) * ((3 * N : ℤ) : ℂ) := by
        push_cast
        linear_combination hsum' - ep - e0 - ei + 3 * hδ
      exact_mod_cast mul_left_cancel₀ hs hc
    rcases hsum with hs' | hs' | hs'
    · exact fin Np _ ep hs'
    · exact fin N0 _ e0 hs'
    · exact fin Ni _ ei hs'
  -- the two smoothings inside the ball, and the three tangles outside
  have hmem0 : ∀ p ∈ ribbonASmoothing ∩ standardBall, φ p ∈ T0.1.1 := by
    intro p hp'
    have hmem : φ p ∈ T0.1.1 ∩ φ '' standardBall := h0 ▸ mem_image_of_mem φ hp'
    exact hmem.1
  have hmemi : ∀ p ∈ ribbonBSmoothing ∩ standardBall, φ p ∈ Ti.1.1 := by
    intro p hp'
    have hmem : φ p ∈ Ti.1.1 ∩ φ '' standardBall := hi ▸ mem_image_of_mem φ hp'
    exact hmem.1
  have hK : ∀ y ∈ bandSystemSet c a,
      (∀ β : Bool, ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        y ≠ φ (crossingRibbon β (t, s))) → y ∈ T0.1.1 ∧ y ∈ Ti.1.1 := by
    intro y hy hno
    by_cases hyC : y ∈ φ '' standardBall
    · have hmem : y ∈ Tp.1.1 ∩ φ '' standardBall := ⟨hB ▸ hy, hyC⟩
      rw [hp, ribbonCrossing_inter_standardBall_eq_iUnion] at hmem
      obtain ⟨q, hq, rfl⟩ := hmem
      obtain ⟨β, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hq
      have ht3 : t = 3 ∨ t = -3 := by
        by_contra hne
        push Not at hne
        exact hno β t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.2), lt_of_le_of_ne ht.2 hne.1⟩ s hs rfl
      exact ⟨hmem0 _ (crossingRibbon_end_mem_zero β ht3 hs),
        hmemi _ (crossingRibbon_end_mem_infty β ht3 hs)⟩
    · have hmem : y ∈ Tp.1.1 \ φ '' standardBall := ⟨hB ▸ hy, hyC⟩
      exact ⟨(hout0 ▸ hmem).1, (houti ▸ hmem).1⟩
  -- a logarithm on the ball
  have h0ball : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by simp
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 3)) standardBall := by
    intro p hp' u v hu hv huv k
    have h1 := abs_le.1 (hp' k)
    have e' : (u • (0 : EuclideanSpace ℝ (Fin 3)) + v • p) k = v * p k := by simp
    rw [e', abs_le]
    constructor <;> nlinarith
  obtain ⟨Λ, hΛ, hΛexp⟩ := Complex.exists_continuousOn_log_of_starConvex hstar h0ball
    (F := fun p => g (φ p).1)
    (hg.comp (continuous_fst.comp hφ.1.continuous)).continuousOn (fun p _ => hg0 _)
  have hrib : ∀ (β : Bool), ∀ t ∈ Icc (-3 : ℝ) 3, crossingRibbon β (t, 0) ∈ standardBall :=
    fun β t ht => crossingRibbon_mem_standardBall β ⟨ht, hz⟩
  have hlogc : ∀ β : Bool,
      ContinuousOn (fun t : ℝ => Λ (crossingRibbon β (t, 0))) (Icc (-3) 3) := fun β =>
    hΛ.comp ((continuous_crossingRibbon β).comp (by fun_prop)).continuousOn (hrib β)
  have hloge : ∀ β : Bool, ∀ t ∈ Icc (-3 : ℝ) 3,
      Complex.exp (Λ (crossingRibbon β (t, 0))) = g (φ (crossingRibbon β (t, 0))).1 :=
    fun β t ht => hΛexp _ (hrib β t ht)
  have hinj : ∀ β : Bool, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3,
      φ (crossingRibbon β (t, 0)) = φ (crossingRibbon β (t', 0)) → t = t' := by
    intro β t ht t' ht' heq
    have := crossingRibbon_injective β (hφ.2.2 (hrib β t ht) (hrib β t' ht') heq)
    exact congrArg Prod.fst this
  -- the smoothings join the ends of the two strands
  have hZ0 : ∀ (β : Bool) (x : ℝ), x = 3 ∨ x = -3 →
      LogJoined (fun p => g p.1) T0.1.1 (φ (crossingRibbon β (x, 0)))
        (φ (crossingRibbon (!β) (-1 * x, 0)))
        (Λ (crossingRibbon (!β) (-1 * x, 0)) - Λ (crossingRibbon β (x, 0))) := by
    intro β x hx
    obtain ⟨Z, hZ, hZc, hZ1, hZ2⟩ := exists_isPreconnected_zeroSmoothing_crossingRibbon β hx
    rw [neg_one_mul]
    refine LogJoined.of_piece hZc hφ.1.continuous.continuousOn ?_
      (hΛ.mono fun p hp' => (hZ hp').2) (fun p hp' => hΛexp p (hZ hp').2) hZ1 hZ2
    rintro _ ⟨p, hp', rfl⟩
    exact hmem0 p (hZ hp')
  have hZi : ∀ (β : Bool) (x : ℝ), x = 3 ∨ x = -3 →
      LogJoined (fun p => g p.1) Ti.1.1 (φ (crossingRibbon β (x, 0)))
        (φ (crossingRibbon (!β) (1 * x, 0)))
        (Λ (crossingRibbon (!β) (1 * x, 0)) - Λ (crossingRibbon β (x, 0))) := by
    intro β x hx
    obtain ⟨Z, hZ, hZc, hZ1, hZ2⟩ := exists_isPreconnected_inftySmoothing_crossingRibbon β hx
    rw [one_mul]
    refine LogJoined.of_piece hZc hφ.1.continuous.continuousOn ?_
      (hΛ.mono fun p hp' => (hZ hp').2) (fun p hp' => hΛexp p (hZ hp').2) hZ1 hZ2
    rintro _ ⟨p, hp', rfl⟩
    exact hmemi p (hZ hp')
  -- a strand on an annulus does not meet the rectangles, and conversely
  have hann : ∀ (β : Bool) {i : Fin n} {t₀ cc e : ℝ}, |e| = 1 →
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        c i (t₀ + cc * t, e * s) = φ (crossingRibbon β (t, s))) →
      ∀ y ∈ arcBandSet a, ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        y ≠ φ (crossingRibbon β (t', s')) := by
    intro β i t₀ cc e he hσ y hy t' ht' s' hs' heq
    refine Set.disjoint_left.1 hpar.1.2.2.2.2.2 ?_ hy
    rw [heq, ← hσ t' ⟨ht'.1.le, ht'.2.le⟩ s' hs']
    refine ⟨i, _, _, ?_, rfl⟩
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs'
  have harcS : ∀ (β : Bool) {j' : Fin m} {t₀ cc e : ℝ}, |e| = 1 →
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ t₀ + cc * t ∧ t₀ + cc * t ≤ 1 ∧
        a j' (t₀ + cc * t, e * s) = φ (crossingRibbon β (t, s))) →
      ∀ y ∈ bandSet c, ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        y ≠ φ (crossingRibbon β (t', s')) := by
    intro β j' t₀ cc e he hσ y hy t' ht' s' hs' heq
    refine Set.disjoint_left.1 hpar.1.2.2.2.2.2 hy ?_
    obtain ⟨h1, h2, h3⟩ := hσ t' ⟨ht'.1.le, ht'.2.le⟩ s' hs'
    rw [heq, ← h3]
    refine mem_iUnion.2 ⟨j', _, ⟨⟨h1, h2⟩, ?_⟩, rfl⟩
    have : |e * s'| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.mpr hs'
    exact abs_le.mp this
  have harcmem : ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) ∈ arcBandSet a := fun t ht =>
    mem_iUnion.2 ⟨j, _, ⟨ht, hz⟩, rfl⟩
  -- pieces of the middle line of the rectangle, and of an annulus, in both smoothings
  have hcore : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      (∀ t ∈ Icc u v, ∀ β : Bool, ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        a j (t, 0) ≠ φ (crossingRibbon β (t', s'))) →
      LogJoined (fun p => g p.1) T0.1.1 (a j (u, 0)) (a j (v, 0)) (l v - l u) ∧
        LogJoined (fun p => g p.1) Ti.1.1 (a j (u, 0)) (a j (v, 0)) (l v - l u) := by
    intro u v hu huv hv hno
    have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hv
    have hmemT : ∀ t ∈ Icc u v, a j (t, 0) ∈ T0.1.1 ∧ a j (t, 0) ∈ Ti.1.1 := fun t ht =>
      hK _ (Or.inr (harcmem t (hsub ht))) (hno t ht)
    exact ⟨hpar.logJoined_core j hu huv hv (fun t ht => (hmemT t ht).1) (hl.mono hsub)
        (fun t ht => hlexp t (hsub ht)),
      hpar.logJoined_core j hu huv hv (fun t ht => (hmemT t ht).2) (hl.mono hsub)
        (fun t ht => hlexp t (hsub ht))⟩
  have hring : ∀ (i : Fin n) (u v : ℝ), u ≤ v →
      (∀ t ∈ Icc u v, ∀ β : Bool, ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        c i (t, 0) ≠ φ (crossingRibbon β (t', s'))) →
      ∃ W : ℂ, LogJoined (fun p => g p.1) T0.1.1 (c i (u, 0)) (c i (v, 0)) W ∧
        LogJoined (fun p => g p.1) Ti.1.1 (c i (u, 0)) (c i (v, 0)) W := by
    intro i u v huv hno
    have hci : Continuous fun t : ℝ => c i (t, 0) :=
      (hpar.1.1.1 i).continuous.comp (by fun_prop)
    obtain ⟨LA, hLA, hLAexp⟩ := Complex.exists_continuousOn_log_of_starConvex
      ((convex_Icc u v).starConvex ⟨le_rfl, huv⟩) ⟨le_rfl, huv⟩
      (F := fun t => g (c i (t, 0)).1) (hg.comp (continuous_fst.comp hci)).continuousOn
      (fun t _ => hg0 _)
    have hmemT : ∀ t ∈ Icc u v, c i (t, 0) ∈ T0.1.1 ∧ c i (t, 0) ∈ Ti.1.1 := fun t ht =>
      hK _ (Or.inl ⟨i, t, 0, by simp, rfl⟩) (hno t ht)
    refine ⟨LA v - LA u, ?_, ?_⟩
    · refine LogJoined.of_piece (ψ := fun t : ℝ => c i (t, 0)) isPreconnected_Icc
        hci.continuousOn ?_ hLA hLAexp ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (hmemT t ht).1
    · refine LogJoined.of_piece (ψ := fun t : ℝ => c i (t, 0)) isPreconnected_Icc
        hci.continuousOn ?_ hLA hLAexp ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (hmemT t ht).2
  have hsign : ∀ {xF xG : ℝ}, xF = 3 ∨ xF = -3 → xG = 3 ∨ xG = -3 →
      (xF = xG ∨ xF = -xG) ∧ ((-1 : ℝ) * xF = xG ∨ (-1 : ℝ) * xF = -xG) ∧
        ((1 : ℝ) * xF = xG ∨ (1 : ℝ) * xF = -xG) ∧
        ∀ x : ℝ, x = xF ∨ x = -xF → x = 3 ∨ x = -3 := by
    rintro xF xG (rfl | rfl) (rfl | rfl) <;>
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;>
      rintro x (rfl | rfl) <;> norm_num
  -- the arc passes once through the ball
  have caseB : ∀ (β : Bool) {t₀ cc e : ℝ} {i : Fin n} {t₀' cc' e' : ℝ}, cc ≠ 0 → |e| = 1 →
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ t₀ + cc * t ∧ t₀ + cc * t ≤ 1 ∧
        a j (t₀ + cc * t, e * s) = φ (crossingRibbon β (t, s))) →
      cc' ≠ 0 → |e'| = 1 →
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        c i (t₀' + cc' * t, e' * s) = φ (crossingRibbon (!β) (t, s))) →
      ∃ δ0 δi : ℂ, LogJoined (fun p => g p.1) T0.1.1 (a j (0, 0)) (a j (1, 0)) δ0 ∧
        LogJoined (fun p => g p.1) Ti.1.1 (a j (0, 0)) (a j (1, 0)) δi ∧
        (l 1 - l 0 + δ0 + δi = 3 * (l 1 - l 0) ∨ l 1 - l 0 + δ0 + δi = 3 * δ0 ∨
          l 1 - l 0 + δ0 + δi = 3 * δi) := by
    intro β t₀ cc e i t₀' cc' e' hcc he hσ hcc' he' hσ'
    obtain ⟨lo, hi', xF, h0lo, hlohi, hhi1, hxF, hPlo, hPhi, hex, -, hid⟩ :=
      hpar.exists_arcStrand hcc he hσ
    have hidF := hid l (fun t => Λ (crossingRibbon β (t, 0))) hl (hlogc β) hlexp (hloge β)
    obtain ⟨lo', hi'', xG, hle, hxG, hQlo, hQhi, hex'⟩ :=
      hpar.exists_annulusStrand hcc' he' hσ' (hinj (!β))
    obtain ⟨hcase, hς0, hςi, hx3⟩ := hsign hxF hxG
    have hno : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo lo hi' → ∀ β' : Bool, ∀ t' ∈ Ioo (-3 : ℝ) 3,
        ∀ s' ∈ Icc (-1 : ℝ) 1, a j (t, 0) ≠ φ (crossingRibbon β' (t', s')) := by
      intro t ht htn β' t' ht' s' hs'
      by_cases hβ : β' = β
      · subst hβ
        exact fun heq => htn (hex t ht t' ht' s' hs' heq)
      · have hβ' : β' = !β := Bool.eq_not_of_ne hβ
        subst hβ'
        exact hann (!β) he' hσ' _ (harcmem t ht) t' ht' s' hs'
    obtain ⟨p1, p1'⟩ := hcore 0 lo le_rfl h0lo (hlohi.le.trans hhi1) fun t ht =>
      hno t ⟨ht.1, ht.2.trans (hlohi.le.trans hhi1)⟩ fun h' => absurd h'.1 (not_lt.2 ht.2)
    obtain ⟨p3, p3'⟩ := hcore hi' 1 (h0lo.trans hlohi.le) hhi1 le_rfl fun t ht =>
      hno t ⟨(h0lo.trans hlohi.le).trans ht.1, ht.2⟩ fun h' => absurd h'.2 (not_lt.2 ht.1)
    obtain ⟨W, w0, wi⟩ := hring i hi'' (lo' + 1) hle (by
      intro t ht β' t' ht' s' hs'
      by_cases hβ : β' = β
      · subst hβ
        exact harcS β' he hσ _ ⟨i, t, 0, by simp, rfl⟩ t' ht' s' hs'
      · have hβ' : β' = !β := Bool.eq_not_of_ne hβ
        subst hβ'
        exact hex' t ht t' ht' s' hs')
    rw [hPlo] at p1 p1'
    rw [hPhi] at p3 p3'
    rw [hQlo, hQhi] at w0 wi
    obtain ⟨δ0, hJ0, ha0, hb0'⟩ := LogJoined.of_strand_annulus
      (P := fun x => φ (crossingRibbon β (x, 0))) (Q := fun x => φ (crossingRibbon (!β) (x, 0)))
      (lF := fun x => Λ (crossingRibbon β (x, 0)))
      (lG := fun x => Λ (crossingRibbon (!β) (x, 0))) hxG hς0 p1 p3 w0
      (fun x hx => hZ0 β x (hx3 x hx))
    obtain ⟨δi, hJi, hai, hbi⟩ := LogJoined.of_strand_annulus
      (P := fun x => φ (crossingRibbon β (x, 0))) (Q := fun x => φ (crossingRibbon (!β) (x, 0)))
      (lF := fun x => Λ (crossingRibbon β (x, 0)))
      (lG := fun x => Λ (crossingRibbon (!β) (x, 0))) hxG hςi p1' p3' wi
      (fun x hx => hZi β x (hx3 x hx))
    refine ⟨δ0, δi, hJ0, hJi, Or.inl ?_⟩
    beta_reduce at ha0 hb0' hai hbi hidF
    rcases hcase with hc | hc
    · have e0 := hb0' (by rw [hc]; ring)
      have ei := hai (by rw [hc]; ring)
      linear_combination e0 + ei - 2 * hidF
    · have e0 := ha0 (by rw [hc]; ring)
      have ei := hbi (by rw [hc]; ring)
      linear_combination e0 + ei - 2 * hidF
  -- the arc passes twice through the ball
  have caseA : ∀ (β : Bool) {lo hi' xF lo' hi'' xG : ℝ}, 0 ≤ lo → lo < hi' → hi' ≤ lo' →
      lo' < hi'' → hi'' ≤ 1 → (xF = 3 ∨ xF = -3) → (xG = 3 ∨ xG = -3) →
      a j (lo, 0) = φ (crossingRibbon β (xF, 0)) →
      a j (hi', 0) = φ (crossingRibbon β (-xF, 0)) →
      a j (lo', 0) = φ (crossingRibbon (!β) (xG, 0)) →
      a j (hi'', 0) = φ (crossingRibbon (!β) (-xG, 0)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        a j (t, 0) = φ (crossingRibbon β (t', s')) → t ∈ Ioo lo hi') →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        a j (t, 0) = φ (crossingRibbon (!β) (t', s')) → t ∈ Ioo lo' hi'') →
      l hi' - l lo = Λ (crossingRibbon β (-xF, 0)) - Λ (crossingRibbon β (xF, 0)) →
      l hi'' - l lo' = Λ (crossingRibbon (!β) (-xG, 0)) - Λ (crossingRibbon (!β) (xG, 0)) →
      ∃ δ0 δi : ℂ, LogJoined (fun p => g p.1) T0.1.1 (a j (0, 0)) (a j (1, 0)) δ0 ∧
        LogJoined (fun p => g p.1) Ti.1.1 (a j (0, 0)) (a j (1, 0)) δi ∧
        (l 1 - l 0 + δ0 + δi = 3 * (l 1 - l 0) ∨ l 1 - l 0 + δ0 + δi = 3 * δ0 ∨
          l 1 - l 0 + δ0 + δi = 3 * δi) := by
    intro β lo hi' xF lo' hi'' xG h0lo hlohi hmid hlohi' hhi1 hxF hxG hPlo hPhi hQlo hQhi hex
      hex' hidF hidG
    obtain ⟨hcase, hς0, hςi, hx3⟩ := hsign hxF hxG
    have hno : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo lo hi' → t ∉ Ioo lo' hi'' → ∀ β' : Bool,
        ∀ t' ∈ Ioo (-3 : ℝ) 3, ∀ s' ∈ Icc (-1 : ℝ) 1,
        a j (t, 0) ≠ φ (crossingRibbon β' (t', s')) := by
      intro t ht htn htn' β' t' ht' s' hs'
      by_cases hβ : β' = β
      · subst hβ
        exact fun heq => htn (hex t ht t' ht' s' hs' heq)
      · have hβ' : β' = !β := Bool.eq_not_of_ne hβ
        subst hβ'
        exact fun heq => htn' (hex' t ht t' ht' s' hs' heq)
    obtain ⟨p1, p1'⟩ := hcore 0 lo le_rfl h0lo (by linarith) fun t ht =>
      hno t ⟨ht.1, by linarith [ht.2]⟩ (fun h' => absurd h'.1 (not_lt.2 ht.2))
        (fun h' => absurd h'.1 (by linarith [ht.2]))
    obtain ⟨p2, p2'⟩ := hcore hi' lo' (by linarith) hmid (by linarith) fun t ht =>
      hno t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (fun h' => absurd h'.2 (not_lt.2 ht.1))
        (fun h' => absurd h'.1 (not_lt.2 ht.2))
    obtain ⟨p3, p3'⟩ := hcore hi'' 1 (by linarith) hhi1 le_rfl fun t ht =>
      hno t ⟨by linarith [ht.1], ht.2⟩ (fun h' => absurd h'.2 (by linarith [ht.1]))
        (fun h' => absurd h'.2 (not_lt.2 ht.1))
    rw [hPlo] at p1 p1'
    rw [hPhi, hQlo] at p2 p2'
    rw [hQhi] at p3 p3'
    obtain ⟨δ0, hJ0, ha0, hb0'⟩ := LogJoined.of_two_strands
      (P := fun x => φ (crossingRibbon β (x, 0))) (Q := fun x => φ (crossingRibbon (!β) (x, 0)))
      (lF := fun x => Λ (crossingRibbon β (x, 0)))
      (lG := fun x => Λ (crossingRibbon (!β) (x, 0))) hxG hς0 p1 p2 p3
      (fun x hx => hZ0 β x (hx3 x hx))
    obtain ⟨δi, hJi, hai, hbi⟩ := LogJoined.of_two_strands
      (P := fun x => φ (crossingRibbon β (x, 0))) (Q := fun x => φ (crossingRibbon (!β) (x, 0)))
      (lF := fun x => Λ (crossingRibbon β (x, 0)))
      (lG := fun x => Λ (crossingRibbon (!β) (x, 0))) hxG hςi p1' p2' p3'
      (fun x hx => hZi β x (hx3 x hx))
    rcases hcase with hc | hc
    · have e0 := ha0 (by rw [hc]; ring)
      have ei := hbi (by rw [hc]; ring)
      refine ⟨δ0, δi, hJ0, hJi, Or.inr (Or.inl ?_)⟩
      linear_combination (-2 : ℂ) * e0 + ei + hidF + hidG
    · have e0 := hb0' (by rw [hc]; ring)
      have ei := hai (by rw [hc]; ring)
      refine ⟨δ0, δi, hJ0, hJi, Or.inr (Or.inr ?_)⟩
      linear_combination e0 + (-2 : ℂ) * ei + hidF + hidG
  -- the four positions of the two strands
  have hstrand : ∀ β : Bool, IsCrossStrip c φ (crossingRibbon β) ∨
      IsArcCrossStrip a φ (crossingRibbon β) := by
    intro β
    cases β
    · exact hover
    · exact hunder
  rcases hstrand false with ⟨i, t₀, cc, e, hcc, he, hσ⟩ | ⟨j₁, t₀, cc, e, hcc, he, hσ⟩ <;>
    rcases hstrand true with ⟨i', t₀', cc', e', hcc', he', hσ'⟩ |
      ⟨j₂, t₀', cc', e', hcc', he', hσ'⟩
  · obtain ⟨h1, h2⟩ := hcore 0 1 le_rfl zero_le_one le_rfl fun t ht β' => by
      cases β'
      · exact hann false he hσ _ (harcmem t ht)
      · exact hann true he' hσ' _ (harcmem t ht)
    exact ⟨_, _, h1, h2, Or.inl (by ring)⟩
  · obtain rfl := hj j₂
    exact caseB true hcc' he' hσ' hcc he hσ
  · obtain rfl := hj j₁
    exact caseB false hcc he hσ hcc' he' hσ'
  · obtain rfl := hj j₁
    obtain rfl := hj j₂
    obtain ⟨lo, hi', xF, h0lo, hlohi, hhi1, hxF, hPlo, hPhi, hex, hsur, hid⟩ :=
      hpar.exists_arcStrand hcc he hσ
    have hidF := hid l (fun t => Λ (crossingRibbon false (t, 0))) hl (hlogc false) hlexp
      (hloge false)
    obtain ⟨lo', hi'', xG, h0lo', hlohi', hhi1', hxG, hQlo, hQhi, hex', hsur', hid'⟩ :=
      hpar.exists_arcStrand hcc' he' hσ'
    have hidG := hid' l (fun t => Λ (crossingRibbon true (t, 0))) hl (hlogc true) hlexp
      (hloge true)
    beta_reduce at hidF hidG
    have hord : hi' ≤ lo' ∨ hi'' ≤ lo := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht, ht'⟩ : ∃ t, t ∈ Icc lo hi' ∧ t ∈ Icc lo' hi'' := by
        rcases le_total lo lo' with hle | hle
        · exact ⟨lo', ⟨hle, hcon.1.le⟩, ⟨le_rfl, hlohi'.le⟩⟩
        · exact ⟨lo, ⟨le_rfl, hlohi.le⟩, ⟨hle, hcon.2.le⟩⟩
      obtain ⟨u, hu, e1⟩ := hsur t ht
      obtain ⟨u', hu', e2⟩ := hsur' t ht'
      have heq := hφ.2.2 (hrib false u hu) (hrib true u' hu') (e1.symm.trans e2)
      exact crossingRibbon_ne_not false (p := (u, 0)) (q := (u', 0)) hz hz heq
    rcases hord with hord | hord
    · exact caseA false h0lo hlohi hord hlohi' hhi1' hxF hxG hPlo hPhi hQlo hQhi hex hex'
        hidF hidG
    · exact caseA true h0lo' hlohi' hord hlohi hhi1 hxG hxF hQlo hQhi hPlo hPhi hex' hex
        hidG hidF

end Triple

end Skein
