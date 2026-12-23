/-
The number of turns of the arc of a boundary tangle with both ends at one marked point.
-/
import Canon.Skein.Muller
import Canon.Lemmas.Skein.SmoothingEnds
import Canon.Lemmas.Topology.LogPieces

/-!
# The number of turns of an arc with both ends at one marked point

Fix a point `x` of the surface and a continuous function `g` without zeros on the surface.  A
boundary tangle with exactly two ends, both over `x`, has one component with ends, an arc.
Along this arc, run from its lower end to its higher end, a continuous logarithm of `g` changes
by `2 π i N` for an integer `N`, the *number of turns* of the arc.

The number of turns is determined by the tangle and can be read from the middle line of the
rectangle of any parametrisation.  When `x` is isolated in the end locus, it is invariant under
isotopy, and it is `0` for a trivial arc.  It does not change when the tangle is enlarged
without new ends.

## Main definitions and statements

* `Skein.LogJoined G B y y' δ`: the points `y` and `y'` lie in one connected component of `B`,
  on which every continuous logarithm of `G` changes by `δ` from `y` to `y'`.
* `Skein.StatedTangle.HasTwoEnds`, `Skein.StatedTangle.IsArcTurns`: tangles with two ends over
  one point, and the number of turns of their arc; `Skein.StatedTangle.IsArcTurns.unique`,
  `Skein.StatedTangle.HasTwoEnds.exists_isArcTurns`.
* `Skein.StatedTangle.IsArcTurns.eq_of_core`, `Skein.StatedTangle.isArcTurns_of_param`: the
  number of turns from the middle line of the rectangle.
* `Skein.StatedTangle.IsotopicB.isArcTurns_iff`: invariance under isotopy.
* `Skein.StatedTangle.IsArcTurns.eq_of_subset`,
  `Skein.StatedTangle.IsContractibleArcUnion.isArcTurns_eq_zero`: larger tangles with the same
  ends, and trivial arcs.
-/

open scoped Manifold ContDiff Real
open Set

noncomputable section

namespace Skein

/-! ### Points joined with a given change of the logarithm -/

section LogJoined

variable {Y : Type*} [TopologicalSpace Y] {G : Y → ℂ} {B B' : Set Y} {y y' y'' : Y} {δ δ' : ℂ}

/-- The points `y` and `y'` lie in one connected component of the set `B`, and every continuous
logarithm of the function `G` on this component changes by `δ` from `y` to `y'`. -/
def LogJoined (G : Y → ℂ) (B : Set Y) (y y' : Y) (δ : ℂ) : Prop :=
  Joined B y y' ∧ ∀ ℓ : Y → ℂ, ContinuousOn ℓ (connectedComponentIn B y) →
    (∀ p ∈ connectedComponentIn B y, Complex.exp (ℓ p) = G p) → ℓ y' - ℓ y = δ

/-- The changes of the logarithm add up along a chain. -/
theorem LogJoined.trans (h : LogJoined G B y y' δ) (h' : LogJoined G B y' y'' δ') :
    LogJoined G B y y'' (δ + δ') := by
  refine ⟨h.1.trans h'.1, fun ℓ hℓ he => ?_⟩
  have hc : connectedComponentIn B y = connectedComponentIn B y' := connectedComponentIn_eq h.1
  have e1 := h.2 ℓ hℓ he
  have e2 := h'.2 ℓ (hc ▸ hℓ) (hc ▸ he)
  linear_combination e1 + e2

/-- Run backwards, the logarithm changes by the opposite amount. -/
theorem LogJoined.symm (h : LogJoined G B y y' δ) : LogJoined G B y' y (-δ) := by
  have hc : connectedComponentIn B y = connectedComponentIn B y' := connectedComponentIn_eq h.1
  refine ⟨h.1.symm, fun ℓ hℓ he => ?_⟩
  have e1 := h.2 ℓ (hc ▸ hℓ) (hc ▸ he)
  linear_combination -e1

/-- Points joined in a set with a change of the logarithm are joined in every larger set, with
the same change. -/
theorem LogJoined.mono (h : LogJoined G B y y' δ) (hB : B ⊆ B') : LogJoined G B' y y' δ :=
  ⟨h.1.mono hB, fun ℓ hℓ he => h.2 ℓ (hℓ.mono (connectedComponentIn_mono y hB))
    fun p hp => he p (connectedComponentIn_mono y hB hp)⟩

/-- **A piece with a logarithm.**  Let `ψ` map a preconnected set `A` continuously into `B`, and
let `l` be a continuous logarithm of `G ∘ ψ` on `A`.  Then the images of two points `a`, `b` of
`A` are joined in `B`, with the change `l b - l a` of the logarithm. -/
theorem LogJoined.of_piece {V : Type*} [TopologicalSpace V] {ψ : V → Y} {A : Set V}
    (hA : IsPreconnected A) (hψ : ContinuousOn ψ A) (hsub : ψ '' A ⊆ B) {l : V → ℂ}
    (hl : ContinuousOn l A) (he : ∀ a ∈ A, Complex.exp (l a) = G (ψ a)) {a b : V} (ha : a ∈ A)
    (hb : b ∈ A) : LogJoined G B (ψ a) (ψ b) (l b - l a) := by
  have hQ : IsPreconnected (ψ '' A) := hA.image ψ hψ
  have hK : ψ '' A ⊆ connectedComponentIn B (ψ a) :=
    hQ.subset_connectedComponentIn (mem_image_of_mem ψ ha) hsub
  refine ⟨hK (mem_image_of_mem ψ hb), fun ℓ hℓ hexp => ?_⟩
  exact Complex.log_comp_sub_eq_of_isPreconnected hℓ hA hψ
    (fun t ht => hK (mem_image_of_mem ψ ht)) hl
    (fun t ht => by rw [he t ht, hexp _ (hK (mem_image_of_mem ψ ht))]) ha hb

end LogJoined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-! ### Tangles with two ends over one point -/

section TwoEnds

variable [T2Space S] {T T' : StatedTangle I X L} {x : S} {e e' : Fin 2 → Set (S × ℝ)}

/-- The stated boundary tangle `T` *has the two ends* `e 0` and `e 1` *over the point* `x`: its
end points form two compact connected non-empty sets over `x`, every point of `e 1` being higher
than every point of `e 0`.  So `e 0` is the lower end and `e 1` the higher end. -/
def StatedTangle.HasTwoEnds (T : StatedTangle I X L) (x : S) (e : Fin 2 → Set (S × ℝ)) : Prop :=
  T.endPoints = ⋃ k, e k ∧ (∀ k, IsCompact (e k) ∧ IsConnected (e k)) ∧
    (∀ k, ∀ y ∈ e k, y.1 = x) ∧ ∀ y ∈ e 1, ∀ y' ∈ e 0, y'.2 < y.2

omit [T2Space S] in
/-- Having two given ends depends only on the end points of a tangle. -/
theorem StatedTangle.hasTwoEnds_congr (h : T.1.2 = T'.1.2) :
    T.HasTwoEnds x e ↔ T'.HasTwoEnds x e := by
  unfold StatedTangle.HasTwoEnds StatedTangle.endPoints
  rw [h]

omit [T2Space S] in
/-- The two ends of a tangle with two ends are disjoint. -/
theorem StatedTangle.HasTwoEnds.pairwise_disjoint (hF : T.HasTwoEnds x e) :
    Pairwise (Function.onFun Disjoint e) := by
  obtain ⟨-, -, -, hlt⟩ := hF
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  fin_cases k <;> fin_cases k' <;> simp at hkk'
  · exact lt_irrefl _ (hlt y hy' y hy)
  · exact lt_irrefl _ (hlt y hy y hy')

omit [T2Space S] in
/-- The end points of a stated boundary tangle are points of the tangle. -/
theorem StatedTangle.endPoints_subset (T : StatedTangle I X L) : T.endPoints ⊆ T.1.1 := by
  have hT : T.endPoints = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    T.iUnion_ends_eq_inter_boundary
  rw [hT]
  exact inter_subset_left

omit [T2Space S] in
/-- The ends of a tangle with two ends consist of points of the tangle. -/
theorem StatedTangle.HasTwoEnds.subset (hF : T.HasTwoEnds x e) (k : Fin 2) : e k ⊆ T.1.1 :=
  (subset_iUnion e k).trans (hF.1 ▸ T.endPoints_subset)

/-- **The two ends are determined by the tangle.** -/
theorem StatedTangle.HasTwoEnds.unique (hF : T.HasTwoEnds x e) (hF' : T.HasTwoEnds x e') :
    e = e' := by
  obtain ⟨π', hπ⟩ := FinitePieces.exists_equiv (fun k => (hF.2.1 k).2)
    (fun k => (hF.2.1 k).1.isClosed) hF.pairwise_disjoint (fun k => (hF'.2.1 k).2)
    (fun k => (hF'.2.1 k).1.isClosed) hF'.pairwise_disjoint (hF.1.symm.trans hF'.1)
  have key : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  obtain ⟨y, hy⟩ := (hF.2.1 0).2.nonempty
  obtain ⟨y', hy'⟩ := (hF.2.1 1).2.nonempty
  have a1 := hF.2.2.2 y' hy' y hy
  have h0 : π' 0 = 0 := by
    rcases key (π' 0) with h | h
    · exact h
    · have h1 : π' 1 = 0 := by
        rcases key (π' 1) with h' | h'
        · exact h'
        · exact absurd (π'.injective (h.trans h'.symm)) (by decide)
      have a2 := hF'.2.2.2 y (h ▸ hπ 0 ▸ hy) y' (h1 ▸ hπ 1 ▸ hy')
      exact absurd a1 (not_lt.2 a2.le)
  have h1 : π' 1 = 1 := by
    rcases key (π' 1) with h | h
    · exact absurd (π'.injective (h0.trans h.symm)) (by decide)
    · exact h
  funext k
  rw [hπ k]
  rcases key k with rfl | rfl
  · rw [h0]
  · rw [h1]

/-- **The two ends are the ends of every parametrisation.** -/
theorem StatedTangle.HasTwoEnds.exists_ends {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    (hF : T.HasTwoEnds x e) : ∃ ε : Fin 2 ≃ Fin m × Bool, ∀ k, e k = endSegment a (ε k) := by
  refine FinitePieces.exists_equiv (fun k => (hF.2.1 k).2) (fun k => (hF.2.1 k).1.isClosed)
    hF.pairwise_disjoint
    (fun ε => ⟨⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩, h.isPreconnected_endSegment ε⟩)
    (fun ε => (h.isCompact_endSegment ε).isClosed) ?_ ?_
  · intro ε ε' hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    exact hne (h.eq_of_mem_endSegment hy hy')
  · rw [← hF.1]
    ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst h hB, mem_iUnion]

/-- **A tangle with two ends has one rectangle.**  For a parametrisation of a tangle with two
ends, there is exactly one rectangle `a j`; the lower end of the tangle is one end of this
rectangle, with parameter `endParam b`, and the higher end is the other one. -/
theorem StatedTangle.HasTwoEnds.exists_arc {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    (hF : T.HasTwoEnds x e) :
    ∃ (j : Fin m) (b : Bool), (∀ j' : Fin m, j' = j) ∧ e 0 = endSegment a (j, b) ∧
      e 1 = endSegment a (j, !b) := by
  obtain ⟨ε, hε⟩ := hF.exists_ends h hB
  have hcard : m = 1 := by
    have := Fintype.card_congr ε
    simp at this
    omega
  subst hcard
  have hne : ε 1 ≠ ε 0 := fun h' => absurd (ε.injective h') (by decide)
  refine ⟨0, (ε 0).2, fun j' => Subsingleton.elim _ _, ?_, ?_⟩
  · rw [hε 0]
    exact congrArg _ (Prod.ext (Subsingleton.elim _ _) rfl)
  · rw [hε 1]
    refine congrArg _ (Prod.ext (Subsingleton.elim _ _) ?_)
    by_contra hcon
    refine hne (Prod.ext (Subsingleton.elim _ _) ?_)
    revert hcon
    cases (ε 1).2 <;> cases (ε 0).2 <;> simp

end TwoEnds

/-! ### The number of turns of the arc -/

section Turns

variable [T2Space S] {T T' : StatedTangle I X L} {x : S} {e : Fin 2 → Set (S × ℝ)} {g : S → ℂ}
  {N N' : ℤ}

/-- The arc of the stated boundary tangle `T` *makes `N` turns* with respect to the function
`g` on the surface: `T` has exactly two ends, both over the point `x`, they lie in one connected
component of `T`, and a continuous logarithm of `g` on this component changes by `2 π i N` from
the lower end to the higher end. -/
def StatedTangle.IsArcTurns (g : S → ℂ) (T : StatedTangle I X L) (x : S) (N : ℤ) : Prop :=
  ∃ (e : Fin 2 → Set (S × ℝ)) (y₀ y₁ : S × ℝ) (ℓ : S × ℝ → ℂ), T.HasTwoEnds x e ∧ y₀ ∈ e 0 ∧
    y₁ ∈ e 1 ∧ Joined T.1.1 y₀ y₁ ∧ ContinuousOn ℓ (connectedComponentIn T.1.1 y₀) ∧
    (∀ p ∈ connectedComponentIn T.1.1 y₀, Complex.exp (ℓ p) = g p.1) ∧
    ℓ y₁ - ℓ y₀ = N * (2 * π * Complex.I)

omit [T2Space S] in
/-- A continuous logarithm of `g` is constant on each end of a tangle with two ends over one
point. -/
theorem StatedTangle.HasTwoEnds.log_eq_of_mem (hF : T.HasTwoEnds x e) {k : Fin 2}
    {K : Set (S × ℝ)} (hK : e k ⊆ K) {ℓ : S × ℝ → ℂ} (hℓ : ContinuousOn ℓ K)
    (hexp : ∀ p ∈ K, Complex.exp (ℓ p) = g p.1) {y y' : S × ℝ} (hy : y ∈ e k)
    (hy' : y' ∈ e k) : ℓ y' = ℓ y := by
  have h := Complex.log_sub_log_eq_of_isPreconnected (hF.2.1 k).2.isPreconnected (hℓ.mono hK)
    (continuousOn_const (c := ℓ y))
    (fun p hp => by
      rw [hexp p (hK hp), hexp y (hK hy), hF.2.2.1 k p hp, hF.2.2.1 k y hy]) hy hy'
  linear_combination h

omit [T2Space S] in
/-- The number of turns gives a change of the logarithm between the two ends. -/
theorem StatedTangle.IsArcTurns.exists_logJoined (hN : T.IsArcTurns g x N) :
    ∃ (e : Fin 2 → Set (S × ℝ)) (y₀ y₁ : S × ℝ), T.HasTwoEnds x e ∧ y₀ ∈ e 0 ∧ y₁ ∈ e 1 ∧
      LogJoined (fun p => g p.1) T.1.1 y₀ y₁ (N * (2 * π * Complex.I)) := by
  obtain ⟨e, y₀, y₁, ℓ, hF, hy₀, hy₁, hj, hℓ, hexp, hval⟩ := hN
  refine ⟨e, y₀, y₁, hF, hy₀, hy₁, hj, fun ℓ' hℓ' hexp' => ?_⟩
  rw [← hval]
  exact Complex.log_sub_log_eq_of_isPreconnected isPreconnected_connectedComponentIn hℓ' hℓ
    (fun p hp => by rw [hexp' p hp, hexp p hp]) (mem_connectedComponentIn hj.mem_left) hj

/-- **The number of turns is read from every chain of pieces.**  If the arc of `T` makes `N`
turns, and a point of the lower end is joined to a point of the higher end with the change `δ`
of the logarithm of `g`, then `δ = 2 π i N`. -/
theorem StatedTangle.IsArcTurns.eq_of_logJoined (hN : T.IsArcTurns g x N)
    (hF : T.HasTwoEnds x e) {z₀ z₁ : S × ℝ} (hz₀ : z₀ ∈ e 0) (hz₁ : z₁ ∈ e 1) {δ : ℂ}
    (hJ : LogJoined (fun p => g p.1) T.1.1 z₀ z₁ δ) : δ = N * (2 * π * Complex.I) := by
  obtain ⟨e', y₀, y₁, ℓ, hF', hy₀, hy₁, hj, hℓ, hexp, hval⟩ := hN
  obtain rfl := hF.unique hF'
  have hj0 : Joined T.1.1 y₀ z₀ :=
    Joined.of_isPreconnected (hF.2.1 0).2.isPreconnected (hF.subset 0) hy₀ hz₀
  have hc : connectedComponentIn T.1.1 y₀ = connectedComponentIn T.1.1 z₀ :=
    connectedComponentIn_eq hj0
  have e1 := hJ.2 ℓ (hc ▸ hℓ) (hc ▸ hexp)
  have hK0 : e 0 ⊆ connectedComponentIn T.1.1 y₀ :=
    (hF.2.1 0).2.isPreconnected.subset_connectedComponentIn hy₀ (hF.subset 0)
  have hK1 : e 1 ⊆ connectedComponentIn T.1.1 y₀ := by
    have h1 := (hF.2.1 1).2.isPreconnected.subset_connectedComponentIn hy₁ (hF.subset 1)
    rwa [← connectedComponentIn_eq hj] at h1
  have a0 := hF.log_eq_of_mem hK0 hℓ hexp hy₀ hz₀
  have a1 := hF.log_eq_of_mem hK1 hℓ hexp hy₁ hz₁
  rw [← e1, a0, a1]
  exact hval

/-- **The number of turns is determined by the tangle.** -/
theorem StatedTangle.IsArcTurns.unique (hN : T.IsArcTurns g x N) (hN' : T.IsArcTurns g x N') :
    N = N' := by
  obtain ⟨e, y₀, y₁, hF, hy₀, hy₁, hJ⟩ := hN'.exists_logJoined
  have h := hN.eq_of_logJoined hF hy₀ hy₁ hJ
  have h2 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h
  exact_mod_cast h2.symm

/-- **Every tangle with two ends over one point has a number of turns**, for a continuous
function without zeros: its rectangle carries a continuous logarithm. -/
theorem StatedTangle.HasTwoEnds.exists_isArcTurns (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0)
    (hF : T.HasTwoEnds x e) : ∃ N : ℤ, T.IsArcTurns g x N := by
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
  obtain ⟨j, b, -, he0, he1⟩ := hF.exists_arc h hB
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy₀ : a j (endParam b, 0) ∈ e 0 := he0 ▸ ⟨0, hz, rfl⟩
  have hy₁ : a j (endParam (!b), 0) ∈ e 1 := he1 ▸ ⟨0, hz, rfl⟩
  have hm₀ : a j (endParam b, 0) ∈ a j '' bandRect := ⟨_, endParam_mem_bandRect b hz, rfl⟩
  have hm₁ : a j (endParam (!b), 0) ∈ a j '' bandRect :=
    ⟨_, endParam_mem_bandRect (!b) hz, rfl⟩
  have hcont : ContinuousOn (a j) bandRect := (h.1.2.1 j).continuousOn
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hz⟩
  have hstar : StarConvex ℝ ((0 : ℝ), (0 : ℝ)) bandRect :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).starConvex h00
  obtain ⟨l, hl, hlexp⟩ := Complex.exists_continuousOn_log_of_starConvex hstar h00
    (F := fun p => g (a j p).1) (hg.comp_continuousOn (continuous_fst.comp_continuousOn hcont))
    (fun p _ => hg0 _)
  have hcomp : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hinj : InjOn (a j) bandRect := fun p hp p' hp' hpp' =>
    (h.1.2.2.2.1 j j p hp p' hp' hpp').2
  obtain ⟨ℓ, hℓ, hℓeq⟩ := hcomp.exists_continuousOn_comp_eq hcont hinj hl
  have hjoin : Joined T.1.1 (a j (endParam b, 0)) (a j (endParam (!b), 0)) := by
    rw [hB]
    exact h.joined_of_mem_arc hm₀ hm₁
  have hK : connectedComponentIn T.1.1 (a j (endParam b, 0)) ⊆ a j '' bandRect := by
    intro y hy
    rw [hB] at hy
    exact h.mem_arc_of_joined hm₀ hy
  have hexp : ∀ p ∈ a j '' bandRect, Complex.exp (ℓ p) = g p.1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hℓeq p hp, hlexp p hp]
  have hbase : (a j (endParam (!b), 0)).1 = (a j (endParam b, 0)).1 := by
    rw [hF.2.2.1 1 _ hy₁, hF.2.2.1 0 _ hy₀]
  obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (ℓ (a j (endParam (!b), 0))) = Complex.exp (ℓ (a j (endParam b, 0))) by
      rw [hexp _ hm₁, hexp _ hm₀, hbase])
  exact ⟨N, e, _, _, ℓ, hF, hy₀, hy₁, hjoin, hℓ.mono hK, fun p hp => hexp p (hK hp), by
    rw [hN]
    ring⟩

/-! ### The number of turns from a parametrisation -/

section Core

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [T2Space S] in
/-- The middle line of a rectangle of a boundary tangle carries a continuous logarithm of every
continuous function without zeros on the surface. -/
theorem IsTangleParam.exists_coreLog (h : IsTangleParam I X c a) (hg : Continuous g)
    (hg0 : ∀ z, g z ≠ 0) (j : Fin m) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (l t) = g (a j (t, 0)).1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine Complex.exists_continuousOn_log_of_starConvex ((convex_Icc (0 : ℝ) 1).starConvex h0) h0
    (F := fun t => g (a j (t, 0)).1) ?_ (fun t _ => hg0 _)
  refine hg.comp_continuousOn (continuous_fst.comp_continuousOn ?_)
  exact (h.1.2.1 j).continuousOn.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)
    fun t ht => ⟨ht, by norm_num, by norm_num⟩

omit [T2Space S] in
/-- **A piece of the middle line of a rectangle.**  If the points `a j (t, 0)`, `u ≤ t ≤ v`, of
the middle line of a rectangle lie in the set `B`, and `l` is a continuous logarithm of `g`
along this piece, then its two end points are joined in `B` with the change `l v - l u` of the
logarithm. -/
theorem IsTangleParam.logJoined_core (h : IsTangleParam I X c a) (j : Fin m) {B : Set (S × ℝ)}
    {l : ℝ → ℂ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hsub : ∀ t ∈ Icc u v, a j (t, 0) ∈ B) (hl : ContinuousOn l (Icc u v))
    (hexp : ∀ t ∈ Icc u v, Complex.exp (l t) = g (a j (t, 0)).1) :
    LogJoined (fun p => g p.1) B (a j (u, 0)) (a j (v, 0)) (l v - l u) := by
  refine LogJoined.of_piece (ψ := fun t : ℝ => a j (t, 0)) isPreconnected_Icc ?_ ?_ hl hexp
    ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
  · exact (h.1.2.1 j).continuousOn.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)
      fun t ht => ⟨⟨hu.trans ht.1, ht.2.trans hv⟩, by norm_num, by norm_num⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hsub t ht

/-- **The number of turns from the middle line.**  Let the arc of `T` make `N` turns, and let
`a j` be the rectangle of a parametrisation of `T`, its end `endParam b` being the lower one.
If the two end points of its middle line are joined in `T` with the change `δ` of the logarithm
of `g`, from the parameter `0` to the parameter `1`, then `δ` is `2 π i N` when the lower end
has the parameter `0`, and `-2 π i N` when it has the parameter `1`. -/
theorem StatedTangle.IsArcTurns.eq_of_core (hN : T.IsArcTurns g x N) (hF : T.HasTwoEnds x e)
    {j : Fin m} {b : Bool} (he0 : e 0 = endSegment a (j, b)) (he1 : e 1 = endSegment a (j, !b))
    {δ : ℂ} (hJ : LogJoined (fun p => g p.1) T.1.1 (a j (0, 0)) (a j (1, 0)) δ) :
    δ = (bif b then -1 else 1) * (N * (2 * π * Complex.I)) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : ∀ β : Bool, a j (endParam β, 0) ∈ endSegment a (j, β) := fun β => ⟨0, hz, rfl⟩
  cases b with
  | false =>
    have h := hN.eq_of_logJoined hF (he0 ▸ hm false) (he1 ▸ hm true) hJ
    simpa using h
  | true =>
    have h := hN.eq_of_logJoined hF (he0 ▸ hm true) (he1 ▸ hm false) hJ.symm
    simp only [cond_true]
    linear_combination -h

omit [T2Space S] in
/-- **The two ends of a tangle with one rectangle.**  If both ends of the only rectangle of a
parametrisation of `T` lie over the point `x`, and the middle of its end `endParam b` is lower
than the middle of its other end, then `T` has two ends over `x`: the end `endParam b` is the
lower one. -/
theorem StatedTangle.hasTwoEnds_of_param {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin 1 → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    (hx : ∀ β : Bool, (a 0 (endParam β, 0)).1 = x) {b : Bool}
    (hlt : (a 0 (endParam b, 0)).2 < (a 0 (endParam (!b), 0)).2) :
    T.HasTwoEnds x ![endSegment a (0, b), endSegment a (0, !b)] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbase : ∀ β : Bool, ∀ s ∈ Icc (-1 : ℝ) 1, (a 0 (endParam β, s)).1 = x := by
    intro β s hs
    rw [(h.2.1 0 _ (endParam_mem β) s hs).2]
    exact hx β
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst h hB, mem_iUnion]
    constructor
    · rintro ⟨⟨j', β⟩, hp⟩
      obtain rfl : j' = 0 := Subsingleton.elim _ _
      by_cases hβ : β = b
      · exact ⟨0, by simpa [hβ] using hp⟩
      · have hβ' : β = !b := by cases β <;> cases b <;> simp_all
        exact ⟨1, by simpa [hβ'] using hp⟩
    · rintro ⟨k, hp⟩
      fin_cases k
      · exact ⟨(0, b), by simpa using hp⟩
      · exact ⟨(0, !b), by simpa using hp⟩
  · intro k
    fin_cases k
    · exact ⟨h.isCompact_endSegment (0, b), ⟨_, 0, h0, rfl⟩,
        h.isPreconnected_endSegment (0, b)⟩
    · exact ⟨h.isCompact_endSegment (0, !b), ⟨_, 0, h0, rfl⟩,
        h.isPreconnected_endSegment (0, !b)⟩
  · intro k y hy
    fin_cases k
    · obtain ⟨s, hs, rfl⟩ : y ∈ endSegment a (0, b) := by simpa using hy
      exact hbase b s hs
    · obtain ⟨s, hs, rfl⟩ : y ∈ endSegment a (0, !b) := by simpa using hy
      exact hbase (!b) s hs
  · intro y hy y' hy'
    obtain ⟨s, hs, rfl⟩ : y ∈ endSegment a (0, !b) := by simpa using hy
    obtain ⟨s', hs', rfl⟩ : y' ∈ endSegment a (0, b) := by simpa using hy'
    have hmem : ∀ {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 → ∀ u ∈ Icc (0 : ℝ) 1,
        u * r ∈ Icc (-1 : ℝ) 1 := by
      intro r hr u hu
      constructor <;> nlinarith [hr.1, hr.2, hu.1, hu.2]
    have hcont : ∀ (β : Bool) {r : ℝ}, r ∈ Icc (-1 : ℝ) 1 →
        ContinuousOn (fun u : ℝ => (a 0 (endParam β, u * r)).2) (Icc 0 1) := by
      intro β r hr
      refine continuous_snd.comp_continuousOn ?_
      exact (h.1.2.1 0).continuousOn.comp (f := fun u : ℝ => (endParam β, u * r))
        (by fun_prop) fun u hu => endParam_mem_bandRect β (hmem hr u hu)
    have hne : ∀ u ∈ Icc (0 : ℝ) 1, (a 0 (endParam (!b), u * s)).2 -
        (a 0 (endParam b, u * s')).2 ≠ 0 := by
      intro u hu hzero
      have hr := endParam_mem_bandRect (!b) (hmem hs u hu)
      have hr' := endParam_mem_bandRect b (hmem hs' u hu)
      have hm : a 0 (endParam (!b), u * s) ∈ bandSystemSet c a :=
        Or.inr (mem_iUnion.2 ⟨0, _, hr, rfl⟩)
      have hm' : a 0 (endParam b, u * s') ∈ bandSystemSet c a :=
        Or.inr (mem_iUnion.2 ⟨0, _, hr', rfl⟩)
      have hb := (h.1.2.2.2.2.1 0 _ hr).2 (endParam_mem (!b))
      have hb' := (h.1.2.2.2.2.1 0 _ hr').2 (endParam_mem b)
      have hsame : (a 0 (endParam (!b), u * s)).1 = (a 0 (endParam b, u * s')).1 :=
        (hbase (!b) _ (hmem hs u hu)).trans (hbase b _ (hmem hs' u hu)).symm
      have heq := h.2.2.2 _ hm _ hm' hb hb' (by rw [hsame]) (sub_eq_zero.1 hzero)
      obtain ⟨-, hq⟩ := h.1.2.2.2.1 0 0 _ hr _ hr' heq
      have := endParam_injective (congrArg Prod.fst hq)
      cases b <;> simp at this
    have hpos := pos_of_continuousOn_of_ne_zero ((hcont (!b) hs).sub (hcont b hs')) hne
      (u₀ := 0) (u₁ := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by simpa using hlt)
    simpa using hpos

/-- **The number of turns of a tangle with one rectangle.**  Let both ends of the only rectangle
of a parametrisation of `T` lie over the point `x`, and let a continuous logarithm of `g` along
the middle line of the rectangle change by `2 π i k` from the parameter `0` to the parameter `1`.
Then the arc of `T` makes `k` turns if the end with parameter `0` is the lower one, and `-k`
turns if it is the higher one. -/
theorem StatedTangle.isArcTurns_of_param {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin 1 → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    (hx0 : (a 0 (0, 0)).1 = x) (hx1 : (a 0 (1, 0)).1 = x) (hg : Continuous g)
    (hg0 : ∀ z, g z ≠ 0) {l : ℝ → ℂ} (hl : ContinuousOn l (Icc 0 1))
    (hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (l t) = g (a 0 (t, 0)).1) {k : ℤ}
    (hk : l 1 - l 0 = k * (2 * π * Complex.I)) :
    ((a 0 (0, 0)).2 < (a 0 (1, 0)).2 → T.IsArcTurns g x k) ∧
      ((a 0 (1, 0)).2 < (a 0 (0, 0)).2 → T.IsArcTurns g x (-k)) := by
  have hx : ∀ β : Bool, (a 0 (endParam β, 0)).1 = x := by
    intro β
    cases β
    · exact hx0
    · exact hx1
  have hJ : LogJoined (fun p => g p.1) T.1.1 (a 0 (0, 0)) (a 0 (1, 0)) (l 1 - l 0) := by
    refine h.logJoined_core 0 le_rfl zero_le_one le_rfl (fun t ht => ?_) hl hexp
    rw [hB]
    exact Or.inr (mem_iUnion.2 ⟨0, _, ⟨ht, by norm_num, by norm_num⟩, rfl⟩)
  constructor
  · intro hlt
    have hF := StatedTangle.hasTwoEnds_of_param (T := T) h hB hx (b := false)
      (by simpa [endParam] using hlt)
    obtain ⟨N, hN⟩ := hF.exists_isArcTurns hg hg0
    have hδ := hN.eq_of_core hF (j := 0) (b := false) (by simp) (by simp) hJ
    have h2 : (N : ℂ) * (2 * π * Complex.I) = k * (2 * π * Complex.I) := by
      rw [← hk, hδ]
      simp
    obtain rfl : N = k := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h2
    exact hN
  · intro hlt
    have hF := StatedTangle.hasTwoEnds_of_param (T := T) h hB hx (b := true)
      (by simpa [endParam] using hlt)
    obtain ⟨N, hN⟩ := hF.exists_isArcTurns hg hg0
    have hδ := hN.eq_of_core hF (j := 0) (b := true) (by simp) (by simp) hJ
    have h2 : (N : ℂ) * (2 * π * Complex.I) = ((-k : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [Int.cast_neg, neg_mul, ← hk, hδ]
      simp
    obtain rfl : N = -k := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h2
    exact hN

end Core

/-! ### Invariance under isotopy -/

/-- **The two ends of a tangle follow a deformation.**  Let `c u`, `a u` be a smooth family of
parametrisations of boundary tangles, and let the point `x` be isolated in the end locus.  If the
tangle at the time `u₀` has two ends over `x`, they are the two ends of one rectangle `a u₀ j`,
the tangle at the time `u₁` has the two ends of the rectangle `a u₁ j`, in the same order, and
the ends of the rectangles `a u j` stay over `x`. -/
theorem StatedTangle.HasTwoEnds.of_deformation {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hT : T.1.1 = bandSystemSet (c u₀) (a u₀)) (hT' : T'.1.1 = bandSystemSet (c u₁) (a u₁))
    (hx : connectedComponentIn X x = {x}) (hF : T.HasTwoEnds x e) :
    ∃ (j : Fin m) (b : Bool), e 0 = endSegment (a u₀) (j, b) ∧
      e 1 = endSegment (a u₀) (j, !b) ∧
      T'.HasTwoEnds x ![endSegment (a u₁) (j, b), endSegment (a u₁) (j, !b)] ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ β : Bool, (a u j (endParam β, 0)).1 = x := by
  obtain ⟨j, b, hj, he0, he1⟩ := hF.exists_arc (hpar u₀ hu₀) hT
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hstart : ∀ β : Bool, (a u₀ j (endParam β, 0)).1 = x := by
    intro β
    have hm : a u₀ j (endParam β, 0) ∈ endSegment (a u₀) (j, β) := ⟨0, h0, rfl⟩
    by_cases hβ : β = b
    · exact hF.2.2.1 0 _ (he0 ▸ hβ ▸ hm)
    · have hβ' : β = !b := by cases β <;> cases b <;> simp_all
      exact hF.2.2.1 1 _ (he1 ▸ hβ' ▸ hm)
  -- the points under the ends do not move
  have hbase : ∀ (β : Bool) (u : ℝ), u ∈ Icc (0 : ℝ) 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      (a u j (endParam β, s)).1 = x := by
    intro β u hu s hs
    have hcont : ContinuousOn (fun u : ℝ => (a u j (endParam β, 0)).1) (Icc 0 1) := by
      refine continuous_fst.comp_continuousOn ?_
      exact (hsm.2 j).continuousOn.comp
        (f := fun u : ℝ => (u, (endParam β, (0 : ℝ)))) (by fun_prop)
        fun u _ => ⟨mem_univ _, endParam_mem_bandRect β h0⟩
    have hpre := isPreconnected_Icc.image _ hcont
    have hsub : (fun u : ℝ => (a u j (endParam β, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hpar u hu).end_mem (j, β)
    have hmem : (a u j (endParam β, 0)).1 ∈
        connectedComponentIn X (a u₀ j (endParam β, 0)).1 :=
      hpre.subset_connectedComponentIn (mem_image_of_mem _ hu₀) hsub (mem_image_of_mem _ hu)
    rw [hstart β, hx] at hmem
    rw [((hpar u hu).2.1 j _ (endParam_mem β) s hs).2]
    exact hmem
  have hcont : ∀ (β : Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      ContinuousOn (fun u : ℝ => (a u j (endParam β, s)).2) (Icc 0 1) := by
    intro β s hs
    refine continuous_snd.comp_continuousOn ?_
    exact (hsm.2 j).continuousOn.comp (f := fun u : ℝ => (u, (endParam β, s)))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect β hs⟩
  refine ⟨j, b, he0, he1, ⟨?_, ?_, ?_, ?_⟩, fun u hu β => hbase β u hu 0 h0⟩
  · ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst (hpar u₁ hu₁) hT', mem_iUnion]
    constructor
    · rintro ⟨⟨j', β⟩, hp⟩
      obtain rfl := hj j'
      by_cases hβ : β = b
      · exact ⟨0, by simpa [hβ] using hp⟩
      · have hβ' : β = !b := by cases β <;> cases b <;> simp_all
        exact ⟨1, by simpa [hβ'] using hp⟩
    · rintro ⟨k, hp⟩
      fin_cases k
      · exact ⟨(j, b), by simpa using hp⟩
      · exact ⟨(j, !b), by simpa using hp⟩
  · intro k
    fin_cases k
    · exact ⟨(hpar u₁ hu₁).isCompact_endSegment (j, b), ⟨_, 0, h0, rfl⟩,
        (hpar u₁ hu₁).isPreconnected_endSegment (j, b)⟩
    · exact ⟨(hpar u₁ hu₁).isCompact_endSegment (j, !b), ⟨_, 0, h0, rfl⟩,
        (hpar u₁ hu₁).isPreconnected_endSegment (j, !b)⟩
  · intro k y hy
    fin_cases k
    · obtain ⟨s, hs, rfl⟩ : y ∈ endSegment (a u₁) (j, b) := by simpa using hy
      exact hbase b u₁ hu₁ s hs
    · obtain ⟨s, hs, rfl⟩ : y ∈ endSegment (a u₁) (j, !b) := by simpa using hy
      exact hbase (!b) u₁ hu₁ s hs
  · intro y hy y' hy'
    obtain ⟨s, hs, rfl⟩ : y ∈ endSegment (a u₁) (j, !b) := by simpa using hy
    obtain ⟨s', hs', rfl⟩ : y' ∈ endSegment (a u₁) (j, b) := by simpa using hy'
    have hne : ∀ u ∈ Icc (0 : ℝ) 1, (a u j (endParam (!b), s)).2 -
        (a u j (endParam b, s')).2 ≠ 0 := by
      intro u hu hzero
      have hp := hpar u hu
      have hr := endParam_mem_bandRect (!b) hs
      have hr' := endParam_mem_bandRect b hs'
      have hmem : a u j (endParam (!b), s) ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨j, _, hr, rfl⟩)
      have hmem' : a u j (endParam b, s') ∈ bandSystemSet (c u) (a u) :=
        Or.inr (mem_iUnion.2 ⟨j, _, hr', rfl⟩)
      have hb := (hp.1.2.2.2.2.1 j _ hr).2 (endParam_mem (!b))
      have hb' := (hp.1.2.2.2.2.1 j _ hr').2 (endParam_mem b)
      have hsame : (a u j (endParam (!b), s)).1 = (a u j (endParam b, s')).1 :=
        (hbase (!b) u hu s hs).trans (hbase b u hu s' hs').symm
      have heq := hp.2.2.2 _ hmem _ hmem' hb hb' (by rw [hsame]) (sub_eq_zero.1 hzero)
      obtain ⟨-, hq⟩ := hp.1.2.2.2.1 j j _ hr _ hr' heq
      have := endParam_injective (congrArg Prod.fst hq)
      cases b <;> simp at this
    have hstart' : 0 < (a u₀ j (endParam (!b), s)).2 - (a u₀ j (endParam b, s')).2 := by
      rw [sub_pos]
      exact hF.2.2.2 _ (he1 ▸ ⟨s, hs, rfl⟩) _ (he0 ▸ ⟨s', hs', rfl⟩)
    exact sub_pos.1 (pos_of_continuousOn_of_ne_zero ((hcont (!b) s hs).sub (hcont b s' hs')) hne
      hu₀ hu₁ hstart')

/-- **The number of turns follows a deformation**, when the point `x` is isolated in the end
locus. -/
theorem StatedTangle.IsArcTurns.of_deformation {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (hT : T.1.1 = bandSystemSet (c u₀) (a u₀)) (hT' : T'.1.1 = bandSystemSet (c u₁) (a u₁))
    (hx : connectedComponentIn X x = {x}) (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0)
    (hN : T.IsArcTurns g x N) : T'.IsArcTurns g x N := by
  obtain ⟨e, -, -, hF, -, -, -⟩ := hN.exists_logJoined
  obtain ⟨j, b, he0, he1, hF', hbase⟩ := hF.of_deformation hsm hpar hu₀ hu₁ hT hT' hx
  obtain ⟨N', hN'⟩ := hF'.exists_isArcTurns hg hg0
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨z0, z0⟩
  have hac : ContinuousOn (fun p : ℝ × ℝ => a p.1 j (p.2, 0)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (hsm.2 j).continuousOn.comp (f := fun p : ℝ × ℝ => (p.1, (p.2, (0 : ℝ)))) (by fun_prop)
      fun p hp => ⟨mem_univ _, hp.2, by norm_num, by norm_num⟩
  obtain ⟨Lg, hL, hLexp⟩ := Complex.exists_continuousOn_log_of_starConvex
    (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).starConvex h00) h00
    (F := fun p : ℝ × ℝ => g (a p.1 j (p.2, 0)).1)
    (hg.comp_continuousOn (continuous_fst.comp_continuousOn hac)) (fun p _ => hg0 _)
  have hslice : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t : ℝ => Lg (u, t)) (Icc 0 1) :=
    fun u hu => hL.comp (f := fun t : ℝ => (u, t)) (by fun_prop) fun t ht => ⟨hu, ht⟩
  have hcore : ∀ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (B : Set (S × ℝ)),
      B = bandSystemSet (c u) (a u) →
      LogJoined (fun p => g p.1) B (a u j (0, 0)) (a u j (1, 0)) (Lg (u, 1) - Lg (u, 0)) := by
    intro u hu B hB
    refine (hpar u hu).logJoined_core j (l := fun t => Lg (u, t)) le_rfl zero_le_one le_rfl
      (fun t ht => ?_) (hslice u hu) (fun t ht => hLexp (u, t) ⟨hu, ht⟩)
    rw [hB]
    exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨ht, by norm_num, by norm_num⟩, rfl⟩)
  have E₀ := hN.eq_of_core hF he0 he1 (hcore u₀ hu₀ _ hT)
  have E₁ := hN'.eq_of_core hF' (b := b) (by simp) (by simp) (hcore u₁ hu₁ _ hT')
  have hconst := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_Icc
    (ℓ₁ := fun u : ℝ => Lg (u, 1)) (ℓ₂ := fun u : ℝ => Lg (u, 0))
    (hL.comp (f := fun u : ℝ => (u, (1 : ℝ))) (by fun_prop) fun u hu => ⟨hu, z1⟩)
    (hL.comp (f := fun u : ℝ => (u, (0 : ℝ))) (by fun_prop) fun u hu => ⟨hu, z0⟩)
    (fun u hu => by
      rw [hLexp (u, 1) ⟨hu, z1⟩, hLexp (u, 0) ⟨hu, z0⟩]
      show g (a u j (1, 0)).1 = g (a u j (0, 0)).1
      rw [show ((1 : ℝ), (0 : ℝ)) = (endParam true, 0) from rfl, hbase u hu true,
        show ((0 : ℝ), (0 : ℝ)) = (endParam false, 0) from rfl, hbase u hu false]) hu₀ hu₁
  have hNN : (N : ℂ) * (2 * π * Complex.I) = N' * (2 * π * Complex.I) := by
    cases b with
    | false =>
      simp only [cond_false, one_mul] at E₀ E₁
      linear_combination E₁ - E₀ - hconst
    | true =>
      simp only [cond_true] at E₀ E₁
      linear_combination E₀ - E₁ + hconst
  have h2 := mul_right_cancel₀ Complex.two_pi_I_ne_zero hNN
  have h3 : N = N' := by exact_mod_cast h2
  rw [h3]
  exact hN'

/-- **The number of turns is invariant under isotopy**, when the point `x` is isolated in the
end locus. -/
theorem StatedTangle.IsotopicB.isArcTurns_iff (h : T.IsotopicB T')
    (hx : connectedComponentIn X x = {x}) (hg : Continuous g) (hg0 : ∀ z, g z ≠ 0) :
    T.IsArcTurns g x N ↔ T'.IsArcTurns g x N := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hB : T.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst hT
  have hB' : T'.1.1 = bandSystemSet (c 1) (a 1) := congrArg Prod.fst hT'
  exact ⟨fun hN => hN.of_deformation hsm hpar h0 h1 hB hB' hx hg hg0,
    fun hN => hN.of_deformation hsm hpar h1 h0 hB' hB hx hg hg0⟩

/-! ### A larger tangle with the same ends, and trivial arcs -/

/-- If a tangle is contained in another tangle with the same ends, and both arcs have a number
of turns, the two numbers are equal. -/
theorem StatedTangle.IsArcTurns.eq_of_subset (hN : T.IsArcTurns g x N)
    (hN' : T'.IsArcTurns g x N') (hsub : T.1.1 ⊆ T'.1.1) (hends : T.1.2 = T'.1.2) : N = N' := by
  obtain ⟨e, y₀, y₁, hF, hy₀, hy₁, hJ⟩ := hN.exists_logJoined
  have h := hN'.eq_of_logJoined ((StatedTangle.hasTwoEnds_congr hends).1 hF) hy₀ hy₁
    (hJ.mono hsub)
  have h2 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h
  exact_mod_cast h2

/-- A tangle with a trivial arc which has two ends over the point `x`, isolated in the end locus,
makes no turn: the disc of the trivial arc carries a logarithm, which is constant on its two
sides and on its bottom path. -/
theorem StatedTangle.IsContractibleArcUnion.isArcTurns_eq_zero
    (h : T.IsContractibleArcUnion T') (hx : connectedComponentIn X x = {x}) (hg : Continuous g)
    (hg0 : ∀ z, g z ≠ 0) (hN : T'.IsArcTurns g x N) : N = 0 := by
  obtain ⟨n, m, c, a, σ, j, D, hca, hT', -, hD, htop, hside, -, -⟩ := h
  have hB : T'.1.1 = bandSystemSet c a := congrArg Prod.fst hT'
  obtain ⟨e, -, -, hF, -, -, -⟩ := hN.exists_logJoined
  obtain ⟨j₀, b, hj, he0, he1⟩ := hF.exists_arc hca hB
  obtain rfl := hj j
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨z0, z0⟩
  obtain ⟨Λ, hΛ, hΛexp⟩ := Complex.exists_continuousOn_log_of_starConvex
    (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).starConvex h00) h00
    (F := fun p : ℝ × ℝ => g (D p).1) (hg.comp_continuousOn (continuous_fst.comp_continuousOn hD))
    (fun p _ => hg0 _)
  -- the top edge of the disc is the middle line of the arc
  have hJ : LogJoined (fun p => g p.1) T'.1.1 (a j (0, 0)) (a j (1, 0)) (Λ (1, 1) - Λ (0, 1)) := by
    refine hca.logJoined_core j (l := fun t => Λ (t, 1)) le_rfl zero_le_one le_rfl
      (fun t ht => ?_)
      (hΛ.comp (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop) fun t ht => ⟨ht, z1⟩)
      (fun t ht => by rw [hΛexp (t, 1) ⟨ht, z1⟩, (htop t ht).1])
    rw [hB]
    exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨ht, hz⟩, rfl⟩)
  have E := hN.eq_of_core hF he0 he1 hJ
  have hbase0 : (a j (0, 0)).1 = x := by
    have hm : a j (0, 0) ∈ endSegment a (j, false) := ⟨0, hz, rfl⟩
    cases b with
    | false => exact hF.2.2.1 0 _ (he0 ▸ hm)
    | true => exact hF.2.2.1 1 _ (he1 ▸ hm)
  -- the two sides of the disc are points
  have s1 : Λ (1, 1) - Λ (1, 0) = 0 := by
    have h := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_Icc
      (ℓ₁ := fun u : ℝ => Λ (1, u)) (ℓ₂ := fun _ => Λ (1, 0))
      (hΛ.comp (f := fun u : ℝ => ((1 : ℝ), u)) (by fun_prop) fun u hu => ⟨z1, hu⟩)
      continuousOn_const
      (fun u hu => by
        rw [hΛexp (1, u) ⟨z1, hu⟩, hΛexp (1, 0) ⟨z1, z0⟩, (hside u hu).2, (hside 0 z0).2])
      z0 z1
    simpa using h
  have s0 : Λ (0, 1) - Λ (0, 0) = 0 := by
    have h := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_Icc
      (ℓ₁ := fun u : ℝ => Λ (0, u)) (ℓ₂ := fun _ => Λ (0, 0))
      (hΛ.comp (f := fun u : ℝ => ((0 : ℝ), u)) (by fun_prop) fun u hu => ⟨z0, hu⟩)
      continuousOn_const
      (fun u hu => by
        rw [hΛexp (0, u) ⟨z0, hu⟩, hΛexp (0, 0) ⟨z0, z0⟩, (hside u hu).1, (hside 0 z0).1])
      z0 z1
    simpa using h
  -- the bottom path stays over `x`
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, 0)).1 = x := by
    have hcont : ContinuousOn (fun t : ℝ => (D (t, 0)).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn
        (hD.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, z0⟩)
    have hpre := isPreconnected_Icc.image _ hcont
    have hsub : (fun t : ℝ => (D (t, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨t, ht, rfl⟩
      exact (htop t ht).2
    intro t ht
    have hmem : (D (t, 0)).1 ∈ connectedComponentIn X (D (0, 0)).1 :=
      hpre.subset_connectedComponentIn (mem_image_of_mem _ z0) hsub (mem_image_of_mem _ ht)
    rw [(hside 0 z0).1, hbase0, hx] at hmem
    exact hmem
  have sb : Λ (1, 0) - Λ (0, 0) = 0 := by
    have h := Complex.log_sub_log_eq_of_isPreconnected isPreconnected_Icc
      (ℓ₁ := fun t : ℝ => Λ (t, 0)) (ℓ₂ := fun _ => Λ (0, 0))
      (hΛ.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, z0⟩)
      continuousOn_const
      (fun t ht => by
        rw [hΛexp (t, 0) ⟨ht, z0⟩, hΛexp (0, 0) ⟨z0, z0⟩, hconst t ht, hconst 0 z0])
      z0 z1
    simpa using h
  have hzero : (N : ℂ) * (2 * π * Complex.I) = 0 := by
    cases b with
    | false =>
      simp only [cond_false, one_mul] at E
      linear_combination -E + s1 + sb - s0
    | true =>
      simp only [cond_true] at E
      linear_combination E - s1 - sb + s0
  rcases mul_eq_zero.1 hzero with h | h
  · exact_mod_cast h
  · exact absurd h Complex.two_pi_I_ne_zero

end Turns

end Skein
