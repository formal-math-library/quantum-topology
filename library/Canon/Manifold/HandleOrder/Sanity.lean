/-
Examples and properties of handle orders on four-manifolds.
-/
import Canon.Manifold.HandleOrder
import Canon.Lemmas.Manifold.HandleOrderModels
import Canon.Lemmas.Manifold.SphereSquareSteps
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Handle orders: examples

The four-sphere with one minimum and one maximum is handle-ordered, the product of two two-spheres
is so with two handles of index two, and the product of a circle and a three-sphere with a handle of
each of the indices zero, one, three and four, where orbits do join the saddles to the extremes. On
manifolds that are not compact there are also three copies of `ℝ⁴` with a minimum, a saddle of index
two and a maximum. Each condition is failed by a model that meets the others.

The two levels are regular, each orbit crosses each of them at most once, and turning the function
and the flow round gives a handle order again. A compact manifold with a handle order is connected
and every orbit joins two handles. On a closed manifold the notion is that of handle theory: an
ordered Morse function with one minimum and one maximum and orbits that go up in index.
-/

noncomputable section

namespace Manifold

open Filter Set Export.Manifold
open scoped Manifold ContDiff Topology
open HandleModels

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] {f : M → ℝ}
  {X : ∀ x : M, TangentSpace (𝓡 4) x} {φ : ℝ → M → M} {a b : ℝ}

/-- The critical points of the function are the zeros of the field. -/
theorem IsHandleOrdered.isCriticalPoint_iff (h : IsHandleOrdered f X φ a b) (p : M) :
    IsCriticalPoint (𝓡 4) f p ↔ X p = 0 := by
  refine ⟨h.isPseudoGradient.eq_zero p, fun hp => ?_⟩
  by_contra hc
  have h' := h.isPseudoGradient.pos p hc
  rw [hp, map_zero] at h'
  exact lt_irrefl (0 : ℝ) h'

/-- Both levels are regular. -/
theorem IsHandleOrdered.apply_ne_level (h : IsHandleOrdered f X φ a b) {p : M} (hp : X p = 0) :
    f p ≠ a ∧ f p ≠ b := by
  have := h.levels_lt
  rcases (show morseIndexB (𝓡 4) f p ≤ 1 ∨ morseIndexB (𝓡 4) f p = 2 ∨
      3 ≤ morseIndexB (𝓡 4) f p by omega) with h1 | h2 | h3
  · have := h.index_low p hp h1
    exact ⟨this.ne, by linarith⟩
  · obtain ⟨h1, h1'⟩ := h.index_middle p hp h2
    exact ⟨h1.ne', h1'.ne⟩
  · have := h.index_high p hp h3
    exact ⟨by linarith, this.ne'⟩

/-- An orbit crosses each of the two levels at most once. -/
theorem IsHandleOrdered.eq_of_mem_level (h : IsHandleOrdered f X φ a b) {x : M} {l : ℝ}
    (hl : l = a ∨ l = b) {s t : ℝ} (hs : f (φ s x) = l) (ht : f (φ t x) = l) : s = t := by
  have hd : ∀ r, HasDerivAt (fun r => f (φ r x) - l)
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (φ r x) (X (φ r x))) r := fun r =>
    (hasDerivAt_comp_integralCurve (h.isMIntegralCurve x) r
      (h.isPseudoGradient.isMorseFunction.contMDiff.mdifferentiableAt (by simp))).sub_const l
  have hg : Continuous fun r => f (φ r x) - l :=
    continuous_iff_continuousAt.2 fun r => (hd r).continuousAt
  have hpos : ∀ r, f (φ r x) - l = 0 → ∃ d, 0 < d ∧ HasDerivAt (fun r => f (φ r x) - l) d r :=
    fun r hr => ⟨_, h.isPseudoGradient.pos _ fun hc => by
      have hne := h.apply_ne_level ((h.isCriticalPoint_iff _).1 hc)
      rcases hl with rfl | rfl
      · exact hne.1 (sub_eq_zero.1 hr)
      · exact hne.2 (sub_eq_zero.1 hr), hd r⟩
  obtain ⟨h1, h2⟩ := sign_of_deriv_pos_at_zeros hg hpos (sub_eq_zero.2 hs)
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact absurd (h1 t hlt) (by simp [ht])
  · exact heq
  · exact absurd (h2 t hgt) (by simp [ht])

/-- Handles of index one hang on the zero of index zero alone: any orbit into such a saddle comes
from the minimum. -/
theorem IsHandleOrdered.tendsto_minimum (h : IsHandleOrdered f X φ a b) {m x q : M}
    (hm : X m = 0) (hm0 : morseIndexB (𝓡 4) f m = 0) (hq : X q = 0)
    (hq1 : morseIndexB (𝓡 4) f q = 1) (hxq : x ≠ q)
    (hx : Tendsto (fun t => φ t x) atTop (𝓝 q)) : Tendsto (fun t => φ t x) atBot (𝓝 m) := by
  obtain ⟨p, hp, hp0, hlim⟩ := h.branch_low x q hq hq1 hxq hx
  exact h.existsUnique_minimum.unique ⟨hp, hp0⟩ ⟨hm, hm0⟩ ▸ hlim

/-- Turning function and flow round gives a handle order, with the indices `i` and `4 - i`
interchanged. -/
theorem IsHandleOrdered.neg (h : IsHandleOrdered f X φ a b) :
    IsHandleOrdered (fun x => -f x) (fun x => -X x) (fun t => φ (-t)) (-b) (-a) := by
  have : IsManifold (𝓡 4) 2 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hfun : (fun x => -f x) = fun x => 0 - f x := funext fun x => (zero_sub _).symm
  have hpg := h.isPseudoGradient
  have hcrit : ∀ p, IsCriticalPoint (𝓡 4) (fun x => -f x) p ↔ IsCriticalPoint (𝓡 4) f p :=
    fun p => by rw [hfun]; exact isCriticalPoint_const_sub_iff 0
  have hidx : ∀ p, X p = 0 →
      morseIndexB (𝓡 4) (fun x => -f x) p + morseIndexB (𝓡 4) f p = 4 := fun p hp => by
    rw [hfun, morseIndex_const_sub_add BoundarylessManifold.isInteriorPoint
      ((hpg.isMorseFunction.contMDiff p).of_le (WithTop.coe_le_coe.2 le_top))
      (hpg.isMorseFunction.nondegenerate p ((h.isCriticalPoint_iff p).2 hp))]
    simp
  have hpg' : IsPseudoGradient 4 (fun x => -f x) (fun x => -X x) := by
    refine ⟨⟨hpg.isMorseFunction.contMDiff.neg, fun p hp => ?_⟩, ?_, fun x hx => ?_,
      fun p hp => ?_⟩
    · rw [hfun, isNondegenerateCriticalPoint_const_sub_iff]
      exact hpg.isMorseFunction.nondegenerate p ((hcrit p).1 hp)
    · exact ContMDiff.neg_section hpg.contMDiff_field
    · have hpos := hpg.pos x fun hc => hx ((hcrit x).2 hc)
      have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f x :=
        hpg.isMorseFunction.contMDiff.mdifferentiableAt (by simp)
      rw [show (fun x => -f x) = -f from rfl, hd.hasMFDerivAt.neg.mfderiv]
      exact lt_of_lt_of_eq hpos ((neg_neg _).symm.trans (congrArg Neg.neg
        (map_neg (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x) (X x)).symm))
    · obtain ⟨e, he, ε, hpe, hep, hε, hform⟩ := hpg.normal_form p ((hcrit p).1 hp)
      refine ⟨e, he, fun i => -ε i, hpe, hep, fun i => ?_, fun x hx => ⟨?_, ?_⟩⟩
      · rcases hε i with h1 | h1 <;> simp [h1]
      · simp only [(hform x hx).1, neg_mul, Finset.sum_neg_distrib]
        ring
      · rw [map_neg, (hform x hx).2]
        refine PiLp.ext (p := 2) (α := fun _ : Fin 4 => ℝ) fun i => ?_
        show -(2 * ε i * e x i) = 2 * -ε i * e x i
        ring
  refine ⟨hpg', fun x => by simpa using h.flow_zero x, fun x => ?_, by linarith [h.levels_lt],
    fun p hp q hq hpq => h.injOn_zeros (by simpa using hp) (by simpa using hq) (neg_inj.1 hpq),
    fun p hp hi => ?_, fun p hp hi => ?_, fun p hp hi => ?_, ?_, ?_, ?_, ?_⟩
  · have hc := (h.isMIntegralCurve x).comp_mul (-1)
    convert hc using 1
    · ext t
      simp
    · ext y
      simp
  all_goals simp only [neg_eq_zero] at *
  · have := h.index_high p hp (by have := hidx p hp; omega)
    linarith
  · obtain ⟨h1, h2⟩ := h.index_middle p hp (by have := hidx p hp; omega)
    exact ⟨by linarith, by linarith⟩
  · have := h.index_low p hp (by have := hidx p hp; omega)
    linarith
  · obtain ⟨p, ⟨hp, hi⟩, huniq⟩ := h.existsUnique_maximum
    refine ⟨p, ⟨hp, by have := hidx p hp; omega⟩, fun q ⟨hq, hqi⟩ => huniq q ⟨hq, ?_⟩⟩
    have := hidx q hq; omega
  · obtain ⟨p, ⟨hp, hi⟩, huniq⟩ := h.existsUnique_minimum
    refine ⟨p, ⟨hp, by have := hidx p hp; omega⟩, fun q ⟨hq, hqi⟩ => huniq q ⟨hq, ?_⟩⟩
    have := hidx q hq; omega
  · intro x q hq hi hxq hlim
    obtain ⟨p, hp, hp4, hlim'⟩ := h.branch_high x q hq (by have := hidx q hq; omega) hxq
      (by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop)
    exact ⟨p, hp, by have := hidx p hp; omega, hlim'.comp tendsto_neg_atBot_atTop⟩
  · intro x q hq hi hxq hlim
    obtain ⟨p, hp, hp0, hlim'⟩ := h.branch_low x q hq (by have := hidx q hq; omega) hxq
      (by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot)
    exact ⟨p, hp, by have := hidx p hp; omega, hlim'.comp tendsto_neg_atTop_atBot⟩

end General

section Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] {f : M → ℝ}
  {X : ∀ x : M, TangentSpace (𝓡 4) x} {φ : ℝ → M → M} {a b : ℝ}

/-- A compact manifold with a handle order is connected: no handle floats free of the others. -/
theorem IsHandleOrdered.connectedSpace [CompactSpace M] (h : IsHandleOrdered f X φ a b) :
    ConnectedSpace M :=
  h.isPseudoGradient.isMorseFunction.connectedSpace (by
    simpa only [h.isCriticalPoint_iff] using h.existsUnique_minimum)

/-- On a closed manifold every orbit of a handle order joins two handles, the lower one first. -/
theorem IsHandleOrdered.exists_tendsto [T2Space M] [CompactSpace M]
    (h : IsHandleOrdered f X φ a b) {x : M} (hx : X x ≠ 0) :
    ∃ p q, X p = 0 ∧ X q = 0 ∧ f p < f q ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) ∧
      Tendsto (fun t => φ t x) atTop (𝓝 q) := by
  obtain ⟨p, q, hp, hq, h1, h2, h3⟩ :=
    h.isPseudoGradient.exists_tendsto h.flow_zero h.isMIntegralCurve x
  exact ⟨p, q, hp, hq, (h3 hx).1.trans (h3 hx).2, h1, h2⟩

/-- On a closed manifold the notion is the one of handle theory: a Morse function with distinct
critical values in the order of the indices, one minimum and one maximum, and a pseudo-gradient
whose orbits go from lower to higher index, as they do when stable and unstable manifolds are
transverse, are handle-ordered. -/
theorem isHandleOrdered_of_index_lt [T2Space M] [CompactSpace M] (hX : IsPseudoGradient 4 f X)
    (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X)
    (hinj : InjOn f {p | X p = 0}) (hab : a < b)
    (hlow : ∀ p, X p = 0 → morseIndexB (𝓡 4) f p ≤ 1 → f p < a)
    (hmid : ∀ p, X p = 0 → morseIndexB (𝓡 4) f p = 2 → f p ∈ Ioo a b)
    (hhigh : ∀ p, X p = 0 → 3 ≤ morseIndexB (𝓡 4) f p → b < f p)
    (hmin : ∃! p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 0)
    (hmax : ∃! p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 4)
    (hlt : ∀ x p q, X x ≠ 0 → Tendsto (fun t => φ t x) atBot (𝓝 p) →
      Tendsto (fun t => φ t x) atTop (𝓝 q) → morseIndexB (𝓡 4) f p < morseIndexB (𝓡 4) f q) :
    IsHandleOrdered f X φ a b := by
  have hne : ∀ {x q : M} {l : Filter ℝ} [l.NeBot], Tendsto (fun t => φ t x) l (𝓝 q) → x ≠ q →
      X x ≠ 0 := fun {x q l} _ hlim hxq hx => hxq <| by
    have h1 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hX.contMDiff_field.of_le (by simp)) (hφ x) (isMIntegralCurve_const hx) (h0 x)
    rw [h1] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  refine ⟨hX, h0, hφ, hab, hinj, hlow, hmid, hhigh, hmin, hmax, fun x q hq hi hxq hlim => ?_,
    fun x q hq hi hxq hlim => ?_⟩
  · obtain ⟨p, q', hp, -, h1, h2, -⟩ := hX.exists_tendsto h0 hφ x
    exact ⟨p, hp, by have := hlt x p q (hne hlim hxq) h1 hlim; omega, h1⟩
  · obtain ⟨p', q', -, hq', h1, h2, -⟩ := hX.exists_tendsto h0 hφ x
    have h4 : morseIndexB (𝓡 4) f q' ≤ 4 := (morseIndex_le_finrank f q').trans (by simp)
    exact ⟨q', hq', by have := hlt x q q' (hne hlim hxq) hlim h2; omega, h2⟩

end Closed

/-! ### Examples -/

/-- Example: the four-sphere with one minimum and one maximum, flowing from one pole to the
other by dilations of stereographic coordinates. -/
theorem isHandleOrdered_sphere (v : S4) :
    IsHandleOrdered (sphereFun v 30) (sphereField v) (sphereFlow v) 10 20 := by
  obtain ⟨hpg, hz, h4, h0⟩ := sphere_pseudoGradient v
  have hzero : ∀ p, sphereField v p = 0 ↔ p = v ∨ p = -v := fun p => Set.ext_iff.1 hz p
  refine ⟨hpg, sphereFlow_zero v, isMIntegralCurve_sphereFlow v, by norm_num, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    rcases (hzero p).1 hp with rfl | rfl <;> rcases (hzero q).1 hq with rfl | rfl <;>
      simp_all
  · intro p hp hi
    rcases (hzero p).1 hp with rfl | rfl
    · omega
    · simp
  · intro p hp hi
    rcases (hzero p).1 hp with rfl | rfl <;> omega
  · intro p hp hi
    rcases (hzero p).1 hp with rfl | rfl
    · norm_num
    · omega
  · refine ⟨-v, ⟨(hzero _).2 (Or.inr rfl), h0⟩, fun q ⟨hq, hqi⟩ => ?_⟩
    rcases (hzero q).1 hq with rfl | rfl
    · omega
    · rfl
  · refine ⟨v, ⟨(hzero _).2 (Or.inl rfl), h4⟩, fun q ⟨hq, hqi⟩ => ?_⟩
    rcases (hzero q).1 hq with rfl | rfl
    · rfl
    · omega
  · intro x q hq hi
    rcases (hzero q).1 hq with rfl | rfl <;> omega
  · intro x q hq hi
    rcases (hzero q).1 hq with rfl | rfl <;> omega

/-- Example: copies of `ℝ⁴` whose quadratic functions have distinct centre values in the order
of their indices, with one index zero, one index four and none of index one or three. -/
theorem isHandleOrdered_pieces {k : ℕ} {m : Fin k → ℕ} {c : Fin k → ℝ} {a b : ℝ}
    (hm : ∀ i, m i = 0 ∨ m i = 2 ∨ m i = 4) (hab : a < b) (hc : Function.Injective c)
    (hlow : ∀ i, m i = 0 → c i < a) (hmid : ∀ i, m i = 2 → c i ∈ Ioo a b)
    (hhigh : ∀ i, m i = 4 → b < c i) (hmin : ∃! i, m i = 0) (hmax : ∃! i, m i = 4) :
    IsHandleOrdered (piecesFun (signs m) c) (piecesField (signs m)) (piecesFlow (signs m)) a b := by
  have h4 : ∀ i, m i ≤ 4 := fun i => by rcases hm i with h | h | h <;> omega
  have hz := @forall_zero k m c h4
  exact ⟨(pieces_pseudoGradient (signs m) c (signs_eq m)).1, piecesFlow_zero _,
    isMIntegralCurve_piecesFlow _, hab, injOn_zero m hc,
    hz (P := fun _ n r => n ≤ 1 → r < a)
      (fun i h => hlow i (by rcases hm i with h1 | h1 | h1 <;> omega)),
    hz (P := fun _ n r => n = 2 → r ∈ Ioo a b) hmid,
    hz (P := fun _ n r => 3 ≤ n → b < r)
      (fun i h => hhigh i (by rcases hm i with h1 | h1 | h1 <;> omega)),
    existsUnique_zero m c h4 hmin, existsUnique_zero m c h4 hmax,
    fun _ q hq hi => (hz (P := fun _ n _ => n ≠ 1)
      (fun i => by rcases hm i with h | h | h <;> omega) q hq hi).elim,
    fun _ q hq hi => (hz (P := fun _ n _ => n ≠ 3)
      (fun i => by rcases hm i with h | h | h <;> omega) q hq hi).elim⟩

/-- Example with a two-handle: a minimum, a saddle of index two and a maximum. -/
theorem isHandleOrdered_saddle :
    IsHandleOrdered (piecesFun (signs ![0, 2, 4]) ![0, 5, 10]) (piecesField (signs ![0, 2, 4]))
      (piecesFlow (signs ![0, 2, 4])) 3 7 := by
  refine isHandleOrdered_pieces (fun i => by fin_cases i <;> simp) (by norm_num) (fun i j h => ?_)
    (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) ⟨0, rfl, fun i => by fin_cases i <;> simp⟩
    ⟨2, rfl, fun i => by fin_cases i <;> simp⟩
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)

open Published5 in
/-- Example with handles of index two on a closed manifold: `S² × S²`, where the dilations of both
factors have a zero of index zero, two of index two and one of index four. -/
theorem isHandleOrdered_sphereSquare (v₁ v₂ : Sn 2) :
    IsHandleOrdered (SphereSquare.steps v₁ v₂) (SphereSquare.field v₁ v₂)
      (SphereSquare.flow v₁ v₂) 15 75 := by
  obtain ⟨hpg, hz, hi⟩ := SphereSquare.steps_pseudoGradient v₁ v₂
  have hall : ∀ {P : SphereSquare → ℕ → ℝ → Prop},
      (∀ i, P (SphereSquare.corner v₁ v₂ i) (![0, 2, 2, 4] i) (30 * i)) →
      ∀ p, SphereSquare.field v₁ v₂ p = 0 →
        P p (morseIndexB (𝓡 4) (SphereSquare.steps v₁ v₂) p) (SphereSquare.steps v₁ v₂ p) := by
    intro P h p hp
    obtain ⟨i, rfl⟩ := (hz p).1 hp
    rw [(hi i).1, (hi i).2]
    exact h i
  refine ⟨hpg, SphereSquare.flow_zero v₁ v₂, SphereSquare.isMIntegralCurve_flow v₁ v₂,
    by norm_num, fun p hp q hq hpq => ?_,
    hall (P := fun _ n r => n ≤ 1 → r < 15) fun i => ?_,
    hall (P := fun _ n r => n = 2 → r ∈ Ioo 15 75) fun i => ?_,
    hall (P := fun _ n r => 3 ≤ n → 75 < r) fun i => ?_,
    ⟨_, ⟨(hz _).2 ⟨0, rfl⟩, (hi 0).1⟩, fun q hq => hall (P := fun q n _ => n = 0 → q = _)
      (fun i => ?_) q hq.1 hq.2⟩,
    ⟨_, ⟨(hz _).2 ⟨3, rfl⟩, (hi 3).1⟩, fun q hq => hall (P := fun q n _ => n = 4 → q = _)
      (fun i => ?_) q hq.1 hq.2⟩,
    fun x q hq h1 => (hall (P := fun _ n _ => n ≠ 1) (fun i => ?_) q hq h1).elim,
    fun x q hq h3 => (hall (P := fun _ n _ => n ≠ 3) (fun i => ?_) q hq h3).elim⟩
  · obtain ⟨i, rfl⟩ := (hz p).1 hp
    obtain ⟨j, rfl⟩ := (hz q).1 hq
    rw [(hi i).2, (hi j).2, mul_right_inj' (by norm_num), Nat.cast_inj, Fin.val_inj] at hpq
    rw [hpq]
  all_goals fin_cases i <;> norm_num <;> rfl

/-- The zeros of the dilations of `S¹ × S³` with their indices. -/
private theorem prod_zero_cases (v₁ : Sn 1) (v₃ : Sn 3) {p : S1S3} (hp : prodField v₁ v₃ p = 0) :
    (p = (-v₁, -v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 0 ∧ prodFun v₁ v₃ p = 0) ∨
      (p = (v₁, -v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 1 ∧ prodFun v₁ v₃ p = 30) ∨
      (p = (-v₁, v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 3 ∧ prodFun v₁ v₃ p = 60) ∨
      (p = (v₁, v₃) ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) p = 4 ∧ prodFun v₁ v₃ p = 90) := by
  obtain ⟨-, hz, h0, h1, h3, h4⟩ := prod_pseudoGradient v₁ v₃
  obtain ⟨p₁, p₃⟩ := p
  obtain ⟨hp1, hp3⟩ : (p₁ = v₁ ∨ p₁ = -v₁) ∧ (p₃ = v₃ ∨ p₃ = -v₃) := (Set.ext_iff.1 hz _).1 hp
  rcases hp1 with rfl | rfl <;> rcases hp3 with rfl | rfl
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, h4, by simp [prodFun]; norm_num⟩))
  · exact Or.inr (Or.inl ⟨rfl, h1, by simp [prodFun]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h3, by simp [prodFun]⟩))
  · exact Or.inl ⟨rfl, h0, by simp [prodFun]⟩

/-- Example with handles of index one and three: `S¹ × S³`, where the dilations of both factors
have a zero of each of the indices zero, one, three and four. The orbits into the saddle of index
one come from the minimum, those out of the saddle of index three go to the maximum. -/
theorem isHandleOrdered_prod (v₁ : Sn 1) (v₃ : Sn 3) :
    IsHandleOrdered (prodFun v₁ v₃) (prodField v₁ v₃) (prodFlow v₁ v₃) 40 50 := by
  obtain ⟨hpg, hz, h0, h1, h3, h4⟩ := prod_pseudoGradient v₁ v₃
  have hcase := @prod_zero_cases v₁ v₃
  have hzero : ∀ p ∈ poles v₁ v₃, prodField v₁ v₃ p = 0 := fun p hp => (Set.ext_iff.1 hz p).2 hp
  refine ⟨hpg, prodFlow_zero v₁ v₃, isMIntegralCurve_prodFlow v₁ v₃, by norm_num,
    fun p hp q hq hpq => ?_, fun p hp hi => ?_, fun p hp hi => ?_, fun p hp hi => ?_,
    ⟨_, ⟨hzero _ ⟨Or.inr rfl, Or.inr rfl⟩, h0⟩, fun q hq => ?_⟩,
    ⟨_, ⟨hzero _ ⟨Or.inl rfl, Or.inl rfl⟩, h4⟩, fun q hq => ?_⟩,
    fun x q hq hi hxq hlim => ?_, fun x q hq hi hxq hlim => ?_⟩
  · rcases hcase hp with ⟨rfl, -, ha⟩ | ⟨rfl, -, ha⟩ | ⟨rfl, -, ha⟩ | ⟨rfl, -, ha⟩ <;>
      rcases hcase hq with ⟨rfl, -, hb⟩ | ⟨rfl, -, hb⟩ | ⟨rfl, -, hb⟩ | ⟨rfl, -, hb⟩ <;>
        first | rfl | (rw [ha, hb] at hpq; norm_num at hpq)
  · rcases hcase hp with ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ <;>
      first | omega | (rw [ha]; norm_num)
  · rcases hcase hp with ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ <;> omega
  · rcases hcase hp with ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ | ⟨-, hn, ha⟩ <;>
      first | omega | (rw [ha]; norm_num)
  · rcases hcase hq.1 with ⟨rfl, hn, -⟩ | ⟨rfl, hn, -⟩ | ⟨rfl, hn, -⟩ | ⟨rfl, hn, -⟩ <;>
      first | rfl | (have := hq.2; omega)
  · rcases hcase hq.1 with ⟨rfl, hn, -⟩ | ⟨rfl, hn, -⟩ | ⟨rfl, hn, -⟩ | ⟨rfl, hn, -⟩ <;>
      first | rfl | (have := hq.2; omega)
  · rcases hcase hq with ⟨-, hn, -⟩ | ⟨rfl, -, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩
    · omega
    rotate_left
    · omega
    · omega
    obtain ⟨x₁, x₃⟩ := x
    have hx3 : x₃ = -v₃ := by
      by_contra hne
      exact self_ne_neg v₃ (tendsto_nhds_unique (tendsto_sphereFlow_atTop v₃ hne)
        ((continuous_snd.tendsto _).comp hlim))
    subst hx3
    have hx1 : x₁ ≠ v₁ := fun he => hxq (by rw [he])
    refine ⟨_, hzero _ ⟨Or.inr rfl, Or.inr rfl⟩, h0, ?_⟩
    exact (tendsto_sphereFlow_atBot v₁ hx1).prodMk_nhds
      (tendsto_sphereFlow_atBot v₃ (self_ne_neg v₃).symm)
  · rcases hcase hq with ⟨-, hn, -⟩ | ⟨-, hn, -⟩ | ⟨rfl, -, -⟩ | ⟨-, hn, -⟩
    · omega
    · omega
    rotate_left
    · omega
    obtain ⟨x₁, x₃⟩ := x
    have hx3 : x₃ = v₃ := by
      by_contra hne
      exact (self_ne_neg v₃).symm (tendsto_nhds_unique (tendsto_sphereFlow_atBot v₃ hne)
        ((continuous_snd.tendsto _).comp hlim))
    subst hx3
    have hx1 : x₁ ≠ -v₁ := fun he => hxq (by rw [he])
    refine ⟨_, hzero _ ⟨Or.inl rfl, Or.inl rfl⟩, h4, ?_⟩
    exact (tendsto_sphereFlow_atTop v₁ hx1).prodMk_nhds
      (tendsto_sphereFlow_atTop x₃ (self_ne_neg x₃))

/-- In that example there is an orbit from the minimum into the saddle of index one, so the
condition on these orbits is not empty. -/
theorem exists_orbit_into_oneHandle (v₁ : Sn 1) (v₃ : Sn 3) :
    ∃ x q : S1S3, prodField v₁ v₃ q = 0 ∧ morseIndexB (𝓡 4) (prodFun v₁ v₃) q = 1 ∧ x ≠ q ∧
      Tendsto (fun t => prodFlow v₁ v₃ t x) atTop (𝓝 q) := by
  obtain ⟨-, hz, -, h1, -, -⟩ := prod_pseudoGradient v₁ v₃
  obtain ⟨y, hy⟩ := exists_ne (0 : En 1)
  have hne : (stereo v₁).symm y ≠ -v₁ := fun h =>
    hy (by rw [← stereo_right_inv v₁ y, h, stereo_neg_self])
  refine ⟨((stereo v₁).symm y, -v₃), (v₁, -v₃),
    (Set.ext_iff.1 hz _).2 ⟨Or.inl rfl, Or.inr rfl⟩, h1,
    fun h => stereo_symm_ne v₁ y (congrArg Prod.fst h), ?_⟩
  refine (tendsto_sphereFlow_atTop v₁ hne).prodMk_nhds ?_
  simp only [sphereFlow_neg]
  exact tendsto_const_nhds

/-! ### Models that fail one condition -/

/-- Equal levels are not allowed. -/
theorem not_isHandleOrdered_equal_levels (v : S4) :
    ¬IsHandleOrdered (sphereFun v 30) (sphereField v) (sphereFlow v) 15 15 :=
  fun h => lt_irrefl _ h.levels_lt

/-- Two saddles of index two with one value are not allowed. -/
theorem not_isHandleOrdered_equal_values :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2, 2, 4]) ![0, 5, 5, 10])
      (piecesField (signs ![0, 2, 2, 4])) (piecesFlow (signs ![0, 2, 2, 4])) 3 7 := by
  intro h
  have := h.injOn_zeros ((piecesField_eq_zero_iff _ _).2 ⟨1, rfl⟩)
    ((piecesField_eq_zero_iff _ _).2 ⟨2, rfl⟩) (by simp)
  exact absurd (congrArg pieceIdx this) (by simp [pieceIdx, piece])

/-- A saddle of index two below the lower level is not allowed. -/
theorem not_isHandleOrdered_low_saddle :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2, 4]) ![0, 5, 10]) (piecesField (signs ![0, 2, 4]))
      (piecesFlow (signs ![0, 2, 4])) 6 7 := by
  intro h
  have := h.index_middle _ ((piecesField_eq_zero_iff _ _).2 ⟨1, rfl⟩)
    (morseIndexB_piece _ _ (by simp))
  norm_num at this

/-- A minimum above the lower level is not allowed. -/
theorem not_isHandleOrdered_high_minimum :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2, 4]) ![4, 5, 10]) (piecesField (signs ![0, 2, 4]))
      (piecesFlow (signs ![0, 2, 4])) 3 7 := by
  intro h
  have := h.index_low _ ((piecesField_eq_zero_iff _ _).2 ⟨0, rfl⟩)
    (by rw [morseIndexB_piece _ _ (by simp)]; simp)
  norm_num at this

/-- A maximum below the upper level is not allowed. -/
theorem not_isHandleOrdered_low_maximum :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2, 4]) ![0, 5, 6]) (piecesField (signs ![0, 2, 4]))
      (piecesFlow (signs ![0, 2, 4])) 3 7 := by
  intro h
  have := h.index_high _ ((piecesField_eq_zero_iff _ _).2 ⟨2, rfl⟩)
    (by rw [morseIndexB_piece _ _ (by simp)]; simp)
  rw [piecesFun_piece_zero] at this
  exact absurd (show (7 : ℝ) < 6 from this) (by norm_num)

/-- Two minima are not allowed. -/
theorem not_isHandleOrdered_two_minima :
    ¬IsHandleOrdered (piecesFun (signs ![0, 0, 2, 4]) ![0, 1, 5, 10])
      (piecesField (signs ![0, 0, 2, 4])) (piecesFlow (signs ![0, 0, 2, 4])) 3 7 := by
  intro h
  have := h.existsUnique_minimum.unique
    ⟨(piecesField_eq_zero_iff _ _).2 ⟨0, rfl⟩, morseIndexB_piece _ _ (by simp)⟩
    ⟨(piecesField_eq_zero_iff _ _).2 ⟨1, rfl⟩, morseIndexB_piece _ _ (by simp)⟩
  exact absurd (congrArg pieceIdx this) (by simp [pieceIdx, piece])

/-- A maximum is required. -/
theorem not_isHandleOrdered_no_maximum :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2]) ![0, 5]) (piecesField (signs ![0, 2]))
      (piecesFlow (signs ![0, 2])) 3 7 := by
  intro h
  obtain ⟨p, ⟨hp, hi⟩, -⟩ := h.existsUnique_maximum
  obtain ⟨i, rfl⟩ := (piecesField_eq_zero_iff _ p).1 hp
  rw [morseIndexB_piece _ _ (by fin_cases i <;> simp)] at hi
  fin_cases i <;> simp at hi

/-- A minimum is required. -/
theorem not_isHandleOrdered_no_minimum :
    ¬IsHandleOrdered (piecesFun (signs ![2, 4]) ![5, 10]) (piecesField (signs ![2, 4]))
      (piecesFlow (signs ![2, 4])) 3 7 := by
  intro h
  obtain ⟨p, ⟨hp, hi⟩, -⟩ := h.existsUnique_minimum
  obtain ⟨i, rfl⟩ := (piecesField_eq_zero_iff _ p).1 hp
  rw [morseIndexB_piece _ _ (by fin_cases i <;> simp)] at hi
  fin_cases i <;> simp at hi

/-- A ray of an axis leaves every compact set, so it has no limit. -/
private theorem not_tendsto_piecesFlow_ray {k : ℕ} {w : Fin k → Fin 4 → ℝ} {i : Fin k} {j : Fin 4}
    {l : Filter ℝ} [l.NeBot] (hl : Tendsto (fun t => Real.exp (2 * w i j * t)) l atTop)
    (p : Pieces k) :
    ¬Tendsto (fun t => piecesFlow w t (piece i (EuclideanSpace.single j 1))) l (𝓝 p) := by
  intro h
  have hc : Continuous fun x : Pieces k => pieceCoord x j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  have h1 := (hc.tendsto p).comp h
  refine not_tendsto_nhds_of_tendsto_atTop hl _ (h1.congr fun t => ?_)
  rw [Function.comp_apply, piecesFlow_single]
  simp [pieceCoord, piece]

/-- A ray of an axis in the direction in which the flow contracts tends to the origin. -/
private theorem tendsto_piecesFlow_ray {k : ℕ} {w : Fin k → Fin 4 → ℝ} {i : Fin k} {j : Fin 4}
    {l : Filter ℝ} (hl : Tendsto (fun t => Real.exp (2 * w i j * t)) l (𝓝 0)) :
    Tendsto (fun t => piecesFlow w t (piece i (EuclideanSpace.single j 1))) l
      (𝓝 (piece i 0)) := by
  have h1 : Tendsto (fun t => Real.exp (2 * w i j * t) • EuclideanSpace.single j (1 : ℝ)) l
      (𝓝 (0 : E4)) := by
    simpa using hl.smul_const (EuclideanSpace.single j (1 : ℝ))
  refine (((contMDiff_piece i).continuous.tendsto 0).comp h1).congr fun t => ?_
  rw [piecesFlow_single, Function.comp_apply]
  congr 1
  ext l
  simp

/-- A one-handle must hang on the zero-handle: it is not allowed that an orbit into a saddle of
index one comes from infinity. -/
theorem not_isHandleOrdered_free_oneHandle :
    ¬IsHandleOrdered (piecesFun (signs ![0, 1, 2, 4]) ![0, 1, 5, 10])
      (piecesField (signs ![0, 1, 2, 4])) (piecesFlow (signs ![0, 1, 2, 4])) 3 7 := by
  intro h
  have hw : signs ![0, 1, 2, 4] 1 0 = -1 := by simp [signs]
  obtain ⟨p, -, -, hp⟩ := h.branch_low (piece 1 (EuclideanSpace.single 0 1)) (piece 1 0)
    ((piecesField_eq_zero_iff _ _).2 ⟨1, rfl⟩) (morseIndexB_piece _ _ (by simp))
    (fun he => by simpa [piece, pieceCoord] using congrArg pieceCoord he)
    (tendsto_piecesFlow_ray (by
      rw [hw]
      exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num)).2
        tendsto_id)))
  refine not_tendsto_piecesFlow_ray (l := atBot) ?_ p hp
  rw [hw]
  exact Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_iff_neg tendsto_id).2 (by norm_num))

/-- A three-handle must hang on the four-handle: it is not allowed that an orbit out of a saddle
of index three goes to infinity. -/
theorem not_isHandleOrdered_free_threeHandle :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2, 3, 4]) ![0, 5, 8, 10])
      (piecesField (signs ![0, 2, 3, 4])) (piecesFlow (signs ![0, 2, 3, 4])) 3 7 := by
  intro h
  have hw : signs ![0, 2, 3, 4] 2 3 = 1 := by simp [signs]
  obtain ⟨p, -, -, hp⟩ := h.branch_high (piece 2 (EuclideanSpace.single 3 1)) (piece 2 0)
    ((piecesField_eq_zero_iff _ _).2 ⟨2, rfl⟩) (morseIndexB_piece _ _ (by simp))
    (fun he => by simpa [piece, pieceCoord] using congrArg pieceCoord he)
    (tendsto_piecesFlow_ray (by
      rw [hw]
      exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by norm_num)).2
        tendsto_id)))
  refine not_tendsto_piecesFlow_ray (l := atTop) ?_ p hp
  rw [hw]
  exact Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (by norm_num)).2 tendsto_id)

/-- A family of maps that does not start at the identity is not the flow. -/
theorem not_isHandleOrdered_constant_flow (v : S4) :
    ¬IsHandleOrdered (sphereFun v 30) (sphereField v) (fun _ _ => v) 10 20 :=
  fun h => self_ne_neg v (h.flow_zero (-v))

/-- The flow run at double speed is not the flow. -/
theorem not_isHandleOrdered_fast_flow :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2, 4]) ![0, 5, 10]) (piecesField (signs ![0, 2, 4]))
      (fun t => piecesFlow (signs ![0, 2, 4]) (t * 2)) 3 7 := by
  intro h
  set x : Pieces 3 := piece 0 (EuclideanSpace.single 0 1)
  have h2 := (isMIntegralCurve_piecesFlow (signs ![0, 2, 4]) x).comp_mul 2 0
  have heq := DFunLike.congr_fun (hasMFDerivAt_unique h2 (h.isMIntegralCurve x 0)) (1 : ℝ)
  have hne : piecesField (signs ![0, 2, 4]) (piecesFlow (signs ![0, 2, 4]) (0 * 2) x) ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := (piecesField_eq_zero_iff _ _).1 h0
    rw [zero_mul, piecesFlow_zero] at hi
    simpa [x, piece, pieceCoord] using congrArg pieceCoord hi
  refine hne ?_
  set u := piecesField (signs ![0, 2, 4]) (piecesFlow (signs ![0, 2, 4]) (0 * 2) x)
  have heq' : (1 : ℝ) • (2 : ℝ) • u = (1 : ℝ) • u := heq
  rw [one_smul, one_smul, two_smul] at heq'
  exact add_eq_left.1 heq'

/-- Twice a pseudo-gradient has no normal form, so it gives no handle order, although the
function increases along it. -/
theorem not_isHandleOrdered_double :
    ¬IsHandleOrdered (piecesFun (signs ![0, 2, 4]) ![0, 5, 10])
      ((2 : ℝ) • piecesField (signs ![0, 2, 4]))
      (fun t => piecesFlow (signs ![0, 2, 4]) (t * 2)) 3 7 := by
  intro h
  set w := signs ![0, 2, 4]
  have hw1 : ∀ j, w 0 j = 1 := fun j => by simp [w, signs]
  have hcrit : IsCriticalPoint (𝓡 4) (piecesFun w ![0, 5, 10]) (piece 0 0) :=
    (h.isCriticalPoint_iff _).2 (by
      rw [Pi.smul_apply, (piecesField_eq_zero_iff _ _).2 ⟨0, rfl⟩, smul_zero])
  obtain ⟨e, he, ε, hpe, hep, hε, hform⟩ := h.isPseudoGradient.normal_form _ hcrit
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (e.symm.isOpen_inter_preimage (pieceChart (0 : Fin 3)).open_source) 0
    ⟨hep ▸ e.map_source hpe, by rw [mem_preimage, ← hep, e.left_inv hpe]; rfl⟩
  set y : E4 := EuclideanSpace.single 0 (r / 2)
  obtain ⟨hyt, hy0⟩ := hball (show y ∈ Metric.ball 0 r by
    simp [y, abs_of_pos hr]; linarith)
  set z := e.symm y
  have hze : z ∈ e.source := e.map_target hyt
  have hez : e z = y := e.right_inv hyt
  have hz : pieceIdx z = 0 := hy0
  have hs : (pieceChart (0 : Fin 3)) z = pieceCoord z := rfl
  obtain ⟨hf, hd⟩ := hform z hze
  have h1 := DiagQuadratic.mfderiv_apply_of_eq_quad ε he (fun x hx => (hform x hx).1) hze
    (((2 : ℝ) • piecesField w) z)
  have h2 := DiagQuadratic.mfderiv_apply_of_eq_quad (w 0) (pieceChart_mem (0 : Fin 3))
    (f := piecesFun w ![0, 5, 10]) (c := 0) (fun x hx => by
      rw [piecesFun, show pieceIdx x = 0 from hx]
      simp [DiagQuadratic.quad_apply]; rfl) hz (piecesField w z)
  rw [hd, hez] at h1
  rw [mfderiv_pieceChart_piecesField w hz, hs] at h2
  rw [Pi.smul_apply, map_smul] at h1
  replace h1 : 2 * (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (piecesFun w ![0, 5, 10]) z
      (piecesField w z)) = ∑ i, 2 * ε i * y i * (2 * ε i * y i) := h1
  rw [h2] at h1
  rw [hez] at hf
  simp only [piecesFun, hz, DiagQuadratic.quad_apply, hw1, DiagQuadratic.grad_apply] at h1 hf
  simp [y, Fin.sum_univ_four, pieceIdx, pieceCoord, piece] at h1 hf
  have hεsq : ε 0 * ε 0 = 1 := by rcases hε 0 with h' | h' <;> simp [h']
  have hr2 : (0 : ℝ) < (r / 2) ^ 2 := by positivity
  rcases hε 0 with h' | h' <;> rw [h'] at h1 hf <;> nlinarith

end Manifold

end
