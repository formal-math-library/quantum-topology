/-
Closed curves on the boundary torus of a tube, read in the angle coordinates of the tube.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TorusPoint
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Curves on the boundary torus of a tube

A tube `T` of a link parametrizes its `i`-th boundary torus by the plane: the pair of angles
`(s, θ)` goes to the point `T i (s, e^{iθ})`, and two pairs give the same point exactly when both
angles differ by integer multiples of `2π`.  A curve on the torus is given in these coordinates
by two real functions `a`, `b`, as `t ↦ T i (a t, e^{i b t})`.

This file holds the elementary facts on such curves that do not depend on any definition of
slopes: when two of them meet, how far a quasi-periodic angle function travels, and the relation
between the angle functions of a curve that runs inside a straight line of the torus.
-/

open scoped Manifold
open Set

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Two unit complex numbers `e^{iθ}`, `e^{iφ}` are equal exactly when the angles differ by an
integer multiple of `2π`. -/
theorem cexp_mul_I_eq_iff {θ φ : ℝ} :
    Complex.exp (θ * Complex.I) = Complex.exp (φ * Complex.I) ↔
      ∃ m : ℤ, θ - φ = m * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h : ((θ - φ : ℝ) : ℂ) * Complex.I = ((m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hm
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h : (θ : ℂ) = φ + m * (2 * Real.pi) := by
      have : θ = φ + m * (2 * Real.pi) := by linarith
      exact_mod_cast this
    rw [h]
    ring

/-- Two points of the `i`-th boundary torus, given by their angle coordinates, are equal exactly
when both angles differ by integer multiples of `2π`. -/
theorem torus_apply_eq_iff (T : Tube L) (i : Fin n) {s t θ φ : ℝ} :
    T i (s, Complex.exp (θ * Complex.I)) = T i (t, Complex.exp (φ * Complex.I)) ↔
      (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧ ∃ m : ℤ, θ - φ = m * (2 * Real.pi) := by
  rw [T.apply_eq_iff, cexp_mul_I_eq_iff]
  tauto

/-- A point with angle coordinates lies on the `i`-th boundary torus. -/
theorem torus_apply_mem_boundaryTorus (T : Tube L) (i : Fin n) (s θ : ℝ) :
    T i (s, Complex.exp (θ * Complex.I)) ∈ T.boundaryTorus i :=
  T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Complex.norm_exp_ofReal_mul_I θ⟩

/-- Every point of the `i`-th boundary torus has angle coordinates. -/
theorem exists_torus_apply_eq (T : Tube L) (i : Fin n) {x : M} (hx : x ∈ T.boundaryTorus i) :
    ∃ s θ : ℝ, x = T i (s, Complex.exp (θ * Complex.I)) := by
  obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  refine ⟨s, Complex.arg w, ?_⟩
  have h1 : ‖w‖ = 1 := by simpa using hw
  have h2 : Complex.exp (Complex.arg w * Complex.I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [h1] at this
    simpa using this
  rw [h2]

/-- The curve with continuous angle functions `a`, `b` is continuous. -/
theorem continuous_torus_curve (T : Tube L) (i : Fin n) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun t => T i (a t, Complex.exp (b t * Complex.I)) := by
  have h : Continuous fun t : ℝ => (a t, Complex.exp (b t * Complex.I)) := by fun_prop
  exact (T.continuous i).comp h

/-- A curve whose angle functions both increase by integer multiples of `2π` over `2π` is
periodic of period `2π`. -/
theorem torus_curve_periodic (T : Tube L) (i : Fin n) {a b : ℝ → ℝ} {p q : ℤ}
    (ha : ∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi))
    (hb : ∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi)) (t : ℝ) :
    T i (a (t + 2 * Real.pi), Complex.exp (b (t + 2 * Real.pi) * Complex.I)) =
      T i (a t, Complex.exp (b t * Complex.I)) := by
  rw [T.torus_apply_eq_iff, ha, hb]
  exact ⟨⟨q, by ring⟩, ⟨p, by ring⟩⟩

end Knot.Tube

namespace Knot.SlopeCurve

/-- A continuous real function all of whose values are integer multiples of a fixed non-zero
number is constant. -/
theorem const_of_forall_exists_int_mul {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ t, ∃ k : ℤ, f t = k * c) (s t : ℝ) : f s = f t := by
  by_contra hne
  obtain ⟨k, hk⟩ := h s
  obtain ⟨m, hm⟩ := h t
  have hkm : k ≠ m := by
    rintro rfl
    exact hne (hk.trans hm.symm)
  -- the value half-way between two consecutive multiples is taken, which is absurd
  have key : ∀ u v : ℝ, ∀ k m : ℤ, f u = k * c → f v = m * c → k < m → False := by
    intro u v k m hu hv hlt
    have hmid : ((k : ℝ) + 1 / 2) * c ∈ Set.uIcc (f u) (f v) := by
      rw [hu, hv]
      have h1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      rcases lt_or_gt_of_ne hc with hc' | hc'
      · rw [Set.uIcc_of_ge (by nlinarith)]
        constructor <;> nlinarith
      · rw [Set.uIcc_of_le (by nlinarith)]
        constructor <;> nlinarith
    have hrange : ((k : ℝ) + 1 / 2) * c ∈ Set.range f := by
      rcases le_total (f u) (f v) with hle | hle
      · rw [Set.uIcc_of_le hle] at hmid
        exact intermediate_value_univ u v hf hmid
      · rw [Set.uIcc_of_ge hle] at hmid
        exact intermediate_value_univ v u hf hmid
    obtain ⟨w, hw⟩ := hrange
    obtain ⟨j, hj⟩ := h w
    have h2 : (j : ℝ) = k + 1 / 2 := by
      have := hw.symm.trans hj
      exact (mul_right_cancel₀ hc this).symm
    have h3 : (2 * j : ℤ) = 2 * k + 1 := by
      have : (2 : ℝ) * j = 2 * k + 1 := by rw [h2]; ring
      exact_mod_cast this
    omega
  rcases lt_or_gt_of_ne hkm with hlt | hlt
  · exact key s t k m hk hm hlt
  · exact key t s m k hm hk hlt

/-- In the union of two disjoint closed sets, the component of a point of the first set, when
that set is connected, is the first set. -/
theorem connectedComponentIn_union_of_disjoint {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hAc : IsPreconnected A) {x : X}
    (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  refine Subset.antisymm ?_ (hAc.subset_connectedComponentIn hx subset_union_left)
  intro y hy
  have hsub := connectedComponentIn_subset (A ∪ B) x
  rcases hsub hy with hyA | hyB
  · exact hyA
  · exfalso
    have hpre : IsPreconnected (connectedComponentIn (A ∪ B) x) :=
      isPreconnected_connectedComponentIn
    obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 hpre A B hA hB hsub
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩ ⟨y, hy, hyB⟩
    exact Set.disjoint_left.1 hAB hzA hzB

end Knot.SlopeCurve

namespace Knot.SlopeCurve

/-- A real function that increases by `D` over each step `P` increases by `k * D` over `k`
steps, for every integer `k`. -/
theorem apply_add_int_mul_step {f : ℝ → ℝ} {P D : ℝ} (h : ∀ t, f (t + P) = f t + D) (t : ℝ)
    (k : ℤ) : f (t + k * P) = f t + k * D := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ k ih =>
    have h1 := h (t + (k : ℝ) * P)
    have h2 := ih t
    push_cast at h2 ⊢
    rw [show t + ((k : ℝ) + 1) * P = t + k * P + P by ring, h1, h2]
    ring
  | pred k ih =>
    have h1 := h (t + (-(k : ℝ) - 1) * P)
    have h2 := ih t
    push_cast at h2 ⊢
    rw [show t + (-(k : ℝ) - 1) * P + P = t + -(k : ℝ) * P by ring, h2] at h1
    linarith

end Knot.SlopeCurve

namespace Knot.Tube

open Knot.SlopeCurve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A straight line of the torus with coprime direction `(q, p)` is a simple closed curve: the
parametrization `t ↦ T i (q t + α, e^{i (p t + β)})` meets no point twice within a period. -/
theorem torus_line_injective (T : Tube L) (i : Fin n) {p q : ℤ} (h : IsCoprime p q) (α β : ℝ)
    {s t : ℝ}
    (hst : T i ((q : ℝ) * s + α, Complex.exp (((p : ℝ) * s + β : ℝ) * Complex.I)) =
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨⟨k, hk⟩, m, hm⟩ := (T.torus_apply_eq_iff i).1 hst
  exact Knot.exists_int_mul_two_pi_of_isCoprime h ⟨m, by rw [← hm]; ring⟩ ⟨k, by rw [← hk]; ring⟩

/-- If a curve with continuous angle functions `a`, `b` runs inside the straight line
`u ↦ T i (q u + α, e^{i (p u + β)})` of the torus, then `p * a - q * b` is constant. -/
theorem mul_sub_mul_eq_of_mem_line (T : Tube L) (i : Fin n) (p q : ℤ) (α β : ℝ) {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, ∃ u : ℝ, T i (a t, Complex.exp (b t * Complex.I)) =
      T i ((q : ℝ) * u + α, Complex.exp (((p : ℝ) * u + β : ℝ) * Complex.I))) (s t : ℝ) :
    (p : ℝ) * a s - q * b s = p * a t - q * b t := by
  have hf : Continuous fun t => (p : ℝ) * a t - q * b t - (p * α - q * β) := by fun_prop
  have key := const_of_forall_exists_int_mul hf Real.two_pi_pos.ne' (fun t => ?_) s t
  · linarith
  obtain ⟨u, hu⟩ := h t
  obtain ⟨⟨k, hk⟩, m, hm⟩ := (T.torus_apply_eq_iff i).1 hu
  refine ⟨p * k - q * m, ?_⟩
  push_cast
  linear_combination (p : ℝ) * hk - (q : ℝ) * hm

/-- If a closed curve whose angle functions increase by `2πq'` and `2πp'` over a period runs
inside a straight line of the torus with direction `(q, p)`, then the two directions are
proportional: `p * q' = q * p'`. -/
theorem mul_eq_mul_of_mem_line (T : Tube L) (i : Fin n) (p q : ℤ) (α β : ℝ) {a b : ℝ → ℝ}
    {p' q' : ℤ} (ha : Continuous a) (hb : Continuous b)
    (hqa : ∀ t, a (t + 2 * Real.pi) = a t + q' * (2 * Real.pi))
    (hpb : ∀ t, b (t + 2 * Real.pi) = b t + p' * (2 * Real.pi))
    (h : ∀ t, ∃ u : ℝ, T i (a t, Complex.exp (b t * Complex.I)) =
      T i ((q : ℝ) * u + α, Complex.exp (((p : ℝ) * u + β : ℝ) * Complex.I))) :
    p * q' = q * p' := by
  have h1 := T.mul_sub_mul_eq_of_mem_line i p q α β ha hb h (0 + 2 * Real.pi) 0
  rw [hqa, hpb] at h1
  have h2 : ((p * q' : ℤ) : ℝ) * (2 * Real.pi) = ((q * p' : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h2

/-- Let `c'` be a simple closed curve on the torus whose angle functions increase by `2πq'` and
`2πp'` over a period, and let `c` be a closed curve with angle functions increasing by `2πq` and
`2πp` that runs inside the image of `c'`.  Then `(p, q)` is an integer multiple of `(p', q')`:
the curve `c` goes `d` times around `c'`. -/
theorem exists_int_mul_eq_of_subset_range [T2Space M] (T : Tube L) (i : Fin n)
    {a b a' b' : ℝ → ℝ} {p q p' q' : ℤ}
    (ha : Continuous a) (hb : Continuous b) (ha' : Continuous a') (hb' : Continuous b')
    (hqa : ∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi))
    (hpb : ∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi))
    (hqa' : ∀ t, a' (t + 2 * Real.pi) = a' t + q' * (2 * Real.pi))
    (hpb' : ∀ t, b' (t + 2 * Real.pi) = b' t + p' * (2 * Real.pi))
    (hinj' : ∀ s t, T i (a' s, Complex.exp (b' s * Complex.I)) =
      T i (a' t, Complex.exp (b' t * Complex.I)) → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hsub : ∀ t, ∃ u, T i (a t, Complex.exp (b t * Complex.I)) =
      T i (a' u, Complex.exp (b' u * Complex.I))) :
    ∃ d : ℤ, p = d * p' ∧ q = d * q' := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  set c : ℝ → M := fun t => T i (a t, Complex.exp (b t * Complex.I)) with hc
  set c' : ℝ → M := fun t => T i (a' t, Complex.exp (b' t * Complex.I)) with hc'
  have hcc : Continuous c := T.continuous_torus_curve i ha hb
  have hcc' : Continuous c' := T.continuous_torus_curve i ha' hb'
  have hper' : Function.Periodic c' (2 * Real.pi) := fun t => T.torus_curve_periodic i hqa' hpb' t
  have hper : Function.Periodic c (2 * Real.pi) := fun t => T.torus_curve_periodic i hqa hpb t
  -- the curve `c'` as an embedding of the circle
  let e : AddCircle (2 * Real.pi) → M := hper'.lift
  have he_coe : ∀ t : ℝ, e (t : AddCircle (2 * Real.pi)) = c' t := fun t => hper'.lift_coe t
  have he_cont : Continuous e := by
    have hq : Topology.IsQuotientMap
        (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi)) :=
      QuotientAddGroup.isQuotientMap_mk _
    rw [hq.continuous_iff]
    exact hcc'.congr fun t => (he_coe t).symm
  have he_inj : Function.Injective e := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    rw [he_coe, he_coe] at hxy
    obtain ⟨k, hk⟩ := hinj' s t hxy
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    linarith
  have he_emb : Topology.IsEmbedding e := (he_cont.isClosedEmbedding he_inj).isEmbedding
  -- the curve `c` read on that circle, and its lift to the line
  choose u hu using hsub
  let ψ : ℝ → AddCircle (2 * Real.pi) := fun t => (u t : AddCircle (2 * Real.pi))
  have hψ : ∀ t, e (ψ t) = c t := fun t => (he_coe (u t)).trans (hu t).symm
  have hψ_cont : Continuous ψ := by
    rw [he_emb.continuous_iff]
    exact hcc.congr fun t => (hψ t).symm
  obtain ⟨g, ⟨-, hg⟩, -⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    ⟨ψ, hψ_cont⟩ 0 (u 0) rfl
  have hg' : ∀ t, c' (g t) = c t := by
    intro t
    rw [← he_coe, ← hψ]
    exact congrArg e (congrFun hg t)
  -- the angle functions of `c` and of `c' ∘ g` differ by constants
  have hA : ∀ t, ∃ k : ℤ, a' (g t) - a t = k * (2 * Real.pi) := fun t =>
    ((T.torus_apply_eq_iff i).1 (hg' t)).1
  have hB : ∀ t, ∃ k : ℤ, b' (g t) - b t = k * (2 * Real.pi) := fun t =>
    ((T.torus_apply_eq_iff i).1 (hg' t)).2
  have hAc := const_of_forall_exists_int_mul (f := fun t => a' (g t) - a t)
    ((ha'.comp g.continuous).sub ha) Real.two_pi_pos.ne' hA
  have hBc := const_of_forall_exists_int_mul (f := fun t => b' (g t) - b t)
    ((hb'.comp g.continuous).sub hb) Real.two_pi_pos.ne' hB
  -- the lift `g` increases by a multiple of `2π` over a period
  have hG : ∀ t, ∃ k : ℤ, g (t + 2 * Real.pi) - g t = k * (2 * Real.pi) := by
    intro t
    refine hinj' _ _ ?_
    show c' (g (t + 2 * Real.pi)) = c' (g t)
    rw [hg', hg', hper t]
  have hGc := const_of_forall_exists_int_mul (f := fun t => g (t + 2 * Real.pi) - g t)
    ((g.continuous.comp (continuous_id.add continuous_const)).sub g.continuous)
    Real.two_pi_pos.ne' hG
  obtain ⟨d, hd⟩ := hG 0
  have hgd : g (0 + 2 * Real.pi) = g 0 + d * (2 * Real.pi) := by linarith
  refine ⟨d, ?_, ?_⟩
  · have h1 : b' (g (0 + 2 * Real.pi)) - b (0 + 2 * Real.pi) = b' (g 0) - b 0 :=
      hBc (0 + 2 * Real.pi) 0
    rw [hgd, apply_add_int_mul_step hpb', hpb] at h1
    have h2 : ((p : ℤ) : ℝ) * (2 * Real.pi) = ((d * p' : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h2
  · have h1 : a' (g (0 + 2 * Real.pi)) - a (0 + 2 * Real.pi) = a' (g 0) - a 0 :=
      hAc (0 + 2 * Real.pi) 0
    rw [hgd, apply_add_int_mul_step hqa', hqa] at h1
    have h2 : ((q : ℤ) : ℝ) * (2 * Real.pi) = ((d * q' : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h2

/-- The straight line `t ↦ T i (q t + α, e^{i (p t + β)})` with coprime `p`, `q`, as a closed
curve given by angle functions: these are continuous, increase by `2πq` and `2πp` over a period,
and the curve meets no point twice within a period. -/
theorem exists_line_curve (T : Tube L) (i : Fin n) {p q : ℤ} (h : IsCoprime p q) (α β : ℝ) :
    ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
      (∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi)) ∧
      (∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi)) ∧
      (∀ s t, T i (a s, Complex.exp (b s * Complex.I)) =
        T i (a t, Complex.exp (b t * Complex.I)) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (range fun t : ℝ =>
        T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) =
        range fun t => T i (a t, Complex.exp (b t * Complex.I)) :=
  ⟨fun t => q * t + α, fun t => p * t + β, by fun_prop, by fun_prop, fun t => by ring,
    fun t => by ring, fun _ _ hst => T.torus_line_injective i h α β hst, rfl⟩

/-- The image of a closed curve on the torus is compact. -/
theorem isCompact_range_torus_curve (T : Tube L) (i : Fin n) {a b : ℝ → ℝ} {p q : ℤ}
    (ha : Continuous a) (hb : Continuous b)
    (hqa : ∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi))
    (hpb : ∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi)) :
    IsCompact (range fun t => T i (a t, Complex.exp (b t * Complex.I))) := by
  have hper : Function.Periodic (fun t => T i (a t, Complex.exp (b t * Complex.I)))
      (2 * Real.pi) := fun t => T.torus_curve_periodic i hqa hpb t
  rw [← hper.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image (T.continuous_torus_curve i ha hb)

/-- The union of the meridian circle `{T i (0, e^{iθ})}` and the parallel circle `{T i (s, 1)}`,
two circles that meet in one point, is not a simple closed curve: it is not the image of a closed
curve, given by continuous angle functions, that meets no point twice within a period. -/
theorem range_ne_meridian_union_parallel (T : Tube L) (i : Fin n) {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hper : ∀ t, T i (a (t + 2 * Real.pi), Complex.exp (b (t + 2 * Real.pi) * Complex.I)) =
      T i (a t, Complex.exp (b t * Complex.I)))
    (hinj : ∀ s t, T i (a s, Complex.exp (b s * Complex.I)) =
      T i (a t, Complex.exp (b t * Complex.I)) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    (range fun t => T i (a t, Complex.exp (b t * Complex.I))) ≠
      (range fun θ : ℝ => T i (0, Complex.exp (θ * Complex.I))) ∪ range fun s : ℝ => T i (s, 1) := by
  intro hR
  have hone : ∀ s : ℝ, T i (s, 1) = T i (s, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    intro s
    simp
  -- each point of the curve has first angle or second angle a multiple of `2π`
  have h_or : ∀ t, (∃ k : ℤ, a t = k * (2 * Real.pi)) ∨ ∃ m : ℤ, b t = m * (2 * Real.pi) := by
    intro t
    have hmem : T i (a t, Complex.exp (b t * Complex.I)) ∈
        (range fun θ : ℝ => T i (0, Complex.exp (θ * Complex.I))) ∪
          range fun s : ℝ => T i (s, 1) := by
      rw [← hR]
      exact ⟨t, rfl⟩
    rcases hmem with ⟨θ, hθ⟩ | ⟨s, hs⟩
    · obtain ⟨⟨k, hk⟩, -⟩ := (T.torus_apply_eq_iff i).1 hθ.symm
      exact Or.inl ⟨k, by linarith⟩
    · have hs' : T i (s, 1) = T i (a t, Complex.exp (b t * Complex.I)) := hs
      rw [hone] at hs'
      obtain ⟨-, m, hm⟩ := (T.torus_apply_eq_iff i).1 hs'.symm
      exact Or.inr ⟨m, by linarith⟩
  -- the common point of the two circles is met at a parameter `t₀`, and only there
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, T i (a t₀, Complex.exp (b t₀ * Complex.I)) =
      T i (0, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
    have hmem : T i (0, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) ∈
        range fun t => T i (a t, Complex.exp (b t * Complex.I)) := by
      rw [hR]
      exact Or.inl ⟨0, rfl⟩
    exact hmem
  have h_both : ∀ t, (∃ k : ℤ, a t = k * (2 * Real.pi)) → (∃ m : ℤ, b t = m * (2 * Real.pi)) →
      ∃ j : ℤ, t - t₀ = j * (2 * Real.pi) := by
    rintro t ⟨k, hk⟩ ⟨m, hm⟩
    refine hinj t t₀ ?_
    rw [ht₀, T.torus_apply_eq_iff]
    exact ⟨⟨k, by linarith⟩, ⟨m, by linarith⟩⟩
  have hF : IsClosed {t | Real.sin (a t / 2) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hG : IsClosed {t | Real.sin (b t / 2) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hsin : ∀ x : ℝ, Real.sin (x / 2) = 0 ↔ ∃ k : ℤ, x = k * (2 * Real.pi) := by
    intro x
    rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
  have hcover : Ioo t₀ (t₀ + 2 * Real.pi) ⊆
      {t | Real.sin (a t / 2) = 0} ∪ {t | Real.sin (b t / 2) = 0} := by
    intro t _
    rcases h_or t with h | h
    · exact Or.inl ((hsin _).2 h)
    · exact Or.inr ((hsin _).2 h)
  have hnot : ¬ ((Ioo t₀ (t₀ + 2 * Real.pi) ∩ {t | Real.sin (a t / 2) = 0}).Nonempty ∧
      (Ioo t₀ (t₀ + 2 * Real.pi) ∩ {t | Real.sin (b t / 2) = 0}).Nonempty) := by
    rintro ⟨h1, h2⟩
    obtain ⟨t, ⟨ht1, ht2⟩, htF, htG⟩ :=
      isPreconnected_closed_iff.1 isPreconnected_Ioo _ _ hF hG hcover h1 h2
    obtain ⟨j, hj⟩ := h_both t ((hsin _).1 htF) ((hsin _).1 htG)
    have hpos : (0 : ℝ) < j := by
      by_contra hneg
      have : (j : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) Real.two_pi_pos.le
      linarith
    have hlt : (j : ℝ) < 1 := by
      have : (j : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
      exact lt_of_mul_lt_mul_right this Real.two_pi_pos.le
    have h0 : (0 : ℤ) < j := by exact_mod_cast hpos
    have h1' : j < 1 := by exact_mod_cast hlt
    omega
  have hperiodic : Function.Periodic (fun t => T i (a t, Complex.exp (b t * Complex.I)))
      (2 * Real.pi) := hper
  -- a point of the curve, met at a parameter of the closed set `A` but not at `t₀`, gives a
  -- point of `A` in the open interval
  have hpoint : ∀ (x : M) (A : Set ℝ),
      x ∈ (range fun t => T i (a t, Complex.exp (b t * Complex.I))) →
      (∀ t, T i (a t, Complex.exp (b t * Complex.I)) = x → t ∈ A) →
      x ≠ T i (0, Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) →
      (Ioo t₀ (t₀ + 2 * Real.pi) ∩ A).Nonempty := by
    rintro x A ⟨t, rfl⟩ hA hx
    obtain ⟨t', ⟨h1, h2⟩, ht'⟩ := hperiodic.exists_mem_Ico Real.two_pi_pos t t₀
    have ht'eq : T i (a t', Complex.exp (b t' * Complex.I)) =
        T i (a t, Complex.exp (b t * Complex.I)) := ht'.symm
    refine ⟨t', ⟨lt_of_le_of_ne h1 ?_, h2⟩, hA t' ht'eq⟩
    rintro rfl
    exact hx (ht'eq.symm.trans ht₀)
  apply hnot
  constructor
  · -- the point of the meridian with second angle `π`
    refine hpoint (T i (0, Complex.exp ((Real.pi : ℂ) * Complex.I))) _ ?_ ?_ ?_
    · rw [hR]
      exact Or.inl ⟨Real.pi, rfl⟩
    · intro t ht
      obtain ⟨⟨k, hk⟩, -⟩ := (T.torus_apply_eq_iff i).1 ht
      exact (hsin _).2 ⟨k, by linarith⟩
    · intro h
      obtain ⟨-, m, hm⟩ := (T.torus_apply_eq_iff i).1 h
      have h3 : (1 : ℝ) = (2 * m : ℤ) := by
        push_cast
        have := Real.pi_pos
        field_simp at hm ⊢
        nlinarith
      have h4 : (1 : ℤ) = 2 * m := by exact_mod_cast h3
      omega
  · -- the point of the parallel with first angle `π`
    refine hpoint (T i (Real.pi, Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) _ ?_ ?_ ?_
    · rw [hR, ← hone]
      exact Or.inr ⟨Real.pi, rfl⟩
    · intro t ht
      obtain ⟨-, m, hm⟩ := (T.torus_apply_eq_iff i).1 ht
      exact (hsin _).2 ⟨m, by linarith⟩
    · intro h
      obtain ⟨⟨k, hk⟩, -⟩ := (T.torus_apply_eq_iff i).1 h
      have h3 : (1 : ℝ) = (2 * k : ℤ) := by
        push_cast
        have := Real.pi_pos
        field_simp at hk ⊢
        nlinarith
      have h4 : (1 : ℤ) = 2 * k := by exact_mod_cast h3
      omega

/-- The image of the meridian `θ ↦ T i (0, e^{iθ})` is the straight line of the torus with
direction `(0, 1)` through the point with angles `(0, 0)`. -/
theorem range_meridian_eq_line (T : Tube L) (i : Fin n) :
    range (T.meridian i 0) = range fun t : ℝ =>
      T i (((0 : ℤ) : ℝ) * t + 0, Complex.exp ((((1 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  congr 1
  funext t
  show T i (0, Complex.exp (t * Complex.I)) = _
  simp

/-- The image of the parallel `t ↦ T i (t, 1)` is the straight line of the torus with direction
`(1, 0)` through the point with angles `(0, 0)`. -/
theorem range_parallel_eq_line (T : Tube L) (i : Fin n) :
    range (T.parallel i 0) = range fun t : ℝ =>
      T i (((1 : ℤ) : ℝ) * t + 0, Complex.exp ((((0 : ℤ) : ℝ) * t + 0 : ℝ) * Complex.I)) := by
  congr 1
  funext t
  show T i (t, 1) = _
  simp

/-- A set that meets the `i`-th boundary torus in a straight line of coprime direction `(q, p)`
has non-empty intersection with the torus, and the connected component of each point of the
intersection is the image of a simple closed curve of period `2π` along which the first angle
increases by `2πq` and the second by `2πp`. -/
theorem boundary_curve_of_inter_eq_line (T : Tube L) (i : Fin n) {D : Set M} {p q : ℤ}
    (hpq : IsCoprime p q) (α β : ℝ)
    (hD : D ∩ T.boundaryTorus i = range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) :
    (D ∩ T.boundaryTorus i).Nonempty ∧ ∀ x ∈ D ∩ T.boundaryTorus i,
      IsCoprime p q ∧ ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
        (∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi)) ∧
        (∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi)) ∧
        (∀ s t, T i (a s, Complex.exp (b s * Complex.I)) =
          T i (a t, Complex.exp (b t * Complex.I)) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        connectedComponentIn (D ∩ T.boundaryTorus i) x =
          range fun t => T i (a t, Complex.exp (b t * Complex.I)) := by
  have hconn : IsPreconnected (range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) :=
    isPreconnected_range (T.continuous_torus_curve i (a := fun t => (q : ℝ) * t + α)
      (b := fun t => (p : ℝ) * t + β) (by fun_prop) (by fun_prop))
  rw [hD]
  refine ⟨⟨_, 0, rfl⟩, fun x hx => ⟨hpq, ?_⟩⟩
  rw [hconn.connectedComponentIn hx]
  exact T.exists_line_curve i hpq α β

/-- A set that meets the `i`-th boundary torus in two disjoint straight lines of the same coprime
direction `(q, p)` has non-empty intersection with the torus, and the connected component of each
point of the intersection is the image of a simple closed curve of period `2π` along which the
first angle increases by `2πq` and the second by `2πp`. -/
theorem boundary_curve_of_inter_eq_union [T2Space M] (T : Tube L) (i : Fin n) {D : Set M}
    {p q : ℤ} (hpq : IsCoprime p q) (α β α' β' : ℝ)
    (hD : D ∩ T.boundaryTorus i =
      (range fun t : ℝ =>
        T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) ∪
      range fun t : ℝ =>
        T i ((q : ℝ) * t + α', Complex.exp (((p : ℝ) * t + β' : ℝ) * Complex.I)))
    (hdisj : Disjoint
      (range fun t : ℝ =>
        T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I)))
      (range fun t : ℝ =>
        T i ((q : ℝ) * t + α', Complex.exp (((p : ℝ) * t + β' : ℝ) * Complex.I)))) :
    (D ∩ T.boundaryTorus i).Nonempty ∧ ∀ x ∈ D ∩ T.boundaryTorus i,
      IsCoprime p q ∧ ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧
        (∀ t, a (t + 2 * Real.pi) = a t + q * (2 * Real.pi)) ∧
        (∀ t, b (t + 2 * Real.pi) = b t + p * (2 * Real.pi)) ∧
        (∀ s t, T i (a s, Complex.exp (b s * Complex.I)) =
          T i (a t, Complex.exp (b t * Complex.I)) → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        connectedComponentIn (D ∩ T.boundaryTorus i) x =
          range fun t => T i (a t, Complex.exp (b t * Complex.I)) := by
  have hconn : ∀ α β : ℝ, IsPreconnected (range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) := fun α β =>
    isPreconnected_range (T.continuous_torus_curve i (a := fun t => (q : ℝ) * t + α)
      (b := fun t => (p : ℝ) * t + β) (by fun_prop) (by fun_prop))
  have hcl : ∀ α β : ℝ, IsClosed (range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) := fun α β =>
    (T.isCompact_range_torus_curve i (a := fun t => (q : ℝ) * t + α)
      (b := fun t => (p : ℝ) * t + β) (p := p) (q := q) (by fun_prop) (by fun_prop)
      (fun t => by ring) (fun t => by ring)).isClosed
  rw [hD]
  refine ⟨⟨_, Or.inl ⟨0, rfl⟩⟩, ?_⟩
  rintro x (hx | hx)
  · refine ⟨hpq, ?_⟩
    rw [connectedComponentIn_union_of_disjoint (hcl α β) (hcl α' β') hdisj (hconn α β) hx]
    exact T.exists_line_curve i hpq α β
  · refine ⟨hpq, ?_⟩
    rw [union_comm,
      connectedComponentIn_union_of_disjoint (hcl α' β') (hcl α β) hdisj.symm (hconn α' β') hx]
    exact T.exists_line_curve i hpq α' β'

end Knot.Tube
