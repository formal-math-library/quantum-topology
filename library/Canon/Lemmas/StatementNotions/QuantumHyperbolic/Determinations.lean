/-
Other common determinations of the roots of a D-triangulation.
-/
import Canon.Lemmas.StatementNotions.QuantumHyperbolic.OrientedFaces
import Canon.Lemmas.SpineCalculus.Dilogarithm.Homogeneous
import Canon.Lemmas.StatementNotions.QuantumHyperbolic.RootShift

/-!
# The choice of common determinations

The state sum takes the roots of the numerators from principal roots on the edges.  Any other
`2N`-th roots of the squared brackets on the edges, with any factor and any signs in each
tetrahedron for which the powers have sum zero, multiply it by an `N`-th root of unity.  Turning
the root of an edge is a change of the states of the faces around it: this needs the branching and
the opposite orientations which the two tetrahedra at a face induce on it.

## Main results

* `StatementNotions.QuantumHyperbolic.exists_edgeShift`: other roots are turned roots.
* `StatementNotions.QuantumHyperbolic.exists_sum_prod_gauge`: turning is a gauge transformation
  of the states.
* `StatementNotions.QuantumHyperbolic.exists_root_mul_stateSum`: the independence of the choice.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic SpineCalculus SpineCalculus.Dilogarithm
open scoped Classical

namespace StatementNotions.QuantumHyperbolic

section

universe u

variable {W : Type u} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2}

variable (T : DTriangulation W L ρ) {N : ℕ} [NeZero N]

/-- The values on the two edges of each of the three types of a tetrahedron, added. -/
def typeEdgeSum {A : Type*} [Add A] (l : T.tri.Edge → A) (t : T.tri.Tet) : Fin 3 → A :=
  ![l (T.tri.edge t (T.orderedEdge t 0 1 (by decide))) +
      l (T.tri.edge t (T.orderedEdge t 2 3 (by decide))),
    l (T.tri.edge t (T.orderedEdge t 1 2 (by decide))) +
      l (T.tri.edge t (T.orderedEdge t 0 3 (by decide))),
    l (T.tri.edge t (T.orderedEdge t 0 2 (by decide))) +
      l (T.tri.edge t (T.orderedEdge t 1 3 (by decide)))]

/-- Roots made from other `2N`-th roots on the edges are the chosen roots turned by values on the
edges and multiplied by a number in each tetrahedron. -/
theorem exists_edgeShift (hN : Odd N) (μ : TopManifold.ROrientation ℤ 3 W)
    (r : T.tri.Edge → ℂ)
    (hr : ∀ t j k (h : j ≠ k), r (T.tri.edge t (T.orderedEdge t j k h)) ^ (2 * N) =
      T.bracket t j k ^ 2)
    (q : ∀ t, (T.chargedTetrahedron μ t).Roots N) (u : T.tri.Tet → Fin 3 → rootsOfUnity N ℂ)
    (hq : ∀ t, ∃ c : ℂ, ∀ i, (q t).turn (u t) i ^ 2 = c *
      (![r (T.tri.edge t (T.orderedEdge t 0 1 (by decide))) *
          r (T.tri.edge t (T.orderedEdge t 2 3 (by decide))),
        r (T.tri.edge t (T.orderedEdge t 1 2 (by decide))) *
          r (T.tri.edge t (T.orderedEdge t 0 3 (by decide))),
        r (T.tri.edge t (T.orderedEdge t 0 2 (by decide))) *
          r (T.tri.edge t (T.orderedEdge t 1 3 (by decide)))] i) ^ 2) :
    ∃ l : T.tri.Edge → ZMod N, ∀ t, ∃ s : ℂ, s ≠ 0 ∧ (q t).turn (u t) =
      fun i => s * (ZMod.stdAddChar (typeEdgeSum T l t i) * numeratorRoot T N t i) := by
  let ρ₀ : T.tri.Edge → ℂ := fun E => (r E ^ (2 * N)) ^ ((1 : ℂ) / (2 * N))
  have h2N : (2 * N : ℕ) ≠ 0 := mul_ne_zero two_ne_zero (NeZero.ne N)
  have hρ : ∀ E, ρ₀ E ^ (2 * N) = r E ^ (2 * N) := fun E => by
    simp only [ρ₀]
    rw [show ((1 : ℂ) / (2 * N)) = (((2 * N : ℕ)) : ℂ)⁻¹ by push_cast; simp,
      Complex.cpow_nat_inv_pow _ h2N]
  have hm : ∀ E, ∃ m : ZMod N, r E ^ 2 = (ZMod.stdAddChar m * ρ₀ E) ^ 2 := fun E => by
    rcases eq_or_ne (ρ₀ E) 0 with h | h
    · refine ⟨0, ?_⟩
      have hr0 := hρ E
      rw [h, zero_pow h2N, eq_comm] at hr0
      simp [h, (pow_eq_zero_iff h2N).1 hr0]
    · obtain ⟨j, -, hj⟩ := chi_isPrimitiveRoot (N := N).eq_pow_of_pow_eq_one
        (ξ := r E ^ 2 / ρ₀ E ^ 2) (by
          rw [div_pow, ← pow_mul, ← pow_mul, hρ, div_self]
          rw [← hρ]
          exact pow_ne_zero _ h)
      refine ⟨half N * (j : ZMod N), ?_⟩
      rw [mul_pow, sq (ZMod.stdAddChar _ : ℂ), ← AddChar.map_add_eq_mul,
        show half N * (j : ZMod N) + half N * (j : ZMod N) = j by
          linear_combination (j : ZMod N) * half_mul_two (N := N) hN,
        chi_natCast, hj, div_mul_cancel₀ _ (pow_ne_zero _ h)]
  choose l hl using hm
  refine ⟨l, fun t => ?_⟩
  obtain ⟨c, hc⟩ := hq t
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (k := ℂ) c (n := 2) two_pos
  set d := T.denominator t ^ (N : ℂ)⁻¹
  have hd : d ≠ 0 := Complex.cpow_ne_zero_iff.2
    (Or.inl (Finset.prod_ne_zero_iff.2 fun k _ => T.ne_infty t k))
  have hnum : ∀ i, numeratorRoot T N t i ≠ 0 := fun i h => numerator_apply_ne_zero T t i (by
    rw [← numeratorRoot_pow_eq T N t i, h, zero_pow (NeZero.ne N)])
  let x : Fin 3 → ℂ := fun i => ZMod.stdAddChar (typeEdgeSum T l t i) * numeratorRoot T N t i
  have hx : ∀ i, x i ≠ 0 := fun i => mul_ne_zero (chi_ne_zero _) (hnum i)
  have hbr : ∀ j k (h : j ≠ k), ρ₀ (T.tri.edge t (T.orderedEdge t j k h)) =
      (T.bracket t j k ^ 2) ^ ((1 : ℂ) / (2 * N)) := fun j k h => by simp only [ρ₀, hr t j k h]
  have hsq : ∀ i, (q t).turn (u t) i ^ 2 = (σ * d * x i) ^ 2 := fun i => by
    rw [hc i, ← hσ]
    simp only [x, d, numeratorRoot_eq_quadRoot_div T hN t]
    rw [mul_assoc σ, mul_left_comm (T.denominator t ^ (N : ℂ)⁻¹) (ZMod.stdAddChar _ : ℂ),
      mul_div_cancel₀ _ hd]
    fin_cases i <;>
      simp [typeEdgeSum, quadRoot, mul_pow, hl, hbr, Dilogarithm.edgeRoot_sq,
        DTriangulation.bracket, AddChar.map_add_eq_mul] <;> left <;> ring
  have hσd : σ * d ≠ 0 := fun h => (q t).turn_ne_zero (u t) 0 (by simpa [h] using hsq 0)
  obtain ⟨s, hs, h⟩ := eq_mul_of_sq_eq hN (x := fun i => σ * d * x i)
    (fun i => mul_ne_zero hσd (hx i)) hsq (by
      simp only [x, mul_pow, chi_pow_card, one_mul, numeratorRoot_pow_eq, ← mul_add,
        numerator_sum_eq_zero, mul_zero]) (turn_pow_sum (q t) (u t))
  exact ⟨s * (σ * d), mul_ne_zero hs hσd, funext fun i => by rw [h i]; ring⟩

/-- The value on the edge between two places of the branching; `0` for equal places. -/
def placeValue {A : Type*} [Zero A] (l : T.tri.Edge → A) (t : T.tri.Tet) (j k : Fin 4) : A :=
  if h : j ≠ k then l (T.tri.edge t (T.orderedEdge t j k h)) else 0

/-- A gluing keeps the places of the three vertices of a face. -/
theorem rank_perm_vertex (f : T.tri.Face) (i : Fin 3) :
    T.rank (T.tri.side (f, true)).1 (T.tri.perm f (T.vertex (T.tri.side (f, false)).1
        ((T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2).succAbove i))) =
      (T.rank (T.tri.side (f, true)).1 (T.tri.side (f, true)).2).succAbove i := by
  have key : ∀ (k : Fin 4) (g : Fin 3 → Fin 4), g 0 < g 1 → g 1 < g 2 → (∀ i, g i ≠ k) →
      ∀ i, g i = k.succAbove i := by decide
  set r := T.rank (T.tri.side (f, false)).1
  set k := r (T.tri.side (f, false)).2
  have hne : ∀ i, T.vertex (T.tri.side (f, false)).1 (k.succAbove i) ≠
      (T.tri.side (f, false)).2 := fun i h =>
    Fin.succAbove_ne k i ((r.apply_symm_apply _).symm.trans (congrArg r h))
  refine key _ (fun i => T.rank (T.tri.side (f, true)).1 (T.tri.perm f
    (T.vertex (T.tri.side (f, false)).1 (k.succAbove i)))) ?_ ?_ ?_ i
  · exact (T.isBranching f _ _ (hne 0) (hne 1)).2 (by simp [r, DTriangulation.vertex])
  · exact (T.isBranching f _ _ (hne 1) (hne 2)).2 (by simp [DTriangulation.vertex])
  · intro i h
    have h' := (T.rank (T.tri.side (f, true)).1).injective h
    rw [← T.tri.perm_apex f] at h'
    exact hne i ((T.tri.perm f).injective h')

/-- The two sides of a face see the same edges at the same places. -/
theorem placeValue_side {A : Type*} [Zero A] (l : T.tri.Edge → A) (f : T.tri.Face) (m n : Fin 3) :
    placeValue T l (T.tri.side (f, true)).1
        ((T.rank (T.tri.side (f, true)).1 (T.tri.side (f, true)).2).succAbove m)
        ((T.rank (T.tri.side (f, true)).1 (T.tri.side (f, true)).2).succAbove n) =
      placeValue T l (T.tri.side (f, false)).1
        ((T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2).succAbove m)
        ((T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2).succAbove n) := by
  rcases eq_or_ne m n with rfl | h
  · simp [placeValue]
  set k := T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2
  have hne : ∀ i, T.vertex (T.tri.side (f, false)).1 (k.succAbove i) ≠
      (T.tri.side (f, false)).2 := fun i h =>
    Fin.succAbove_ne k i (((T.rank _).apply_symm_apply _).symm.trans (congrArg (T.rank _) h))
  rw [placeValue, placeValue, dif_pos (Fin.succAbove_right_injective.ne h),
    dif_pos (Fin.succAbove_right_injective.ne h)]
  refine congrArg l (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm
  · simp [DTriangulation.orderedEdge, (hne m).symm, (hne n).symm]
  · simp [DTriangulation.orderedEdge, DTriangulation.vertex, ← rank_perm_vertex, k]

end

variable {W : Type} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2}

variable (T : DTriangulation W L ρ) {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The two tetrahedra at a face induce opposite orientations on it. -/
theorem orient_side (hW : TopManifold.IsClosedManifold 3 W) (μ : TopManifold.ROrientation ℤ 3 W)
    (f : T.tri.Face) :
    orient N (IsPositive T μ (T.tri.side (f, true)).1) *
        (-1) ^ (T.rank (T.tri.side (f, true)).1 (T.tri.side (f, true)).2 : ℕ) =
      -(orient N (IsPositive T μ (T.tri.side (f, false)).1) *
        (-1) ^ (T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2 : ℕ)) := by
  have := hW.t2Space
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (k : Fin 4),
      (∀ i, σ (k.succAbove i) = (σ k).succAbove i) →
      Equiv.Perm.sign σ = (-1) ^ ((k : ℕ) + (σ k : ℕ)) := by decide
  have hiff := isPositive_side_iff hW T μ f
  set k := T.rank (T.tri.side (f, false)).1 (T.tri.side (f, false)).2
  set σ := T.rank (T.tri.side (f, true)).1 * T.tri.perm f * (T.rank (T.tri.side (f, false)).1)⁻¹
  have hk : σ k = T.rank (T.tri.side (f, true)).1 (T.tri.side (f, true)).2 := by
    simp [σ, k, T.tri.perm_apex, Equiv.Perm.inv_def]
  have hσ := key σ k fun i => by
    rw [hk, ← rank_perm_vertex T f i]
    rfl
  rw [hσ] at hiff
  rw [← hk]
  rcases Nat.even_or_odd (k : ℕ) with a | a <;>
    rcases Nat.even_or_odd (σ k : ℕ) with b | b <;>
    simp only [pow_add, a.neg_one_pow, b.neg_one_pow] at hiff ⊢ <;>
    by_cases h : IsPositive T μ (T.tri.side (f, false)).1 <;>
    by_cases h' : IsPositive T μ (T.tri.side (f, true)).1 <;>
    simp [orient, h, h'] at hiff ⊢

/-- **The gauge transformation.** Moving the charges of the kernels by values on the edges, as a
turn of the roots does, multiplies the contraction by an `N`-th root of unity. -/
theorem exists_sum_prod_gauge (hW : TopManifold.IsClosedManifold 3 W) (hN : Odd N)
    (μ : TopManifold.ROrientation ℤ 3 W) (q : T.tri.Tet → Fin 3 → ℂ)
    (c₀ c₁ : T.tri.Tet → ZMod N) (l : T.tri.Edge → ZMod N) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧
      ∑ σ : T.tri.Face → ZMod N, ∏ t, chargeKernel N (IsPositive T μ t) (q t)
          (c₀ t + 2 * orient N (IsPositive T μ t) * (typeEdgeSum T l t 2 - typeEdgeSum T l t 1))
          (c₁ t + 2 * orient N (IsPositive T μ t) * (typeEdgeSum T l t 0 - typeEdgeSum T l t 2))
          (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1))
          (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)) =
        ξ * ∑ σ : T.tri.Face → ZMod N, ∏ t, chargeKernel N (IsPositive T μ t) (q t) (c₀ t) (c₁ t)
          (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1))
          (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)) := by
  let v : T.tri.Tet → Fin 4 → Fin 3 → Fin 3 → ZMod N := fun t k m n =>
    placeValue T l t (k.succAbove m) (k.succAbove n)
  let sh : T.tri.Tet → Fin 4 → ZMod N := fun t k => v t k 0 2 - v t k 1 2
  let ph : T.tri.Tet → Fin 4 → ZMod N := fun t k =>
    orient N (IsPositive T μ t) * (-1) ^ (k : ℕ) * (v t k 0 1 - v t k 1 2)
  have h : ∀ t, ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ σ : T.tri.Face → ZMod N,
      chargeKernel N (IsPositive T μ t) (q t)
          (c₀ t + 2 * orient N (IsPositive T μ t) * (typeEdgeSum T l t 2 - typeEdgeSum T l t 1))
          (c₁ t + 2 * orient N (IsPositive T μ t) * (typeEdgeSum T l t 0 - typeEdgeSum T l t 2))
          (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1))
          (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)) =
        ξ * ZMod.stdAddChar (∑ k, ph t k * σ (T.oppositeFace t k)) *
          chargeKernel N (IsPositive T μ t) (q t) (c₀ t) (c₁ t)
            (σ (T.oppositeFace t 3) + sh t 3) (σ (T.oppositeFace t 1) + sh t 1)
            (σ (T.oppositeFace t 2) + sh t 2) (σ (T.oppositeFace t 0) + sh t 0) := by
    intro t
    obtain ⟨ξ, hξ, e⟩ := chargeKernel_gauge hN (IsPositive T μ t) (q t) (c₀ t) (c₁ t)
      (c₀ t + 2 * orient N (IsPositive T μ t) * (typeEdgeSum T l t 2 - typeEdgeSum T l t 1))
      (c₁ t + 2 * orient N (IsPositive T μ t) * (typeEdgeSum T l t 0 - typeEdgeSum T l t 2))
      (placeValue T l t 0 1) (placeValue T l t 2 3) (placeValue T l t 0 3) (placeValue T l t 1 2)
      (placeValue T l t 0 2) (placeValue T l t 1 3)
      (by simp [typeEdgeSum, placeValue]; ring) (by simp [typeEdgeSum, placeValue])
    refine ⟨ξ, hξ, fun σ => ?_⟩
    rw [e]
    congr 1
    refine congrArg (fun z => ξ * ZMod.stdAddChar z) ?_
    simp only [Fin.sum_univ_four, ph, v]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  choose ξ hξ hker using h
  refine ⟨∏ t, ξ t, by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun t _ => hξ t, ?_⟩
  let place : T.tri.Face → Bool → Fin 4 := fun f b =>
    T.rank (T.tri.side (f, b)).1 (T.tri.side (f, b)).2
  have hface : ∀ f b, T.oppositeFace (T.tri.side (f, b)).1 (place f b) = f := fun f b => by
    simp [DTriangulation.oppositeFace, DTriangulation.vertex, place]
  let S : T.tri.Face → ZMod N := fun f => sh (T.tri.side (f, false)).1 (place f false)
  have hS : ∀ t k, sh t k = S (T.oppositeFace t k) := by
    intro t k
    obtain ⟨⟨f, b⟩, hfb⟩ := T.tri.side.surjective (t, T.vertex t k)
    have ht : (T.tri.side (f, b)).1 = t := by rw [hfb]
    have hk : place f b = k := by simp [place, hfb, DTriangulation.vertex]
    rw [← hk, ← ht, hface]
    cases b
    · rfl
    · simp only [S, sh, v, place, placeValue_side]
  have hph : ∀ σ : T.tri.Face → ZMod N, ∑ t, ∑ k, ph t k * σ (T.oppositeFace t k) = 0 := by
    intro σ
    have h : ∀ t, ∑ k, ph t k * σ (T.oppositeFace t k) =
        ∑ a, ph t (T.rank t a) * σ (T.oppositeFace t (T.rank t a)) := fun t =>
      (Equiv.sum_comp (T.rank t) fun k => ph t k * σ (T.oppositeFace t k)).symm
    rw [Finset.sum_congr rfl fun t _ => h t, ← Fintype.sum_prod_type',
      ← Equiv.sum_comp T.tri.side, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [Fintype.sum_bool]
    change ph (T.tri.side (f, true)).1 (place f true) *
        σ (T.oppositeFace (T.tri.side (f, true)).1 (place f true)) +
      ph (T.tri.side (f, false)).1 (place f false) *
        σ (T.oppositeFace (T.tri.side (f, false)).1 (place f false)) = 0
    simp only [hface, ph, v, place, placeValue_side, orient_side T hW μ f]
    ring
  have hchi : ∀ z : T.tri.Tet → ZMod N,
      ∏ t, (ZMod.stdAddChar (z t) : ℂ) = ZMod.stdAddChar (∑ t, z t) := fun z =>
    (map_prod (ZMod.stdAddChar : AddChar (ZMod N) ℂ).toMonoidHom
      (fun t => Multiplicative.ofAdd (z t)) Finset.univ).symm
  simp only [hker, hS, Finset.prod_mul_distrib, hchi, hph, AddChar.map_zero_eq_one, mul_one,
    ← Finset.mul_sum]
  refine congrArg _ (Equiv.sum_comp (Equiv.addRight S) fun σ : T.tri.Face → ZMod N =>
    ∏ t, chargeKernel N (IsPositive T μ t) (q t) (c₀ t) (c₁ t) (σ (T.oppositeFace t 3))
      (σ (T.oppositeFace t 1)) (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)))

/-- The state sum does not depend, up to an `N`-th root of unity, on the common determinations of
the roots through the edges. -/
theorem exists_root_mul_stateSum (hW : TopManifold.IsClosedManifold 3 W) (hN : Odd N)
    (μ : TopManifold.ROrientation ℤ 3 W)
    (r : T.tri.Edge → ℂ)
    (hr : ∀ t j k (h : j ≠ k), r (T.tri.edge t (T.orderedEdge t j k h)) ^ (2 * N) =
      T.bracket t j k ^ 2)
    (q : ∀ t, (T.chargedTetrahedron μ t).Roots N) (u : T.tri.Tet → Fin 3 → rootsOfUnity N ℂ)
    (hq : ∀ t, ∃ c : ℂ, ∀ i, (q t).turn (u t) i ^ 2 = c *
      (![r (T.tri.edge t (T.orderedEdge t 0 1 (by decide))) *
          r (T.tri.edge t (T.orderedEdge t 2 3 (by decide))),
        r (T.tri.edge t (T.orderedEdge t 1 2 (by decide))) *
          r (T.tri.edge t (T.orderedEdge t 0 3 (by decide))),
        r (T.tri.edge t (T.orderedEdge t 0 2 (by decide))) *
          r (T.tri.edge t (T.orderedEdge t 1 3 (by decide)))] i) ^ 2) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧
      ((N : ℂ) ^ Nat.card T.tri.Vertex)⁻¹ *
        ∑ σ : T.tri.Face → ZMod N, ∏ t : T.tri.Tet,
          symDilog N (T.chargedTetrahedron μ t) (q t)
            (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1))
            (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)) (u t) =
        ξ * stateSum T N μ := by
  obtain ⟨l, hl⟩ := exists_edgeShift T hN μ r hr q u hq
  choose s hs hqs using hl
  have hnum : ∀ t i, numeratorRoot T N t i ≠ 0 := fun t i h =>
    numerator_apply_ne_zero T t i (by
      rw [← numeratorRoot_pow_eq T N t i, h, zero_pow (NeZero.ne N)])
  let c : T.tri.Tet → Fin 3 → ℤ := fun t => (T.chargedTetrahedron μ t).edgeCharge
  have hentry : ∀ t (p : (T.chargedTetrahedron μ t).Roots N) (v : Fin 3 → rootsOfUnity N ℂ)
      (α β γ δ : ZMod N), symDilog N (T.chargedTetrahedron μ t) p α β γ δ v =
        chargeScalar N (p.turn v) (c t 0) (c t 1) *
          chargeKernel N (IsPositive T μ t) (p.turn v) (c t 0) (c t 1) α β γ δ := by
    intro t p v α β γ δ
    rw [symDilog_eq, dilogEntry]
    congr! 2
    exact T.index_chargedTetrahedron_eq_one_iff μ t
  choose ξ hξ hker using fun t =>
    exists_chargeKernel_turn hN (IsPositive T μ t) (hnum t)
      (by simp only [numeratorRoot_pow_eq]; exact numerator_sum_eq_zero T t)
      (typeEdgeSum T l t) (c t 0 : ZMod N) (c t 1)
  have hscalar : ∀ t, RootEq N (chargeScalar N ((q t).turn (u t)) (c t 0) (c t 1))
      (chargeScalar N (numeratorRoot T N t) (c t 0) (c t 1)) := by
    intro t
    refine rootEq_of_pow_eq (pow_ne_zero _ (mul_ne_zero
      (zpow_ne_zero _ (div_ne_zero (neg_ne_zero.2 (hnum t 1)) (hnum t 2)))
      (zpow_ne_zero _ (div_ne_zero (neg_ne_zero.2 (hnum t 2)) (hnum t 0))))) ?_
    have hp : ∀ i, (q t).turn (u t) i ^ N = s t ^ N * numeratorRoot T N t i ^ N := fun i => by
      rw [hqs t, mul_pow, mul_pow, chi_pow_card, one_mul]
    have hrat : ∀ i j, (-((q t).turn (u t) i) / (q t).turn (u t) j) ^ N =
        (-(numeratorRoot T N t i) / numeratorRoot T N t j) ^ N := fun i j => by
      rw [div_pow, div_pow, hN.neg_pow, hN.neg_pow, hp, hp, neg_mul_eq_mul_neg,
        mul_div_mul_left _ _ (pow_ne_zero _ (hs t))]
    have hz : ∀ (z : ℂ) (k : ℤ), (z ^ k) ^ N = (z ^ N) ^ k := fun z k => by
      rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
    simp only [chargeScalar, ← pow_mul, mul_comm (N / 2) N]
    simp only [pow_mul, mul_pow, hz, hrat]
  choose η hη hscal using hscalar
  obtain ⟨θ, hθ, hgauge⟩ := exists_sum_prod_gauge T hW hN μ (fun t => numeratorRoot T N t)
    (fun t => (c t 0 : ZMod N)) (fun t => (c t 1 : ZMod N)) l
  refine ⟨(∏ t, η t) * ((∏ t, ξ t) * θ), ?_, ?_⟩
  · simp only [mul_pow, ← Finset.prod_pow, hη, hξ, hθ, Finset.prod_const_one, one_mul]
  simp only [stateSum, hentry, hscal]
  simp only [T.turn_roots, hqs, chargeKernel_smul _ (hs _), hker,
    Finset.prod_mul_distrib, ← Finset.mul_sum, hgauge]
  ring

end StatementNotions.QuantumHyperbolic

end
