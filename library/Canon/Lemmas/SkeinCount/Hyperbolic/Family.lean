/-
The curves about a hyperbolic crossing of the torus brane as a family.
-/
import Canon.Lemmas.SkeinCount.Hyperbolic.Pieces
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism
import Canon.Lemmas.SkeinCount.Walls.Family

/-!
# The family of a hyperbolic crossing

At the time `t` there is the pair of discs with the parameter `t`, and on one side of the time zero
there is also the disc with the parameter `exp (-1 / t)`. At the time zero the two discs meet in a
boundary point, and the single discs begin as the pair with a node there.

## Main definitions and results

* `SkeinsOnBranes.Hyperbolic.curve`: the family.
* `SkeinsOnBranes.Hyperbolic.branches_eq_iff`: the pair of discs meets in one point at the time
  zero.
-/

noncomputable section

open Set Filter Topology
open Canon.Models.CayleyDisc
open SkeinsOnBranes.Torus SkeinsOnBranes.Wall
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Hyperbolic

/-- The boundary point of the disc in which the two discs meet. -/
def pole : Surface :=
  point (-Complex.I)

theorem quarter_pole : quarter pole = -Complex.I :=
  quarter_point (by simp)

theorem pole_mem_boundary : pole ∈ (𝓡∂ 2).boundary Surface :=
  (mem_boundary_iff _).2 ((norm_quarter _).symm.trans (by rw [quarter_pole]; simp))

/-- The two points over the node. -/
def node : Sym2 (Surface ⊕ Surface) :=
  s(Sum.inl pole, Sum.inr pole)

theorem mem_boundary_of_mem_node {p : Surface ⊕ Surface} (hp : p ∈ node) :
    p ∈ (𝓡∂ 2).boundary (Surface ⊕ Surface) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  rcases Sym2.mem_iff.1 hp with rfl | rfl
  exacts [.inl ⟨_, pole_mem_boundary, rfl⟩, .inr ⟨_, pole_mem_boundary, rfl⟩]

theorem branches_node {p : Surface ⊕ Surface} (hp : p ∈ node) : (branches 0).toFun p = origin := by
  have h0 : ((-0 : ℝ) : ℂ) = 0 := by simp
  rcases Sym2.mem_iff.1 hp with rfl | rfl
  · show ![quarter pole, Complex.I, ((0 : ℝ) : ℂ)] = _
    rw [quarter_pole, Complex.ofReal_zero, origin]
  · show ![-Complex.I, -quarter pole, ((-0 : ℝ) : ℂ)] = _
    rw [quarter_pole, neg_neg, h0, origin]

theorem eq_pole_iff {p : Surface} : quarter p = -Complex.I ↔ p = pole :=
  ⟨fun h => quarter_injective (h.trans quarter_pole.symm), fun h => h ▸ quarter_pole⟩

/-- **The two discs meet in one point at the time zero**, and at no other time. -/
theorem branches_eq_iff {t : ℝ} {p q : Surface ⊕ Surface} :
    (branches t).toFun p = (branches t).toFun q ↔ p = q ∨ t = 0 ∧ s(p, q) = node := by
  have key (p q : Surface) : (branches t).toFun (Sum.inl p) = (branches t).toFun (Sum.inr q) ↔
      t = 0 ∧ p = pole ∧ q = pole := by
    constructor
    · intro h
      have h0 : quarter p = -Complex.I := congrFun h 0
      have h1 : Complex.I = -quarter q := congrFun h 1
      have h2 : ((0 : ℝ) : ℂ) = ((-t : ℝ) : ℂ) := congrFun h 2
      exact ⟨neg_eq_zero.1 (Complex.ofReal_injective h2).symm, eq_pole_iff.1 h0,
        eq_pole_iff.1 (by rw [h1, neg_neg])⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact (branches_node (Sym2.mem_mk_left _ _)).trans
        (branches_node (Sym2.mem_mk_right _ _)).symm
  rcases p with p | p <;> rcases q with q | q
  · refine ⟨fun h => .inl (congrArg Sum.inl (quarter_injective (congrFun h 0))), fun h => ?_⟩
    rcases h with h | ⟨-, h⟩
    · rw [h]
    · simp [node] at h
  · rw [key]
    simp [node]
  · rw [eq_comm, key]
    simp [node, and_comm]
  · refine ⟨fun h => .inl (congrArg Sum.inr (quarter_injective (neg_injective (congrFun h 1)))),
      fun h => ?_⟩
    rcases h with h | ⟨-, h⟩
    · rw [h]
    · simp [node] at h

theorem isNodeSet_node :
    IsNodeSet (branches 0).toFun ({node} : Finset (Sym2 (Surface ⊕ Surface))) := by
  intro p q h
  have h' := Finset.mem_singleton.1 h
  have hn {p : Surface ⊕ Surface} (hp : p ∈ node) :
      p ∉ (𝓡∂ 2).interior (Surface ⊕ Surface) := fun hp' =>
    Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hp' (mem_boundary_of_mem_node hp)
  have hp : p ∈ node := h' ▸ Sym2.mem_mk_left p q
  have hq : q ∈ node := h' ▸ Sym2.mem_mk_right p q
  exact ⟨branches_eq_iff.2 (.inr ⟨rfl, h'⟩), iff_of_false (hn hp) (hn hq),
    fun hpq => absurd (show node.IsDiag from h' ▸ Sym2.mk_isDiag_iff.2 hpq) (by simp [node]),
    fun q' hq' => Sym2.congr_right.1 ((Finset.mem_singleton.1 hq').trans h'.symm)⟩

/-- The pair of discs with a node at the point in which they meet. -/
abbrev nodal : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { branches 0 with nodes := {node}, isNodeSet := isNodeSet_node }

open Classical in
/-- The disc with the parameter `exp (-1 / g)`, for `g = 0` the pair of discs with a node. -/
def smoothed (g : Ici (0 : ℝ)) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  if (g : ℝ) = 0 then nodal else smoothing (Real.exp_pos (-1 / g))

/-- The family of the pairs of discs and of the single discs. -/
def curve : ℝ ⊕ Ici (0 : ℝ) → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  Sum.elim branches smoothed

/-- The single discs begin as the pair with a node. -/
theorem isomorphicWithNodes_half :
    (curve (half 0)).IsomorphicWithNodes (curve (Sum.inl 0)) {node} := by
  have h : curve (half 0) = nodal := if_pos (max_self 0)
  rw [h]
  refine ⟨Diffeomorph.refl (𝓡∂ 2) (Surface ⊕ Surface) ∞,
    BorderedRiemannSurface.isBiholomorphism_refl, fun _ => rfl, ?_⟩
  show Sym2.map id '' _ = _
  rw [Sym2.map_id, image_id]
  rfl

theorem isModelPiece_half {g : ℝ} (hg : 0 < g) : (curve (half g)).IsModelPiece region chart
    hyperbolicDomain fun _ : Unit => hyperbolicSmoothing (Real.exp (-1 / g)) := by
  have h : curve (half g) = smoothing (Real.exp_pos (-1 / max g 0)) :=
    if_neg ((max_eq_left hg.le).trans_ne hg.ne')
  rw [h, max_eq_left hg.le]
  exact isModelPiece_smoothing _

/-! ### The two discs at the time zero -/

theorem injective_mfderiv_branches (t : ℝ) (p : Surface ⊕ Surface) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (branches t).toFun p) := by
  have h := NodalMap.mfderiv_union (disc isDisc_first) (disc (isDisc_second t)) p
  rcases p with p | p
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ => Function.Injective L)
      h).mpr (injective_mfderiv_disc isDisc_first p)
  · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ => Function.Injective L)
      h).mpr (injective_mfderiv_disc (isDisc_second t) p)

/-- The boundary tangents are along the first and the second coordinate. -/
theorem partialDeriv_branches (t : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (branches t).partialDeriv (Sum.inl p) 1 =
      Pi.single 0 (Disc.stretch p * (Complex.I * quarter p)) ∧
    (branches t).partialDeriv (Sum.inr p) 1 =
      Pi.single 1 (-(Disc.stretch p * (Complex.I * quarter p))) := by
  have h (q) := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ =>
    L (EuclideanSpace.single 1 1))
      (NodalMap.mfderiv_union (disc isDisc_first) (disc (isDisc_second t)) q)
  have hd1 :
      HasDerivAt (fun z : ℂ => ![z, Complex.I, ((0 : ℝ) : ℂ)]) (Pi.single 0 1) (quarter p) := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    exacts [hasDerivAt_id _, hasDerivAt_const _ _, hasDerivAt_const _ _]
  have hd2 : HasDerivAt (fun z : ℂ => ![-Complex.I, -z, ((-t : ℝ) : ℂ)]) (Pi.single 1 (-1))
      (quarter p) := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    exacts [hasDerivAt_const _ _, (hasDerivAt_id _).neg, hasDerivAt_const _ _]
  refine ⟨(h (Sum.inl p)).trans ((partialDeriv_disc isDisc_first hp).1.trans ?_),
    (h (Sum.inr p)).trans ((partialDeriv_disc (isDisc_second t) hp).1.trans ?_)⟩
  · rw [hd1.deriv, ← Pi.single_smul, smul_eq_mul, mul_one]
  · rw [hd2.deriv, ← Pi.single_smul, smul_eq_mul, mul_neg_one]

theorem I_mul_quarter_pole : Complex.I * quarter pole = 1 := by
  rw [quarter_pole, mul_neg, Complex.I_mul_I, neg_neg]

/-- At the node the two boundary tangents and the field are linearly independent. -/
theorem linearIndependent_node {v : Fin 3 → ℂ} (hv : v = Pi.single 2 1) : LinearIndependent ℝ
    ![(branches 0).partialDeriv (Sum.inl pole) 1, (branches 0).partialDeriv (Sum.inr pole) 1,
      v] := by
  obtain ⟨h1, h2⟩ := partialDeriv_branches 0 pole_mem_boundary
  have ha := (Disc.stretch_pos pole).ne'
  rw [h1, h2, hv, I_mul_quarter_pole, mul_one, Fintype.linearIndependent_iff]
  intro g hg k
  rw [Fin.sum_univ_three] at hg
  have hk := congrFun hg k
  fin_cases k <;> simpa [ha] using hk

end SkeinsOnBranes.Hyperbolic
