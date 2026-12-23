/-
The times at which a member of a family of tangles with generic heights is not in Morse position
are countable; a quantity that is locally constant on the Morse times takes the same value at
the two ends of the family.
-/
import Canon.Lemmas.Tangle.HeightEvents
import Canon.Lemmas.Tangle.DefectFinite
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
# The Morse times of a family of tangles

Let `G` be a smooth family of tangles all of whose defects are nondegenerate and whose heights
are generic at every time of `[0, 1]` (`TangleB.HasNondegenerateDefects`,
`TangleB.HasGenericHeights`), as produced by `TangleB.exists_morse_generic_family`.  A member of
the family fails to be in Morse position only at a time at which the projection is not generic,
a critical point of the height is flat, a double point has a critical branch, or two nodes lie
at one height.  Each of these is a nondegenerate zero of a smooth map of the time and finitely
many parameters, so the zeros are isolated and form a countable set: the times at which the
member is not in Morse position are countable (`TangleB.countable_setOf_not_isMorseAt`), and
every interval of times contains a Morse time (`TangleB.exists_isMorseAt_mem_Ioo`).  No
compactness is used, so the statements hold over any set of times at which the defects are
nondegenerate and the heights generic.

Several degenerate points may occur at one time, at different heights, and the times need not be
isolated.  The file therefore ends with the principle by which invariants are carried along the
family (`TangleB.eq_of_forall_exists_pos_forall_eq`): a quantity defined at the times of a set
that meets every interval, and constant on the times of the set near every time of `[0, 1]`,
has the same value at `0` and at `1`.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Discrete sets are countable -/

/-- A set of a second countable space each of whose points has a punctured neighbourhood that
misses the set is countable. -/
theorem countable_of_forall_eventually_notMem {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {Z : Set X} (h : ∀ z ∈ Z, ∀ᶠ z' in 𝓝[≠] z, z' ∉ Z) :
    Z.Countable := by
  refine (HereditarilyLindelofSpace.isLindelof Z).countable
    (discreteTopology_subtype_iff.2 fun x hx => ?_)
  rw [← disjoint_iff, disjoint_principal_right]
  exact h x hx

/-! ### The maps of the degenerate points are smooth -/

section Smooth

variable {γ₁ γ₂ γ₃ γ₄ : ℝ → ℝ → ℝ × ℝ}

/-- A moving curve evaluated at smooth functions of a point is smooth. -/
theorem contDiff_moving_comp {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {γ : ℝ → ℝ → E}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) {f g : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => γ (f x) (g x) :=
  hγ.comp (hf.prodMk hg)

/-- The velocity of a moving plane curve evaluated at smooth functions of a point is smooth. -/
theorem contDiff_deriv_moving_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ : ℝ → ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2) {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => deriv (γ (f x)) (g x) :=
  contDiff_moving_comp (γ := fun s t => deriv (γ s) t) (contDiff_deriv_moving hγ) hf hg

/-- The map of the double points with a critical branch of two moving plane curves is smooth. -/
theorem contDiff_crossCritMap (h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) : ContDiff ℝ ∞ (crossCritMap γ₁ γ₂) := by
  have p1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have p2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  exact ((contDiff_moving_comp h₁ contDiff_fst p1).sub
    (contDiff_moving_comp h₂ contDiff_fst p2)).prodMk
    (contDiff_snd.comp (contDiff_deriv_moving_comp h₁ contDiff_fst p1))

/-- The map of the pairs of critical points at one height of two moving plane curves is
smooth. -/
theorem contDiff_critLevelCritMap (h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2) :
    ContDiff ℝ ∞ (critLevelCritMap γ₁ γ₂) := by
  have p1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have p2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 := contDiff_snd.comp contDiff_snd
  exact (contDiff_snd.comp (contDiff_deriv_moving_comp h₁ contDiff_fst p1)).prodMk
    ((contDiff_snd.comp
      (contDiff_deriv_moving_comp h₂ contDiff_fst p2)).prodMk
      ((contDiff_snd.comp (contDiff_moving_comp h₁ contDiff_fst p1)).sub
        (contDiff_snd.comp (contDiff_moving_comp h₂ contDiff_fst p2))))

/-- The map of the double points at the height of a critical point of three moving plane curves
is smooth. -/
theorem contDiff_crossLevelCritMap (h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2)
    (h₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₃ p.1 p.2) :
    ContDiff ℝ ∞ (crossLevelCritMap γ₁ γ₂ γ₃) := by
  have p1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have p2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have p3 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_moving_comp h₁ contDiff_fst p1).sub
    (contDiff_moving_comp h₂ contDiff_fst p2)).prodMk
    ((contDiff_snd.comp
      (contDiff_deriv_moving_comp h₃ contDiff_fst p3)).prodMk
      ((contDiff_snd.comp (contDiff_moving_comp h₁ contDiff_fst p1)).sub
        (contDiff_snd.comp (contDiff_moving_comp h₃ contDiff_fst p3))))

/-- The map of the pairs of double points at one height of four moving plane curves is
smooth. -/
theorem contDiff_crossLevelCrossMap (h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₁ p.1 p.2)
    (h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₂ p.1 p.2)
    (h₃ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₃ p.1 p.2)
    (h₄ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ₄ p.1 p.2) :
    ContDiff ℝ ∞ (crossLevelCrossMap γ₁ γ₂ γ₃ γ₄) := by
  have p1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have p2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have p3 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have p4 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact ((contDiff_moving_comp h₁ contDiff_fst p1).sub
    (contDiff_moving_comp h₂ contDiff_fst p2)).prodMk
    (((contDiff_moving_comp h₃ contDiff_fst p3).sub
      (contDiff_moving_comp h₄ contDiff_fst p4)).prodMk
      ((contDiff_snd.comp (contDiff_moving_comp h₁ contDiff_fst p1)).sub
        (contDiff_snd.comp (contDiff_moving_comp h₃ contDiff_fst p3))))

end Smooth

/-! ### The degenerate configurations are countable -/

section Countable

variable {G : ℝ → TangleB a c} {I : Set ℝ}

/-- The flat critical points of a component of a family: the pairs of a time of the set `I` and a
parameter at which the first two derivatives of the height vanish. -/
def flatCritSet (G : ℝ → TangleB a c) (I : Set ℝ) (k : Fin a ⊕ Fin c) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2 ∈ familyDomain k ∧ (deriv (projCurve G k z.1) z.2).2 = 0 ∧
    (iteratedDeriv 2 (projCurve G k z.1) z.2).2 = 0}

/-- The double points with a critical branch of two components of a family: a time of the set `I`
and two parameters giving different points of the tangle over one point of the plane, the first
a critical point of the height. -/
def crossCritSet (G : ℝ → TangleB a c) (I : Set ℝ) (k₁ k₂ : Fin a ⊕ Fin c) :
    Set (ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2.1 ∈ familyDomain k₁ ∧ z.2.2 ∈ familyDomain k₂ ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2 ∧
    projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2 ∧
    (deriv (projCurve G k₁ z.1) z.2.1).2 = 0}

/-- The pairs of critical points of the height at one height of two components of a family, at
a time of the set `I`. -/
def critLevelCritSet (G : ℝ → TangleB a c) (I : Set ℝ) (k₁ k₂ : Fin a ⊕ Fin c) :
    Set (ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2.1 ∈ familyDomain k₁ ∧ z.2.2 ∈ familyDomain k₂ ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2 ∧
    (deriv (projCurve G k₁ z.1) z.2.1).2 = 0 ∧ (deriv (projCurve G k₂ z.1) z.2.2).2 = 0 ∧
    (projCurve G k₁ z.1 z.2.1).2 = (projCurve G k₂ z.1 z.2.2).2}

/-- The double points of the first two of three components of a family at the height of a
critical point of the third, at a time of the set `I`. -/
def crossLevelCritSet (G : ℝ → TangleB a c) (I : Set ℝ) (k₁ k₂ k₃ : Fin a ⊕ Fin c) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2.1 ∈ familyDomain k₁ ∧ z.2.2.1 ∈ familyDomain k₂ ∧
    z.2.2.2 ∈ familyDomain k₃ ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2.1 ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2 ∧
    familyCurve G k₂ z.1 z.2.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2 ∧
    projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2.1 ∧
    (deriv (projCurve G k₃ z.1) z.2.2.2).2 = 0 ∧
    (projCurve G k₁ z.1 z.2.1).2 = (projCurve G k₃ z.1 z.2.2.2).2}

/-- The pairs of a double point of the first two and a double point of the last two of four
components of a family at one height, at a time of the set `I`. -/
def crossLevelCrossSet (G : ℝ → TangleB a c) (I : Set ℝ) (k₁ k₂ k₃ k₄ : Fin a ⊕ Fin c) :
    Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2.1 ∈ familyDomain k₁ ∧ z.2.2.1 ∈ familyDomain k₂ ∧
    z.2.2.2.1 ∈ familyDomain k₃ ∧ z.2.2.2.2 ∈ familyDomain k₄ ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2.1 ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2.1 ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₄ z.1 z.2.2.2.2 ∧
    familyCurve G k₂ z.1 z.2.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2.1 ∧
    familyCurve G k₂ z.1 z.2.2.1 ≠ familyCurve G k₄ z.1 z.2.2.2.2 ∧
    familyCurve G k₃ z.1 z.2.2.2.1 ≠ familyCurve G k₄ z.1 z.2.2.2.2 ∧
    projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2.1 ∧
    projCurve G k₃ z.1 z.2.2.2.1 = projCurve G k₄ z.1 z.2.2.2.2 ∧
    (projCurve G k₁ z.1 z.2.1).2 = (projCurve G k₃ z.1 z.2.2.2.1).2}

/-- In a family with generic heights the flat critical points of a component are countable. -/
theorem countable_flatCritSet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasGenericHeights G u) (k : Fin a ⊕ Fin c) :
    (flatCritSet G I k).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  have key := eventually_ne_zero_of_injective_fderiv (f := flatCritMap (projCurve G k)) (z := z)
    ((contDiff_flatCritMap (hG.contDiff_projCurve k)).differentiable (by simp) z)
    fun _ => (h z.1 hz.1).flatCrit k z.2 hz.2.1 hz.2.2.1 hz.2.2.2
  filter_upwards [key] with z' hz' hmem
  exact hz' (Prod.mk_eq_zero.2 ⟨hmem.2.2.1, hmem.2.2.2⟩)

/-- In a family with generic heights the double points with a critical branch of two components
are countable. -/
theorem countable_crossCritSet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasGenericHeights G u) (k₁ k₂ : Fin a ⊕ Fin c) :
    (crossCritSet G I k₁ k₂).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂, hne, heq, h1⟩ := hz
  have key := eventually_ne_zero_of_injective_fderiv
    (f := crossCritMap (projCurve G k₁) (projCurve G k₂)) (z := z)
    ((contDiff_crossCritMap (hG.contDiff_projCurve k₁)
      (hG.contDiff_projCurve k₂)).differentiable (by simp) z)
    fun _ => ((h z.1 hu).crossCrit k₁ z.2.1 k₂ z.2.2 ht₁ ht₂ hne heq h1).1
  filter_upwards [key] with z' hz' hmem
  exact hz' (Prod.mk_eq_zero.2 ⟨sub_eq_zero.2 hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩)

/-- In a family with generic heights the pairs of critical points at one height of two
components are countable. -/
theorem countable_critLevelCritSet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasGenericHeights G u) (k₁ k₂ : Fin a ⊕ Fin c) :
    (critLevelCritSet G I k₁ k₂).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂, hne, h1, h2, hz⟩ := hz
  have key := eventually_ne_zero_of_injective_fderiv
    (f := critLevelCritMap (projCurve G k₁) (projCurve G k₂)) (z := z)
    ((contDiff_critLevelCritMap (hG.contDiff_projCurve k₁)
      (hG.contDiff_projCurve k₂)).differentiable (by simp) z)
    fun _ => (h z.1 hu).critLevelCrit k₁ z.2.1 k₂ z.2.2 ht₁ ht₂ hne h1 h2 hz
  filter_upwards [key] with z' hz' hmem
  obtain ⟨-, -, -, -, h1', h2', hz''⟩ := hmem
  exact hz' (Prod.mk_eq_zero.2 ⟨h1', Prod.mk_eq_zero.2 ⟨h2', sub_eq_zero.2 hz''⟩⟩)

/-- In a family with generic heights the double points at the height of a critical point, of
three components, are countable. -/
theorem countable_crossLevelCritSet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasGenericHeights G u) (k₁ k₂ k₃ : Fin a ⊕ Fin c) :
    (crossLevelCritSet G I k₁ k₂ k₃).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂, ht₃, h12, h13, h23, heq, h1, hz⟩ := hz
  have key := eventually_ne_zero_of_injective_fderiv
    (f := crossLevelCritMap (projCurve G k₁) (projCurve G k₂) (projCurve G k₃)) (z := z)
    ((contDiff_crossLevelCritMap (hG.contDiff_projCurve k₁) (hG.contDiff_projCurve k₂)
      (hG.contDiff_projCurve k₃)).differentiable (by simp) z)
    fun _ => (h z.1 hu).crossLevelCrit k₁ z.2.1 k₂ z.2.2.1 k₃ z.2.2.2 ht₁ ht₂ ht₃ h12 h13 h23
      heq h1 hz
  filter_upwards [key] with z' hz' hmem
  obtain ⟨-, -, -, -, -, -, -, heq', h1', hz''⟩ := hmem
  exact hz' (Prod.mk_eq_zero.2 ⟨sub_eq_zero.2 heq', Prod.mk_eq_zero.2 ⟨h1', sub_eq_zero.2 hz''⟩⟩)

/-- In a family with generic heights the pairs of double points at one height, of four
components, are countable. -/
theorem countable_crossLevelCrossSet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasGenericHeights G u) (k₁ k₂ k₃ k₄ : Fin a ⊕ Fin c) :
    (crossLevelCrossSet G I k₁ k₂ k₃ k₄).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂, ht₃, ht₄, h12, h13, h14, h23, h24, h34, heq, heq', hz⟩ := hz
  have key := eventually_ne_zero_of_injective_fderiv
    (f := crossLevelCrossMap (projCurve G k₁) (projCurve G k₂) (projCurve G k₃)
      (projCurve G k₄)) (z := z)
    ((contDiff_crossLevelCrossMap (hG.contDiff_projCurve k₁) (hG.contDiff_projCurve k₂)
      (hG.contDiff_projCurve k₃) (hG.contDiff_projCurve k₄)).differentiable (by simp) z)
    fun _ => (h z.1 hu).crossLevelCross k₁ z.2.1 k₂ z.2.2.1 k₃ z.2.2.2.1 k₄ z.2.2.2.2 ht₁ ht₂
      ht₃ ht₄ h12 h13 h14 h23 h24 h34 heq heq' hz
  filter_upwards [key] with z' hz' hmem
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, e1, e2, hz''⟩ := hmem
  exact hz' (Prod.mk_eq_zero.2 ⟨sub_eq_zero.2 e1,
    Prod.mk_eq_zero.2 ⟨sub_eq_zero.2 e2, sub_eq_zero.2 hz''⟩⟩)

/-! ### The defects of the projection are countable -/

/-- The cusps of a component of a family: the pairs of a time of the set `I` and a parameter at
which the projected velocity vanishes. -/
def cuspSet (G : ℝ → TangleB a c) (I : Set ℝ) (k : Fin a ⊕ Fin c) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2 ∈ familyDomain k ∧ deriv (projCurve G k z.1) z.2 = 0}

/-- The tangencies of two components of a family: a time of the set `I` and two parameters
giving different points of the tangle over one point of the plane, with parallel projected
velocities. -/
def tangencySet (G : ℝ → TangleB a c) (I : Set ℝ) (k₁ k₂ : Fin a ⊕ Fin c) : Set (ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2.1 ∈ familyDomain k₁ ∧ z.2.2 ∈ familyDomain k₂ ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2 ∧
    projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2 ∧
    det2 (deriv (projCurve G k₁ z.1) z.2.1) (deriv (projCurve G k₂ z.1) z.2.2) = 0}

/-- The triple points of three components of a family: a time of the set `I` and three
parameters giving pairwise different points of the tangle over one point of the plane. -/
def tripleSet (G : ℝ → TangleB a c) (I : Set ℝ) (k₁ k₂ k₃ : Fin a ⊕ Fin c) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ I ∧ z.2.1 ∈ familyDomain k₁ ∧ z.2.2.1 ∈ familyDomain k₂ ∧
    z.2.2.2 ∈ familyDomain k₃ ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₂ z.1 z.2.2.1 ∧
    familyCurve G k₁ z.1 z.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2 ∧
    familyCurve G k₂ z.1 z.2.2.1 ≠ familyCurve G k₃ z.1 z.2.2.2 ∧
    projCurve G k₁ z.1 z.2.1 = projCurve G k₂ z.1 z.2.2.1 ∧
    projCurve G k₁ z.1 z.2.1 = projCurve G k₃ z.1 z.2.2.2}

/-- In a family with nondegenerate defects the cusps of a component are countable. -/
theorem countable_cuspSet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasNondegenerateDefects G u) (k : Fin a ⊕ Fin c) :
    (cuspSet G I k).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  have key := eventually_ne_zero_of_injective_fderiv (f := cuspMap (projCurve G k)) (z := z)
    ((contDiff_cuspMap (hG.contDiff_projCurve k)).differentiable (by simp) z)
    fun _ => ((h z.1 hz.1).cusp k z.2 hz.2.1 hz.2.2).1
  filter_upwards [key] with z' hz' hmem
  exact hz' hmem.2.2

/-- In a family with nondegenerate defects the tangencies of two components are countable. -/
theorem countable_tangencySet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasNondegenerateDefects G u) (k₁ k₂ : Fin a ⊕ Fin c) :
    (tangencySet G I k₁ k₂).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂, hne, heq, hdet⟩ := hz
  have key := eventually_ne_zero_of_injective_fderiv
    (f := tangencyMap det2L (projCurve G k₁) (projCurve G k₂)) (z := z)
    ((contDiff_tangencyMap (hG.contDiff_projCurve k₁)
      (hG.contDiff_projCurve k₂)).differentiable (by simp) z)
    fun _ => (h z.1 hu).tangency k₁ z.2.1 k₂ z.2.2 ht₁ ht₂ hne heq hdet
  filter_upwards [key] with z' hz' hmem
  apply hz'
  simp only [tangencyMap, Prod.mk_eq_zero, sub_eq_zero, det2L_apply]
  exact ⟨hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩

/-- In a family with nondegenerate defects the triple points of three components are
countable. -/
theorem countable_tripleSet (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasNondegenerateDefects G u) (k₁ k₂ k₃ : Fin a ⊕ Fin c) :
    (tripleSet G I k₁ k₂ k₃).Countable := by
  refine countable_of_forall_eventually_notMem fun z hz => ?_
  obtain ⟨hu, ht₁, ht₂, ht₃, h12, h13, h23, e12, e13⟩ := hz
  have key := eventually_ne_zero_of_injective_fderiv
    (f := tripleMap (projCurve G k₁) (projCurve G k₂) (projCurve G k₃)) (z := z)
    ((contDiff_tripleMap (hG.contDiff_projCurve k₁) (hG.contDiff_projCurve k₂)
      (hG.contDiff_projCurve k₃)).differentiable (by simp) z) fun _ => by
      refine ((h z.1 hu).triple ![k₁, k₂, k₃] ![z.2.1, z.2.2.1, z.2.2.2] (fun l => ?_)
        (fun l l' hll => ?_) fun l => ?_).1
      · fin_cases l
        · exact ht₁
        · exact ht₂
        · exact ht₃
      · fin_cases l <;> fin_cases l'
        · exact absurd rfl hll
        · exact h12
        · exact h13
        · exact h12.symm
        · exact absurd rfl hll
        · exact h23
        · exact h13.symm
        · exact h23.symm
        · exact absurd rfl hll
      · fin_cases l
        · rfl
        · exact e12.symm
        · exact e13.symm
  filter_upwards [key] with z' hz' hmem
  apply hz'
  simp only [tripleMap, Prod.mk_eq_zero, sub_eq_zero]
  exact ⟨hmem.2.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.2⟩

/-- **The non-generic times are countable.**  If all defects of the projections of the members
of a smooth family of tangles at the times of a set `I` are nondegenerate, then the projection
is generic at all times of `I` except countably many. -/
theorem countable_setOf_not_hasGenericProjection (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasNondegenerateDefects G u) :
    {u | u ∈ I ∧ ¬ (G u).HasGenericProjection}.Countable := by
  have c1 := countable_iUnion fun k => (countable_cuspSet hG h k).image Prod.fst
  have c2 := countable_iUnion fun k₁ => countable_iUnion fun k₂ =>
    (countable_tangencySet hG h k₁ k₂).image Prod.fst
  have c3 := countable_iUnion fun k₁ => countable_iUnion fun k₂ => countable_iUnion fun k₃ =>
    (countable_tripleSet hG h k₁ k₂ k₃).image Prod.fst
  refine (c1.union (c2.union c3)).mono ?_
  rintro u ⟨hu, hnot⟩
  obtain ⟨x, hx | hx | hx⟩ := exists_isDefectOver_of_not_hasGenericProjection G hnot
  · obtain ⟨k, t, ht, -, h0⟩ := hx
    exact Or.inl (mem_iUnion.2 ⟨k, (u, t), ⟨hu, ht, h0⟩, rfl⟩)
  · obtain ⟨k₁, t₁, k₂, t₂, ht₁, ht₂, hne, hx₁, hx₂, hdet⟩ := hx
    exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨k₁, k₂, (u, t₁, t₂),
      ⟨hu, ht₁, ht₂, hne, hx₁.trans hx₂.symm, hdet⟩, rfl⟩))
  · obtain ⟨k, t, hmem, hne, hx⟩ := hx
    exact Or.inr (Or.inr (mem_iUnion.2 ⟨k 0, mem_iUnion₂.2 ⟨k 1, k 2, (u, t 0, t 1, t 2),
      ⟨hu, hmem 0, hmem 1, hmem 2, hne 0 1 (by decide), hne 0 2 (by decide),
        hne 1 2 (by decide), (hx 0).trans (hx 1).symm, (hx 0).trans (hx 2).symm⟩, rfl⟩⟩))

/-! ### The times without Morse position are countable -/

/-- A member of a family with generic projection at a time of `I` at which there is no flat
critical point, no double point with a critical branch and no pair of nodes at one height is in
Morse position. -/
theorem isMorseAt_of_notMem {u : ℝ} (hu : u ∈ I) (hg : (G u).HasGenericProjection)
    (h1 : ∀ k t, (u, t) ∉ flatCritSet G I k)
    (h2 : ∀ k₁ k₂ t₁ t₂, (u, t₁, t₂) ∉ crossCritSet G I k₁ k₂)
    (h3 : ∀ k₁ k₂ t₁ t₂, (u, t₁, t₂) ∉ critLevelCritSet G I k₁ k₂)
    (h4 : ∀ k₁ k₂ k₃ t₁ t₂ t₃, (u, t₁, t₂, t₃) ∉ crossLevelCritSet G I k₁ k₂ k₃)
    (h5 : ∀ k₁ k₂ k₃ k₄ t₁ t₂ t₃ t₄,
      (u, t₁, t₂, t₃, t₄) ∉ crossLevelCrossSet G I k₁ k₂ k₃ k₄) :
    IsMorseAt G u where
  generic := hg
  crit k t ht hz hz' := h1 k t ⟨hu, ht, hz, hz'⟩
  crossing k₁ t₁ k₂ t₂ ht₁ ht₂ hne heq hz := h2 k₁ k₂ t₁ t₂ ⟨hu, ht₁, ht₂, hne, heq, hz⟩
  level x y hx hy hh := by
    by_contra hxy
    rcases hx with ⟨k₁, t₁, ht₁, hx₁, hz₁⟩ | ⟨k₁, t₁, k₁', t₁', ht₁, ht₁', hne₁, hx₁, hx₁'⟩ <;>
      rcases hy with ⟨k₂, t₂, ht₂, hy₂, hz₂⟩ | ⟨k₂, t₂, k₂', t₂', ht₂, ht₂', hne₂, hy₂, hy₂'⟩
    · exact h3 k₁ k₂ t₁ t₂ ⟨hu, ht₁, ht₂, familyCurve_ne_of_projCurve_ne hx₁ hy₂ hxy, hz₁, hz₂,
        by rw [hx₁, hy₂]; exact hh⟩
    · exact h4 k₂ k₂' k₁ t₂ t₂' t₁ ⟨hu, ht₂, ht₂', ht₁, hne₂,
        (familyCurve_ne_of_projCurve_ne hx₁ hy₂ hxy).symm,
        (familyCurve_ne_of_projCurve_ne hx₁ hy₂' hxy).symm, hy₂.trans hy₂'.symm, hz₁,
        by rw [hy₂, hx₁]; exact hh.symm⟩
    · exact h4 k₁ k₁' k₂ t₁ t₁' t₂ ⟨hu, ht₁, ht₁', ht₂, hne₁,
        familyCurve_ne_of_projCurve_ne hx₁ hy₂ hxy, familyCurve_ne_of_projCurve_ne hx₁' hy₂ hxy,
        hx₁.trans hx₁'.symm, hz₂, by rw [hx₁, hy₂]; exact hh⟩
    · exact h5 k₁ k₁' k₂ k₂' t₁ t₁' t₂ t₂' ⟨hu, ht₁, ht₁', ht₂, ht₂', hne₁,
        familyCurve_ne_of_projCurve_ne hx₁ hy₂ hxy, familyCurve_ne_of_projCurve_ne hx₁ hy₂' hxy,
        familyCurve_ne_of_projCurve_ne hx₁' hy₂ hxy,
        familyCurve_ne_of_projCurve_ne hx₁' hy₂' hxy, hne₂, hx₁.trans hx₁'.symm,
        hy₂.trans hy₂'.symm, by rw [hx₁, hy₂]; exact hh⟩

/-- **The times without Morse position are countable.**  In a smooth family of tangles all of
whose defects are nondegenerate and whose heights are generic at the times of a set `I`, the
member is in Morse position at all times of `I` except countably many. -/
theorem countable_setOf_not_isMorseAt (hG : IsSmoothFamily G)
    (h : ∀ u ∈ I, HasNondegenerateDefects G u ∧ HasGenericHeights G u) :
    {u | u ∈ I ∧ ¬ IsMorseAt G u}.Countable := by
  have hh : ∀ u ∈ I, HasGenericHeights G u := fun u hu => (h u hu).2
  have c0 := countable_setOf_not_hasGenericProjection hG fun u hu => (h u hu).1
  have c1 := countable_iUnion fun k => (countable_flatCritSet hG hh k).image Prod.fst
  have c2 := countable_iUnion fun k₁ => countable_iUnion fun k₂ =>
    (countable_crossCritSet hG hh k₁ k₂).image Prod.fst
  have c3 := countable_iUnion fun k₁ => countable_iUnion fun k₂ =>
    (countable_critLevelCritSet hG hh k₁ k₂).image Prod.fst
  have c4 := countable_iUnion fun k₁ => countable_iUnion fun k₂ => countable_iUnion fun k₃ =>
    (countable_crossLevelCritSet hG hh k₁ k₂ k₃).image Prod.fst
  have c5 := countable_iUnion fun k₁ => countable_iUnion fun k₂ => countable_iUnion fun k₃ =>
    countable_iUnion fun k₄ => (countable_crossLevelCrossSet hG hh k₁ k₂ k₃ k₄).image Prod.fst
  refine (c0.union (c1.union (c2.union (c3.union (c4.union c5))))).mono ?_
  rintro u ⟨hu, hnot⟩
  by_contra hcon
  refine hnot (isMorseAt_of_notMem hu ?_ (fun k t hm => ?_) (fun k₁ k₂ t₁ t₂ hm => ?_)
    (fun k₁ k₂ t₁ t₂ hm => ?_) (fun k₁ k₂ k₃ t₁ t₂ t₃ hm => ?_)
    fun k₁ k₂ k₃ k₄ t₁ t₂ t₃ t₄ hm => ?_)
  · by_contra hg
    exact hcon (Or.inl ⟨hu, hg⟩)
  · exact hcon (Or.inr (Or.inl (mem_iUnion.2 ⟨k, _, hm, rfl⟩)))
  · exact hcon (Or.inr (Or.inr (Or.inl (mem_iUnion₂.2 ⟨k₁, k₂, _, hm, rfl⟩))))
  · exact hcon (Or.inr (Or.inr (Or.inr (Or.inl (mem_iUnion₂.2 ⟨k₁, k₂, _, hm, rfl⟩)))))
  · exact hcon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_iUnion.2 ⟨k₁, mem_iUnion₂.2 ⟨k₂, k₃, _, hm, rfl⟩⟩))))))
  · exact hcon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (mem_iUnion₂.2 ⟨k₁, k₂, mem_iUnion₂.2 ⟨k₃, k₄, _, hm, rfl⟩⟩))))))

/-- **Morse times are dense.**  In a smooth family of tangles all of whose defects are
nondegenerate and whose heights are generic at the times of an open interval, the interval
contains a time at which the member is in Morse position. -/
theorem exists_isMorseAt_mem_Ioo (hG : IsSmoothFamily G) {s t : ℝ} (hst : s < t)
    (h : ∀ u ∈ Ioo s t, HasNondegenerateDefects G u ∧ HasGenericHeights G u) :
    ∃ u ∈ Ioo s t, IsMorseAt G u := by
  have hd := (countable_setOf_not_isMorseAt hG h).dense_compl ℝ
  obtain ⟨u, hu, hmem⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hst)
  refine ⟨u, hmem, ?_⟩
  by_contra hnot
  exact hu ⟨hmem, hnot⟩

end Countable

/-! ### The continuity principle -/

/-- **The continuity principle.**  Let `M` be a set of times that contains `0` and `1` and meets
every interval of times between `0` and `1`, and let `J` be a function of the time such that
every time of `[0, 1]` has a neighbourhood on whose times of `M` the function `J` is constant.
Then `J 0 = J 1`. -/
theorem eq_of_forall_exists_pos_forall_eq {X : Type*} {J : ℝ → X} {M : Set ℝ}
    (hM : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ u ∈ Ioo s t, u ∈ M) (h0 : (0 : ℝ) ∈ M)
    (h1 : (1 : ℝ) ∈ M)
    (hloc : ∀ e ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ u ∈ M, ∀ v ∈ M, u ∈ Icc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) 1 → |u - e| < ε → |v - e| < ε → J u = J v) : J 0 = J 1 := by
  -- the times before which `J` takes the value `J 0` on `M`
  set S : Set ℝ := {t | ∀ u ∈ M, u ∈ Icc (0 : ℝ) 1 → u < t → J u = J 0} with hS
  have hclosed : IsClosed S := by
    have e : S = ⋂ u ∈ {u | u ∈ M ∧ u ∈ Icc (0 : ℝ) 1 ∧ J u ≠ J 0}, Iic u := by
      ext t
      simp only [hS, mem_ofPred_eq, mem_iInter, mem_Iic]
      constructor
      · intro h u hu
        by_contra hlt
        exact hu.2.2 (h u hu.1 hu.2.1 (not_le.1 hlt))
      · intro h u hu hu' hlt
        by_contra hne
        exact absurd (h u ⟨hu, hu', hne⟩) (not_le.2 hlt)
    rw [e]
    exact isClosed_biInter fun u _ => isClosed_Iic
  -- a time of `M` close to a time of `S`, not after it, at which `J` takes the value `J 0`
  have hprev : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 → ∀ ε > 0,
      ∃ v ∈ M, v ∈ Icc (0 : ℝ) 1 ∧ |v - x| < ε ∧ J v = J 0 := by
    intro x hxS hx ε hε
    rcases eq_or_lt_of_le hx.1 with h | h
    · exact ⟨0, h0, ⟨le_rfl, zero_le_one⟩, by rw [← h]; simpa using hε, rfl⟩
    · obtain ⟨v, hv, hvM⟩ := hM (max 0 (x - ε)) x (le_max_left _ _) (max_lt h (by linarith))
        hx.2
      have hv0 : 0 ≤ v := (le_max_left _ _).trans hv.1.le
      have hv1 : x - ε < v := (le_max_right _ _).trans_lt hv.1
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hv0, by linarith [hv.2, hx.2]⟩
      exact ⟨v, hvM, hv01, by rw [abs_lt]; constructor <;> linarith [hv.2],
        hxS v hvM hv01 hv.2⟩
  have key : Icc (0 : ℝ) 1 ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hclosed.inter isClosed_Icc) ?_ ?_
    · intro u _ hu hlt
      exact absurd hu.1 (not_le.2 hlt)
    · intro x hx
      obtain ⟨ε, hε, hloc'⟩ := hloc x ⟨hx.2.1, hx.2.2.le⟩
      obtain ⟨v, hvM, hv01, hvx, hJv⟩ := hprev x hx.1 ⟨hx.2.1, hx.2.2.le⟩ ε hε
      filter_upwards [Ioo_mem_nhdsGT (show x < x + ε by linarith)] with t ht u hu hu01 hut
      rcases lt_or_ge u x with hux | hux
      · exact hx.1 u hu hu01 hux
      · exact (hloc' u hu v hvM hu01 hv01 (by rw [abs_lt]; constructor <;> linarith [ht.2])
          hvx).trans hJv
  obtain ⟨ε, hε, hloc'⟩ := hloc 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨v, hvM, hv01, hvx, hJv⟩ :=
    hprev 1 (key ⟨zero_le_one, le_rfl⟩) ⟨zero_le_one, le_rfl⟩ ε hε
  exact (hJv.symm.trans (hloc' v hvM 1 h1 hv01 ⟨zero_le_one, le_rfl⟩ hvx (by simpa using hε)))

/-- **Invariants of Morse position are carried along a family.**  Let `G` be a smooth family of
tangles all of whose defects are nondegenerate and whose heights are generic at every time of
`[0, 1]`, with `G 0` and `G 1` in Morse position.  If every time of `[0, 1]` has a neighbourhood
on whose Morse times a function `J` of the time is constant, then `J 0 = J 1`. -/
theorem eq_of_forall_isMorseAt_eq {G : ℝ → TangleB a c} {X : Type*} {J : ℝ → X}
    (hG : IsSmoothFamily G)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u ∧ HasGenericHeights G u)
    (h0 : IsMorseAt G 0) (h1 : IsMorseAt G 1)
    (hloc : ∀ e ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      IsMorseAt G u → IsMorseAt G v → |u - e| < ε → |v - e| < ε → J u = J v) : J 0 = J 1 :=
  eq_of_forall_exists_pos_forall_eq (M := {u | IsMorseAt G u})
    (fun s t hs hst ht => exists_isMorseAt_mem_Ioo hG hst fun u hu =>
      h u ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩) h0 h1 fun e he => by
      obtain ⟨ε, hε, hJ⟩ := hloc e he
      exact ⟨ε, hε, fun u hu v hv hu01 hv01 hue hve => hJ u v hu01 hv01 hu hv hue hve⟩

end TangleB
