import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# An indiscrete space that is homeomorphic to its own loop space

Every map into an indiscrete space is continuous, so the loops of an indiscrete pointed space are
all the maps from the interval that send its two ends to the base point, and the loop space is
indiscrete again. For the set `LoopSet` of the Boolean functions on the sequences of interior
points of the interval, restricting a function to the sequences with a given first term gives a
bijection between `LoopSet` and the set of its loops, hence a homeomorphism `LoopSet ≃ₜ Ω LoopSet`
that sends the base point to the constant loop.
-/

open scoped Topology.Homotopy unitInterval

noncomputable section

namespace Topology

/-- The Boolean functions on the sequences of points of the unit interval other than its ends,
with the indiscrete topology. -/
def LoopSet : Type :=
  (ℕ → {t : I // t ≠ 0 ∧ t ≠ 1}) → Bool

namespace LoopSet

/-- The set `LoopSet` carries the indiscrete topology. -/
instance : TopologicalSpace LoopSet := ⊤

/-- The base point: the function that is constantly `false`. -/
def base : LoopSet := fun _ => false

/-- The function that is constantly `true`. -/
def top : LoopSet := fun _ => true

/-- The constant function `true` is not the base point of `LoopSet`. -/
theorem top_ne_base : top ≠ base := fun h =>
  Bool.noConfusion (congrFun h fun _ => ⟨⟨1 / 2, by norm_num, by norm_num⟩,
    fun h => by simpa using congrArg Subtype.val h, fun h => by
      have := congrArg Subtype.val h
      norm_num at this⟩)

/-- The sequence `(θ, w_0, w_1, …)`. -/
def cons (θ : {t : I // t ≠ 0 ∧ t ≠ 1}) (w : ℕ → {t : I // t ≠ 0 ∧ t ≠ 1}) :
    ℕ → {t : I // t ≠ 0 ∧ t ≠ 1}
  | 0 => θ
  | n + 1 => w n

/-- The loop of a function `x`: at an interior point `θ` of the interval it is the function
`w ↦ x (θ, w_0, w_1, …)`, and at the two ends it is the base point. -/
def loop (x : LoopSet) : Ω LoopSet base where
  toFun θ := if h : θ ≠ 0 ∧ θ ≠ 1 then fun w => x (cons ⟨θ, h⟩ w) else base
  continuous_toFun := continuous_top
  source' := dif_neg fun h => h.1 rfl
  target' := dif_neg fun h => h.2 rfl

/-- At an interior point `θ` of the interval the loop of `x` is the function `w ↦ x (θ, w_0, w_1,
…)`. -/
theorem loop_apply (x : LoopSet) (θ : I) (h : θ ≠ 0 ∧ θ ≠ 1) (w : ℕ → {t : I // t ≠ 0 ∧ t ≠ 1}) :
    loop x θ w = x (cons ⟨θ, h⟩ w) :=
  congrFun (dif_pos h : loop x θ = fun w => x (cons ⟨θ, h⟩ w)) w

/-- The function of a loop `γ`: its value at the sequence `(w_0, w_1, w_2, …)` is the value of
`γ (w_0)` at `(w_1, w_2, …)`. -/
def unloop (γ : Ω LoopSet base) : LoopSet := fun w => γ (w 0).1 fun n => w (n + 1)

/-- The function of the loop of a function `x` is `x`. -/
theorem unloop_loop (x : LoopSet) : unloop (loop x) = x := by
  funext w
  show loop x (w 0).1 (fun n => w (n + 1)) = x w
  rw [loop_apply x (w 0).1 (w 0).2]
  congr 1
  funext n
  cases n <;> rfl

/-- The loop of the function of a loop `γ` is `γ`. -/
theorem loop_unloop (γ : Ω LoopSet base) : loop (unloop γ) = γ := by
  refine Path.ext (funext fun θ => ?_)
  by_cases h : θ ≠ 0 ∧ θ ≠ 1
  · funext w
    rw [loop_apply _ θ h]
    rfl
  · have h0 : loop (unloop γ) θ = base := dif_neg h
    rw [h0]
    by_cases h1 : θ = 0
    · rw [h1]
      exact γ.source.symm
    · have h2 : θ = 1 := by
        by_contra h2
        exact h ⟨h1, h2⟩
      rw [h2]
      exact γ.target.symm

/-- The loop of the base point is the constant loop. -/
theorem loop_base : loop base = Path.refl base := by
  refine Path.ext (funext fun θ => ?_)
  by_cases h : θ ≠ 0 ∧ θ ≠ 1
  · funext w
    rw [loop_apply _ θ h]
    rfl
  · exact dif_neg h

/-- The loop of the function `top` is not constant. -/
theorem loop_top_ne : loop top ≠ Path.refl base := by
  intro h
  have hθ : (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≠ 1 :=
    ⟨fun h => by simpa using congrArg Subtype.val h, fun h => by
      have := congrArg Subtype.val h
      norm_num at this⟩
  have h1 := congrFun (congrFun (congrArg (fun γ : Ω LoopSet base => (γ : I → LoopSet)) h)
    ⟨1 / 2, by norm_num, by norm_num⟩) fun _ => ⟨_, hθ⟩
  rw [loop_apply _ _ hθ] at h1
  exact Bool.noConfusion h1

/-- The homeomorphism between `LoopSet` and its loop space at the base point. -/
def loopHomeomorph : LoopSet ≃ₜ Ω LoopSet base where
  toFun := loop
  invFun := unloop
  left_inv := unloop_loop
  right_inv := loop_unloop
  continuous_toFun := continuous_induced_rng.2
    (ContinuousMap.continuous_of_continuous_uncurry _ continuous_top)
  continuous_invFun := continuous_top

/-- The homeomorphism of `LoopSet` that exchanges the two values of each function. -/
def neg : LoopSet ≃ₜ LoopSet where
  toFun x := fun w => !x w
  invFun x := fun w => !x w
  left_inv x := funext fun w => Bool.not_not (x w)
  right_inv x := funext fun w => Bool.not_not (x w)
  continuous_toFun := continuous_top
  continuous_invFun := continuous_top

/-- The homeomorphism `neg` takes the base point to the constant function `true`. -/
theorem neg_base : neg base = top := rfl

/-- The loop space of `LoopSet` is not discrete. -/
theorem not_discreteTopology_loopSpace : ¬DiscreteTopology (Ω LoopSet base) := by
  intro hd
  have ho : IsOpen (loopHomeomorph ⁻¹' {Path.refl base}) :=
    (isOpen_discrete _).preimage loopHomeomorph.continuous
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · have hb : base ∈ loopHomeomorph ⁻¹' {Path.refl base} := loop_base
    rw [h] at hb
    exact hb
  · have ht : top ∈ loopHomeomorph ⁻¹' {Path.refl base} := h ▸ Set.mem_univ _
    exact loop_top_ne ht

end LoopSet

end Topology

end
