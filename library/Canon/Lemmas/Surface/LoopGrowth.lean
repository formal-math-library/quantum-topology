/-
Growth of loops under iteration of a homeomorphism.
-/
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Growth of conjugacy classes and of loops

For the closed case of the classification of mapping classes, homeomorphisms of surfaces punctured
at different invariant sets are compared by the growth of the lengths of their iterated loops.

These are auxiliary definitions; none of them is a notion of a source.

* `Group.conjLength`: the shortest word in given elements conjugate to a given element.
* `MonoidHom.IterateGrowthLE`: conjugacy classes grow at most like `r ^ n` under iteration.
* `Homeomorph.LoopGrowthLE`: the same for free loops under a homeomorphism.
-/

open scoped unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map)

noncomputable section

variable {G : Type*} [Group G]

/-- The least length of a word in the elements of `T` and their inverses that is conjugate to
`a`. -/
def Group.conjLength (T : Set G) (a : G) : ℕ :=
  sInf {k | ∃ l : List G, l.length = k ∧ (∀ s ∈ l, s ∈ T ∨ s⁻¹ ∈ T) ∧ IsConj l.prod a}

/-- Under iteration of `θ` every conjugacy class grows at most like `r ^ n`, measured by any
finite generating set. -/
def MonoidHom.IterateGrowthLE (θ : G →* G) (r : ℝ) : Prop :=
  ∀ T : Finset G, Subgroup.closure (T : Set G) = ⊤ → ∀ a, ∃ C : ℝ, ∀ n : ℕ,
    (Group.conjLength (T : Set G) (θ^[n] a) : ℝ) ≤ C * r ^ n

/-- Under iteration of the homeomorphism every free loop grows at most like `r ^ n`. -/
def Homeomorph.LoopGrowthLE {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X) (r : ℝ) : Prop :=
  ∀ (x : X) (q : Path (φ x) x), MonoidHom.IterateGrowthLE
    ((fundamentalGroupMulEquivOfPath q).toMonoidHom.comp (map (φ : C(X, X)) x)) r

namespace Group

variable {T : Set G}

/-- A word conjugate to an element bounds its length from above. -/
theorem conjLength_le {a : G} {l : List G} (hl : ∀ s ∈ l, s ∈ T ∨ s⁻¹ ∈ T)
    (h : IsConj l.prod a) : conjLength T a ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, h⟩

/-- Conjugate elements have the same length. -/
theorem conjLength_eq_of_isConj {a b : G} (h : IsConj a b) :
    conjLength T a = conjLength T b := by
  refine congrArg sInf (Set.ext fun k => ?_)
  exact ⟨fun ⟨l, hk, hl, hc⟩ => ⟨l, hk, hl, hc.trans h⟩,
    fun ⟨l, hk, hl, hc⟩ => ⟨l, hk, hl, hc.trans h.symm⟩⟩

/-- For a generating set a shortest word exists. -/
theorem exists_conjLength_eq (hT : Subgroup.closure T = ⊤) (a : G) :
    ∃ l : List G, l.length = conjLength T a ∧ (∀ s ∈ l, s ∈ T ∨ s⁻¹ ∈ T) ∧ IsConj l.prod a := by
  apply Nat.sInf_mem (s := {k | ∃ l : List G, l.length = k ∧ (∀ s ∈ l, s ∈ T ∨ s⁻¹ ∈ T) ∧
    IsConj l.prod a})
  have ha : a ∈ Subgroup.closure T := hT ▸ Subgroup.mem_top a
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at ha
  obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure ha
  exact ⟨_, l, rfl, fun s hs => (hl s hs).imp id id, hp ▸ IsConj.refl _⟩

end Group
