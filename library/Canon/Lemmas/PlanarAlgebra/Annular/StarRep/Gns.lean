/-
Representations by inner product spaces from invariant positive semidefinite forms, and a test
for their irreducibility.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Corner
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.SeparationQuotient.Section

/-!
# Representations from invariant positive semidefinite forms

Modules `M x` with positive semidefinite Hermitian forms and linear maps adjoint in pairs descend
to inner product spaces, the quotients by the null vectors. A representation with a vector whose
orbit is dense and which spans its own level is irreducible.

## Main results

* `StarFamily.exists_representation_of_form`: the descent to the quotients by null vectors.
* `StarFamily.closedIrreducible_of_cyclic_line`: irreducibility from a cyclic vector on a line.
-/

open scoped InnerProductSpace
open Submodule

namespace StarFamily

universe u

variable {ι : Type*} {H : ι → ι → Type*}

/-- Positive semidefinite forms that linear maps respect up to adjoints give inner product
spaces, surjections onto them from the given modules, and maps between them. -/
theorem exists_representation_of_form {M : ι → Type u} [∀ x, AddCommGroup (M x)]
    [∀ x, Module ℂ (M x)] (c : ∀ x, PreInnerProductSpace.Core ℂ (M x))
    (L : ∀ x y, H x y → M x →ₗ[ℂ] M y) (adj : ∀ {x y}, H x y → H y x)
    (hL : ∀ {x y} (f : H x y) m n,
      (c y).inner (L x y f m) n = (c x).inner m (L y x (adj f) n)) :
    ∃ (V : ι → Type u) (_ : ∀ x, NormedAddCommGroup (V x))
      (_ : ∀ x, InnerProductSpace ℂ (V x)) (q : ∀ x, M x →ₗ[ℂ] V x)
      (act : ∀ x y, H x y → V x →ₗ[ℂ] V y),
      (∀ x, Function.Surjective (q x)) ∧ (∀ x m n, ⟪q x m, q x n⟫_ℂ = (c x).inner m n) ∧
      ∀ x y (f : H x y) m, act x y f (q x m) = q y (L x y f m) := by
  let : ∀ x, SeminormedAddCommGroup (M x) := fun x =>
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := c x)
  let : ∀ x, InnerProductSpace ℂ (M x) := fun x => InnerProductSpace.ofCore (c x)
  let q : ∀ x, M x →ₗ[ℂ] SeparationQuotient (M x) := fun x =>
    (SeparationQuotient.mkCLM ℂ (M x)).toLinearMap
  have hq : ∀ x, Function.Surjective (q x) := fun x => SeparationQuotient.surjective_mk
  have hinner : ∀ x m n, ⟪q x m, q x n⟫_ℂ = (c x).inner m n := fun x m n =>
    SeparationQuotient.inner_mk_mk m n
  choose s hs using fun x =>
    (q x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hq x))
  refine ⟨fun x => SeparationQuotient (M x), inferInstance, inferInstance, q,
    fun x y f => (q y).comp ((L x y f).comp (s x)), hq, hinner, fun x y f m => ?_⟩
  have hd : ∀ d, q x d = 0 → q y (L x y f d) = 0 := by
    intro d hd
    rw [← inner_self_eq_zero (𝕜 := ℂ), hinner, hL, ← hinner, hd, inner_zero_left]
  have he : q x (s x (q x m) - m) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congr($(hs x) (q x m))
  have := hd _ he
  rwa [map_sub, map_sub, sub_eq_zero] at this

variable {V : ι → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  {act : ∀ x y, H x y → V x →L[ℂ] V y}

/-- A representation closed under adjoints is irreducible if some vector spans its level and has
a dense orbit. -/
theorem closedIrreducible_of_cyclic_line (adj : ∀ {x y}, H x y → H y x)
    (hadj : ∀ {x y} (f : H x y) v w, ⟪act _ _ f v, w⟫_ℂ = ⟪v, act _ _ (adj f) w⟫_ℂ)
    {x : ι} {v : V x} (hline : ℂ ∙ v = ⊤)
    (hdense : ∀ y, (span ℂ (Set.range fun f : H x y => act x y f v)).topologicalClosure = ⊤) :
    ClosedIrreducible act := by
  intro W hc hW
  by_cases hv : v ∈ W x
  · right
    refine funext fun y => top_le_iff.1 ((hdense y).ge.trans (topologicalClosure_minimal _ ?_ (hc y)))
    rw [span_le]
    rintro _ ⟨f, rfl⟩
    exact hW f v hv
  · left
    refine funext fun y => (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have hx : W x = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 (hline.ge (mem_top : u ∈ ⊤))
      by_contra h
      exact hv ((smul_mem_iff _ fun ha => h (by rw [ha, zero_smul])).1 hu)
    have horth : (span ℂ (Set.range fun f : H x y => act x y f v)).topologicalClosure
        ≤ (ℂ ∙ w)ᗮ := by
      refine topologicalClosure_minimal _ (span_le.2 ?_) (isClosed_orthogonal _)
      rintro _ ⟨f, rfl⟩
      rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_left, hadj]
      have := hW (adj f) w hw
      rw [hx, mem_bot] at this
      change act y x (adj f) w = 0 at this
      rw [this, inner_zero_right]
    rw [hdense] at horth
    exact inner_self_eq_zero.1
      (mem_orthogonal_singleton_iff_inner_left.1 (horth (mem_top : w ∈ ⊤)))

end StarFamily
