import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-!
# The domain of the closure of an operator

An operator on a dense subspace of a Hilbert space, with an adjoint on the same subspace, is
closable, and the domain of its closure can be read off the closure of its graph.  The sequences with
finite support are an example of a dense subspace that is not everything.
-/

open Filter Topology

namespace Published5

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {D : Submodule ℂ V}
  {f g : Module.End ℂ D}

/-- An operator on a dense subspace with an adjoint on the same subspace is closable. -/
theorem isClosable_of_inner_apply [CompleteSpace V] (hD : Dense (D : Set V))
    (h : ∀ x y : D, inner ℂ (f x : V) (y : V) = inner ℂ (x : V) (g y : V)) :
    (LinearPMap.mk D (D.subtype ∘ₗ f)).IsClosable :=
  (LinearPMap.adjoint_isClosed (T := LinearPMap.mk D (D.subtype ∘ₗ g)) hD).isClosable.leIsClosable
    (LinearPMap.IsFormalAdjoint.le_adjoint hD (LinearPMap.IsFormalAdjoint.symm fun x y => h x y))

/-- The domain of the closure consists of the first members of the pairs in the closure of the
graph. -/
theorem mem_closure_domain_iff (hf : (LinearPMap.mk D (D.subtype ∘ₗ f)).IsClosable) {x : V} :
    x ∈ (LinearPMap.mk D (D.subtype ∘ₗ f)).closure.domain ↔
      ∃ y, (x, y) ∈ closure (Set.range fun z : D => ((z : V), (f z : V))) := by
  rw [LinearPMap.mem_domain_iff, ← hf.graph_closure_eq_closure_graph]
  refine exists_congr fun y => ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  have : ((LinearPMap.mk D (D.subtype ∘ₗ f)).graph : Set (V × V)) =
      Set.range fun z : D => ((z : V), (f z : V)) := by
    ext ⟨z, z'⟩
    simp [eq_comm]
  rw [this]

/-- A sequence in the domain whose images converge has its limit in the domain of the closure. -/
theorem mem_closure_domain_of_tendsto (hf : (LinearPMap.mk D (D.subtype ∘ₗ f)).IsClosable)
    {u : ℕ → D} {x y : V} (hu : Tendsto (fun n => (u n : V)) atTop (𝓝 x))
    (hfu : Tendsto (fun n => (f (u n) : V)) atTop (𝓝 y)) :
    x ∈ (LinearPMap.mk D (D.subtype ∘ₗ f)).closure.domain :=
  (mem_closure_domain_iff hf).2 ⟨y, mem_closure_of_tendsto (hu.prodMk_nhds hfu)
    (.of_forall fun n => Set.mem_range_self (u n))⟩

/-- The image of a limit in the domain is the limit of the images. -/
theorem apply_eq_of_tendsto (hD : Dense (D : Set V))
    (h : ∀ x y : D, inner ℂ (f x : V) (y : V) = inner ℂ (x : V) (g y : V)) {u : ℕ → D} {x : D} {y : V}
    (hu : Tendsto (fun n => (u n : V)) atTop (𝓝 (x : V)))
    (hfu : Tendsto (fun n => (f (u n) : V)) atTop (𝓝 y)) : (f x : V) = y := by
  refine hD.eq_of_inner_left (𝕜 := ℂ) fun z hz => ?_
  have h1 : Tendsto (fun n => inner ℂ (f (u n) : V) z) atTop (𝓝 (inner ℂ y z)) :=
    hfu.inner tendsto_const_nhds
  have h2 : Tendsto (fun n => inner ℂ (f (u n) : V) z) atTop (𝓝 (inner ℂ (f x : V) z)) := by
    simp only [h _ ⟨z, hz⟩]
    exact hu.inner tendsto_const_nhds
  exact tendsto_nhds_unique h2 h1

/-- The sequences with finite support are dense in the square summable ones. -/
theorem dense_of_forall_mem_iff {D : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)}
    (hD : ∀ x, x ∈ D ↔ {n | x n ≠ 0}.Finite) : Dense (D : Set (lp (fun _ : ℕ => ℂ) 2)) := fun x => by
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) x) (.of_forall fun s =>
    Submodule.sum_mem _ fun i _ => (hD _).2 ((Set.finite_singleton i).subset fun n hn => ?_))
  by_contra hni
  exact hn (by simp [show n ≠ i from hni])

/-- Not all square summable sequences have finite support. -/
theorem ne_top_of_forall_mem_iff {D : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)}
    (hD : ∀ x, x ∈ D ↔ {n | x n ≠ 0}.Finite) : D ≠ ⊤ := fun htop => by
  have hs : Memℓp (fun n : ℕ => ((n : ℂ) + 1)⁻¹) 2 := by
    refine memℓp_gen (((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)).congr fun n => ?_)
    rw [← Nat.cast_succ, norm_inv, Complex.norm_natCast]
    simp
  have h2 : (⟨_, hs⟩ : lp (fun _ : ℕ => ℂ) 2) ∈ D := htop ▸ Submodule.mem_top
  exact Set.infinite_univ (((hD _).1 h2).subset fun n _ =>
    inv_ne_zero (Nat.cast_add_one_ne_zero n))

/-- There is a dense subspace of a Hilbert space that is not everything. -/
theorem exists_dense_ne_top :
    ∃ D : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2),
      Dense (D : Set (lp (fun _ : ℕ => ℂ) 2)) ∧ D ≠ ⊤ := by
  let D : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    { carrier := {x | {n | x n ≠ 0}.Finite}
      add_mem' := fun {x y} hx hy => (hx.union hy).subset fun n hn => by
        by_contra h
        rw [Set.mem_union, not_or] at h
        exact hn (by simp [not_not.1 h.1, not_not.1 h.2])
      zero_mem' := by simp
      smul_mem' := fun c x hx => hx.subset fun n hn => right_ne_zero_of_mul hn }
  exact ⟨D, dense_of_forall_mem_iff fun _ => Iff.rfl, ne_top_of_forall_mem_iff fun _ => Iff.rfl⟩

end Published5
