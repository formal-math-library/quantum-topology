import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Sequences

/-!
# The closure of a ∗-representation by unbounded operators

Let a ∗-ring act on a dense subspace `D` of a Hilbert space so that conjugate elements have formally
adjoint operators.  Then the operators are closable, and on the common domain `S` of their closures
the ring acts by the closures.

## Main definitions

* `Published5.SchwartzAction.closedGraph`: the closure of the graph of an operator.
* `Published5.SchwartzAction.IsStar`: conjugate elements have formally adjoint operators.
* `Published5.SchwartzAction.IsClosure`: the action on the common domain of the closures.

## Main results

* `Published5.SchwartzAction.IsStar.apply_eq`: unitary operators that intertwine two actions on a
  dense subspace.
* `Published5.SchwartzAction.exists_isClosure`: existence.
* `Published5.SchwartzAction.IsClosure.isStar`: in the closure too conjugate elements have formally
  adjoint operators.
* `Published5.SchwartzAction.IsClosure.iInf_domain_le`: closing once more changes nothing.
* `Published5.SchwartzAction.IsClosure.map`: maps that intertwine the actions on the dense subspaces
  intertwine the closures.
-/

open Filter Topology

namespace Published5.SchwartzAction

variable {L V : Type*} [Ring L] [NormedAddCommGroup V] [InnerProductSpace ℂ V] {D : Submodule ℂ V}

/-- The closure of the graph of the operator of `A`. -/
def closedGraph (a : L →+* Module.End ℂ D) (A : L) : Submodule ℂ (V × V) :=
  (LinearMap.range (D.subtype.prod (D.subtype ∘ₗ a A))).topologicalClosure

variable {a : L →+* Module.End ℂ D} {A B : L} {x y z : V}

/-- The closure of the graph as a set. -/
theorem coe_closedGraph (a : L →+* Module.End ℂ D) (A : L) :
    (closedGraph a A : Set (V × V)) = closure (Set.range fun d : D => ((d : V), (a A d : V))) :=
  rfl

/-- Pairs in the closure of the graph are limits of sequences. -/
theorem mem_closedGraph_iff : (x, y) ∈ closedGraph a A ↔ ∃ d : ℕ → D,
    Tendsto (fun n => (d n : V)) atTop (𝓝 x) ∧ Tendsto (fun n => (a A (d n) : V)) atTop (𝓝 y) := by
  rw [← SetLike.mem_coe, coe_closedGraph, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨s, hs, h⟩
    choose d hd using hs
    obtain rfl : (fun n => ((d n : V), (a A (d n) : V))) = s := funext hd
    exact ⟨d, (Prod.tendsto_iff _ _).1 h⟩
  · rintro ⟨d, h⟩
    exact ⟨_, fun n => ⟨d n, rfl⟩, (Prod.tendsto_iff _ _).2 h⟩

/-- The graph lies in its closure. -/
theorem mem_closedGraph (a : L →+* Module.End ℂ D) (A : L) (d : D) :
    ((d : V), (a A d : V)) ∈ closedGraph a A :=
  subset_closure ⟨d, rfl⟩

/-- The domain of the closure of an operator. -/
theorem exists_mem_closedGraph (h : x ∈ (LinearPMap.mk D (D.subtype ∘ₗ a A)).closure.domain) :
    ∃ y, (x, y) ∈ closedGraph a A := by
  set f := LinearPMap.mk D (D.subtype ∘ₗ a A)
  have hf : (f.graph : Set (V × V)) ⊆ closedGraph a A := by
    rintro ⟨u, v⟩ huv
    obtain ⟨d, rfl, rfl⟩ := f.mem_graph_iff.1 huv
    exact mem_closedGraph a A d
  have hf' : (f.closure.graph : Set (V × V)) ⊆ closedGraph a A := by
    by_cases hc : f.IsClosable
    · rw [← hc.graph_closure_eq_closure_graph]
      exact closure_minimal hf (Submodule.isClosed_topologicalClosure _)
    · rwa [LinearPMap.closure_def' hc]
  exact ⟨_, hf' (f.closure.mem_graph ⟨x, h⟩)⟩

/-- The action `π` of the ring on `S` is the closure of its action `a` on `D`: the space `S` is the
common domain of the closures of the operators of `a`, and the operators of `π` are the restrictions
of these closures. -/
structure IsClosure (a : L →+* Module.End ℂ D) {S : Submodule ℂ V} (π : L →+* Module.End ℂ S) :
    Prop where
  mem_iff (x : V) : x ∈ S ↔ ∀ A, ∃ y, (x, y) ∈ closedGraph a A
  apply_mem (A : L) (x : S) : ((x : V), (π A x : V)) ∈ closedGraph a A

namespace IsClosure

variable {S : Submodule ℂ V} {π : L →+* Module.End ℂ S} (h : IsClosure a π)
include h

/-- The dense subspace lies in the common domain. -/
theorem le : D ≤ S := fun x hx => (h.mem_iff x).2 fun A => ⟨_, mem_closedGraph a A ⟨x, hx⟩⟩

/-- The closures of the operators of the closure. -/
theorem closedGraph_le (A : L) : closedGraph π A ≤ closedGraph a A := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨x, rfl⟩
  exact h.apply_mem A x

/-- **Closing once more changes nothing.** -/
theorem iInf_domain_le : ⨅ A, (LinearPMap.mk S (S.subtype ∘ₗ π A)).closure.domain ≤ S :=
  fun x hx => (h.mem_iff x).2 fun A =>
    (exists_mem_closedGraph ((Submodule.mem_iInf _).1 hx A)).imp fun _ hy => h.closedGraph_le A hy

end IsClosure

variable [StarRing L]

/-- Conjugate elements have formally adjoint operators. -/
def IsStar (a : L →+* Module.End ℂ D) : Prop :=
  ∀ A (x y : D), inner ℂ (a A x : V) (y : V) = inner ℂ (x : V) (a (star A) y : V)

namespace IsStar

variable (ha : IsStar a) (hD : Dense (D : Set V))
include ha

/-- The formal adjoint, on the closure of the graph. -/
theorem inner_eq (h : (x, y) ∈ closedGraph a A) (d : D) :
    inner ℂ y (d : V) = inner ℂ x (a (star A) d : V) := by
  obtain ⟨s, hs, hs'⟩ := mem_closedGraph_iff.1 h
  refine tendsto_nhds_unique (hs'.inner tendsto_const_nhds) ?_
  simp only [ha A]
  exact hs.inner tendsto_const_nhds

/-- The square of the norm of `a A x`. -/
theorem norm_sq_eq (A : L) (x : D) :
    (‖(a A x : V)‖ : ℂ) ^ 2 = inner ℂ (x : V) (a (star A * A) x : V) := by
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a A x : V)).symm.trans ?_
  rw [ha, map_mul, Module.End.mul_apply]

/-- One operator bounds two given ones. -/
theorem norm_le (A B : L) (x : D) :
    ‖(a A x : V)‖ ≤ ‖(a (1 + star A * A + star B * B) x : V)‖ ∧
      ‖(a B x : V)‖ ≤ ‖(a (1 + star A * A + star B * B) x : V)‖ := by
  set C := 1 + star A * A + star B * B
  have h : ‖(x : V)‖ ^ 2 + ‖(a A x : V)‖ ^ 2 + ‖(a B x : V)‖ ^ 2 ≤ ‖(x : V)‖ * ‖(a C x : V)‖ := by
    have h1 : ((‖(x : V)‖ ^ 2 + ‖(a A x : V)‖ ^ 2 + ‖(a B x : V)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (x : V) (a C x : V) := by
      push_cast
      rw [ha.norm_sq_eq, ha.norm_sq_eq, map_add, map_add, map_one, LinearMap.add_apply,
        LinearMap.add_apply, Module.End.one_apply, Submodule.coe_add, Submodule.coe_add,
        inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K]
      rfl
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (x : V) (a C x : V)
    rw [← h1, Complex.norm_real] at h2
    exact (le_abs_self _).trans h2
  have hx := norm_nonneg (x : V)
  have hC := norm_nonneg (a C x : V)
  have hxC : ‖(x : V)‖ ≤ ‖(a C x : V)‖ := by
    by_contra! hlt
    nlinarith [sq_nonneg ‖(a A x : V)‖, sq_nonneg ‖(a B x : V)‖]
  constructor <;> refine abs_le_of_sq_le_sq' ?_ hC |>.2 <;>
    nlinarith [sq_nonneg ‖(a A x : V)‖, sq_nonneg ‖(a B x : V)‖, sq_nonneg ‖(x : V)‖]

include hD

/-- The operators are closable. -/
theorem eq_of_mem (h : (x, y) ∈ closedGraph a A) (h' : (x, z) ∈ closedGraph a A) : y = z :=
  hD.eq_of_inner_left ℂ fun d hd =>
    (ha.inner_eq h ⟨d, hd⟩).trans (ha.inner_eq h' ⟨d, hd⟩).symm

variable [CompleteSpace V]

/-- At a point in the domain of all the closures the values of two of them are the limits along one
sequence. -/
theorem exists_tendsto (hx : ∀ A, ∃ y, (x, y) ∈ closedGraph a A) (hy : (x, y) ∈ closedGraph a A)
    (hz : (x, z) ∈ closedGraph a B) : ∃ d : ℕ → D, Tendsto (fun n => (d n : V)) atTop (𝓝 x) ∧
      Tendsto (fun n => (a A (d n) : V)) atTop (𝓝 y) ∧
        Tendsto (fun n => (a B (d n) : V)) atTop (𝓝 z) := by
  obtain ⟨w, hw⟩ := hx (1 + star A * A + star B * B)
  obtain ⟨d, hd, hd'⟩ := mem_closedGraph_iff.1 hw
  have key (E : L) {y : V} (hy : (x, y) ∈ closedGraph a E)
      (hE : ∀ x : D, ‖(a E x : V)‖ ≤ ‖(a (1 + star A * A + star B * B) x : V)‖) :
      Tendsto (fun n => (a E (d n) : V)) atTop (𝓝 y) := by
    have hc : CauchySeq fun n => (a E (d n) : V) := Metric.cauchySeq_iff.2 fun ε hε =>
      (Metric.cauchySeq_iff.1 hd'.cauchySeq ε hε).imp fun N hN m hm n hn => by
        refine lt_of_le_of_lt ?_ (hN m hm n hn)
        rw [dist_eq_norm, dist_eq_norm, ← Submodule.coe_sub, ← Submodule.coe_sub, ← map_sub,
          ← map_sub]
        exact hE _
    obtain ⟨y', hy'⟩ := cauchySeq_tendsto_of_complete hc
    rwa [ha.eq_of_mem hD hy (mem_closedGraph_iff.2 ⟨d, hd, hy'⟩)]
  exact ⟨d, hd, key A hy fun x => (ha.norm_le A B x).1, key B hz fun x => (ha.norm_le A B x).2⟩

end IsStar

/-- A unitary operator that intertwines two actions on a dense subspace intertwines them wherever
both are defined. -/
theorem IsStar.apply_eq {L' V' : Type*} [Ring L'] [StarRing L'] [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] {D' : Submodule ℂ V'} {a' : L' →+* Module.End ℂ D'} (ha : IsStar a)
    (ha' : IsStar a') {f : L → L'} (hf : ∀ A, f (star A) = star (f A)) {u : V → V'}
    {U : V ≃ₗᵢ[ℂ] V'} (hu : ∀ x, u x = U x) {X : Set V} (hX : Dense X)
    (h : ∀ y ∈ X, ∃ (hy : y ∈ D) (hy' : u y ∈ D'), ∀ A,
      (a' (f A) ⟨u y, hy'⟩ : V') = u (a A ⟨y, hy⟩)) (z : D) (hz : u z ∈ D') (A : L) :
    (a' (f A) ⟨u z, hz⟩ : V') = u (a A z) := by
  obtain rfl : u = U := funext hu
  refine U.symm_apply_eq.1 (hX.eq_of_inner_left ℂ fun y hy => ?_)
  obtain ⟨hy, hy', e⟩ := h y hy
  rw [← U.inner_map_map, U.apply_symm_apply, ha A z ⟨y, hy⟩, ← U.inner_map_map (z : V),
    ← e, hf]
  exact ha' (f A) ⟨U z, hz⟩ ⟨U y, hy'⟩

/-- **The closure of a ∗-representation by unbounded operators.** -/
theorem exists_isClosure [CompleteSpace V] (hD : Dense (D : Set V)) (ha : IsStar a) :
    ∃ (S : Submodule ℂ V) (π : L →+* Module.End ℂ S), IsClosure a π := by
  let S : Submodule ℂ V :=
    { carrier := {x | ∀ A, ∃ y, (x, y) ∈ closedGraph a A}
      add_mem' := fun hx hy A => by
        obtain ⟨⟨u, hu⟩, v, hv⟩ := And.intro (hx A) (hy A)
        exact ⟨u + v, add_mem hu hv⟩
      zero_mem' := fun A => ⟨0, zero_mem _⟩
      smul_mem' := fun c x hx A => by
        obtain ⟨u, hu⟩ := hx A
        exact ⟨c • u, Submodule.smul_mem _ c hu⟩ }
  have hS (x : S) (A : L) : ∃ y, ((x : V), y) ∈ closedGraph a A := x.2 A
  choose f hf using hS
  have hcomp (x : S) (A B : L) : (f x B, f x (A * B)) ∈ closedGraph a A := by
    obtain ⟨d, -, h, h'⟩ := ha.exists_tendsto hD x.2 (hf x B) (hf x (A * B))
    exact mem_closedGraph_iff.2 ⟨fun n => a B (d n), h, by
      simpa only [map_mul, Module.End.mul_apply] using h'⟩
  have huniq (x : S) (A : L) {y : V} (h : ((x : V), y) ∈ closedGraph a A) : f x A = y :=
    ha.eq_of_mem hD (hf x A) h
  let π (A : L) : Module.End ℂ S :=
    { toFun := fun x => ⟨f x A, fun B => ⟨_, hcomp x B A⟩⟩
      map_add' := fun x y => Subtype.ext (huniq _ _ (add_mem (hf x A) (hf y A)))
      map_smul' := fun c x => Subtype.ext (huniq _ _ (Submodule.smul_mem _ c (hf x A))) }
  refine ⟨S,
    { toFun := π
      map_one' := ?_
      map_mul' := fun A B => ?_
      map_zero' := ?_
      map_add' := fun A B => ?_ }, fun x => Iff.rfl, fun A x => hf x A⟩ <;>
    refine LinearMap.ext fun x => Subtype.ext ?_
  · obtain ⟨d, hd, -⟩ := ha.exists_tendsto hD x.2 (hf x 1) (hf x 1)
    exact huniq x 1 (mem_closedGraph_iff.2 ⟨d, hd, by
      simpa only [map_one, Module.End.one_apply] using hd⟩)
  · exact ha.eq_of_mem hD (hcomp x A B) (hf (π B x) A)
  · obtain ⟨d, hd, -⟩ := ha.exists_tendsto hD x.2 (hf x 1) (hf x 1)
    exact huniq x 0 (mem_closedGraph_iff.2 ⟨d, hd, by simp⟩)
  · obtain ⟨d, hd, h, h'⟩ := ha.exists_tendsto hD x.2 (hf x A) (hf x B)
    refine huniq x (A + B) (mem_closedGraph_iff.2 ⟨d, hd, ?_⟩)
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact h.add h'

namespace IsClosure

variable {S : Submodule ℂ V} {π : L →+* Module.End ℂ S} (h : IsClosure a π)
include h

/-- The action on the common domain extends that on the dense subspace. -/
theorem apply_coe (hD : Dense (D : Set V)) (ha : IsStar a) (A : L) (d : D) :
    (π A ⟨d, h.le d.2⟩ : V) = a A d :=
  ha.eq_of_mem hD (h.apply_mem A ⟨d, h.le d.2⟩) (mem_closedGraph a A d)

/-- In the closure too conjugate elements have formally adjoint operators. -/
theorem isStar (ha : IsStar a) : IsStar π := fun A x y => by
  obtain ⟨d, hd, hd'⟩ := mem_closedGraph_iff.1 (h.apply_mem (star A) y)
  refine tendsto_nhds_unique (tendsto_const_nhds.inner hd) ?_
  simp only [ha.inner_eq (h.apply_mem A x)]
  exact tendsto_const_nhds.inner hd'

omit [StarRing L] in
/-- **Maps that intertwine the actions on the dense subspaces intertwine the closures.** -/
theorem map {L' V' : Type*} [Ring L'] [StarRing L'] [NormedAddCommGroup V']
    [InnerProductSpace ℂ V'] {D' S' : Submodule ℂ V'} {a' : L' →+* Module.End ℂ D'}
    {π' : L' →+* Module.End ℂ S'} (h' : IsClosure a' π') (hD' : Dense (D' : Set V'))
    (ha' : IsStar a') (U : V →L[ℂ] V') {f : L → L'} (hf : Function.Surjective f)
    (hU : ∀ A (d : D), ∃ hd : U d ∈ S', (π' (f A) ⟨U d, hd⟩ : V') = U (a A d)) (x : S) :
    ∃ hx : U x ∈ S', ∀ A, (π' (f A) ⟨U x, hx⟩ : V') = U (π A x) := by
  have key (A : L) : (U x, U (π A x)) ∈ closedGraph a' (f A) := by
    obtain ⟨d, hd, hd'⟩ := mem_closedGraph_iff.1 (h.apply_mem A x)
    choose hS hπ using fun n => hU A (d n)
    refine h'.closedGraph_le _ (mem_closedGraph_iff.2
      ⟨fun n => ⟨U (d n), hS n⟩, (U.continuous.tendsto _).comp hd, ?_⟩)
    simp only [hπ]
    exact (U.continuous.tendsto _).comp hd'
  have hx : U x ∈ S' := (h'.mem_iff _).2 fun B => by
    obtain ⟨A, rfl⟩ := hf B
    exact ⟨_, key A⟩
  exact ⟨hx, fun A => ha'.eq_of_mem hD' (h'.apply_mem (f A) ⟨U x, hx⟩) (key A)⟩

end IsClosure

end Published5.SchwartzAction
