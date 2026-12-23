/-
Exceptional fibres of a Seifert fibration and the cores of a family of fibred solid tori.
-/
import Canon.Lemmas.FurtherTheory.FibreMultiplicity
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# Exceptional fibres

A fibre is exceptional when it is the core of a fibred solid torus of multiplicity at least two.
In a 3-manifold without boundary every fibre is the core of a fibred solid torus, so that a family
of tubes has all the exceptional fibres among its cores exactly when every fibre that is not one of
its cores is the core of a tube of multiplicity one.

## Main results

* `FurtherNotions.core_eq_core`: two cores with a common point coincide.
* `FurtherNotions.multiplicity_eq_of_mem_core`: the multiplicity depends on the fibre alone.
* `FurtherNotions.exists_fibredTube_core`: without boundary every fibre is a core.
* `FurtherNotions.forall_exceptional_iff_forall_regular`: the equivalence.
* `FurtherNotions.isTubeSystem_of_forall_regular`, `FurtherNotions.exists_regular_of_isTubeSystem`: systems
  of tubes and regular fibres.
-/

open Set Manifold3 Manifold3.SeifertFibration

namespace FurtherNotions

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The core of a fibred solid torus is the fibre of each of its points. -/
theorem core_eq_fibre_of_mem (V : S.FibredTube) {x : M} (hx : x ∈ V.core) :
    V.core = {y | S.fibres x y} := by
  have h := hx
  rw [V.core_eq_fibre_centre] at h ⊢
  exact Set.ext fun y => ⟨S.fibres.trans' (S.fibres.symm' h), S.fibres.trans' h⟩

/-- Two cores with a common point coincide. -/
theorem core_eq_core (V W : S.FibredTube) {x : M} (hV : x ∈ V.core) (hW : x ∈ W.core) :
    V.core = W.core :=
  (core_eq_fibre_of_mem V hV).trans (core_eq_fibre_of_mem W hW).symm

/-- Two fibred solid tori around one fibre have the same multiplicity. -/
theorem multiplicity_eq_of_mem_core (V W : S.FibredTube) {x : M} (hV : x ∈ V.core)
    (hW : x ∈ W.core) : V.α = W.α :=
  multiplicity_unique V.isClosedEmbedding W.isClosedEmbedding V.isCoprime W.isCoprime
    V.comap_fibres W.comap_fibres W.range_mem_nhdsSet (core_eq_core V W hV hW)

variable {ι : Type*} {V : ι → S.FibredTube}

/-- If every fibre that is not a core of the family is the core of a tube of multiplicity one, then
the exceptional fibres are cores of the family. -/
theorem exists_core_eq_of_forall_regular
    (h : ∀ x : M, (∀ i, x ∉ (V i).core) → ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1)
    (W : S.FibredTube) (hW : 2 ≤ W.α) : ∃ i, W.core = (V i).core := by
  have hc : W.centre ∈ W.core := ⟨_, rfl, rfl⟩
  by_contra! hne
  obtain ⟨W', hW', h1⟩ := h W.centre fun i hi => hne i (core_eq_core W (V i) hc hi)
  have := multiplicity_eq_of_mem_core W W' hc hW'
  omega

variable {r : ℕ} {T : Fin (r + 1) → S.FibredTube}

/-- Disjoint tubes, the first around a regular fibre and the others around exceptional ones, form a
system if every other fibre is the core of a tube of multiplicity one. -/
theorem isTubeSystem_of_forall_regular
    (hd : Pairwise fun i j => Disjoint (range (T i).toFun) (range (T j).toFun)) (h0 : (T 0).α = 1)
    (h2 : ∀ i : Fin r, 2 ≤ (T i.succ).α)
    (h : ∀ x : M, (∀ i : Fin r, x ∉ (T i.succ).core) → ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1) :
    S.IsTubeSystem T :=
  ⟨hd, h0, h2, exists_core_eq_of_forall_regular h⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In a 3-manifold without boundary every fibre is the core of a fibred solid torus. -/
theorem exists_fibredTube_core (S : SeifertFibration M) (x : M) :
    ∃ W : S.FibredTube, x ∈ W.core := by
  have := S.isOrientableManifold.1
  obtain ⟨p, q, φ, hφ, -, hx⟩ :=
    S.exists_isTube TopManifold.boundary_eq_empty_of_chartedSpace x Filter.univ_mem
  refine ⟨hφ.toFibredTube one_pos, (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1), rfl, ?_⟩
  show φ (((1 : ℝ) : ℂ) * 0, 1) = x
  rw [mul_zero, hx]

/-- In a 3-manifold without boundary the exceptional fibres are all among the cores of a family of
tubes exactly when every other fibre is the core of a tube of multiplicity one. -/
theorem forall_exceptional_iff_forall_regular :
    (∀ W : S.FibredTube, 2 ≤ W.α → ∃ i, W.core = (V i).core) ↔
      ∀ x : M, (∀ i, x ∉ (V i).core) → ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1 := by
  refine ⟨fun h x hx => ?_, exists_core_eq_of_forall_regular⟩
  obtain ⟨W, hW⟩ := exists_fibredTube_core S x
  refine ⟨W, hW, ?_⟩
  by_contra h1
  have h0 := W.α_pos
  obtain ⟨i, hi⟩ := h W (by omega)
  exact hx i (hi ▸ hW)

/-- In a 3-manifold without boundary every fibre that is not the core of one of the exceptional
tubes of a system is the core of a tube of multiplicity one. -/
theorem exists_regular_of_isTubeSystem (hT : S.IsTubeSystem T) (x : M)
    (hx : ∀ i : Fin r, x ∉ (T i.succ).core) : ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1 :=
  forall_exceptional_iff_forall_regular.1 hT.2.2.2 x hx

end FurtherNotions
