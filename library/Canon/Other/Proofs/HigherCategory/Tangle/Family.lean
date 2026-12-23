import Canon.Other.Proofs.HigherCategory.Bordism.Interval
import Canon.Other.Proofs.HigherCategory.Bordism.SmoothFamily
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Families of tangles in a grid of boxes

A tangle in `ℝ^d` is a smooth submanifold of an open box which is cut by a grid of intervals in
each coordinate direction, in the way in which a bordism is cut by a grid in its time directions:
near a cut in direction `i` it projects submersively to the coordinates `i, …, d - 1`. So an
`n`-dimensional tangle avoids the cuts of the first `d - n` directions. More generally a tangle
may have further coordinates, those of a vector space `ℝ^r`, in which it is bounded and not cut:
these are the tangles of codimension `r` when `d = n`.
-/

open CategoryTheory Set

namespace Canon.HigherTangle

open Bordism

/-- A point of `ℝ^d` together with a parameter. -/
abbrev Point (d l : ℕ) : Type := (Fin d → ℝ) × TopologicalSimplex l

variable {d n l : ℕ} {lev lev' lev'' : Fin d → ℕ} {a b c : SimplexCategory}

/-- The member of a family of subsets of `ℝ^d` at a parameter. -/
def fibre (M : Set (Point d l)) (s : TopologicalSimplex l) : Set (Fin d → ℝ) := {x | (x, s) ∈ M}

/-- The tangent space at a point of the member of a family through that point: the span of its
tangent directions. -/
noncomputable def tangentSpace (M : Set (Point d l)) (p : Point d l) :
    Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (tangentConeAt ℝ (fibre M p.2) p.1)

/-- The box part of a point of `ℝ^d × ℝ^r` with a parameter, the vector space standing in the last
`r` coordinates: the first `d` coordinates and the parameter. -/
def boxPart {r : ℕ} (p : Point (d + r) l) : Point d l := (fun i ↦ p.1 (Fin.castAdd r i), p.2)

@[simp]
theorem boxPart_zero (p : Point (d + 0) l) : boxPart p = p := rfl

/-- `M` is a family, over the simplex, of `n`-dimensional tangles in `ℝ^d × ℝ^r` cut by the grid
`I`, that is of the levels of `PBord^{d-n,V}_n` for `V = ℝ^r`: smooth `n`-dimensional submanifolds
of the product of the open box with `V`, varying continuously over the simplex, closed there and
bounded in `V`, such that at each point whose `i`-th coordinate lies in one of the intervals of
direction `i` the member through it projects submersively to the coordinates `i, …, d - 1`.


-/
structure IsTangleFamily (r n : ℕ) (I : IntervalGrid lev l) (M : Set (Point (d + r) l)) : Prop where
  subset_box : M ⊆ boxPart ⁻¹' I.box
  isSubmanifold : IsFibrewiseSubmanifold n M
  isClosed : ∀ p ∈ closure M, boxPart p ∈ I.box → p ∈ M
  bounded : Bornology.IsBounded ((fun p k ↦ p.1 (Fin.natAdd d k)) '' M : Set (Fin r → ℝ))
  transverse : ∀ p ∈ M, ∀ i, ∀ j,
    (boxPart p).1 i ∈ Icc ((I i).lo j p.2) ((I i).hi j p.2) →
      ∀ w : Fin d → ℝ, ∃ v ∈ tangentSpace M p, ∀ k, i ≤ k → v (Fin.castAdd r k) = w k

/-- `T'` is near each of its points the pullback of `T` along the map of simplices given by
`f`. -/
def IsOpenPullback (f : a ⟶ b) (T' : Set (Point d a.len)) (T : Set (Point d b.len)) : Prop :=
  ∀ p ∈ T', (p.1, TopologicalSimplex.map f p.2) ∈ T ∧
    ∀ᶠ q in nhds p, q ∈ T' ↔ (q.1, TopologicalSimplex.map f q.2) ∈ T

theorem continuous_pull (f : a ⟶ b) :
    Continuous fun p : Point d a.len ↦ (p.1, TopologicalSimplex.map f p.2) :=
  continuous_fst.prodMk ((TopologicalSimplex.map f).continuous.comp continuous_snd)

theorem IsOpenPullback.refl (T : Set (Point d a.len)) : IsOpenPullback (𝟙 a) T T := fun p hp ↦
  ⟨by simpa using hp, Filter.Eventually.of_forall fun q ↦ by simp⟩

theorem IsOpenPullback.comp {f : a ⟶ b} {g : c ⟶ a} {T : Set (Point d b.len)}
    {T' : Set (Point d a.len)} {T'' : Set (Point d c.len)} (h : IsOpenPullback f T' T)
    (h' : IsOpenPullback g T'' T') : IsOpenPullback (g ≫ f) T'' T := fun p hp ↦ by
  obtain ⟨hp', hev'⟩ := h' p hp
  obtain ⟨hp'', hev⟩ := h _ hp'
  refine ⟨by simpa using hp'', ?_⟩
  filter_upwards [hev', (continuous_pull g).continuousAt.eventually hev] with q hq hq'
  simpa using hq.trans hq'

theorem IsOpenPullback.tangentSpace_eq {f : a ⟶ b} {T : Set (Point d b.len)}
    {T' : Set (Point d a.len)} (h : IsOpenPullback f T' T) {p : Point d a.len} (hp : p ∈ T') :
    tangentSpace T' p = tangentSpace T (p.1, TopologicalSimplex.map f p.2) := by
  have h' := (Continuous.prodMk_left (X := Fin d → ℝ) p.2).continuousAt.eventually (h p hp).2
  unfold tangentSpace
  congr 1
  refine tangentConeAt_congr ?_
  exact nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 (h'.mono fun e he ↦ he))

/-- The family obtained by reindexing: pull back along the map of parameters and cut to the new
box. -/
noncomputable def reindexSet (I : IntervalGrid lev b.len) (M : Set (Point d b.len))
    (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b) : Set (Point d a.len) :=
  (I.reindex g f).box ∩ (fun p ↦ (p.1, TopologicalSimplex.map f p.2)) ⁻¹' M

theorem isOpenPullback_reindexSet (I : IntervalGrid lev b.len) (M : Set (Point d b.len))
    (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b) :
    IsOpenPullback f (reindexSet I M g f) M := fun _ hp ↦
  ⟨hp.2, ((I.reindex g f).isOpen_box.eventually_mem hp.1).mono
    fun _ hq ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩⟩

/-- Reindexing preserves families of tangles. -/
theorem IsTangleFamily.reindex {I : IntervalGrid lev b.len} {M : Set (Point d b.len)}
    (hM : IsTangleFamily 0 n I M) (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b) :
    IsTangleFamily 0 n (I.reindex g f) (reindexSet I M g f) where
  subset_box := inter_subset_left
  isSubmanifold := IsFibrewiseSubmanifold.of_local fun p hp ↦
    ⟨_, (I.reindex g f).box, hM.isSubmanifold.preimage (TopologicalSimplex.map f).continuous,
      hp.2, (I.reindex g f).isOpen_box, hp.1, fun _ hq ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hq, h⟩⟩⟩
  isClosed p hp hbox := ⟨hbox, hM.isClosed _
    (map_mem_closure (f := fun q : Point d a.len ↦ (q.1, TopologicalSimplex.map f q.2))
      (continuous_pull f) hp fun _ h ↦ h.2) (I.mapsTo_box_reindex g f hbox)⟩
  transverse p hp i j hij := by
    rw [(isOpenPullback_reindexSet I M g f).tangentSpace_eq hp]
    exact hM.transverse _ hp.2 i (g i j) hij
  bounded := Bornology.IsBounded.all _

/-- An `l`-simplex of the space of `n`-dimensional tangles in `ℝ^d` at a level: a grid together
with a family of tangles cut by it, without coordinates in a vector space. -/
abbrev TangleFamily (d n : ℕ) (lev : Fin d → ℕ) (l : ℕ) : Type :=
  Σ I : IntervalGrid lev l, {M : Set (Point d l) // IsTangleFamily 0 n I M}

namespace TangleFamily

/-- The grid of intervals. -/
abbrev intervals (σ : TangleFamily d n lev l) : IntervalGrid lev l := σ.1

/-- The tangles. -/
abbrev carrier (σ : TangleFamily d n lev l) : Set (Point d l) := σ.2.1

theorem isTangleFamily (σ : TangleFamily d n lev l) :
    IsTangleFamily 0 n σ.intervals σ.carrier :=
  σ.2.2

theorem ext {σ τ : TangleFamily d n lev l} (hI : σ.intervals = τ.intervals)
    (hM : σ.carrier = τ.carrier) : σ = τ := by
  obtain ⟨I, M, hσ⟩ := σ
  obtain ⟨J, N, hτ⟩ := τ
  obtain rfl : I = J := hI
  obtain rfl : M = N := hM
  rfl

/-- The effect of monotone maps of interval indices and of a map of vertices of simplices. -/
noncomputable def reindex (σ : TangleFamily d n lev b.len)
    (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b) :
    TangleFamily d n lev' a.len :=
  ⟨σ.intervals.reindex g f, reindexSet σ.intervals σ.carrier g f, σ.isTangleFamily.reindex g f⟩

theorem isOpenPullback_reindex (σ : TangleFamily d n lev b.len)
    (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b) :
    IsOpenPullback f (σ.reindex g f).carrier σ.carrier :=
  isOpenPullback_reindexSet _ _ g f

theorem reindex_id (σ : TangleFamily d n lev a.len) :
    σ.reindex (fun _ ↦ OrderHom.id) (𝟙 a) = σ := by
  refine TangleFamily.ext σ.intervals.reindex_id (Set.ext fun p ↦ ?_)
  simp only [reindex, reindexSet, IntervalGrid.reindex_id, TopologicalSimplex.map_id]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨σ.isTangleFamily.subset_box hp, hp⟩⟩

theorem reindex_reindex (σ : TangleFamily d n lev b.len)
    (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b)
    (g' : ∀ i, Fin (lev'' i + 1) →o Fin (lev' i + 1)) (f' : c ⟶ a) :
    (σ.reindex g f).reindex g' f' = σ.reindex (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  refine TangleFamily.ext (σ.intervals.reindex_reindex g f g' f') (Set.ext fun p ↦ ?_)
  simp only [reindex, intervals, carrier, reindexSet, IntervalGrid.reindex_reindex,
    TopologicalSimplex.map_comp]
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
  refine (σ.intervals.reindex g f).mapsTo_box_reindex g' f' (x := p) ?_
  rw [IntervalGrid.reindex_reindex]
  exact h.1

end TangleFamily

end Canon.HigherTangle
