import Canon.Manifold.PuncturedSurface
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Interval
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for punctured surfaces

Every boundary component of a punctured surface carries a puncture lying on the boundary, so a
surface with boundary has punctures; punctures may be added and the orientation reversed; a
closed surface with any finite set of points, such as the sphere with one puncture or none, is a
punctured surface; the annulus with one puncture on each boundary circle is one, with a puncture
on one circle only or with no puncture it is not; the disc with one puncture on its boundary
circle is one, with inner punctures only it is not.
-/

namespace Manifold

namespace PuncturedSurface

open scoped Manifold
open Module Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] [CompactSpace S] [T2Space S]

/-- Every boundary point has, in its component of the boundary, a puncture, and this puncture
lies on the boundary. -/
theorem exists_mem_boundary (X : PuncturedSurface I S) {x : S} (hx : x ∈ I.boundary S) :
    ∃ p ∈ X.punctures, p ∈ I.boundary S ∧
      connectedComponentIn (I.boundary S) p = connectedComponentIn (I.boundary S) x := by
  obtain ⟨p, hp, hpx⟩ := X.exists_mem_connectedComponentIn x hx
  exact ⟨p, hp, connectedComponentIn_subset _ _ hpx, (connectedComponentIn_eq hpx).symm⟩

/-- A surface with nonempty boundary has a puncture. -/
theorem punctures_nonempty (X : PuncturedSurface I S) (h : (I.boundary S).Nonempty) :
    X.punctures.Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨p, hp, -⟩ := X.exists_mem_connectedComponentIn x hx
  exact ⟨p, hp⟩

/-- Punctures may be added: every finite set of points containing the punctures of a punctured
surface is the set of punctures of a punctured surface with the same orientation. -/
theorem exists_punctures_eq_of_subset (X : PuncturedSurface I S) {Q : Finset S}
    (h : X.punctures ⊆ Q) :
    ∃ X' : PuncturedSurface I S, X'.punctures = Q ∧ X'.orientation = X.orientation :=
  ⟨⟨X.finrank_eq, X.orientation, Q, fun x hx =>
    let ⟨p, hp, hpx⟩ := X.exists_mem_connectedComponentIn x hx
    ⟨p, h hp, hpx⟩⟩, rfl, rfl⟩

/-- The surface with the opposite orientation and the same punctures is a punctured surface. -/
theorem exists_orientation_eq_neg (X : PuncturedSurface I S) :
    ∃ X' : PuncturedSurface I S, X'.punctures = X.punctures ∧ X'.orientation = -X.orientation :=
  ⟨⟨X.finrank_eq, -X.orientation, X.punctures, X.exists_mem_connectedComponentIn⟩, rfl, rfl⟩

/-- A closed oriented surface with any finite set of its points is a punctured surface: all
punctures are inner, and there may be none. -/
theorem exists_of_boundaryless [BoundarylessManifold I S] (h : finrank ℝ E = 2)
    (o : Orientation I S) (P : Finset S) :
    ∃ X : PuncturedSurface I S, X.punctures = P ∧ X.orientation = o :=
  ⟨⟨h, o, P, fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim⟩, rfl, rfl⟩

end General

section Sphere

/-- The sphere `S²` with its standard orientation and any finite set of punctures, for instance
one point or none, is a punctured surface. -/
theorem exists_sphere (P : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ X : PuncturedSurface (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      X.punctures = P ∧ X.orientation = sphereOrientation 2 :=
  exists_of_boundaryless (by simp) _ P

/-- Non-instance: a curve is not a surface, so the circle carries no structure of punctured
surface. -/
theorem isEmpty_circle :
    IsEmpty (PuncturedSurface (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨fun X => by simpa using X.finrank_eq⟩

end Sphere

section Annulus

/-- The boundary of the annulus `S¹ × [0, 1]` consists of the points over the two ends of the
segment. -/
theorem mem_boundary_annulus
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1) :
    q ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Icc (0 : ℝ) 1) ↔ q.2 = ⊥ ∨ q.2 = ⊤ := by
  rw [boundary_product]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- Each of the two circles `S¹ × {t}`, `t` an end of the segment, lies in one component of the
boundary of the annulus. -/
theorem mem_connectedComponentIn_boundary_annulus
    (c z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {t : Icc (0 : ℝ) 1}
    (ht : t = ⊥ ∨ t = ⊤) :
    (c, t) ∈ connectedComponentIn (((𝓡 1).prod (𝓡∂ 1)).boundary
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1)) (z, t) := by
  have hsph : IsPreconnected (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    rw [← preconnectedSpace_iff_univ, ← isPreconnected_iff_preconnectedSpace]
    refine isPreconnected_sphere ?_ 0 1
    have h : 1 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    exact_mod_cast Module.lt_rank_of_lt_finrank h
  have hpre : IsPreconnected ((fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (w, t)) '' univ) := hsph.image _ (by fun_prop : Continuous fun w => (w, t)).continuousOn
  refine hpre.subset_connectedComponentIn ⟨z, mem_univ _, rfl⟩ ?_ ⟨c, mem_univ _, rfl⟩
  rintro _ ⟨w, -, rfl⟩
  exact (mem_boundary_annulus _).2 ht

/-- The annulus `S¹ × [0, 1]`, with the product of the standard orientations and one puncture
on each of its two boundary circles, is a punctured surface. -/
theorem exists_annulus (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ X : PuncturedSurface ((𝓡 1).prod (𝓡∂ 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1),
      (∀ q, q ∈ X.punctures ↔ q = (c, ⊥) ∨ q = (c, ⊤)) ∧
        X.orientation = (sphereOrientation 1).prod (Orientation.icc 0 1) := by
  classical
  refine ⟨⟨by simp, (sphereOrientation 1).prod (Orientation.icc 0 1), {(c, ⊥), (c, ⊤)},
    fun x hx => ?_⟩, fun q => by simp, rfl⟩
  obtain ⟨z, t⟩ := x
  have ht : t = ⊥ ∨ t = ⊤ := (mem_boundary_annulus _).1 hx
  refine ⟨(c, t), ?_, mem_connectedComponentIn_boundary_annulus c z ht⟩
  rcases ht with rfl | rfl <;> simp

/-- Non-instance: the annulus with a puncture on one boundary circle only is not a punctured
surface, since the other circle carries no puncture. -/
theorem not_exists_annulus_one_puncture (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ¬ ∃ X : PuncturedSurface ((𝓡 1).prod (𝓡∂ 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1),
      ∀ q, q ∈ X.punctures ↔ q = (c, ⊥) := by
  rintro ⟨X, hX⟩
  obtain ⟨p, hp, hpx⟩ := X.exists_mem_connectedComponentIn (c, ⊤)
    ((mem_boundary_annulus _).2 (Or.inr rfl))
  rw [(hX p).1 hp] at hpx
  have hcont : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Icc (0 : ℝ) 1 => (q.2 : ℝ) := by fun_prop
  have himg := (isPreconnected_connectedComponentIn.image _ hcont.continuousOn).Icc_subset
    ⟨_, hpx, rfl⟩ ⟨_, mem_connectedComponentIn ((mem_boundary_annulus _).2 (Or.inr rfl)), rfl⟩
  obtain ⟨q, hq, hq2⟩ := himg (show (1 / 2 : ℝ) ∈ Icc (((⊥ : Icc (0 : ℝ) 1) : ℝ))
    ((⊤ : Icc (0 : ℝ) 1) : ℝ) from ⟨by norm_num [Set.Icc.coe_bot], by norm_num [Set.Icc.coe_top]⟩)
  replace hq2 : (q.2 : ℝ) = 1 / 2 := hq2
  rcases (mem_boundary_annulus q).1 (connectedComponentIn_subset _ _ hq) with h | h <;>
    rw [h] at hq2 <;> norm_num [Set.Icc.coe_bot, Set.Icc.coe_top] at hq2

/-- Non-instance: the annulus with no puncture is not a punctured surface. -/
theorem not_exists_annulus_no_puncture (c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ¬ ∃ X : PuncturedSurface ((𝓡 1).prod (𝓡∂ 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (0 : ℝ) 1),
      X.punctures = ∅ := by
  rintro ⟨X, hX⟩
  have h := punctures_nonempty X ⟨(c, ⊥), (mem_boundary_annulus _).2 (Or.inl rfl)⟩
  rw [hX] at h
  exact Finset.not_nonempty_empty h

end Annulus

section Disc

/-- The boundary of the square `[0, 1] × [0, 1]`, a closed disc with four corners, consists of
the points with a coordinate at an end of the segment. -/
theorem mem_boundary_disc (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    q ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↔
      (q.1 = ⊥ ∨ q.1 = ⊤) ∨ q.2 = ⊥ ∨ q.2 = ⊤ := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  constructor
  · rintro (h | h)
    · exact Or.inr h.2
    · exact Or.inl h.1
  · rintro (h | h)
    · exact Or.inr ⟨h, mem_univ _⟩
    · exact Or.inl ⟨mem_univ _, h⟩

/-- The boundary of the disc is connected: it is one circle, made of the four sides of the
square. -/
theorem isPreconnected_boundary_disc :
    IsPreconnected (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  have hu : IsPreconnected (univ : Set (Icc (0 : ℝ) 1)) := isPreconnected_univ
  have hs : ∀ t : Icc (0 : ℝ) 1, IsPreconnected ({t} : Set (Icc (0 : ℝ) 1)) := fun t =>
    isPreconnected_singleton
  have h₁ : IsPreconnected ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ ({⊥} : Set (Icc (0 : ℝ) 1)) ∪
      ({⊥} : Set (Icc (0 : ℝ) 1)) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) :=
    IsPreconnected.union (⊥, ⊥) ⟨mem_univ _, rfl⟩ ⟨rfl, mem_univ _⟩ (hu.prod (hs ⊥))
      ((hs ⊥).prod hu)
  have h₂ := IsPreconnected.union (⊥, ⊤) (Or.inr ⟨rfl, mem_univ _⟩)
    (show ((⊥, ⊤) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ∈
      (univ : Set (Icc (0 : ℝ) 1)) ×ˢ ({⊤} : Set (Icc (0 : ℝ) 1)) from ⟨mem_univ _, rfl⟩)
    h₁ (hu.prod (hs ⊤))
  have h₃ := IsPreconnected.union (⊤, ⊥) (Or.inl (Or.inl ⟨mem_univ _, rfl⟩))
    (show ((⊤, ⊥) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ∈
      ({⊤} : Set (Icc (0 : ℝ) 1)) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) from ⟨rfl, mem_univ _⟩)
    h₂ ((hs ⊤).prod hu)
  convert h₃ using 1
  ext q
  rw [mem_boundary_disc]
  simp only [mem_union, mem_prod, mem_univ, mem_singleton_iff, true_and, and_true]
  tauto

/-- The source's example: the disc, here the square `[0, 1] × [0, 1]` with the product of the
standard orientations, with one puncture on its boundary circle is a punctured surface. -/
theorem exists_disc {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1}
    (hp : p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    ∃ X : PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1),
      X.punctures = {p} ∧
        X.orientation = (Orientation.icc 0 1).prod (Orientation.icc 0 1) :=
  ⟨⟨by simp, (Orientation.icc 0 1).prod (Orientation.icc 0 1), {p}, fun _ hx =>
    ⟨p, Finset.mem_singleton_self p,
      isPreconnected_boundary_disc.subset_connectedComponentIn hx subset_rfl hp⟩⟩, rfl, rfl⟩

/-- Non-instance: the disc whose punctures are all inner, for instance with its centre as only
puncture or with no puncture, is not a punctured surface, since its boundary circle carries no
puncture. -/
theorem not_exists_disc_inner_punctures :
    ¬ ∃ X : PuncturedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1),
      ∀ p ∈ X.punctures,
        p ∉ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) := by
  rintro ⟨X, hX⟩
  obtain ⟨p, hp, hpb, -⟩ := exists_mem_boundary X
    ((mem_boundary_disc (⊥, ⊥)).2 (Or.inl (Or.inl rfl)))
  exact hX p hp hpb

end Disc

end PuncturedSurface

end Manifold
