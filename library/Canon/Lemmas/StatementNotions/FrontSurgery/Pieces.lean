/-
Spaces made of the same pieces.
-/
import Canon.Lemmas.StatementNotions.FrontSurgery.ClosedTube
import Canon.Lemmas.StatementNotions.FrontSurgery.Fold

/-!
# Spaces made of the pieces of a surgery

The front boundary of a 2-handlebody and the exterior of the tangle that surgery leaves are both
made of the cube without the tubes of a framed tangle, of a solid torus for each closed component,
and of a plugged ring times a circle for each arc, glued in one way.  So they are homeomorphic.

## Main definitions and results

* `StatementNotions.FrontSurgery.IsPieced`: a space with the pieces.
* `StatementNotions.FrontSurgery.IsPieced.exists_homeomorph`: two such spaces are homeomorphic.
-/

open Set Topology FiniteTypeFoundations Metric

noncomputable section

namespace StatementNotions.FrontSurgery

/-- Two images of a compact space with the same fibres are homeomorphic. -/
theorem exists_homeomorph_of_fibres {Z X Y : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {p : Z → X} {q : Z → Y}
    (hp : Continuous p) (hq : Continuous q) (h : ∀ z z', p z = p z' ↔ q z = q z') :
    ∃ e : range p ≃ₜ range q, ∀ z, (e ⟨p z, mem_range_self z⟩ : Y) = q z := by
  have hP : IsQuotientMap (rangeFactorization p) :=
    (hp.subtype_mk _).isClosedMap.isQuotientMap (hp.subtype_mk _) rangeFactorization_surjective
  let F : range p → range q := fun x => rangeFactorization q (Function.surjInv hP.surjective x)
  have hF : ∀ z, F (rangeFactorization p z) = rangeFactorization q z := fun z =>
    Subtype.ext ((h _ _).1 (congrArg Subtype.val (Function.surjInv_eq hP.surjective _)))
  have hc : Continuous F := hP.continuous_iff.2 ((hq.subtype_mk _).congr fun z => (hF z).symm)
  have : CompactSpace (range p) := isCompact_iff_compactSpace.1 (isCompact_range hp)
  have hb : Function.Bijective F := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := hP.surjective x
      obtain ⟨z', rfl⟩ := hP.surjective y
      rw [hF, hF] at e
      exact Subtype.ext ((h z z').2 (congrArg Subtype.val e))
    · obtain ⟨z, rfl⟩ := rangeFactorization_surjective (f := q) y
      exact ⟨_, hF z⟩
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb),
    fun z => congrArg Subtype.val (hF z)⟩

variable {s t k : ℕ} {K : ArcIndex t s → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}

/-- The part of the cube off the tubes, those of the arcs being twice as wide as those of the
circles. -/
def offTubes (K : ArcIndex t s → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space) :
    Set (cubeExterior J) :=
  {q | ∀ a (p : TubeDomain), ‖(p.2 : ℂ)‖ < 2 → (q : Space) ≠ K a ((p.1 : ℝ), (p.2 : ℂ))}

/-- The point of the boundary of a solid torus over the point of the boundary of a tube with the
parameter `x` and the angle `θ`. -/
def torusPoint (x θ : ℝ) : Circle × closedBall (0 : ℂ) 1 :=
  (Circle.exp θ, ⟨Circle.exp (2 * Real.pi * x), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)

/-- A space contains the cube off the tubes by `f`, a plugged ring times a circle for each arc by
`g`, and a solid torus for each circle by `ν`, glued along the boundaries of the tubes. -/
structure IsPieced {X : Type*} [TopologicalSpace X] (f : offTubes K J → X)
    (g : ArcIndex t s × pluggedRing × Circle → X)
    (ν : Fin k × Circle × closedBall (0 : ℂ) 1 → X) : Prop where
  /-- The cube off the tubes lies in the space continuously. -/
  continuous_base : Continuous f
  /-- The cube off the tubes is embedded. -/
  base_injective : Function.Injective f
  /-- The rings lie in the space continuously. -/
  continuous_ring : Continuous g
  /-- The rings are embedded and disjoint. -/
  ring_injective : Function.Injective g
  /-- The solid tori lie in the space continuously. -/
  continuous_torus : Continuous ν
  /-- The solid tori are embedded and disjoint. -/
  torus_injective : Function.Injective ν
  /-- The rings are glued along the boundary of the wide tubes. -/
  base_eq_ring_iff : ∀ q a z b, f q = g (a, z, b) ↔
    ‖(z : ℂ)‖ = 4 ∧ ((q : cubeExterior J) : Space) = K a (halfTurns z, 2 * b)
  /-- The solid tori are glued along the boundary of the tubes of the circles. -/
  base_eq_torus_iff : ∀ q j p, f q = ν (j, p) ↔
    ∃ x θ, ((q : cubeExterior J) : Space) = J j (x, Circle.exp θ) ∧ p = torusPoint x θ
  /-- The other pieces are disjoint. -/
  ring_ne_torus : ∀ x y, g x ≠ ν y

theorem isCompact_pluggedRing : IsCompact pluggedRing := by
  refine (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).union
        (isClosed_le continuous_norm continuous_const))) fun z hz => mem_closedBall_zero_iff.2 hz.1

instance : CompactSpace pluggedRing :=
  isCompact_iff_compactSpace.1 isCompact_pluggedRing

/-- **Spaces made of the same pieces are homeomorphic.** -/
theorem IsPieced.exists_homeomorph {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace (offTubes K J)] {f : offTubes K J → X}
    {g : ArcIndex t s × pluggedRing × Circle → X} {ν : Fin k × Circle × closedBall (0 : ℂ) 1 → X}
    {f' : offTubes K J → Y} {g' : ArcIndex t s × pluggedRing × Circle → Y}
    {ν' : Fin k × Circle × closedBall (0 : ℂ) 1 → Y} (h : IsPieced f g ν) (h' : IsPieced f' g' ν')
    {A : Set X} {B : Set Y} (hA : range f ∪ (range g ∪ range ν) = A)
    (hB : range f' ∪ (range g' ∪ range ν') = B) :
    ∃ e : A ≃ₜ B, (∀ (x : A) q, (x : X) = f q → (e x : Y) = f' q) ∧
      ∀ (x : A) y, (x : X) = g y → (e x : Y) = g' y := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_fibres (p := Sum.elim f (Sum.elim g ν))
    (q := Sum.elim f' (Sum.elim g' ν'))
    (h.continuous_base.sumElim (h.continuous_ring.sumElim h.continuous_torus))
    (h'.continuous_base.sumElim (h'.continuous_ring.sumElim h'.continuous_torus)) (by
      rintro (q | ⟨a, z, b⟩ | ⟨j, p⟩) (q' | ⟨a', z', b'⟩ | ⟨j', p'⟩)
      · exact h.base_injective.eq_iff.trans h'.base_injective.eq_iff.symm
      · exact (h.base_eq_ring_iff q a' z' b').trans (h'.base_eq_ring_iff q a' z' b').symm
      · exact (h.base_eq_torus_iff q j' p').trans (h'.base_eq_torus_iff q j' p').symm
      · exact eq_comm.trans (((h.base_eq_ring_iff q' a z b).trans
          (h'.base_eq_ring_iff q' a z b).symm).trans eq_comm)
      · exact h.ring_injective.eq_iff.trans h'.ring_injective.eq_iff.symm
      · exact iff_of_false (h.ring_ne_torus _ _) (h'.ring_ne_torus _ _)
      · exact eq_comm.trans (((h.base_eq_torus_iff q' j p).trans
          (h'.base_eq_torus_iff q' j p).symm).trans eq_comm)
      · exact iff_of_false (h.ring_ne_torus _ _).symm (h'.ring_ne_torus _ _).symm
      · exact h.torus_injective.eq_iff.trans h'.torus_injective.eq_iff.symm)
  have hA' : range (Sum.elim f (Sum.elim g ν)) = A := by rw [Sum.elim_range, Sum.elim_range, hA]
  have hB' : range (Sum.elim f' (Sum.elim g' ν')) = B := by
    rw [Sum.elim_range, Sum.elim_range, hB]
  exact ⟨(Homeomorph.setCongr hA').symm.trans (e.trans (Homeomorph.setCongr hB')),
    fun x q hx => (congrArg (fun y => (e y : Y)) (Subtype.ext hx)).trans (he (.inl q)),
    fun x y hx => (congrArg (fun y => (e y : Y)) (Subtype.ext hx)).trans (he (.inr (.inl y)))⟩

end StatementNotions.FrontSurgery

end
