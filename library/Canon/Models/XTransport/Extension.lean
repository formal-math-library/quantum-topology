import Mathlib.Topology.Homotopy.Path
import Canon.Topology.Homotopy.HomotopyExtension

open unitInterval

namespace XTransport

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- The map `y ↦ (y, 1)` onto the top of the cylinder. -/
def toTop (Y : Type*) [TopologicalSpace Y] : C(Y, Y × I) :=
  ⟨fun y => (y, 1), by fun_prop⟩

/-- The retraction `r = D (1, ·)` at the end of a deformation `D` takes the extension of `g` and
`α` to a map on the whole cylinder: `F (p) = α t` if `r p = (b, t)` with `b ∈ B`, else
`g (r p).1`. Given a deformation into the free mapping cylinder of a closed `B`, with `g = α 0`
on `B`, it is continuous, starts at `g` and follows `α` on `B`. -/
theorem exists_extension_of_deformation {B : Set Y} (hB : IsClosed B)
    (D : C(I × (Y × I), Y × I)) (hDA : ∀ s, ∀ p ∈ B.freeMappingCylinder, D (s, p) = p)
    (hD1 : ∀ p, D (1, p) ∈ B.freeMappingCylinder) (g : C(Y, X)) {x y : X} (α : Path x y)
    (hg : ∀ b ∈ B, g b = x) :
    ∃ F : C(Y × I, X), (∀ m, F (m, 0) = g m) ∧ ∀ b ∈ B, ∀ t, F (b, t) = α t := by
  classical
  let G : Y × I → X := fun p => if p.1 ∈ B then α p.2 else g p.1
  have hG0 : ContinuousOn G (Set.univ ×ˢ {0}) := by
    refine (g.continuous.comp continuous_fst).continuousOn.congr ?_
    rintro ⟨m, t⟩ ⟨-, ht⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    by_cases hm : m ∈ B
    · simp [G, hm, hg m hm]
    · simp [G, hm]
  have hGB : ContinuousOn G (B ×ˢ Set.univ) := by
    refine (α.continuous.comp continuous_snd).continuousOn.congr ?_
    rintro ⟨m, t⟩ ⟨hm, -⟩
    simp [G, show m ∈ B from hm]
  have hGA : ContinuousOn G B.freeMappingCylinder :=
    hG0.union_of_isClosed hGB (isClosed_univ.prod isClosed_singleton) (hB.prod isClosed_univ)
  let r : C(Y × I, Y × I) := D.comp ⟨fun p => (1, p), by fun_prop⟩
  have hr : Continuous fun p => G (r p) :=
    hGA.comp_continuous r.continuous fun p => hD1 p
  refine ⟨⟨fun p => G (r p), hr⟩, fun m => ?_, fun b hb t => ?_⟩
  · have h0 : r (m, 0) = (m, 0) := hDA 1 (m, 0) (Or.inl ⟨trivial, rfl⟩)
    show G (r (m, 0)) = g m
    rw [h0]
    by_cases hm : m ∈ B
    · simp [G, hm, hg m hm]
    · simp [G, hm]
  · have h0 : r (b, t) = (b, t) := hDA 1 (b, t) (Or.inr ⟨hb, trivial⟩)
    show G (r (b, t)) = α t
    rw [h0]
    simp [G, hb]

/-- Two maps out of the cylinder that agree on the free mapping cylinder `A` are homotopic rel
`A`, once the identity of the cylinder deforms rel `A` into a map with values in `A`: each is
homotopic rel `A` to its composite with the end of the deformation, and those composites agree. -/
theorem homotopicRel_of_deformation {B : Set Y} (D : C(I × (Y × I), Y × I))
    (hD0 : ∀ p, D (0, p) = p) (hDA : ∀ s, ∀ p ∈ B.freeMappingCylinder, D (s, p) = p)
    (hD1 : ∀ p, D (1, p) ∈ B.freeMappingCylinder) (F F' : C(Y × I, X))
    (hFF' : ∀ p ∈ B.freeMappingCylinder, F p = F' p) :
    F.HomotopicRel F' B.freeMappingCylinder := by
  let r : C(Y × I, Y × I) := D.comp ⟨fun p => (1, p), by fun_prop⟩
  have key : ∀ G : C(Y × I, X), G.HomotopicRel (G.comp r) B.freeMappingCylinder := fun G =>
    ⟨{ toFun := fun q => G (D q)
       continuous_toFun := G.continuous.comp D.continuous
       map_zero_left := fun p => by simp [hD0]
       map_one_left := fun p => rfl
       prop' := fun s p hp => by simp [hDA s p hp] }⟩
  have hr : F.comp r = F'.comp r := by
    ext p
    exact hFF' _ (hD1 p)
  exact (key F).trans (hr ▸ (key F').symm)

/-- The ends of two maps out of the cylinder that are homotopic rel the free mapping cylinder
of `B` are homotopic rel `B`: restrict the homotopy to the top of the cylinder. -/
theorem homotopicRel_top_of_homotopicRel {B : Set Y} {F F' : C(Y × I, X)}
    (h : F.HomotopicRel F' B.freeMappingCylinder) :
    (F.comp (toTop Y)).HomotopicRel (F'.comp (toTop Y)) B := by
  obtain ⟨Φ⟩ := h
  exact ⟨{ Φ.toHomotopy.compContinuousMap (toTop Y) with
    prop' := fun s b hb => by
      have hA : toTop Y b ∈ B.freeMappingCylinder := Or.inr ⟨hb, trivial⟩
      simpa using Φ.eq_fst s hA }⟩

end XTransport
