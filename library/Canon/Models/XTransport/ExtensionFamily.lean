import Mathlib.Topology.Homotopy.Path
import Canon.Topology.Homotopy.HomotopyExtension

open unitInterval

namespace XTransport

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- Extensions of `g : Y → X` along a continuous family of maps `K (s, ·) : I → X` on `B`, with
`K (s, 0) = g b` on `B`, chosen continuously in the parameter `s`: a map `Φ` with
`Φ (s, (y, 0)) = g y` and `Φ (s, (b, t)) = K (s, t)` on `B`, given a deformation of the cylinder
into the free mapping cylinder of the closed set `B`, fixing it. -/
theorem exists_extension_family_of_deformation {B : Set Y} (hB : IsClosed B)
    (D : C(I × (Y × I), Y × I)) (hDA : ∀ s, ∀ p ∈ B.freeMappingCylinder, D (s, p) = p)
    (hD1 : ∀ p, D (1, p) ∈ B.freeMappingCylinder) (g : C(Y, X)) (K : C(I × I, X))
    (hg : ∀ s, ∀ b ∈ B, g b = K (s, 0)) :
    ∃ Φ : C(I × (Y × I), X), (∀ s m, Φ (s, (m, 0)) = g m) ∧
      ∀ s, ∀ b ∈ B, ∀ t, Φ (s, (b, t)) = K (s, t) := by
  classical
  let G : I × (Y × I) → X := fun q => if q.2.1 ∈ B then K (q.1, q.2.2) else g q.2.1
  let P0 : Set (I × (Y × I)) := {q | q.2.2 = 0}
  let P1 : Set (I × (Y × I)) := {q | q.2.1 ∈ B}
  have hP0 : IsClosed P0 := isClosed_eq continuous_snd.snd continuous_const
  have hP1 : IsClosed P1 := hB.preimage continuous_snd.fst
  have hG0 : ContinuousOn G P0 := by
    refine (g.continuous.comp continuous_snd.fst).continuousOn.congr ?_
    rintro ⟨s, m, t⟩ ht
    have ht' : t = 0 := ht
    subst ht'
    by_cases hm : m ∈ B
    · simp [G, hm, hg s m hm]
    · simp [G, hm]
  have hG1 : ContinuousOn G P1 := by
    refine (K.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).continuousOn.congr ?_
    rintro ⟨s, m, t⟩ hm
    have hm' : m ∈ B := hm
    simp [G, hm']
  have hG : ContinuousOn G (P0 ∪ P1) := hG0.union_of_isClosed hG1 hP0 hP1
  let R : C(I × (Y × I), I × (Y × I)) :=
    ⟨fun q => (q.1, D (1, q.2)), by fun_prop⟩
  have hR : ∀ q, R q ∈ P0 ∪ P1 := by
    intro q
    rcases hD1 q.2 with ⟨-, h0⟩ | ⟨hb, -⟩
    · exact Or.inl h0
    · exact Or.inr hb
  have hcont : Continuous fun q => G (R q) := hG.comp_continuous R.continuous hR
  refine ⟨⟨fun q => G (R q), hcont⟩, fun s m => ?_, fun s b hb t => ?_⟩
  · have h0 : D (1, (m, 0)) = (m, 0) := hDA 1 (m, 0) (Or.inl ⟨trivial, rfl⟩)
    show G (s, D (1, (m, 0))) = g m
    rw [h0]
    by_cases hm : m ∈ B
    · simp [G, hm, hg s m hm]
    · simp [G, hm]
  · have h0 : D (1, (b, t)) = (b, t) := hDA 1 (b, t) (Or.inr ⟨hb, trivial⟩)
    show G (s, D (1, (b, t))) = K (s, t)
    rw [h0]
    simp [G, hb]

end XTransport
