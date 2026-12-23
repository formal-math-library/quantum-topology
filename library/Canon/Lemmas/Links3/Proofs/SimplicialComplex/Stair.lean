import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum
import Canon.Published3.Topology.PrismTriangulation
import Canon.SimplicialComplex.SingularManifold

/-!
# Stairs and the staircase triangulation of a prism

Let `A` be a set of marked vertices of a simplicial complex, at most one in each simplex.  The proof
about truncations of such a complex cuts the band between two levels of a marked vertex `a` into
*stairs*: the band is a prism over the link of `a`, whose bottom end over a vertex `v` is written
`(none, v)` and whose top end is written `(some a, v)`.  The stairs are the simplices of the
official staircase triangulation.

## Main result

* `Published3.Links.Stair.isStair_iff`
-/

namespace Published3.Links.Stair

open LowDimensionalTopology.Tower

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)}

/-- The vertex of a prism below the marked vertex `a`, as it is written in the stairs. -/
def corner (a : Fin n) (p : Fin n × Fin 2) : Option (Fin n) × Fin n :=
  (if p.2 = 0 then none else some a, p.1)

/-- **Stairs are simplices of the staircase triangulation.**  If a simplex of `K` has at most one
marked vertex, then the stairs are the simplices of the staircase triangulation of the prism over
`K` that have no marked vertices below them and that, if they reach the top, lie over the link of a
marked vertex `a`, to which the top belongs. -/
theorem isStair_iff (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1)
    {σ : Finset (Option (Fin n) × Fin n)} (hσ : σ.Nonempty) :
    IsStair K A σ ↔ ∃ a, ∃ s ∈ (prismComplex K).faces, s.image (corner a) = σ ∧
      Disjoint (s.image Prod.fst) A ∧ ((∃ v, (v, 1) ∈ s) →
        a ∈ A ∧ s.image Prod.fst ∈ (K.toPreAbstractSimplicialComplex.link {a}).faces) := by
  constructor
  · intro h
    obtain ⟨F, hF, hp⟩ := h.face
    -- the marked vertex of the top ends
    obtain ⟨a, ha⟩ : ∃ a, ∀ p ∈ σ, ∀ b ∈ p.1, b = a := by
      by_cases hex : ∃ p ∈ σ, ∃ b, b ∈ p.1
      · obtain ⟨p, hpσ, a, ha⟩ := hex
        exact ⟨a, fun q hq b hb => Finset.card_le_one.1 (hA F hF) b
          (Finset.mem_inter.2 ⟨(hp q hq).2 b hb, h.mem q hq b hb⟩) a
          (Finset.mem_inter.2 ⟨(hp p hpσ).2 a ha, h.mem p hpσ a ha⟩)⟩
      · obtain ⟨p, -⟩ := hσ
        exact ⟨p.2, fun q hq b hb => (hex ⟨q, hq, b, hb⟩).elim⟩
    let f : Option (Fin n) × Fin n → Fin n × Fin 2 := fun p => (p.2, if p.1 = none then 0 else 1)
    have hfst : (σ.image f).image Prod.fst ⊆ F := by
      simp only [Finset.subset_iff, Finset.mem_image]
      rintro _ ⟨_, ⟨p, hpσ, rfl⟩, rfl⟩
      exact (hp p hpσ).1
    have hbot (v : Fin n) (hv : (v, 0) ∈ σ.image f) : (none, v) ∈ σ := by
      obtain ⟨⟨_ | b, u⟩, hpσ, e⟩ := Finset.mem_image.1 hv <;> simp_all [f]
    have htop (v : Fin n) (hv : (v, 1) ∈ σ.image f) : (some a, v) ∈ σ := by
      obtain ⟨⟨_ | b, u⟩, hpσ, e⟩ := Finset.mem_image.1 hv
      · simp [f] at e
      · obtain rfl : b = a := ha _ hpσ b rfl
        simp_all [f]
    refine ⟨a, σ.image f, ⟨(K.isRelLowerSet_faces hF).2 hfst ((hσ.image f).image _),
      fun v w hv hw => h.mono _ (hbot v hv) _ (htop w hw) rfl (by simp)⟩, ?_, ?_, ?_⟩
    · rw [Finset.image_image]
      refine (Finset.image_congr fun p hpσ => ?_).trans Finset.image_id
      rcases p with ⟨_ | b, v⟩
      · simp [corner, f]
      · obtain rfl : b = a := ha _ hpσ b rfl
        simp [corner, f]
    · simp only [Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨_, ⟨p, hpσ, rfl⟩, rfl⟩
      exact h.notMem p hpσ
    · rintro ⟨v, hv⟩
      have haA : a ∈ A := h.mem _ (htop v hv) a rfl
      refine ⟨haA, (hσ.image f).image _, ?_, (K.isRelLowerSet_faces hF).2 (Finset.union_subset hfst
        (Finset.singleton_subset_iff.2 ((hp _ (htop v hv)).2 a rfl))) (by simp)⟩
      simp only [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨_, ⟨p, hpσ, rfl⟩, e⟩
      exact h.notMem p hpσ ((show a = p.2 from e.symm) ▸ haA)
  · rintro ⟨a, s, hs, rfl, hd, htop⟩
    have hfst (p : Fin n × Fin 2) (hp : p ∈ s) : p.1 ∈ s.image Prod.fst :=
      Finset.mem_image_of_mem _ hp
    have h1 (p : Fin n × Fin 2) (hp : p ∈ s) (b : Fin n) (hb : b ∈ (corner a p).1) :
        b = a ∧ ∃ v, (v, 1) ∈ s := by
      rcases p with ⟨v, i⟩
      fin_cases i
      · simp [corner] at hb
      · exact ⟨by simpa [corner, eq_comm] using hb, v, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun p hp => Finset.disjoint_left.1 hd (hfst p hp)
    · simp only [Finset.forall_mem_image]
      intro p hp b hb
      obtain ⟨rfl, hv⟩ := h1 p hp b hb
      exact (htop hv).1
    · simp only [Finset.forall_mem_image]
      rintro ⟨v, i⟩ hp ⟨w, j⟩ hq hi hj
      fin_cases i <;> fin_cases j <;> simp [corner] at hi hj
      exact hs.2 v w hp hq
    · by_cases hex : ∃ v, (v, 1) ∈ s
      · refine ⟨_, (htop hex).2.2.2, ?_⟩
        simp only [Finset.forall_mem_image]
        refine fun p hp => ⟨Finset.mem_union_left _ (hfst p hp), fun b hb => ?_⟩
        obtain ⟨rfl, -⟩ := h1 p hp b hb
        simp
      · refine ⟨_, hs.1, ?_⟩
        simp only [Finset.forall_mem_image]
        exact fun p hp => ⟨hfst p hp, fun b hb => (hex (h1 p hp b hb).2).elim⟩

end Published3.Links.Stair
