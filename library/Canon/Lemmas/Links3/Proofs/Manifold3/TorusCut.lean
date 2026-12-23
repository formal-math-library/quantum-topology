import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CompressingDisc
import Canon.Published3.Manifold3.SeparatingSurface

/-!
# The sides of a bicollared torus

The proof of the cyclic surgery theorem for toroidal fillings names the two closed sides of a torus
with a bicollar.  They are the sides of a separating surface that is a torus: the official
definition asks for some bicollar, in the proof the bicollar is fixed.

## Main results

* `Published3.Links.TorusCut.separatesInto_iff`: a torus separates the space into two sides exactly
  if one of its bicollars cuts the space into these sides.
* `Published3.Links.TorusCut.isTorusCut_iff`: the condition for a fixed bicollar.
-/

open Set Topology Manifold3.CyclicSurgery

namespace Published3.Links.TorusCut

variable {W : Type*} [TopologicalSpace W]

/-- The subset `S`, parametrised by the torus, separates the space into the sides `A` and `B`
exactly if it has a bicollar that extends the parametrisation and cuts the space into `A` and
`B`. -/
theorem separatesInto_iff {S A B : Set W} (φ : Circle × Circle ≃ₜ S) :
    SeparatesInto S A B ↔ ∃ e, IsTorusCut e A B ∧ ∀ x, e (x, 0) = φ x := by
  constructor
  · rintro ⟨hA, hB, hu, hi, c, hc, h0, hl, hr⟩
    have hS : ∀ p : S × ℝ, c p ∈ A → c p ∈ B → p.2 = 0 := fun p h1 h2 => by
      have h3 : c p ∈ S := hi ▸ ⟨h1, h2⟩
      exact congrArg Prod.snd (hc.injective (h0 ⟨c p, h3⟩).symm : p = (⟨c p, h3⟩, 0))
    refine ⟨fun p => c (φ p.1, p.2), ⟨hc.comp (φ.isOpenEmbedding.prodMap IsOpenEmbedding.id), hA,
      hB, hu, ?_, fun p => ⟨fun h => ?_, hl (φ p.1, p.2)⟩,
      fun p => ⟨fun h => ?_, hr (φ p.1, p.2)⟩⟩, fun x => h0 _⟩
    · rw [hi]
      ext y
      constructor
      · exact fun hy => ⟨φ.symm ⟨y, hy⟩, by simp [h0]⟩
      · rintro ⟨x, rfl⟩
        simp [h0]
    · by_contra h1
      exact h1 (hS _ h (hr _ (not_le.1 h1).le)).le
    · by_contra h1
      exact h1 (hS _ (hl _ (not_le.1 h1).le) h).ge
  · rintro ⟨e, he, h0⟩
    refine ⟨he.isClosed_left, he.isClosed_right, he.union_eq, ?_, fun p => e (φ.symm p.1, p.2),
      he.isOpenEmbedding.comp (φ.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id), fun x => ?_,
      fun p hp => (he.mem_left_iff _).2 hp, fun p hp => (he.mem_right_iff _).2 hp⟩
    · rw [he.inter_eq]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        simp [h0]
      · exact fun hy => ⟨φ.symm ⟨y, hy⟩, by simp [h0]⟩
    · simp [h0]

/-- A bicollared torus cuts the space into the sides `A` and `B` exactly if it separates the space
into these sides and the bicollar passes from `A` to `B`. -/
theorem isTorusCut_iff {e : (Circle × Circle) × ℝ → W} {A B : Set W} :
    IsTorusCut e A B ↔ SeparatesInto (range fun x => e (x, 0)) A B ∧ IsOpenEmbedding e ∧
      (∀ p, p.2 ≤ 0 → e p ∈ A) ∧ ∀ p, 0 ≤ p.2 → e p ∈ B := by
  constructor
  · intro he
    exact ⟨(separatesInto_iff (he.isOpenEmbedding.isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph).2 ⟨e, he, fun x => rfl⟩,
      he.isOpenEmbedding, fun p => (he.mem_left_iff p).2, fun p => (he.mem_right_iff p).2⟩
  · rintro ⟨⟨hA, hB, hu, hi, -⟩, he, hl, hr⟩
    have hS : ∀ p, e p ∈ A → e p ∈ B → p.2 = 0 := fun p h1 h2 => by
      obtain ⟨x, hx⟩ : e p ∈ range fun x => e (x, 0) := hi ▸ ⟨h1, h2⟩
      exact congrArg Prod.snd (he.injective hx).symm
    refine ⟨he, hA, hB, hu, hi, fun p => ⟨fun h => ?_, hl p⟩, fun p => ⟨fun h => ?_, hr p⟩⟩
    · by_contra h1
      exact h1 (hS _ h (hr _ (not_le.1 h1).le)).le
    · by_contra h1
      exact h1 (hS _ (hl _ (not_le.1 h1).le) h).ge

end Published3.Links.TorusCut
