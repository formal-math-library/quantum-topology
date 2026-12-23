/-
The separating one-node degenerations of pointed curves of a given type.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData

/-!
# Splits

A split of the type `(g, n)` distributes the genus and the labels over the two sides of a
separating node, both sides stable with the node counted.  The two sides are ordered, so each
boundary divisor with a separating node occurs twice.

## Main definitions

* `Split g n`: the splits.
* `Split.relabelling`: the permutation putting the labels of the first side first.
* `Split.glue`: the gluing map of a split.
-/

universe u

noncomputable section

namespace StableMappingClass.Recon

/-- An ordered separating degeneration of a curve of genus `g` with `n` marked points. -/
@[ext] structure Split (g n : ℕ) where
  /-- The genus of the first side. -/
  genusFst : ℕ
  /-- The genus of the second side. -/
  genusSnd : ℕ
  /-- The labels on the first side. -/
  legs : Finset (Fin n)
  genus_eq : genusFst + genusSnd = g
  stable_fst : 2 < 2 * genusFst + (legs.card + 1)
  stable_snd : 2 < 2 * genusSnd + (legsᶜ.card + 1)

namespace Split

variable {g n : ℕ}

/-- There are finitely many splits. -/
instance finite : Finite (Split g n) := by
  refine Finite.of_injective
    (fun s => ((⟨s.genusFst, by have := s.genus_eq; omega⟩ : Fin (g + 1)), s.legs)) ?_
  intro s t h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  have := s.genus_eq
  have := t.genus_eq
  exact Split.ext h.1 (by omega) h.2

instance fintype : Fintype (Split g n) :=
  Fintype.ofFinite _

variable (s : Split g n)

/-- The labels of the first side come first. -/
theorem card_add_card_compl : s.legs.card + s.legsᶜ.card = n := by
  rw [Finset.card_add_card_compl, Fintype.card_fin]

/-- The label of a point of either side, the node left out. -/
def label : Fin s.legs.card ⊕ Fin s.legsᶜ.card → Fin n :=
  Sum.elim (s.legs.orderEmbOfFin rfl) (s.legsᶜ.orderEmbOfFin rfl)

/-- Every label is on exactly one side. -/
theorem bijective_label : Function.Bijective s.label := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun j => ?_, ?_⟩
  · by_cases h : j ∈ s.legs
    · have : j ∈ Set.range (s.legs.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨i, rfl⟩ := this
      exact ⟨Sum.inl i, rfl⟩
    · have : j ∈ Set.range (s.legsᶜ.orderEmbOfFin rfl) := by
        simpa [Finset.range_orderEmbOfFin] using h
      obtain ⟨i, rfl⟩ := this
      exact ⟨Sum.inr i, rfl⟩
  · simp [s.card_add_card_compl]

/-- The permutation of the labels putting those of the first side first, each side in its
order. -/
def relabelling : Equiv.Perm (Fin n) :=
  ((finSumFinEquiv.trans (finCongr s.card_add_card_compl)).symm).trans
    (Equiv.ofBijective s.label s.bijective_label)

/-- The split with its two sides exchanged. -/
def swap : Split g n where
  genusFst := s.genusSnd
  genusSnd := s.genusFst
  legs := s.legsᶜ
  genus_eq := by rw [add_comm, s.genus_eq]
  stable_fst := s.stable_snd
  stable_snd := by
    rw [compl_compl]
    exact s.stable_fst

/-- Exchanging the sides twice gives the split back. -/
theorem swap_swap : s.swap.swap = s :=
  Split.ext rfl rfl (compl_compl _)

variable (M : ModularGluingData.{u})

/-- The gluing map of a split: glue at the last points, then give every point its label. -/
def glue : C(M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1),
    M.space g n) :=
  (M.relabel s.relabelling).hom.comp (M.glueSep s.genus_eq s.card_add_card_compl).hom

end Split

end StableMappingClass.Recon
