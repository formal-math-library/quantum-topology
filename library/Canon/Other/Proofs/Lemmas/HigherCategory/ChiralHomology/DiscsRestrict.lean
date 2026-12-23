import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension

/-!
# Restricting framed embeddings to an open subset

A family of framed embeddings of discs whose values lie in an open subset is a family of framed
embeddings into that subset. Restricting a framed manifold to all of itself changes nothing, so
the discs over it are those over the manifold.

## Main definitions

* `Canon.FramedEmbeddingFamily.intoOpen`
* `Canon.discsOverTopIso`

## Main results

* `Canon.FramedSubmanifold.restrictOpen_top_eq`
* `Canon.discsOverTopIso_hom_discsOverForget`
-/

open CategoryTheory TopologicalSpace

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

namespace FramedEmbeddingFamily

/-- A family of framed embeddings with values in an open subset, as a family into that subset. -/
noncomputable def intoOpen {k l : ℕ} (j : FramedEmbeddingFamily M k l) {U : Opens M.carrier}
    (h : ∀ i x s, j.toFun i x s ∈ U) : FramedEmbeddingFamily (M.restrictOpen U) k l where
  toFun i x s := ⟨(j.toFun i x s).1, j.toFun i x s, h i x s, rfl⟩
  homotopy := j.homotopy
  smooth := j.smooth
  injective s _ _ hpq := j.injective s (Subtype.ext (congrArg Subtype.val hpq :))
  det_ne_zero := j.det_ne_zero
  homotopy_zero := j.homotopy_zero
  homotopy_one := j.homotopy_one

end FramedEmbeddingFamily

namespace FramedSubmanifold

/-- Framed submanifolds with the same points and the same framing are equal. -/
private theorem eq_of_carrier_eq (N : FramedSubmanifold n E) (h : N.carrier = M.carrier)
    (hv : ∀ p : N.carrier, N.vec p = M.vec ⟨p, h ▸ p.2⟩) : N = M := by
  obtain ⟨c, _, v, _, _, _⟩ := N
  obtain ⟨c', _, v', _, _, _⟩ := M
  change c = c' at h
  subst h
  obtain rfl : v = v' := funext hv
  rfl

/-- Restricting a framed manifold to all of itself changes nothing. -/
theorem restrictOpen_top_eq (M : FramedSubmanifold n E) : M.restrictOpen ⊤ = M :=
  eq_of_carrier_eq _ ((Set.image_univ).trans Subtype.range_coe) fun _ ↦ rfl

end FramedSubmanifold

/-- The discs over all of a framed manifold are the discs over it. -/
noncomputable def discsOverTopIso (M : FramedSubmanifold n E) :
    discsOver (M.restrictOpen ⊤) ≅ discsOver M :=
  eqToIso (congrArg discsOver M.restrictOpen_top_eq)

/-- The identification of the discs over all of a framed manifold is over little discs. -/
theorem discsOverTopIso_hom_discsOverForget (M : FramedSubmanifold n E) :
    (discsOverTopIso M).hom ≫ discsOverForget M = discsOverForget (M.restrictOpen ⊤) := by
  have key : ∀ (N : FramedSubmanifold n E) (h : N = M),
      eqToHom (congrArg discsOver h) ≫ discsOverForget M = discsOverForget N := by
    rintro _ rfl
    exact Category.id_comp _
  exact key _ M.restrictOpen_top_eq

end Canon
