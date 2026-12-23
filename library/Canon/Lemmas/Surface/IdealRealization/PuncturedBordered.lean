/-
A glued space of ideal triangles without boundary is a compact surface minus one point for each
vertex of the triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Compactification

/-!
# A glued space of ideal triangles is a punctured surface

Let `side : F → Fin 3 → E` be a labelling of the sides of finitely many ideal triangles in which
every label is carried by exactly two sides.  The compactification of
`Surface.IdealRealization.exists_compactification` adds one point to the glued space for each
cycle of the permutation of the corners; these cycles are the classes of corners glued to each
other, the vertices of the triangles after the gluing.

## Main statements

* `Surface.IdealRealization.ncard_range_label_cornerPerm`: the number of cycles of the
  permutation of the corners is the number of vertices.
* `Surface.IdealRealization.exists_isOpenEmbedding_compl`: the glued space is the complement of
  as many points as there are vertices in a compact Hausdorff smooth oriented surface without
  boundary.
-/

open Function Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F]

/-- The cycles of the permutation of the corners are the classes of corners glued to each other:
there are as many of them as vertices. -/
theorem ncard_range_label_cornerPerm (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) :
    (range (CuspCycle.label (cornerPerm hs hb))).ncard = Nat.card (Quot (CornerGlued side)) := by
  set σ := cornerPerm hs hb with hσ
  have hstep : ∀ c : F × Fin 3, Quot.mk (CornerGlued side) (σ c) = Quot.mk _ c := fun c =>
    Quot.sound ((cornerGlued_iff hs hb (σ c) c).2 rfl)
  have hpow : ∀ (n : ℕ) (c : F × Fin 3),
      Quot.mk (CornerGlued side) ((σ ^ n) c) = Quot.mk _ c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  let g : Quot (CornerGlued side) → range (CuspCycle.label σ) :=
    Quot.lift (fun c => ⟨CuspCycle.label σ c, c, rfl⟩) (by
      intro p q h
      have hq : σ q = p := (cornerGlued_iff hs hb p q).1 h
      refine Subtype.ext ?_
      change CuspCycle.label σ p = CuspCycle.label σ q
      rw [← hq, CuspCycle.label_apply])
  have hg : Bijective g := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      have h1 : CuspCycle.label σ p = CuspCycle.label σ q := congrArg Subtype.val h
      obtain ⟨n, -, hn⟩ := ((CuspCycle.label_eq_iff σ).1 h1).exists_pow_eq'
      change Quot.mk (CornerGlued side) p = Quot.mk _ q
      rw [← hn, hpow]
    · rintro ⟨_, c, rfl⟩
      exact ⟨Quot.mk _ c, rfl⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

variable [Nonempty F] [hs : Fact (SideLeTwo side)]

/-- **A glued space of ideal triangles without boundary is a compact surface minus its
vertices.**  There are a compact Hausdorff smooth oriented surface `K` without boundary, a finite
subset `P` of `K` with as many points as the triangles have vertices after the gluing, and an
open embedding of the glued space into `K` with image the complement of `P`. -/
theorem exists_isOpenEmbedding_compl (hb : ∀ f k, ¬ IsBoundarySide side f k) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : Manifold.Orientation (𝓡∂ 2) K) (P : Set K)
      (j : IdealRealization side → K),
      CompactSpace K ∧ T2Space K ∧ (𝓡∂ 2).boundary K = ∅ ∧ P.Finite ∧ IsOpenEmbedding j ∧
      range j = Pᶜ ∧ P.ncard = Nat.card (Quot (CornerGlued side)) := by
  obtain ⟨K, _, _, _, oK, j, hK, hT, hbd, hj, hinj, -, hfin, hcard⟩ := exists_compactification hb
  refine ⟨K, inferInstance, inferInstance, inferInstance, oK, (range j)ᶜ, j, hK, hT, hbd, hfin,
    .of_continuous_injective_isOpenMap hj.contMDiff.continuous hinj hj.isOpenMap,
    (compl_compl _).symm, ?_⟩
  rw [hcard, ncard_range_label_cornerPerm]

end IdealRealization

end Surface
