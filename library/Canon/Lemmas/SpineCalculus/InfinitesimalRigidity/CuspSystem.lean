/-
Cusps of a group of isometries of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Coordinates
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Unfolding

/-!
# Cusp systems

A cusp system of a group consists of coordinates for finitely many cusps and heights such that
the horoballs above the heights are moved onto each other only by their translations, each
lattice of translations is cocompact and the rest of the space is compact modulo the group.  The
heights may then be raised: a slab above the old heights is compact modulo the translations.

## Main definitions

* `SpineCalculus.InfinitesimalRigidity.cuspTranslation`: a translation in a coordinate.
* `SpineCalculus.InfinitesimalRigidity.IsCuspSystem`: the system.

## Main results

* `SpineCalculus.InfinitesimalRigidity.IsCuspSystem.exists_isCompact_above`: the heights may be
  raised.
-/

noncomputable section

open Set Metric
open scoped MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The translation by `l` in the coordinate `H`. -/
def cuspTranslation (H : SL(2, ℂ)) (l : ℂ) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  moebius H * translation l * (moebius H)⁻¹

/-- The translation moves the point `H p` to `H` of the translated point. -/
theorem cuspTranslation_apply (H : SL(2, ℂ)) (l : ℂ) (p : UpperHalfSpace) :
    cuspTranslation H l (moebius H p) = moebius H (translation l p) := by
  show moebius H (translation l ((moebius H).symm (moebius H p))) = _
  rw [IsometryEquiv.symm_apply_apply]

/-- Sums of translations are products in a coordinate. -/
theorem cuspTranslation_add (H : SL(2, ℂ)) (l m : ℂ) :
    cuspTranslation H (l + m) = cuspTranslation H l * cuspTranslation H m := by
  have e : translation (l + m) = translation l * translation m :=
    IsometryEquiv.ext fun p => UpperHalfSpace.ext (by simp; ring) (by simp)
  simp only [cuspTranslation, e]
  group

/-- A translation in a coordinate is the transformation of a matrix. -/
theorem cuspTranslation_eq_moebius (H : SL(2, ℂ)) (l : ℂ) :
    cuspTranslation H l = moebius (H * translationMatrix l * H⁻¹) := by
  rw [map_mul, map_mul, map_inv, moebius_translationMatrix]
  rfl

/-- The translation by zero is the identity. -/
theorem cuspTranslation_zero (H : SL(2, ℂ)) : cuspTranslation H 0 = 1 := by
  have h := cuspTranslation_add H 0 0
  rwa [add_zero, right_eq_mul] at h

/-- Coordinates of finitely many cusps, with heights above which the horoballs meet their
translates only under their translations, cocompact translations and compact rest. -/
structure IsCuspSystem {ι : Type*} (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (H : ι → SL(2, ℂ)) (ht : ι → ℝ) : Prop where
  /-- The heights are positive. -/
  pos : ∀ i, 0 < ht i
  /-- The horoballs are precisely invariant. -/
  eq_of_mem : ∀ i j, ∀ g ∈ Γ, ∀ p : UpperHalfSpace, ht i < p.t →
    ht j < ((moebius (H j))⁻¹ (g (moebius (H i) p))).t →
      i = j ∧ ∃ l, g = cuspTranslation (H i) l
  /-- The translations are cocompact. -/
  cocompact : ∀ i, ∃ D : Set ℂ, IsCompact D ∧
    ∀ z, ∃ l, cuspTranslation (H i) l ∈ Γ ∧ z + l ∈ D
  /-- The rest is compact. -/
  exists_isCompact : ∃ K, IsCompact K ∧
    ∀ p, ∃ g ∈ Γ, g p ∈ K ∨ ∃ i, ht i < ((moebius (H i))⁻¹ (g p)).t

/-- A closed slab over a compact set is compact. -/
theorem isCompact_slab {D : Set ℂ} (hD : IsCompact D) {a b : ℝ} (ha : 0 < a) :
    IsCompact {p : UpperHalfSpace | p.z ∈ D ∧ a ≤ p.t ∧ p.t ≤ b} := by
  have h : IsCompact (coords ⁻¹' (D ×ˢ Icc a b)) := by
    refine isOpenEmbedding_coords.isInducing.isCompact_preimage' (hD.prod isCompact_Icc) ?_
    rw [range_coords]
    exact fun y hy => ha.trans_le hy.2.1
  exact h

/-- **Heights may be raised**: above any greater heights the rest is still compact. -/
theorem IsCuspSystem.exists_isCompact_above {ι : Type*} [Finite ι]
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {H : ι → SL(2, ℂ)} {ht : ι → ℝ}
    (h : IsCuspSystem Γ H ht) (T : ι → ℝ) :
    ∃ K, IsCompact K ∧ ∀ p, ∃ g ∈ Γ, g p ∈ K ∨
      ∃ i, T i < ((moebius (H i))⁻¹ (g p)).t := by
  obtain ⟨K, hK, hcov⟩ := h.exists_isCompact
  choose D hD hmove using h.cocompact
  refine ⟨K ∪ ⋃ i, moebius (H i) '' {p | p.z ∈ D i ∧ ht i ≤ p.t ∧ p.t ≤ T i},
    hK.union (isCompact_iUnion fun i =>
      (isCompact_slab (hD i) (h.pos i)).image (moebius (H i)).continuous), fun p => ?_⟩
  obtain ⟨g, hg, hgK | ⟨i, hi⟩⟩ := hcov p
  · exact ⟨g, hg, Or.inl (Or.inl hgK)⟩
  · rcases lt_or_ge (T i) ((moebius (H i))⁻¹ (g p)).t with hlt | hge
    · exact ⟨g, hg, Or.inr ⟨i, hlt⟩⟩
    · set q := (moebius (H i))⁻¹ (g p) with hq
      obtain ⟨l, hl, hlD⟩ := hmove i q.z
      refine ⟨cuspTranslation (H i) l * g, Γ.mul_mem hl hg,
        Or.inl (Or.inr (mem_iUnion.2 ⟨i, translation l q, ⟨?_, ?_, ?_⟩, rfl⟩))⟩
      · rwa [translation_apply_z]
      · rw [translation_apply_t]
        exact hi.le
      · rw [translation_apply_t]
        exact hge

/-- A ball that meets a raised horoball lies in the horoball. -/
theorem lt_t_of_dist_le {a : ℝ} (ha : 0 < a) {p q : UpperHalfSpace} {r : ℝ}
    (hd : dist p q ≤ r) (hq : a * Real.exp r < q.t) : a < p.t := by
  have h1 := (abs_le.1 (abs_log_t_sub_log_t_le p q)).1
  have h2 : Real.log a + r < Real.log q.t := by
    rw [← Real.log_exp r, ← Real.log_mul ha.ne' (Real.exp_pos _).ne']
    exact Real.log_lt_log (by positivity) hq
  exact (Real.log_lt_log_iff ha p.t_pos).1 (by linarith)

end SpineCalculus.InfinitesimalRigidity

end
