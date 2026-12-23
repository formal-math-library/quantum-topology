/-
Bands of curves in a level are annular neighbourhoods.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Commutative
import Canon.Published3.Surface.AnnularNeighbourhood
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Bands of curves in a level

The classification of Seifert fibrations thickens a curve `γ` in a level surface `L` to a band: a
map of the annulus `S¹ × (-1, 1)` which is open into `L` and whose middle is `γ`.  The official
annular neighbourhoods are maps of `S¹ × ℝ`.  The standard homeomorphism of the line with the
interval `(-1, 1)` carries the bands to the annular neighbourhoods of `γ` on the surface `L`.

## Main results

* `Published3.Links.LevelBand.isBandOf_iff`: the two notions agree.
-/

open Set Topology

namespace Published3.Links.LevelBand

/-- The annulus `S¹ × ℝ` as the part `S¹ × (-1, 1)` of itself. -/
noncomputable def squeeze (p : Circle × ℝ) : Circle × ℝ :=
  (p.1, Homeomorph.unitBall p.2)

theorem isOpenEmbedding_squeeze : IsOpenEmbedding squeeze :=
  IsOpenEmbedding.id.prodMap
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

theorem range_squeeze : range squeeze = {p | |p.2| < 1} := by
  ext ⟨z, t⟩
  refine ⟨?_, fun ht => ⟨(z, Homeomorph.unitBall.symm ⟨t, mem_ball_zero_iff.2 ht⟩), by
    simp [squeeze]⟩⟩
  rintro ⟨p, hp⟩
  rw [← hp]
  exact mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2

open Manifold3.SeifertIsotopy in
/-- **Bands of a curve in a level** are the annular neighbourhoods of the curve on the level: a map
of `S¹ × (-1, 1)` is a band of `γ` in `L` exactly when, after the standard homeomorphism of `ℝ` with
`(-1, 1)`, it is an annular neighbourhood on the surface `L` of a closed curve with image `γ`. -/
theorem isBandOf_iff {M : Type} [TopologicalSpace M] {L γ : Set M} {b : Circle × ℝ → M} :
    IsBandOf L γ b ↔ ∃ (c : Circle → L) (e : Circle × ℝ → L), IsAnnularNeighbourhood c e ∧
      (∀ z t, (e (z, t) : M) = b (z, Homeomorph.unitBall t)) ∧ range (fun z => (c z : M)) = γ := by
  constructor
  · intro h
    have hL : ∀ p, b (squeeze p) ∈ L := fun p => by
      obtain ⟨O, -, hO⟩ := h.isOpen_image _ subset_rfl
        (range_squeeze ▸ isOpenEmbedding_squeeze.isOpen_range)
      exact (hO.le ⟨_, range_squeeze.le ⟨p, rfl⟩, rfl⟩).2
    refine ⟨fun z => ⟨b (squeeze (z, 0)), hL _⟩, fun p => ⟨b (squeeze p), hL p⟩,
      ⟨.of_continuous_injective_isOpenMap ?_ ?_ ?_, fun _ => rfl⟩, fun _ _ => rfl, ?_⟩
    · exact (h.continuousOn.comp_continuous isOpenEmbedding_squeeze.continuous fun p =>
        range_squeeze.le ⟨p, rfl⟩).subtype_mk _
    · exact fun p q hpq => isOpenEmbedding_squeeze.injective <|
        h.injOn (range_squeeze.le ⟨p, rfl⟩) (range_squeeze.le ⟨q, rfl⟩) (congrArg Subtype.val hpq)
    · intro U hU
      obtain ⟨O, hO, hOL⟩ := h.isOpen_image (squeeze '' U)
        ((image_subset_range _ _).trans range_squeeze.le) (isOpenEmbedding_squeeze.isOpenMap U hU)
      convert hO.preimage continuous_subtype_val using 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (hOL.le ⟨_, ⟨p, hp, rfl⟩, rfl⟩).1
      · intro hx
        obtain ⟨-, ⟨p, hp, rfl⟩, he⟩ := hOL.ge ⟨hx, x.2⟩
        exact ⟨p, hp, Subtype.ext he⟩
    · simpa [squeeze] using h.range_middle
  · rintro ⟨c, e, ⟨he, hc⟩, heb, rfl⟩
    have hes : ∀ p, (e p : M) = b (squeeze p) := fun p => heb p.1 p.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← range_squeeze]
      rintro - ⟨p, rfl⟩
      refine (isOpenEmbedding_squeeze.continuousAt_iff.1 ?_).continuousWithinAt
      exact ((continuous_subtype_val.comp he.continuous).congr hes).continuousAt
    · rw [← range_squeeze]
      rintro - ⟨p, rfl⟩ - ⟨q, rfl⟩ hpq
      rw [← hes, ← hes] at hpq
      rw [he.injective (Subtype.ext hpq)]
    · intro U hU hUo
      obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1
        (he.isOpenMap _ (hUo.preimage isOpenEmbedding_squeeze.continuous))
      refine ⟨O, hO, ?_⟩
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q, rfl⟩ := range_squeeze.ge (hU hp)
        rw [← hes]
        exact ⟨hOU.ge ⟨q, hp, rfl⟩, (e q).2⟩
      · rintro ⟨hxO, hxL⟩
        obtain ⟨q, hq, hqx⟩ := hOU.le (show (⟨x, hxL⟩ : L) ∈ Subtype.val ⁻¹' O from hxO)
        exact ⟨squeeze q, hq, by rw [← hes, hqx]⟩
    · congr 1
      ext z
      rw [← hc, heb]
      simp

end Published3.Links.LevelBand
