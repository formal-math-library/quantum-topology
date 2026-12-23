/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndMatching
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.Reparam

/-!
# Isotopy of stated tangles is an equivalence relation

An isotopy of stated tangles (`Skein.StatedTangle.IsotopicB`) is a smooth family of
parametrisations of tangles.  Two isotopies, the second beginning at the tangle at which the
first ends, need not fit together: the middle tangle comes with two parametrisations, which have
the same bands and the same labelled ends, and nothing else in common.  This file reads the
second isotopy in the parameters of the end of the first one and concatenates the two.

## Main definitions

* `Skein.IsAnnulusReparam Φ`, `Skein.IsRectReparam Ψ`: a change of parameters of an annulus
  (a smooth map of the plane inducing a diffeomorphism of the strip `ℝ × [-1, 1]` modulo the
  integer translations), and of a rectangle (a diffeomorphism of `[0, 1] × [-1, 1]` which maps
  ends to ends, upwards).
* `Skein.IsTangleIsotopy I X c a`: the maps `c u`, `a u` form a smooth family of
  parametrisations of boundary tangles for `0 ≤ u ≤ 1`.
* `Skein.KRel.clampedBand l c`: the closed bands `c i` of relative width `1 - 3 l / 4`, read off
  the strip by a clamp of the transversal variable (`Skein.KRel.clampWidth`).

## Main results

* `Skein.IsTangleParam.comp_reparam`: a parametrisation of a tangle read in new parameters is a
  parametrisation of the same tangle.
* `Skein.IsTangleParam.exists_reparam`: two parametrisations of one tangle in a Hausdorff
  thickened surface differ by a renumbering of the bands and changes of parameters.
* `Skein.IsTangleIsotopy.comp_reparam`, `Skein.IsTangleIsotopy.trans`: an isotopy in new
  parameters, and the concatenation of two isotopies.
* `Skein.StatedTangle.IsotopicB.refl`, `Skein.StatedTangle.IsotopicB.symm`,
  `Skein.StatedTangle.IsotopicB.trans`, `Skein.KRel.isotopicB_equivalence`: isotopy of stated
  tangles of a Hausdorff surface is reflexive, symmetric and transitive.

The values of a closed band off the strip `ℝ × [-1, 1]` are not determined by the tangle, and
two families of closed bands can only be concatenated when they agree there.  For this reason
the closed bands are thinned to a quarter of their width while the first isotopy runs, and
widened again during the second: the thin bands are read by a clamp of the transversal variable
(`Skein.KRel.bandClamp`), so that they depend on the values on the strip only.

Without the Hausdorff property the statement is false: two bands in contact along a line where
the surface branches can be joined crosswise to two other bands with the same points.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-! ### Changes of parameters of the bands -/

/-- The map `Φ` of the plane is a *change of parameters of the annulus* `(ℝ / ℤ) × [-1, 1]`: it
is smooth, commutes with the translation of the first variable by `1` up to an integer
translation, maps the strip `ℝ × [-1, 1]` into itself with injective derivative at its points,
and induces a bijection of the strip modulo the integer translations of the first variable. -/
structure IsAnnulusReparam (Φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ Φ
  /-- The translation by `1` of the first variable becomes an integer translation. -/
  map_add_one : ∃ k : ℤ, ∀ s t : ℝ, Φ (s + 1, t) = Φ (s, t) + ((k : ℝ), 0)
  /-- The strip is mapped into itself. -/
  abs_snd_le : ∀ s t : ℝ, |t| ≤ 1 → |(Φ (s, t)).2| ≤ 1
  /-- The derivative is injective at the points of the strip. -/
  injective_fderiv : ∀ s t : ℝ, |t| ≤ 1 → Injective (fderiv ℝ Φ (s, t))
  /-- The map is injective on the strip modulo the integer translations. -/
  eq_of_eq : ∀ s t s' t' : ℝ, |t| ≤ 1 → |t'| ≤ 1 → ∀ k : ℤ,
    Φ (s', t') = Φ (s, t) + ((k : ℝ), 0) →
    t = t' ∧ ∃ k' : ℤ, s' = s + k'
  /-- The map is surjective onto the strip modulo the integer translations. -/
  exists_eq : ∀ s' t' : ℝ, |t'| ≤ 1 → ∃ s t : ℝ, |t| ≤ 1 ∧ ∃ k : ℤ, Φ (s, t) = (s' + (k : ℝ), t')

/-- The map `Ψ` of the plane is a *change of parameters of the rectangle* `[0, 1] × [-1, 1]`: it
is smooth on the rectangle with injective derivative there, maps the rectangle bijectively onto
itself, maps each of the two ends `t = 0`, `t = 1` into one of them, and the other points to
points off the ends, and its second coordinate increases along the ends. -/
structure IsRectReparam (Ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ Ψ bandRect
  /-- The rectangle is mapped into itself. -/
  mapsTo : MapsTo Ψ bandRect bandRect
  /-- The map is injective on the rectangle. -/
  injOn : InjOn Ψ bandRect
  /-- The map is onto the rectangle. -/
  surjOn : SurjOn Ψ bandRect bandRect
  /-- The derivative within the rectangle is injective. -/
  injective_fderivWithin : ∀ p ∈ bandRect, Injective (fderivWithin ℝ Ψ bandRect p)
  /-- Exactly the points of the ends are mapped to points of the ends. -/
  end_iff : ∀ p ∈ bandRect, ((Ψ p).1 = 0 ∨ (Ψ p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1)
  /-- An end is mapped into one end. -/
  end_fst : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (Ψ (t, s)).1 = (Ψ (t, 0)).1
  /-- The second coordinate increases along the ends. -/
  strictMonoOn : ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (Ψ (t, s)).2) (Icc (-1) 1)

section Bands

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' m m' : ℕ}

/-- A family of bands read in new parameters, the bands being renumbered, is a family of
bands. -/
theorem IsBandFamily.comp_annulusReparam {b : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily J b)
    {π : Fin n → Fin n'} (hπ : Injective π) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ}
    (hΦ : ∀ i, IsAnnulusReparam (Φ i)) : IsBandFamily J fun i => b (π i) ∘ Φ i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun i => (h1 (π i)).comp (hΦ i).contDiff.contMDiff, fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => h5 (π i) _ _ ((hΦ i).abs_snd_le s t ht)⟩
  · obtain ⟨k, hk⟩ := (hΦ i).map_add_one
    show b (π i) (Φ i (s + 1, t)) = b (π i) (Φ i (s, t))
    have h6 : Φ i (s, t) + ((k : ℝ), 0) = ((Φ i (s, t)).1 + k, (Φ i (s, t)).2) := by
      ext <;> simp
    rw [hk s t, h6]
    exact apply_add_int_of_periodic (h2 (π i)) k (Φ i (s, t)).1 (Φ i (s, t)).2
  · have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (b (π i)) (Φ i (s, t)) :=
      (h1 (π i)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Φ i) (s, t) :=
      (hΦ i).contDiff.contMDiff.mdifferentiableAt (by simp)
    rw [mfderiv_comp (s, t) hd1 hd2, mfderiv_eq_fderiv]
    exact (h3 (π i) _ _ ((hΦ i).abs_snd_le s t ht)).comp ((hΦ i).injective_fderiv s t ht)
  · obtain ⟨hij, htt, k, hk⟩ := h4 (π i) (π j) _ _ _ _ ((hΦ i).abs_snd_le s t ht)
      ((hΦ j).abs_snd_le s' t' ht') heq
    obtain rfl := hπ hij
    obtain ⟨h6, h7⟩ := (hΦ i).eq_of_eq s t s' t' ht ht' k
      (Prod.ext (by simpa using hk) (by simpa using htt.symm))
    exact ⟨rfl, h6, h7⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Bands of period `1` read in new parameters, the bands being renumbered, sweep out the same
set. -/
theorem bandSet_comp_annulusReparam {b : Fin n' → ℝ × ℝ → M}
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {π : Fin n → Fin n'} (hπ : Surjective π)
    {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i)) :
    bandSet (fun i => b (π i) ∘ Φ i) = bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨π i, (Φ i (s, t)).1, (Φ i (s, t)).2, (hΦ i).abs_snd_le s t ht, rfl⟩
  · rintro ⟨i', s', t', ht', rfl⟩
    obtain ⟨i, rfl⟩ := hπ i'
    obtain ⟨s, t, ht, k, hk⟩ := (hΦ i).exists_eq s' t' ht'
    refine ⟨i, s, t, ht, ?_⟩
    show b (π i) (Φ i (s, t)) = b (π i) (s', t')
    rw [hk]
    exact apply_add_int_of_periodic (hper (π i)) k s' t'

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Rectangles read in new parameters, the rectangles being renumbered, sweep out the same
set. -/
theorem arcBandSet_comp_rectReparam (d : Fin m' → ℝ × ℝ → M) {ρ : Fin m → Fin m'}
    (hρ : Surjective ρ) {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectReparam (Ψ j)) :
    arcBandSet (fun j => d (ρ j) ∘ Ψ j) = arcBandSet d := by
  ext x
  simp only [arcBandSet, mem_iUnion, mem_image, comp_apply]
  constructor
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨ρ j, Ψ j p, (hΨ j).mapsTo hp, rfl⟩
  · rintro ⟨j', q, hq, rfl⟩
    obtain ⟨j, rfl⟩ := hρ j'
    obtain ⟨p, hp, rfl⟩ := (hΨ j).surjOn hq
    exact ⟨j, p, hp, rfl⟩

/-- A system of bands read in new parameters, the bands being renumbered, is a system of
bands. -/
theorem IsBandSystem.comp_reparam {b : Fin n' → ℝ × ℝ → M} {d : Fin m' → ℝ × ℝ → M}
    (h : IsBandSystem J b d) {π : Fin n → Fin n'} (hπ : Bijective π) {ρ : Fin m → Fin m'}
    (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i))
    {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectReparam (Ψ j)) :
    IsBandSystem J (fun i => b (π i) ∘ Φ i) (fun j => d (ρ j) ∘ Ψ j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.comp_annulusReparam hπ.1 hΦ, fun j => ?_, fun j p hp => ?_,
    fun j j' p hp p' hp' heq => ?_, fun j p hp => ?_, ?_⟩
  · exact (h2 (ρ j)).comp (contMDiffOn_iff_contDiffOn.2 (hΨ j).contDiffOn) (hΨ j).mapsTo
  · have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (d (ρ j)) bandRect (Ψ j p) :=
      ((h2 (ρ j)).mdifferentiableOn (by simp)) _ ((hΨ j).mapsTo hp)
    have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Ψ j) bandRect p :=
      ((contMDiffOn_iff_contDiffOn.2 (hΨ j).contDiffOn).mdifferentiableOn (by simp)) p hp
    have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    rw [mfderivWithin_comp p hd1 hd2 (hΨ j).mapsTo hu, mfderivWithin_eq_fderivWithin]
    exact (h3 (ρ j) _ ((hΨ j).mapsTo hp)).comp ((hΨ j).injective_fderivWithin p hp)
  · obtain ⟨hjj, hpp⟩ := h4 (ρ j) (ρ j') _ ((hΨ j).mapsTo hp) _ ((hΨ j').mapsTo hp') heq
    obtain rfl := hρ.1 hjj
    exact ⟨rfl, (hΨ j).injOn hp hp' hpp⟩
  · exact (h5 (ρ j) _ ((hΨ j).mapsTo hp)).trans ((hΨ j).end_iff p hp)
  · rw [bandSet_comp_annulusReparam h1.2.1 hπ.2 hΦ, arcBandSet_comp_rectReparam d hρ.2 hΨ]
    exact h6

end Bands

/-! ### Tangles in new parameters -/

/-- The end of the rectangle into which a change of parameters `Ψ` of the rectangle maps the
end `ε`: the end `t = 1` if the middle of the end `ε` is mapped to a point with first coordinate
`1`, and the end `t = 0` otherwise. -/
def endImage (Ψ : ℝ × ℝ → ℝ × ℝ) (ε : Bool) : Bool :=
  open Classical in decide ((Ψ (endParam ε, 0)).1 = 1)

/-- A change of parameters of the rectangle maps the end `ε` into the end `endImage Ψ ε`. -/
theorem IsRectReparam.apply_end {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectReparam Ψ) (ε : Bool) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    Ψ (endParam ε, s) = (endParam (endImage Ψ ε), (Ψ (endParam ε, s)).2) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have h1 : (Ψ (endParam ε, 0)).1 = 0 ∨ (Ψ (endParam ε, 0)).1 = 1 :=
    (hΨ.end_iff _ (endParam_mem_bandRect ε h0)).2 (endParam_mem ε)
  refine Prod.ext ?_ rfl
  show (Ψ (endParam ε, s)).1 = endParam (endImage Ψ ε)
  rw [hΨ.end_fst _ (endParam_mem ε) s hs]
  rcases h1 with h | h
  · have h2 : endImage Ψ ε = false := by simp [endImage, h]
    rw [h2, h]
    rfl
  · have h2 : endImage Ψ ε = true := by simp [endImage, h]
    rw [h2, h]
    rfl

section Tangles

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n n' m m' : ℕ}

/-- **A tangle in new parameters.**  A parametrisation of a boundary tangle read in new
parameters, the bands being renumbered, is a parametrisation of a boundary tangle. -/
theorem IsTangleParam.comp_reparam {c : Fin n' → ℝ × ℝ → S × ℝ} {a : Fin m' → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X c a) {π : Fin n → Fin n'} (hπ : Bijective π) {ρ : Fin m → Fin m'}
    (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ} (hΦ : ∀ i, IsAnnulusReparam (Φ i))
    {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectReparam (Ψ j)) :
    IsTangleParam I X (fun i => c (π i) ∘ Φ i) (fun j => a (ρ j) ∘ Ψ j) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hset : bandSystemSet (fun i => c (π i) ∘ Φ i) (fun j => a (ρ j) ∘ Ψ j) =
      bandSystemSet c a := by
    rw [bandSystemSet, bandSystemSet, bandSet_comp_annulusReparam h1.1.2.1 hπ.2 hΦ,
      arcBandSet_comp_rectReparam a hρ.2 hΨ]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hrect : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  -- an end is mapped into an end
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (Ψ j (t, 0)).1 ∈ ({0, 1} : Set ℝ) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, Ψ j (t, s) = ((Ψ j (t, 0)).1, (Ψ j (t, s)).2) ∧
        (Ψ j (t, s)).2 ∈ Icc (-1 : ℝ) 1 := fun j t ht =>
    ⟨((hΨ j).end_iff _ (hrect t ht 0 h0)).2 ht, fun s hs =>
      ⟨Prod.ext ((hΨ j).end_fst t ht s hs) rfl, ((hΨ j).mapsTo (hrect t ht s hs)).2⟩⟩
  refine ⟨h1.comp_reparam hπ hρ hΦ hΨ, fun j t ht s hs => ?_, fun j t ht => ?_,
    fun p hp q hq => h4 p (hset ▸ hp) q (hset ▸ hq)⟩
  · obtain ⟨ht', hts⟩ := hend j t ht
    obtain ⟨e1, m1⟩ := hts s hs
    obtain ⟨e0, m0⟩ := hts 0 h0
    show (a (ρ j) (Ψ j (t, s))).1 ∈ X ∧ (a (ρ j) (Ψ j (t, s))).1 = (a (ρ j) (Ψ j (t, 0))).1
    rw [e1, e0]
    exact ⟨(h2 (ρ j) _ ht' _ m1).1, (h2 (ρ j) _ ht' _ m1).2.trans (h2 (ρ j) _ ht' _ m0).2.symm⟩
  · obtain ⟨ht', hts⟩ := hend j t ht
    intro s₁ hs₁ s₂ hs₂ hlt
    show (a (ρ j) (Ψ j (t, s₁))).2 < (a (ρ j) (Ψ j (t, s₂))).2
    rw [(hts s₁ hs₁).1, (hts s₂ hs₂).1]
    exact h3 (ρ j) _ ht' (hts s₁ hs₁).2 (hts s₂ hs₂).2 ((hΨ j).strictMonoOn t ht hs₁ hs₂ hlt)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The labelled ends of rectangles read in new parameters: an end carries the label of the end
into which it is mapped. -/
theorem bandEnds_comp_rectReparam (a : Fin m' → ℝ × ℝ → S × ℝ) {ρ : Fin m → Fin m'}
    (hρ : Surjective ρ) {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ} (hΨ : ∀ j, IsRectReparam (Ψ j))
    (σ : Fin m' → Bool → L) :
    bandEnds (fun j => a (ρ j) ∘ Ψ j) (fun j ε => σ (ρ j) (endImage (Ψ j) ε)) =
      bandEnds a σ := by
  funext l
  ext p
  rw [mem_bandEnds_iff, mem_bandEnds_iff]
  constructor
  · rintro ⟨⟨j, ε⟩, hl, s, hs, rfl⟩
    refine ⟨(ρ j, endImage (Ψ j) ε), hl, (Ψ j (endParam ε, s)).2,
      ((hΨ j).mapsTo (endParam_mem_bandRect ε hs)).2, ?_⟩
    show a (ρ j) (endParam (endImage (Ψ j) ε), (Ψ j (endParam ε, s)).2) =
      a (ρ j) (Ψ j (endParam ε, s))
    rw [← (hΨ j).apply_end ε hs]
  · rintro ⟨⟨j', ε'⟩, hl, s', hs', rfl⟩
    obtain ⟨j, rfl⟩ := hρ j'
    obtain ⟨q, hq, hqe⟩ := (hΨ j).surjOn (endParam_mem_bandRect ε' hs')
    have hq1 : q.1 = 0 ∨ q.1 = 1 := ((hΨ j).end_iff q hq).1 (by
      rw [hqe]
      exact endParam_mem ε')
    obtain ⟨ε, hε⟩ : ∃ ε, endParam ε = q.1 := by
      rcases hq1 with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩
    have hq' : q = (endParam ε, q.2) := Prod.ext hε.symm rfl
    have himg : endImage (Ψ j) ε = ε' := by
      apply endParam_injective
      have h5 := (hΨ j).apply_end ε hq.2
      rw [← hq', hqe] at h5
      exact (congrArg Prod.fst h5).symm
    refine ⟨(j, ε), ?_, q.2, hq.2, ?_⟩
    · show σ (ρ j) (endImage (Ψ j) ε) = l
      rw [himg]
      exact hl
    · show a (ρ j) (Ψ j (endParam ε, q.2)) = a (ρ j) (endParam ε', s')
      rw [← hq', hqe]

end Tangles

/-! ### Two parametrisations of one tangle -/

section Junction

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {X : Set S} {n n' m m' : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

omit [IsManifold I ∞ S] in
/-- Two parametrisations of one tangle have the same bands: the annuli of the first are the
annuli of the second in another order, and likewise the rectangles. -/
theorem IsTangleParam.exists_bijective_band_eq (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ (π : Fin n → Fin n') (ρ : Fin m → Fin m'), Bijective π ∧ Bijective ρ ∧
      (∀ i, band c i = band c' (π i)) ∧ ∀ j, a j '' bandRect = a' (ρ j) '' bandRect := by
  rw [bandSystemSet_eq_iUnion_tangleBand, bandSystemSet_eq_iUnion_tangleBand] at hset
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv h.isConnected_tangleBand h.isClosed_tangleBand
    h.pairwise_disjoint_tangleBand h'.isConnected_tangleBand h'.isClosed_tangleBand
    h'.pairwise_disjoint_tangleBand hset
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
  -- an annulus is not a rectangle: it has no boundary point
  have hne : ∀ {k₁ k₂ k₃ k₄ : ℕ} {b : Fin k₁ → ℝ × ℝ → S × ℝ} {d₀ : Fin k₂ → ℝ × ℝ → S × ℝ}
      {b₀ : Fin k₃ → ℝ × ℝ → S × ℝ} {d : Fin k₄ → ℝ × ℝ → S × ℝ}
      (_ : IsTangleParam I X b d₀) (_ : IsTangleParam I X b₀ d) (i : Fin k₁) (j : Fin k₄),
      band b i ≠ d j '' bandRect := by
    intro k₁ k₂ k₃ k₄ b d₀ b₀ d hb hd i j heq
    have hmem : d j (0, 0) ∈ band b i := heq ▸ mem_image_of_mem _ h00
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := hmem
    have hint := hb.1.1.2.2.2.2 i s t (abs_le.2 ht)
    rw [hst, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hint
    exact hint ((hd.1.2.2.2.2.1 j (0, 0) h00).2 (Or.inl rfl))
  have hl : ∀ i, ∃ i', e (Sum.inl i) = Sum.inl i' := fun i => by
    rcases hk : e (Sum.inl i) with i' | j'
    · exact ⟨i', rfl⟩
    · have h1 := he (Sum.inl i)
      rw [hk] at h1
      exact absurd h1 (hne h h' i j')
  have hr : ∀ j, ∃ j', e (Sum.inr j) = Sum.inr j' := fun j => by
    rcases hk : e (Sum.inr j) with i' | j'
    · have h1 := he (Sum.inr j)
      rw [hk] at h1
      exact absurd h1.symm (hne h' h i' j)
    · exact ⟨j', rfl⟩
  choose π hπ using hl
  choose ρ hρ using hr
  refine ⟨π, ρ, ⟨fun i i₂ hii => ?_, fun i' => ?_⟩, ⟨fun j j₂ hjj => ?_, fun j' => ?_⟩,
    fun i => ?_, fun j => ?_⟩
  · exact Sum.inl_injective (e.injective (by rw [hπ i, hπ i₂, hii]))
  · rcases hk : e.symm (Sum.inl i') with i | j
    · refine ⟨i, Sum.inl_injective (β := Fin m') ?_⟩
      rw [← hπ i, ← hk, e.apply_symm_apply]
    · have h1 := hρ j
      rw [← hk, e.apply_symm_apply] at h1
      exact absurd h1 (by simp)
  · exact Sum.inr_injective (e.injective (by rw [hρ j, hρ j₂, hjj]))
  · rcases hk : e.symm (Sum.inr j') with i | j
    · have h1 := hπ i
      rw [← hk, e.apply_symm_apply] at h1
      exact absurd h1 (by simp)
    · refine ⟨j, Sum.inr_injective (α := Fin n') ?_⟩
      rw [← hρ j, ← hk, e.apply_symm_apply]
  · have h1 := he (Sum.inl i)
    rwa [hπ i] at h1
  · have h1 := he (Sum.inr j)
    rwa [hρ j] at h1

/-- **Two parametrisations of one tangle differ by changes of parameters.**  If two
parametrisations of boundary tangles of a Hausdorff surface have the same points, the bands of
the first are the bands of the second in another order, read in other parameters. -/
theorem IsTangleParam.exists_reparam (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ (π : Fin n → Fin n') (ρ : Fin m → Fin m') (Φ : Fin n → ℝ × ℝ → ℝ × ℝ)
      (Ψ : Fin m → ℝ × ℝ → ℝ × ℝ), Bijective π ∧ Bijective ρ ∧ (∀ i, IsAnnulusReparam (Φ i)) ∧
      (∀ j, IsRectReparam (Ψ j)) ∧ (∀ i s t, |t| ≤ 1 → c' (π i) (Φ i (s, t)) = c i (s, t)) ∧
      ∀ j, ∀ p ∈ bandRect, a' (ρ j) (Ψ j p) = a j p := by
  obtain ⟨π, ρ, hπ, hρ, hband, hrect⟩ := h.exists_bijective_band_eq h' hset
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  -- the annuli
  have hann : ∀ i, ∃ Φ : ℝ × ℝ → ℝ × ℝ, IsAnnulusReparam Φ ∧
      ∀ s t, |t| ≤ 1 → c' (π i) (Φ (s, t)) = c i (s, t) := by
    intro i
    obtain ⟨Φ, k, hΦs, hΦk, hΦ⟩ := h.1.1.exists_contDiff_transition h'.1.1 (hband i).subset
    refine ⟨Φ, ⟨hΦs, ⟨k, hΦk⟩, fun s t ht => (hΦ s t ht).1, fun s t ht => ?_,
      fun s t s' t' ht ht' k' heq => ?_, fun s' t' ht' => ?_⟩, fun s t ht => (hΦ s t ht).2⟩
    · -- the derivative: the two maps `c i` and `c' (π i) ∘ Φ` agree on the strip
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (-1 : ℝ) 1) ((s, t) : ℝ × ℝ) :=
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) (s, t)
          ⟨mem_univ _, abs_le.1 ht⟩).uniqueMDiffWithinAt
      have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c' (π i)) (Φ (s, t)) :=
        (h'.1.1.1 (π i)).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ (s, t) :=
        hΦs.contMDiff.mdifferentiableAt (by simp)
      have hd3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, t) :=
        (h.1.1.1 i).mdifferentiableAt (by simp)
      have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i)
          (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c' (π i) ∘ Φ)
            (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
        mfderivWithin_congr (fun p hp => ((hΦ p.1 p.2 (abs_le.2 hp.2)).2).symm)
          ((hΦ s t ht).2).symm
      have hinj := h.1.1.2.2.1 i s t ht
      rw [← mfderivWithin_eq_mfderiv hu hd3, hcongr,
        mfderivWithin_eq_mfderiv hu (hd1.comp (s, t) hd2), mfderiv_comp (s, t) hd1 hd2,
        mfderiv_eq_fderiv] at hinj
      exact Function.Injective.of_comp hinj
    · have h1 : c i (s', t') = c i (s, t) := by
        rw [← (hΦ s' t' ht').2, ← (hΦ s t ht).2, heq]
        have h6 : Φ (s, t) + ((k' : ℝ), 0) = ((Φ (s, t)).1 + k', (Φ (s, t)).2) := by
          ext <;> simp
        rw [h6]
        exact apply_add_int_of_periodic (h'.1.1.2.1 (π i)) k' _ _
      obtain ⟨-, h2, h3⟩ := h.1.1.2.2.2.1 i i s t s' t' ht ht' h1.symm
      exact ⟨h2, h3⟩
    · have hmem : c' (π i) (s', t') ∈ band c i := by
        rw [hband i]
        exact ⟨(s', t'), ⟨mem_univ _, abs_le.1 ht'⟩, rfl⟩
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := hmem
      have ht1 := abs_le.2 ht
      obtain ⟨-, h2, k', hk'⟩ := h'.1.1.2.2.2.1 (π i) (π i) (Φ (s, t)).1 (Φ (s, t)).2 s' t'
        (hΦ s t ht1).1 ht' ((hΦ s t ht1).2.trans hst)
      refine ⟨s, t, ht1, -k', Prod.ext ?_ h2⟩
      simp only [Int.cast_neg]
      linarith
  -- the rectangles
  have harc : ∀ j, ∃ Ψ : ℝ × ℝ → ℝ × ℝ, IsRectReparam Ψ ∧
      ∀ p ∈ bandRect, a' (ρ j) (Ψ p) = a j p := by
    intro j
    have hinj' : InjOn (a' (ρ j)) bandRect := fun p hp q hq e =>
      (h'.1.2.2.2.1 (ρ j) (ρ j) p hp q hq e).2
    obtain ⟨Ψ, hΨs, hΨm, hΨ⟩ := exists_contDiffOn_rect_transition (h.1.2.1 j) (h'.1.2.1 (ρ j))
      hinj' (h'.1.2.2.1 (ρ j)) (hrect j).subset
    have hmemr : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
      rintro t (rfl | rfl) s hs
      · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    have hend : ∀ p ∈ bandRect, ((Ψ p).1 = 0 ∨ (Ψ p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1) :=
      fun p hp => (h'.1.2.2.2.2.1 (ρ j) (Ψ p) (hΨm hp)).symm.trans (by
        rw [hΨ p hp]
        exact h.1.2.2.2.2.1 j p hp)
    have hfst : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (Ψ (t, s)).1 = (Ψ (t, 0)).1 := by
      intro t ht s hs
      have hc : ContinuousOn (fun s : ℝ => (Ψ (t, s)).1) (Icc (-1 : ℝ) 1) :=
        continuous_fst.comp_continuousOn (hΨs.continuousOn.comp
          (by fun_prop) fun s hs => hmemr t ht s hs)
      refine eq_of_continuousOn_of_forall_exists_intCast isPreconnected_Icc hc
        (fun s hs => ?_) hs h0
      rcases (hend _ (hmemr t ht s hs)).2 ht with h1 | h1
      · exact ⟨0, by simpa using h1⟩
      · exact ⟨1, by simpa using h1⟩
    refine ⟨Ψ, ⟨hΨs, hΨm, fun p hp q hq e => ?_, fun q hq => ?_, fun p hp => ?_, hend, hfst,
      fun t ht s₁ hs₁ s₂ hs₂ hlt => ?_⟩, hΨ⟩
    · exact (h.1.2.2.2.1 j j p hp q hq (by rw [← hΨ p hp, ← hΨ q hq, e])).2
    · have hmem : a' (ρ j) q ∈ a j '' bandRect := by
        rw [hrect j]
        exact mem_image_of_mem _ hq
      obtain ⟨p, hp, hpq⟩ := hmem
      exact ⟨p, hp, hinj' (hΨm hp) hq ((hΨ p hp).trans hpq)⟩
    · -- the derivative: `a j` and `a' (ρ j) ∘ Ψ` agree on the rectangle
      have hu := TangleStack.uniqueMDiffOn_bandRect p hp
      have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' (ρ j)) bandRect
          (Ψ p) := ((h'.1.2.1 (ρ j)).mdifferentiableOn (by simp)) _ (hΨm hp)
      have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Ψ bandRect p :=
        ((contMDiffOn_iff_contDiffOn.2 hΨs).mdifferentiableOn (by simp)) p hp
      have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect p =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' (ρ j) ∘ Ψ) bandRect p :=
        mfderivWithin_congr (fun x hx => (hΨ x hx).symm) (hΨ p hp).symm
      have hinj := h.1.2.2.1 j p hp
      rw [hcongr, mfderivWithin_comp p hd1 hd2 hΨm hu, mfderivWithin_eq_fderivWithin] at hinj
      exact Function.Injective.of_comp hinj
    · -- the heights of the two parametrisations along an end
      have ht' : (Ψ (t, 0)).1 ∈ ({0, 1} : Set ℝ) := (hend _ (hmemr t ht 0 h0)).2 ht
      have e1 : Ψ (t, s₁) = ((Ψ (t, 0)).1, (Ψ (t, s₁)).2) := Prod.ext (hfst t ht s₁ hs₁) rfl
      have e2 : Ψ (t, s₂) = ((Ψ (t, 0)).1, (Ψ (t, s₂)).2) := Prod.ext (hfst t ht s₂ hs₂) rfl
      have hlt' := h.2.2.1 j t ht hs₁ hs₂ hlt
      simp only at hlt'
      rw [← hΨ _ (hmemr t ht s₁ hs₁), ← hΨ _ (hmemr t ht s₂ hs₂), e1, e2] at hlt'
      exact ((h'.2.2.1 (ρ j) _ ht').lt_iff_lt (hΨm (hmemr t ht s₁ hs₁)).2
        (hΨm (hmemr t ht s₂ hs₂)).2).1 hlt'
  choose Φ hΦ hΦc using hann
  choose Ψ hΨ hΨa using harc
  exact ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩

end Junction

/-! ### The clamp of the closed bands -/

namespace KRel

/-- The transversal variable of a closed band at the stage `l` of the clamp: it is `s` for
`l = 0`, it is `(1 - 3 l / 4) s` for `|s| ≤ 2`, and for `l = 1` it takes its values in
`[-1, 1]`. -/
def clampWidth (l s : ℝ) : ℝ :=
  (1 - l) * s + l * bandClamp (s / 4)

/-- At the stage `0` the clamp does nothing. -/
@[simp]
theorem clampWidth_zero (s : ℝ) : clampWidth 0 s = s := by
  simp [clampWidth]

/-- On `[-2, 2]` the clamp is a linear map. -/
theorem clampWidth_of_abs_le (l : ℝ) {s : ℝ} (hs : |s| ≤ 2) :
    clampWidth l s = (1 - 3 / 4 * l) * s := by
  have h1 : |s / 4| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  rw [clampWidth, bandClamp_of_abs_le h1]
  ring

/-- At the stage `1` the clamp takes its values in `[-1, 1]`. -/
theorem abs_clampWidth_one_le (s : ℝ) : |clampWidth 1 s| ≤ 1 := by
  have h : clampWidth 1 s = bandClamp (s / 4) := by simp [clampWidth]
  rw [h]
  exact abs_bandClamp_le _

/-- The clamp is smooth in the stage and the variable together. -/
theorem contDiff_clampWidth : ContDiff ℝ ∞ fun p : ℝ × ℝ => clampWidth p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (contDiff_bandClamp.comp (contDiff_snd.div_const _)))

variable {M : Type*} {n : ℕ}

/-- The closed bands `c i` at the stage `l` of the clamp: the point of parameters `(s, t)` is
`c i (s, clampWidth l t)`.  At the stage `0` these are the bands `c i`; on the strip they are
the bands of relative width `1 - 3 l / 4`; at the stage `1` they are defined by the values of
the bands `c i` on the strip. -/
def clampedBand (l : ℝ) (c : Fin n → ℝ × ℝ → M) (i : Fin n) (p : ℝ × ℝ) : M :=
  c i (p.1, clampWidth l p.2)

/-- At the stage `0` the bands are not changed. -/
@[simp]
theorem clampedBand_zero (c : Fin n → ℝ × ℝ → M) : clampedBand 0 c = c := by
  funext i p
  simp [clampedBand]

/-- On the strip `ℝ × [-2, 2]` the clamped bands are thinner bands. -/
theorem clampedBand_apply_of_abs_le (l : ℝ) (c : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ) {t : ℝ}
    (ht : |t| ≤ 2) : clampedBand l c i (s, t) = thinBand (1 - 3 / 4 * l) c i (s, t) := by
  rw [thinBand_apply, clampedBand, clampWidth_of_abs_le l ht]

/-- At the stage `1` the clamped bands depend only on the values of the bands on the strip
`ℝ × [-1, 1]`. -/
theorem clampedBand_one_congr {c c' : Fin n → ℝ × ℝ → M}
    (h : ∀ i s t, |t| ≤ 1 → c i (s, t) = c' i (s, t)) : clampedBand 1 c = clampedBand 1 c' := by
  funext i p
  exact h i p.1 _ (abs_clampWidth_one_le p.2)

end KRel

section Clamp

open KRel

variable {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {l : ℝ}

/-- The relative width of the clamped bands is in `(0, 1]` at the stages `l ∈ [0, 1]`. -/
theorem KRel.clampRatio_mem (hl : l ∈ Icc (0 : ℝ) 1) : 1 - 3 / 4 * l ∈ Ioc (0 : ℝ) 1 :=
  ⟨by linarith [hl.2], by linarith [hl.1]⟩

/-- The clamped bands of a family of bands, at a stage in `[0, 1]`, form a family of bands. -/
theorem IsBandFamily.clampedBand (hb : IsBandFamily J b) (hl : l ∈ Icc (0 : ℝ) 1) :
    IsBandFamily J (KRel.clampedBand l b) := by
  have hthin := hb.thinBand (clampRatio_mem hl).1 (clampRatio_mem hl).2
  have h2 : ∀ {t : ℝ}, |t| ≤ 1 → |t| ≤ 2 := fun ht => ht.trans (by norm_num)
  refine ⟨fun i => ?_, fun i s t => hb.2.1 i s _, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_⟩
  · exact (hb.1 i).comp (contDiff_fst.prodMk
      (contDiff_clampWidth.comp (contDiff_const.prodMk contDiff_snd))).contMDiff
  · have hev : KRel.clampedBand l b i =ᶠ[𝓝 ((s, t) : ℝ × ℝ)]
        Skein.thinBand (1 - 3 / 4 * l) b i := by
      have hopen : IsOpen {p : ℝ × ℝ | |p.2| < 2} :=
        isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
      filter_upwards [hopen.mem_nhds (show |t| < 2 from lt_of_le_of_lt ht (by norm_num))]
        with p hp
      exact clampedBand_apply_of_abs_le l b i p.1 (le_of_lt hp)
    rw [hev.mfderiv_eq]
    exact hthin.2.2.1 i s t ht
  · rw [clampedBand_apply_of_abs_le l b i s (h2 ht),
      clampedBand_apply_of_abs_le l b j s' (h2 ht')] at heq
    exact hthin.2.2.2.1 i j s t s' t' ht ht' heq
  · rw [clampedBand_apply_of_abs_le l b i s (h2 ht)]
    exact hthin.2.2.2.2 i s t ht

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The clamped bands, at a stage in `[0, 1]`, lie in the bands. -/
theorem bandSet_clampedBand_subset (b : Fin n → ℝ × ℝ → M) (hl : l ∈ Icc (0 : ℝ) 1) :
    bandSet (clampedBand l b) ⊆ bandSet b := by
  rintro x ⟨i, s, t, ht, rfl⟩
  refine ⟨i, s, (1 - 3 / 4 * l) * t, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (clampRatio_mem hl).1]
    exact mul_le_one₀ (clampRatio_mem hl).2 (abs_nonneg _) ht
  · rw [clampedBand_apply_of_abs_le l b i s (ht.trans (by norm_num)), thinBand_apply]

end Clamp

/-! ### Isotopies of tangles -/

section Isotopy

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n n' m m' : ℕ}

/-- A parametrisation of a boundary tangle with its closed bands clamped, at a stage in
`[0, 1]`, is a parametrisation of a boundary tangle. -/
theorem IsTangleParam.clampedBand {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X c a) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsTangleParam I X (KRel.clampedBand l c) a := by
  have hsub : bandSystemSet (KRel.clampedBand l c) a ⊆ bandSystemSet c a :=
    union_subset_union_left _ (bandSet_clampedBand_subset c hl)
  exact ⟨⟨h.1.1.clampedBand hl, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
    h.1.2.2.2.2.2.mono_left (bandSet_clampedBand_subset c hl)⟩, h.2.1, h.2.2.1,
    fun p hp q hq => h.2.2.2 p (hsub hp) q (hsub hq)⟩

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The labelled ends of rectangles depend only on the values of the parametrisations on the
rectangle. -/
theorem bandEnds_congr {a a' : Fin m → ℝ × ℝ → S × ℝ} (h : ∀ j, EqOn (a j) (a' j) bandRect)
    (σ : Fin m → Bool → L) : bandEnds a σ = bandEnds a' σ := by
  funext l
  ext p
  simp only [mem_bandEnds_iff]
  refine exists_congr fun e => and_congr_right fun _ => exists_congr fun s =>
    and_congr_right fun hs => ?_
  rw [h e.1 (endParam_mem_bandRect e.2 hs)]

variable (I X) in
/-- The maps `c u`, `a u` form an *isotopy of boundary tangles* with end locus `X`: they depend
smoothly on the time `u` jointly with the variables of the bands, and parametrise a boundary
tangle for every time in `[0, 1]`. -/
def IsTangleIsotopy (c : ℝ → Fin n → ℝ × ℝ → S × ℝ) (a : ℝ → Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a ∧
    ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)

/-- An isotopy of boundary tangles, with labels on the ends, is an isotopy between the stated
tangles at the times `0` and `1`. -/
theorem IsTangleIsotopy.isotopicB {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleIsotopy I X c a) (σ : Fin m → Bool → L)
    {T T' : StatedTangle I X L} (hT : T.1 = (bandSystemSet (c 0) (a 0), bandEnds (a 0) σ))
    (hT' : T'.1 = (bandSystemSet (c 1) (a 1), bandEnds (a 1) σ)) : T.IsotopicB T' :=
  ⟨n, m, c, a, σ, h.1, h.2, hT, hT'⟩

/-- The constant family at a parametrisation of a boundary tangle is an isotopy. -/
theorem IsTangleParam.isTangleIsotopy_const {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) :
    IsTangleIsotopy I X (fun _ => c) fun _ => a :=
  ⟨TangleStack.isSmoothBandDeformation_const h.1, fun _ _ => h⟩

/-- **Change of the time.**  An isotopy of boundary tangles composed with a smooth function of
the time which maps `[0, 1]` to itself is an isotopy. -/
theorem IsTangleIsotopy.comp {c : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleIsotopy I X c a) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hmaps : MapsTo τ (Icc 0 1) (Icc 0 1)) :
    IsTangleIsotopy I X (fun u => c (τ u)) fun u => a (τ u) := by
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => (τ q.1, q.2) :=
    contMDiff_iff_contDiff.2 ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  exact ⟨⟨fun i => (h.1.1 i).comp hφ, fun j => (h.1.2 j).comp hφ.contMDiffOn fun q hq =>
    ⟨mem_univ _, hq.2⟩⟩, fun u hu => h.2 (τ u) (hmaps hu)⟩

/-- An isotopy of boundary tangles with its closed bands clamped, at a stage in `[0, 1]` which
depends smoothly on the time, is an isotopy. -/
theorem IsTangleIsotopy.clampedBand {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleIsotopy I X c a) {lam : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hmaps : MapsTo lam (Icc 0 1) (Icc 0 1)) :
    IsTangleIsotopy I X (fun u => KRel.clampedBand (lam u) (c u)) a := by
  refine ⟨⟨fun i => ?_, h.1.2⟩, fun u hu => (h.2 u hu).clampedBand (hmaps hu)⟩
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, KRel.clampWidth (lam q.1) q.2.2) :=
    contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (KRel.contDiff_clampWidth.comp
        ((hlam.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)))))
  exact (h.1.1 i).comp hφ

/-- **An isotopy in new parameters.**  An isotopy of boundary tangles read in new parameters of
the bands, the same at all times, the bands being renumbered, is an isotopy. -/
theorem IsTangleIsotopy.comp_reparam {c : ℝ → Fin n' → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m' → ℝ × ℝ → S × ℝ} (h : IsTangleIsotopy I X c a) {π : Fin n → Fin n'}
    (hπ : Bijective π) {ρ : Fin m → Fin m'} (hρ : Bijective ρ) {Φ : Fin n → ℝ × ℝ → ℝ × ℝ}
    (hΦ : ∀ i, IsAnnulusReparam (Φ i)) {Ψ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hΨ : ∀ j, IsRectReparam (Ψ j)) :
    IsTangleIsotopy I X (fun u i => c u (π i) ∘ Φ i) fun u j => a u (ρ j) ∘ Ψ j := by
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, fun u hu => (h.2 u hu).comp_reparam hπ hρ hΦ hΨ⟩
  · have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun q : ℝ × ℝ × ℝ => (q.1, Φ i q.2) :=
      contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((hΦ i).contDiff.comp contDiff_snd))
    exact (h.1.1 (π i)).comp hφ
  · have hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, Ψ j q.2)) (univ ×ˢ bandRect) :=
      contMDiffOn_iff_contDiffOn.2 (contDiffOn_fst.prodMk
        ((hΨ j).contDiffOn.comp contDiffOn_snd fun q hq => hq.2))
    exact (h.1.2 (ρ j)).comp hφ fun q hq => ⟨mem_univ _, (hΨ j).mapsTo hq.2⟩

/-- **Concatenation of isotopies.**  Two isotopies of boundary tangles, the second beginning
with the parametrisation at which the first ends — the same closed bands, and the same arcs on
the rectangle — are run through one after the other by one isotopy: the first on the times up
to `1/2` and the second after `1/2`, both slowed down by the smooth step. -/
theorem IsTangleIsotopy.trans {c₁ c₂ : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a₁ a₂ : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h₁ : IsTangleIsotopy I X c₁ a₁)
    (h₂ : IsTangleIsotopy I X c₂ a₂) (hc : c₁ 1 = c₂ 0)
    (ha : ∀ j, EqOn (a₁ 1 j) (a₂ 0 j) bandRect) :
    IsTangleIsotopy I X (KRel.timeConcat c₁ c₂) (KRel.timeConcat a₁ a₂) := by
  have k1 := h₁.comp (τ := fun u => Fibred.step (2 * u))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have k2 := h₂.comp (τ := fun u => Fibred.step (2 * u - 1))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have hlt : ∀ q : ℝ × ℝ × ℝ, q.1 < 5 / 8 → {p : ℝ × ℝ × ℝ | p.1 < 5 / 8} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_fst continuous_const).mem_nhds hq
  have hgt : ∀ q : ℝ × ℝ × ℝ, 3 / 8 < q.1 → {p : ℝ × ℝ × ℝ | 3 / 8 < p.1} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_const continuous_fst).mem_nhds hq
  -- on the rectangle, the arcs of the concatenation are those of the one or the other family
  have ha1 : ∀ j, ∀ p ∈ bandRect, ∀ u : ℝ, u < 5 / 8 →
      KRel.timeConcat a₁ a₂ u j p = a₁ (Fibred.step (2 * u)) j p := by
    intro j p hp u hu
    by_cases hu' : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu']
    · rw [KRel.timeConcat_of_not_le hu', Fibred.step_eq_zero (by linarith),
        Fibred.step_eq_one (by linarith [not_le.1 hu'])]
      exact (ha j hp).symm
  have ha2 : ∀ j, ∀ p ∈ bandRect, ∀ u : ℝ, 3 / 8 < u →
      KRel.timeConcat a₁ a₂ u j p = a₂ (Fibred.step (2 * u - 1)) j p := by
    intro j p hp u hu
    by_cases hu' : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu', Fibred.step_eq_one (by linarith),
        Fibred.step_eq_zero (by linarith)]
      exact ha j hp
    · rw [KRel.timeConcat_of_not_le hu']
  refine ⟨⟨fun i q => ?_, fun j q hq => ?_⟩, fun u _ => ?_⟩
  · -- the closed bands: near every time the family is one of two smooth families
    rcases lt_or_ge q.1 (5 / 8) with hq | hq
    · refine (k1.1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hlt q hq] with p hp
      rw [KRel.timeConcat_of_lt hc hp]
    · refine (k2.1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hgt q (by linarith)] with p hp
      rw [KRel.timeConcat_of_gt hc hp]
  · -- the arcs, on the rectangle
    rcases lt_or_ge q.1 (5 / 8) with hq' | hq'
    · refine (k1.1.2 j q hq).congr_of_eventuallyEq ?_ (ha1 j q.2 hq.2 q.1 hq')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hlt q hq'), self_mem_nhdsWithin] with p hp hp'
      exact ha1 j p.2 hp'.2 p.1 hp
    · refine (k2.1.2 j q hq).congr_of_eventuallyEq ?_ (ha2 j q.2 hq.2 q.1 (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hgt q (by linarith)), self_mem_nhdsWithin]
        with p hp hp'
      exact ha2 j p.2 hp'.2 p.1 hp
  · -- every member is a member of one of the two families
    by_cases hu : u ≤ 1 / 2
    · rw [KRel.timeConcat_of_le hu, KRel.timeConcat_of_le hu]
      exact h₁.2 _ (Fibred.step_mem_Icc _)
    · rw [KRel.timeConcat_of_not_le hu, KRel.timeConcat_of_not_le hu]
      exact h₂.2 _ (Fibred.step_mem_Icc _)

end Isotopy

/-! ### The equivalence relation -/

section Equivalence

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- A stated tangle is isotopic to itself, by the constant isotopy. -/
theorem StatedTangle.IsotopicB.refl (T : StatedTangle I X L) : T.IsotopicB T := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  exact h.isTangleIsotopy_const.isotopicB σ (Prod.ext hB he) (Prod.ext hB he)

/-- Isotopy of stated tangles is symmetric: an isotopy is run through backwards. -/
theorem StatedTangle.IsotopicB.symm {T T' : StatedTangle I X L} (h : T.IsotopicB T') :
    T'.IsotopicB T := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have hiso : IsTangleIsotopy I X c a := ⟨hsm, hpar⟩
  have hrev := hiso.comp (τ := fun u => 1 - u) (contDiff_const.sub contDiff_id) fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine hrev.isotopicB σ ?_ ?_
  · simpa using hT'
  · simpa using hT

variable [IsManifold I ∞ S] [T2Space S]

/-- **Isotopy of stated tangles is transitive** in a Hausdorff surface.  The second isotopy is
read in the parameters of the end of the first one, the closed bands are thinned during the
first isotopy and widened again during the second, and the two are concatenated. -/
theorem StatedTangle.IsotopicB.trans {T T' T'' : StatedTangle I X L} (h : T.IsotopicB T')
    (h' : T'.IsotopicB T'') : T.IsotopicB T'' := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  obtain ⟨n', m', c', a', σ', hsm', hpar', hT'₂, hT''⟩ := h'
  have hiso : IsTangleIsotopy I X c a := ⟨hsm, hpar⟩
  have hiso' : IsTangleIsotopy I X c' a' := ⟨hsm', hpar'⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmid := hT'.symm.trans hT'₂
  have hset : bandSystemSet (c 1) (a 1) = bandSystemSet (c' 0) (a' 0) := congrArg Prod.fst hmid
  have hends : bandEnds (a 1) σ = bandEnds (a' 0) σ' := congrArg Prod.snd hmid
  -- the second isotopy in the parameters of the end of the first
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩ :=
    (hpar 1 h01).exists_reparam (hpar' 0 h00) hset
  have hiso₂ := hiso'.comp_reparam hπ hρ hΦ hΨ
  have harcs : ∀ j, EqOn (a 1 j) (a' 0 (ρ j) ∘ Ψ j) bandRect := fun j p hp => (hΨa j p hp).symm
  -- the labels of the ends are the same
  have hσ : (fun j ε => σ' (ρ j) (endImage (Ψ j) ε)) = σ := by
    have h1 : bandEnds (a 1) (fun j ε => σ' (ρ j) (endImage (Ψ j) ε)) = bandEnds (a 1) σ := by
      rw [bandEnds_congr harcs, bandEnds_comp_rectReparam (a' 0) hρ.2 hΨ σ', hends]
    funext j ε
    exact (hpar 1 h01).label_eq_of_endSegment_eq h1 (e := (j, ε)) (e' := (j, ε)) rfl
  -- the closed bands are thinned during the first isotopy and widened during the second
  have hA := hiso.clampedBand (lam := fun u => u) contDiff_id fun u hu => hu
  have hB := hiso₂.clampedBand (lam := fun u => 1 - u) (contDiff_const.sub contDiff_id)
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hjunction : KRel.clampedBand 1 (c 1) =
      KRel.clampedBand (1 - 0) (fun i => c' 0 (π i) ∘ Φ i) := by
    rw [sub_zero]
    exact KRel.clampedBand_one_congr fun i s t ht => (hΦc i s t ht).symm
  have hcat := hA.trans hB hjunction harcs
  refine hcat.isotopicB σ ?_ ?_
  · rw [KRel.timeConcat_zero, KRel.timeConcat_zero, KRel.clampedBand_zero]
    exact hT
  · rw [KRel.timeConcat_one, KRel.timeConcat_one, sub_self, KRel.clampedBand_zero, hT'',
      ← bandEnds_comp_rectReparam (a' 1) hρ.2 hΨ σ', hσ, bandSystemSet, bandSystemSet,
      bandSet_comp_annulusReparam (hpar' 1 h01).1.1.2.1 hπ.2 hΦ,
      arcBandSet_comp_rectReparam (a' 1) hρ.2 hΨ]

/-- **Isotopy of stated tangles is an equivalence relation**, for tangles in the thickened
surface of a Hausdorff surface. -/
theorem KRel.isotopicB_equivalence :
    Equivalence (StatedTangle.IsotopicB (I := I) (X := X) (L := L)) :=
  ⟨StatedTangle.IsotopicB.refl, StatedTangle.IsotopicB.symm, StatedTangle.IsotopicB.trans⟩

end Equivalence

end Skein
