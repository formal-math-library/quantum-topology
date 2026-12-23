/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.PieceGluing
import Canon.Lemmas.Skein.BandPullback
import Canon.Lemmas.Manifold.BumpEmbedding

/-!
# Gluing pieces of bands in a manifold

`Skein.exists_isBandFamily_of_pieces_bandMap` glues finitely many smooth strips of a normed
space, each continued by the next one for a permutation `ν` of the strips, to a family of bands.
This file carries the statement over to strips `R p : ℝ × ℝ → M` of a manifold `M`: a
neighbourhood of the compact set swept out by the closed rectangles of the strips is embedded in
a normed space (`Manifold.exists_bumpMap_of_isCompact`), the strips are glued there, and the
bands are pulled back (`Skein.exists_isBandFamily_comp_eq`).

## Main results

* `Skein.exists_isBandFamily_of_pieces_manifold`: the family of bands of `M`, one for each cycle
  of `ν`, each of which is on the closed strip the band `Skein.PieceGluing.bandMap` of the chain
  of strips starting at a representative of the cycle, and the set it sweeps out.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open PieceGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Gluing pieces of bands in a manifold.**  Finitely many smooth strips `R p` of a Hausdorff
manifold `M`, of lengths `ℓ p`, each continued by the strip `R (ν p)`
(`R (ν p) (x, t) = R p (ℓ p + x, t)` near `x = 0` on the closed strip), immersed in the interior
of `M` on the closed rectangles `[0, ℓ p] × [-1, 1]`, and jointly injective on the half-open
rectangles `[0, ℓ p) × [-1, 1]`, are swept out by a family of bands `b` of `M`, one for each
cycle of `ν`: with `rep` a system of representatives of the cycles, the band `b i` is on the
closed strip the band `PieceGluing.bandMap R ℓ ν (rep i)` of the chain of strips starting at
`rep i`. -/
theorem exists_isBandFamily_of_pieces_manifold {P : Type*} [Finite P] (R : P → ℝ × ℝ → M)
    (ℓ : P → ℝ) (ν : Equiv.Perm P) {ρ : ℝ} (hρ : 0 < ρ)
    (hR : ∀ p, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (R p)) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t))
    (himm : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (R p) (x, t)))
    (hint : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → I.IsInteriorPoint (R p (x, t)))
    (hinj : ∀ p q x y t t', 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → |t| ≤ 1 → |t'| ≤ 1 →
      R p (x, t) = R q (y, t') → p = q ∧ x = y ∧ t = t') :
    ∃ (n : ℕ) (rep : Fin n → P) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧
      (∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t)) ∧
      (∀ p, ∃ j k, ν^[k] (rep j) = p) ∧
      (∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j') ∧
      bandSet b = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_forall_le_length hℓ
  -- the compact set swept out by the closed rectangles
  set K : Set M := ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) with hKdef
  have hK : IsCompact K := isCompact_iUnion fun p =>
    (isCompact_Icc.prod isCompact_Icc).image (hR p).continuous
  have hmemK : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → R p (x, t) ∈ K := fun p x t h0 h1 ht =>
    mem_iUnion.2 ⟨p, (x, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩
  have hKint : ∀ x ∈ K, I.IsInteriorPoint x := by
    intro x hx
    obtain ⟨p, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := mem_iUnion.1 hx
    exact hint p y t hy.1 hy.2 (abs_le.2 ht)
  obtain ⟨N, j, U, hj, -, hKU, hjsep, hjimm, hjπ'⟩ :=
    Manifold.exists_bumpMap_of_isCompact hK hKint
  have hjinj : InjOn j U := fun x hx y _ h => (hjsep x hx y h.symm).symm
  have hjπ : ∀ x ∈ K, ∃ (W : Set (Fin N → E × ℝ)) (π : (Fin N → E × ℝ) → M), IsOpen W ∧
      j x ∈ W ∧ ContMDiffOn 𝓘(ℝ, Fin N → E × ℝ) I ∞ π W ∧ ∀ᶠ y in 𝓝 x, π (j y) = y := by
    intro x hx
    obtain ⟨π, Ω, h1, h2, h3, h4⟩ := hjπ' x (hKU hx)
    exact ⟨Ω, π, h1, h2, h3, h4⟩
  -- the strips are glued in the normed space
  obtain ⟨n, rep, B, hB, hBF, hrep1, hrep2, hBset⟩ :=
    exists_isBandFamily_of_pieces_bandMap (fun p q => j (R p q)) ℓ ν hρ
      (fun p => (hj.comp (hR p)).contDiff) hℓ
      (fun p x t hx ht => congrArg j (hjoin p x t hx ht))
      (fun p x t hx0 hx ht => by
        have h1 : MDifferentiableAt I 𝓘(ℝ, Fin N → E × ℝ) j (R p (x, t)) :=
          hj.mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (R p) (x, t) :=
          (hR p).mdifferentiableAt (by simp)
        have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin N → E × ℝ) (fun q => j (R p q)) (x, t) =
            (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (R p (x, t))).comp
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (R p) (x, t)) :=
          mfderiv_comp (x, t) h1 h2
        rw [← mfderiv_eq_fderiv, h3]
        exact (hjimm _ (hKU (hmemK p x t hx0 hx ht))).comp (himm p x t hx0 hx ht))
      (fun p q x y t t' hx0 hx hy0 hy ht ht' h =>
        hinj p q x y t t' hx0 hx hy0 hy ht ht'
          (hjinj (hKU (hmemK p x t hx0 hx.le ht)) (hKU (hmemK q y t' hy0 hy.le ht')) h))
  -- the bands are pulled back
  have hBK : bandSet B ⊆ j '' K := by
    rw [hBset]
    refine iUnion_subset fun p => ?_
    rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact ⟨R p (y, t), hmemK p y t hy.1 hy.2 (abs_le.2 ht), rfl⟩
  obtain ⟨b, hb, hjb, hbK⟩ :=
    exists_isBandFamily_comp_eq hj hK hKint (hjinj.mono hKU) hjπ hB hBK
  have hKpos : ∀ i, 0 < minimalPeriod ν (rep i) := fun i => minimalPeriod_pos ν (rep i)
  have hbF : ∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t) := by
    intro i s t ht
    obtain ⟨k, -, y, hy0, hy, -, h1⟩ := bandMap_eq_piece (R := R) ν hm0 hm (rep i) (hKpos i) s t
    refine hjinj (hKU (hbK i s t ht)) (hKU ?_) ?_
    · rw [h1]
      exact hmemK _ y t hy0 hy.le ht
    · rw [hjb i s t ht, hBF i s t ht]
      rfl
  exact ⟨n, rep, b, hb, hbF, hrep1, hrep2,
    bandSet_eq_iUnion_image ν hρ hm0 hm hjoin hKpos hrep1 hbF⟩

end Skein
