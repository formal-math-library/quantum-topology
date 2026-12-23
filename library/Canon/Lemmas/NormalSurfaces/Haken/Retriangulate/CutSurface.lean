/-
The flat surface and what is left on cutting along it.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatCollar
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Manifold3.CutAlong

/-!
# The flat surface cut out

The flat discs of flat coordinates are the pieces of a surface with these coordinates.  A choice
of sides gives it a product neighbourhood whose middle part is the open slab of half width one
quarter, so what lies outside that slab is the space cut along the surface.

## Main results

* `NormalSurfaces.Retriangulate.hasPieceCoordinates_flatSurface`.
* `NormalSurfaces.Retriangulate.exists_collar_compl_flatSlab`,
  `NormalSurfaces.Retriangulate.isCutAlong_compl_flatSlab`.
-/

open Set Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

variable {τ : Type} {g : TetrahedralGluing τ} {y : τ × Fin 10 → ℕ}

/-- **The flat surface has the coordinates it is made from.** -/
theorem hasPieceCoordinates_flatSurface (hy : IsFlatCoordinates g y) :
    g.HasPieceCoordinates (flatSurface y g) y := by
  intro t
  have hk : ∀ p : Σ k : Fin 10, Fin (y (t, k)), p.1.val < 7 := fun p => by
    by_contra h
    have h2 := p.2.isLt
    have h3 := hy.octagon t p.1 (not_lt.1 h)
    omega
  have hc : ∀ p : Σ k : Fin 10, Fin (y (t, k)),
      (⟨p.1.val, hk p⟩ : Fin 7).castLE (by norm_num) = p.1 := fun p => Fin.ext rfl
  refine ⟨fun p => flatPiece y t ⟨p.1.val, hk p⟩ p.2, fun p => ?_, fun p q hpq => ?_, ?_⟩
  · have h := hy.isPieceOfType_level (t := t) (k := ⟨p.1.val, hk p⟩) (j := p.2.val)
      (by rw [hc]; exact p.2.isLt) (r := 0) (by norm_num)
    rw [hc] at h
    convert h using 1
    ext z
    simp only [mem_flatPiece_iff, add_zero, mem_ofPred_eq]
  · refine hy.disjoint_flatPiece (by rw [hc]; exact p.2.isLt) (by rw [hc]; exact q.2.isLt)
      fun ⟨e, e'⟩ => hpq ?_
    obtain ⟨k, i⟩ := p
    obtain ⟨k', i'⟩ := q
    obtain rfl : k = k' := Fin.ext (Fin.mk.inj_iff.1 e)
    exact congrArg (Sigma.mk k) (Fin.ext e')
  · rw [hy.tetrahedronPart_flatSurface]
    ext z
    simp only [flatBand, mem_singleton_iff, mem_iUnion, mem_flatPiece_iff, mem_ofPred_eq,
      sub_eq_zero]
    exact ⟨fun ⟨k, j, hj, e⟩ => ⟨⟨k.castLE (by norm_num), ⟨j, hj⟩⟩, e⟩,
      fun ⟨p, e⟩ => ⟨⟨p.1.val, hk p⟩, p.2, by rw [hc]; exact p.2.isLt, e⟩⟩

/-- The homeomorphism of the line with the interval, as a formula. -/
theorem collarHeight_eq (η r : ℝ) : collarHeight η r = η * (r / (1 + |r|)) := by
  simp [collarHeight, orderIsoIooNegOneOne, codRestrict]

/-- The collar that cuts out the slab of half width one quarter moves along the segments. -/
theorem exists_collar_compl_flatSlab [Finite τ] {ν : τ × Fin 10 × ℕ → ZMod 2}
    (hy : IsFlatCoordinates g y) (hν : IsSideChoice g y ν) :
    ∃ c : flatSurface y g × ℝ → g.space, IsOpenEmbedding c ∧ (∀ z, c (z, 0) = z) ∧
      IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∧
      (flatSlab g y {r | |r| < 1 / 4})ᶜ = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      ∀ q, ∃ r : ℝ, |r| < 1 / 2 ∧ c q = flatShift g y ν r q.1 := by
  have := g.t2Space_space
  have := g.compactSpace_space
  obtain ⟨hc, hrange, h0⟩ :=
    hy.isOpenEmbedding_flatCollar hν (η := 3 / 8) (by norm_num) (by norm_num)
  let double : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ 2 two_ne_zero
  refine ⟨fun q => flatCollar g y ν (3 / 8) (q.1, double q.2),
    hc.comp (IsOpenEmbedding.id.prodMap double.isOpenEmbedding), fun z => ?_, ?_, ?_,
    fun q => ⟨collarHeight (3 / 8) (double q.2),
      (abs_collarHeight_lt (by norm_num) _).trans (by norm_num), rfl⟩⟩
  · simp [double, h0]
  · have hS : IsClosed (flatSurface y g) := by
      rw [← (isQuotientMap_quot_mk (r := g.Glued)).isClosed_preimage, isClosed_sigma_iff]
      intro t
      show IsClosed (g.tetrahedronPart t (flatSurface y g))
      rw [hy.tetrahedronPart_flatSurface, show flatBand y t {0} =
          ⋃ (k : Fin 7) (j : Fin (y (t, k.castLE (by norm_num)))),
            {z : stdSimplex ℝ (Fin 4) | discLevel y t k z - ((j : ℕ) + 1) = 0} by
        ext z
        simp [flatBand, Fin.exists_iff]]
      exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun j =>
        isClosed_eq ((continuous_discLevel y t k).sub continuous_const) continuous_const
    have : CompactSpace (flatSurface y g) := isCompact_iff_compactSpace.1 hS.isCompact
    rw [show {p : flatSurface y g × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image
      (hc.continuous.comp (continuous_id.prodMap double.continuous))).isClosed
  · have hoff : ∀ (z : flatSurface y g) (s : ℝ), |s| < 1 / 2 →
        flatOffset g y ν (flatShift g y ν s z) = s ∧
          ∀ R : Set ℝ, s ∈ R → -s ∈ R → flatShift g y ν s z ∈ flatSlab g y R := fun z s hs => by
      obtain ⟨h1, -, h3⟩ := (hy.flatShift_spec hν (η := 0) (by norm_num) (z := z)
        (by simpa [flatSlab, flatBand] using hy.flatSlab_singleton.superset z.2)).2.2 s hs
      exact ⟨h1, h3⟩
    have hheight : ∀ r : ℝ, |collarHeight (3 / 8) (2 * r)| < 1 / 4 ↔ |r| < 1 := by
      intro r
      have h1 : (0 : ℝ) < 1 + |2 * r| := by positivity
      rw [collarHeight_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8),
        abs_div, abs_of_pos h1,
        mul_div_assoc', div_lt_iff₀ h1, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      constructor <;> intro h <;> linarith
    refine congrArg compl (Subset.antisymm (fun w hw => ?_) ?_)
    · obtain ⟨⟨z, s⟩, rfl⟩ : w ∈ range (flatCollar g y ν (3 / 8)) := by
        rw [hrange]
        refine iUnion_mono (fun t => image_mono fun v hv => ?_) hw
        obtain ⟨k, j, hj, hr⟩ := hv
        exact ⟨k, j, hj, (show _ < (1 / 4 : ℝ) from hr).trans (by norm_num)⟩
      have hs := abs_collarHeight_lt (η := 3 / 8) (by norm_num) s
      obtain ⟨hz, -⟩ := hoff z _ (hs.trans (by norm_num))
      have hlt : |flatOffset g y ν (flatCollar g y ν (3 / 8) (z, s))| < 1 / 4 := by
        generalize flatCollar g y ν (3 / 8) (z, s) = u at hw
        simp only [flatSlab, mem_iUnion, mem_image] at hw
        obtain ⟨t, v, ⟨k, j, hj, hv⟩, rfl⟩ := hw
        rw [hy.flatOffset_toSpace hν hj ((show _ < (1 / 4 : ℝ) from hv).trans (by norm_num)),
          abs_signedBy]
        exact hv
      rw [show flatCollar g y ν (3 / 8) (z, s) = flatShift g y ν (collarHeight (3 / 8) s) z from
        rfl, hz] at hlt
      have e : (2 : ℝ) * (s / 2) = s := by ring
      refine ⟨(z, s / 2), abs_lt.1 ((hheight _).1 (by rwa [e])), ?_⟩
      simp [double, e]
    · rintro _ ⟨⟨z, r⟩, hr, rfl⟩
      have h := (hheight r).2 (abs_lt.2 hr)
      exact (hoff z _ (h.trans (by norm_num))).2 _ h (show |-_| < (1 / 4 : ℝ) by rwa [abs_neg])

/-- **Outside the slab of half width one quarter the space is cut along the flat surface.** -/
theorem isCutAlong_compl_flatSlab [Finite τ] {ν : τ × Fin 10 × ℕ → ZMod 2}
    (hy : IsFlatCoordinates g y) (hν : IsSideChoice g y ν) :
    Manifold3.IsCutAlong (flatSurface y g) (flatSlab g y {r | |r| < 1 / 4})ᶜ := by
  obtain ⟨c, hc, h0, hcl, he, -⟩ := exists_collar_compl_flatSlab hy hν
  exact he ▸ isCutAlong_of_collar hc h0 hcl

end NormalSurfaces.Retriangulate
