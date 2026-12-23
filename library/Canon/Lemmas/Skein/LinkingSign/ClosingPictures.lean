/-
The bands of a cut of a crossing closed by the crossing or by a smoothing.
-/
import Canon.Lemmas.Skein.LinkingSign.CrossPieces

/-!
# The bands of a closed cut of a crossing

A cut of a crossing of a family of bands of a manifold, closed in the box of the crossing by two
strips of `ℝ³` seen through the chart, is a system of pieces which continue each other
(`Skein.KauffmanSphere.IsCrossingCutM.closing`), hence is swept out by a family of bands
(`Skein.exists_isBandFamily_of_pieces_manifold`).  This file records, for such a family, the set
it sweeps out, the union of its centre lines, and its push-off signs
(`Skein.KauffmanSphere.IsCrossingCutM.pushOffSign_closing`), first for any system of pieces of
a closed cut and then for the cut closed by the two strands of the crossing and by the two
bands of a smoothing.

## Main results

* `Skein.KauffmanSphere.IsCrossingCutM.exists_isBandFamily_of_isPieceSystem`: the family of
  bands of a system of pieces of a closed cut.
* `Skein.KauffmanSphere.IsCrossingCutM.exists_isBandFamily_closing_boxStrand`: the family of
  bands of a cut closed by the strands of the crossing.
* `Skein.KauffmanSphere.IsCrossingCutM.exists_isBandFamily_closing_smoothing`: the family of
  bands of a cut closed by the bands of a smoothing.
-/

open Set Function VanKampen

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {φ : E3 → M} {m : ℕ}
  {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M} {len lS lE : Fin 2 → ℝ}
  {dS dE : Fin 2 → Fin 4}

/-- **The bands of a system of pieces of a closed cut.**  Let the bands away from a crossing,
the two strips of a cut and two strips `σ k` of the box, run through with changes of speed
`θ k` and seen through the chart, form a system of pieces which continue each other.  There is a
family of bands which sweeps out what the pieces sweep out, whose centre lines are those of the
bands away from the crossing, of the strips of the cut and the images of those of the strips of
the box, and whose push-off sign with respect to the path transport of any cocycle `Ψ` on the
paths off its centre lines is the product of the values of `Ψ` on the upper edges of the bands
away from the crossing, on the upper edges of the strips of the cut between the parameters
`lS k / 4` and `len k - lE k / 4`, and on the images of the upper edges of the strips of the
box between the parameters `-5/2` and `5/2`. -/
theorem IsCrossingCutM.exists_isBandFamily_of_isPieceSystem
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) (π : Equiv.Perm (Fin 2)) {σ : Fin 2 → ℝ × ℝ → E3}
    (hσ : ∀ k, IsBoxStrip (σ k) (dE k) (dS (π k))) {θ : Fin 2 → ℝ → ℝ}
    (hθ : ∀ k, IsSpeedChange (θ k) (lE k) (lS (π k)))
    (hsys : IsPieceSystem I (closingPiece bZ Λ fun k => chartStripM φ (σ k) (θ k))
      (closingLength m len fun k => 9 * (lE k + lS (π k)) / 4) (closingPerm m π)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      bandSet b = (⋃ p, closingPiece bZ Λ (fun k => chartStripM φ (σ k) (θ k)) p ''
        (Icc 0 (closingLength m len (fun k => 9 * (lE k + lS (π k)) / 4) p) ×ˢ Icc (-1) 1)) ∧
      coreSet b = coreSet bZ ∪ (⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k)) ∪
        ⋃ k, (fun r : ℝ => φ (σ k (r, 0))) '' Icc (-(9 / 4)) (9 / 4) ∧
      ∀ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b)ᶜ Ψ),
        hb.pushOffSign hΨ.toPathTransport =
          (∏ j, segOn Ψ (fun s => bZ j (s, 1)) 0 1) *
            (∏ k, segOn Ψ (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4)) *
            ∏ k, segOn Ψ (fun r => φ (σ k (r, 1))) (-(5 / 2)) (5 / 2) := by
  obtain ⟨ρ, hρ, hjoin⟩ := hsys.exists_join
  obtain ⟨n, rep, b, hbf, hb, hrep1, hrep2, hset⟩ :=
    exists_isBandFamily_of_pieces_manifold _ _ _ hρ hsys.contMDiff hsys.length_pos hjoin
      hsys.injective_mfderiv hsys.isInteriorPoint hsys.inj
  refine ⟨n, b, hbf, hset, ?_, fun Ψ hΨ =>
    hcut.pushOffSign_closing hφ hinj π hσ hθ hρ hjoin hbf rep hrep1 hrep2 hb hΨ⟩
  rw [PieceGluing.coreSet_eq_iUnion_image (closingPerm m π) hρ hsys.length_pos hjoin rep hrep1
    hb, iUnion_sum, iUnion_sum, ← union_assoc]
  simp only [closingPiece, closingLength, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · -- the centre lines of the bands away from the crossing
    congr 1
    have hper := hcut.isBandFamily.2.1
    ext x
    simp only [mem_iUnion, mem_image, mem_Icc, coreSet]
    constructor
    · rintro ⟨j, s, -, rfl⟩
      exact ⟨j, s, rfl⟩
    · rintro ⟨j, s, rfl⟩
      have hp : Function.Periodic (fun s : ℝ => bZ j (s, 0)) 1 := fun s => hper j s 0
      have hs : (fun s : ℝ => bZ j (s, 0)) s ∈ (fun s : ℝ => bZ j (s, 0)) '' Icc 0 (0 + 1) := by
        rw [hp.image_Icc one_pos]
        exact mem_range_self s
      obtain ⟨y, hy, hys⟩ := hs
      rw [zero_add] at hy
      exact ⟨j, y, hy, hys⟩
  · -- the centre lines of the closing strips
    refine iUnion_congr fun k => ?_
    rw [← (hθ k).image_Icc (hcut.lE_pos k) (hcut.lS_pos (π k)), image_image]
    rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The strips of a cut are continued in the box with changes of speed. -/
theorem IsCrossingCutM.exists_isSpeedChange (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (π : Equiv.Perm (Fin 2)) :
    ∃ θ : Fin 2 → ℝ → ℝ, ∀ k, IsSpeedChange (θ k) (lE k) (lS (π k)) := by
  have h : ∀ k, ∃ θ : ℝ → ℝ, IsSpeedChange θ (lE k) (lS (π k)) := fun k => by
    obtain ⟨θ, h1, h2, h3, h4⟩ := exists_speedChange (hcut.lE_pos k) (hcut.lS_pos (π k))
    exact ⟨θ, h1, h2, h3, h4⟩
  exact ⟨fun k => (h k).choose, fun k => (h k).choose_spec⟩

/-- **The bands of a cut closed by the strands of the crossing.**  If every strip of a cut ends
on the face opposite to a face on which a strip begins, there is a family of bands which sweeps
out the bands away from the crossing, the strips of the cut between their ends and the crossing
in the box; its centre lines are those of the bands away from the crossing, of the strips of
the cut and the images of those of the two strands of the crossing; and its push-off sign with
respect to the path transport of any cocycle `Ψ` on the paths off its centre lines is the
product of the values of `Ψ` on the upper edges of the bands away from the crossing, of the
strips of the cut between the parameters `lS k / 4` and `len k - lE k / 4`, and on the images
of the upper edges of the strands, between the parameters `-5/2` and `5/2`. -/
theorem IsCrossingCutM.exists_isBandFamily_closing_boxStrand
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (π : Equiv.Perm (Fin 2))
    (hopp : ∀ k, dS (π k) = dE k + 2) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      bandSet b = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (crossingTangle ∩ crossBox) ∧
      coreSet b = coreSet bZ ∪ (⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k)) ∪
        ⋃ k, (fun r : ℝ => φ (boxStrand (dE k) (strandShift r, 0))) '' Icc (-(9 / 4)) (9 / 4) ∧
      ∀ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b)ᶜ Ψ),
        hb.pushOffSign hΨ.toPathTransport =
          (∏ j, segOn Ψ (fun s => bZ j (s, 1)) 0 1) *
            (∏ k, segOn Ψ (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4)) *
            ∏ k, segOn Ψ (fun r => φ (boxStrand (dE k) (strandShift r, 1))) (-(5 / 2))
              (5 / 2) := by
  obtain ⟨θ, hθ⟩ := hcut.exists_isSpeedChange π
  obtain ⟨hsys, hU⟩ := hcut.closing_boxStrand hφ hinj hder hint π hopp hθ
  obtain ⟨n, b, hb, hset, hcore, hP⟩ := hcut.exists_isBandFamily_of_isPieceSystem hφ.continuous
    hinj π (σ := fun k q => boxStrand (dE k) (strandShift q.1, q.2))
    (fun k => by
      rw [hopp k]
      exact isBoxStrip_boxStrand (dE k)) hθ hsys
  exact ⟨n, b, hb, hset.trans hU, hcore, hP⟩

/-- **The bands of a cut closed by the bands of a smoothing.**  Let `μ` be the pairing of the
four faces of the box by a smoothing `T` of the crossing, as in
`Skein.KauffmanSphere.exists_pairing_of_smoothing`, and let every strip of a cut end on a face
paired with the face on which the strip which `π` assigns to it begins.  There is a family of
bands which sweeps out the bands away from the crossing, the strips of the cut between their
ends and the smoothing in the box; its centre lines are those of the bands away from the
crossing, of the strips of the cut and the images of those of the two bands of the smoothing
around the corners between the paired faces; and its push-off sign with respect to the path
transport of any cocycle `Ψ` on the paths off its centre lines is the product of the values of
`Ψ` on the upper edges of the bands away from the crossing, of the strips of the cut between
the parameters `lS k / 4` and `len k - lE k / 4`, and on the images of the upper edges of the
two bands of the smoothing, between the parameters `-5/2` and `5/2`. -/
theorem IsCrossingCutM.exists_isBandFamily_closing_smoothing
    (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (π : Equiv.Perm (Fin 2))
    {T C : Set E3} {μ : Fin 4 → Fin 4} (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3)
    (hpair : ∀ d d' : Fin 4, d' ≠ d → d' ≠ μ d →
      T = smoothingRegion (axis d) (axis (μ d)) ∪ smoothingRegion (axis d') (axis (μ d')) ∧
      C = smoothingCore (axis d) (axis (μ d)) ∪ smoothingCore (axis d') (axis (μ d')) ∧
      Disjoint (smoothingRegion (axis d) (axis (μ d)))
        (smoothingRegion (axis d') (axis (μ d'))))
    (hπ : ∀ k, dS (π k) = μ (dE k)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      bandSet b = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        φ '' (T ∩ crossBox) ∧
      coreSet b = coreSet bZ ∪ (⋃ k, (fun x : ℝ => Λ k (x, 0)) '' Icc 0 (len k)) ∪
        ⋃ k, (fun r : ℝ => φ (smoothingStrip (axis (dE k)) (axis (dS (π k))) (r, 0))) ''
          Icc (-(9 / 4)) (9 / 4) ∧
      ∀ (Ψ : ∀ a c : M, Path a c → ℤˣ) (hΨ : IsCocycleOn (coreSet b)ᶜ Ψ),
        hb.pushOffSign hΨ.toPathTransport =
          (∏ j, segOn Ψ (fun s => bZ j (s, 1)) 0 1) *
            (∏ k, segOn Ψ (fun x => Λ k (x, 1)) (lS k / 4) (len k - lE k / 4)) *
            ∏ k, segOn Ψ (fun r => φ (smoothingStrip (axis (dE k)) (axis (dS (π k))) (r, 1)))
              (-(5 / 2)) (5 / 2) := by
  obtain ⟨θ, hθ⟩ := hcut.exists_isSpeedChange π
  obtain ⟨hsys, hU⟩ := hcut.closing_smoothing hφ hinj hder hint π hμ hpair hπ hθ
  obtain ⟨n, b, hb, hset, hcore, hP⟩ := hcut.exists_isBandFamily_of_isPieceSystem hφ.continuous
    hinj π (σ := fun k => smoothingStrip (axis (dE k)) (axis (dS (π k))))
    (fun k => isBoxStrip_smoothingStrip (by
      rw [hπ k]
      exact hμ _)) hθ hsys
  exact ⟨n, b, hb, hset.trans hU, hcore, hP⟩

end KauffmanSphere

end Skein
