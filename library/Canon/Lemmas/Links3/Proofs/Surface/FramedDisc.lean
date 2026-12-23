/-
The tubes of the proofs are neighbourhoods of framed discs, and compression along them is surgery.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressModel
import Canon.Published3.Surface.FramedDiscSurgery

/-!
# Compression along tubes is surgery along framed discs

## Main results

* `Published3.Links.FramedDisc.isTube_iff`
* `Published3.Links.FramedDisc.compressed_eq_surgery`
-/

open Set TopManifold.Compression

namespace Published3.Links.FramedDisc

variable {M : Type*} [TopologicalSpace M]

/-- The tubes for a surface are the parametrised neighbourhoods of its framed discs. -/
theorem isTube_iff (e : OpenPartialHomeomorph Coords M) (F : Set M) :
    IsTube e F ↔ Surface.IsFramedDisc e F := by
  have h : tubeDomain = {p : Coords | ‖p.1‖ < 2} := Set.ext fun p => mem_tubeDomain_iff
  refine ⟨fun he => ⟨he.source_eq.trans h, fun z s t hz => ?_⟩,
    fun he => ⟨he.source_eq.trans h.symm, fun p hp => ?_⟩⟩
  · exact he.mem_iff (z, s, t) (mem_tubeDomain_iff.2 hz)
  · exact he.mem_iff p.1 p.2.1 p.2.2 (mem_tubeDomain_iff.1 hp)

/-- Compressing a surface along tubes is surgery along the framed discs. -/
theorem compressed_eq_surgery {ι : Type*} (e : ι → OpenPartialHomeomorph Coords M) (F : Set M) :
    compressed e F = Surface.surgery e F := by
  have h1 : modelBand = {p : Coords | ‖p.1‖ = 1 ∧ |p.2.1| < 1 ∧ p.2.2 = 0} := by
    ext p
    simp only [modelBand, mem_ofPred_eq, mem_Ioo, abs_lt]
  have h2 : modelCaps = {p : Coords | ‖p.1‖ ≤ 1 ∧ |p.2.1| = 1 ∧ p.2.2 = 0} := by
    ext p
    simp only [modelCaps, mem_ofPred_eq, abs_eq zero_le_one]
  rw [compressed, h1, h2]
  rfl

end Published3.Links.FramedDisc
