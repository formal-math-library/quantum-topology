import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family

/-!
# The members of a moving link

All links of a smooth family of links over the times in `[0, 1]` are isotopic.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.CurveFamily

/-- The members of a moving link are isotopic. -/
theorem isIsotopic_link (F : CurveFamily) {σ τ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (F.link hσ).IsIsotopic (F.link hτ) := by
  refine Link.isIsotopic_of_family
    (H := fun i u t => !₂[(F.plane i (u, t)).1, (F.plane i (u, t)).2, F.height i (u, t)])
    (fun i => contDiff_euclidean.2 fun j => ?_)
    (fun u hu => ⟨F.link (uIcc_subset_Icc hσ hτ hu), Equiv.refl _, fun i => rfl⟩)
    (Equiv.refl _) (fun i => rfl) (Equiv.refl _) fun i => rfl
  fin_cases j
  exacts [(F.contDiff_plane i).fst, (F.contDiff_plane i).snd, F.contDiff_height i]

end Canon.CurveFamily
