/-
The sizes of the handles of fine fields, with their scales.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale

/-!
# The sizes of handles

The handles of a fine field are raised from those of its scale, their cores lie in the balls of
their coordinates, and the set where the field may differ from that of the plug does not meet the
short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_isRaised`: **these sizes of fine fields.**
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The handles of fine fields are raised from those of the scale.** Their cores are small, and
the field is that of the plug near the short orbit. -/
theorem IsAligning.holdsWithScale_isRaised (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) :
    HoldsWithScale F w A P ν ε δ fun {n _ H μ B} s _ _ => s.handle.IsRaised H s.left s.right ∧
      H.core < B ∧ ε n ∈ Icc (0 : ℝ) (1 / 4) ∧ μ ∈ Ioc (0 : ℝ) 1 ∧
        Disjoint (A n) ((F n).short.image (F n).short.radius) := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
    hA.eventually_time 1 one_pos] with n hn hAt
  have h1 : (F n).short.image (F n).short.radius = (F 0).short.image (F 0).short.radius := by
    rw [(hF.short_eq n).1]
    exact image_congr fun p _ => (hF.short_eq n).2 p
  refine .of_forall fun K => .of_forall fun α H' hH' _ => ?_
  filter_upwards [eventually_gt_atTop H'.core] with B hB
  refine .of_forall fun η => ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with μ hμ N _
  refine ⟨hH', hB, ⟨(hA.pos_left n).le, hn⟩, hμ, disjoint_left.2 fun y hy hy' => ?_⟩
  obtain ⟨t, -, h2⟩ := hAt y hy
  have h3 := hshort y (h1 ▸ hy')
  rw [h2, norm_exp] at h3
  norm_num [← ofReal_mul, ← ofReal_div] at h3

end SeibergWitten.HeegaardPlug
