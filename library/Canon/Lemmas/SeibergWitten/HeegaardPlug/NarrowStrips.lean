/-
The wide strips over fine fields are hardly wider than the disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales

/-!
# Wide strips that are hardly wider than the disc

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holdsWithScale_strip`
-/

open Filter SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {w : ℝ} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The wide strips of fine fields are wider than the disc by less than given numbers**, which
may depend on the scale. -/
theorem IsAligning.holdsWithScale_strip (hA : IsAligning F w A P ν ε δ δ₀)
    {t : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ} (ht : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d), 0 < t n s) :
    HoldsWithScale F w A P ν ε δ fun {n d H μ _} s _ N => s.handle.IsRaised H s.left s.right ∧
      156 ≤ s.room ∧ 0 < s.bound ∧ 2 < d ∧ μ ∈ Ioc 0 (t n s) ∧
      ∀ Z : StripSize g, N.IsStripSize s Z → Z.α ∈ Icc (-t n s) 0 := by
  refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    hA.tendsto_right.eventually_lt_const hA.pos] with n hε hδ
  filter_upwards [eventually_gt_atTop 0] with K hK
  set s : FineScale w d := ⟨H, l, a₀, a₁, b₁, hH, K⟩
  refine .of_forall fun _ H' hH' _ => .of_forall fun _ => .of_forall fun _ => ?_
  filter_upwards [AlignedField.eventually_sum_rayPlace_le (F := F n) (ε := ε n) s (by linarith) hε
    (hA.pos_right n) (fun j => (hA.isSqueeze j).mono hδ.le) (ht n s), self_mem_nhdsWithin]
    with μ h hμ N _
  replace hμ : 0 < μ := hμ
  have h := h N hH'.stretch_eq
  have h0 : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨hH', hl, hK, by linarith, ⟨hμ, by linarith⟩, fun Z hZ => ?_⟩
  have hα := hZ.α_eq
  exact ⟨by linarith, by linarith⟩

end SeibergWitten.HeegaardPlug
