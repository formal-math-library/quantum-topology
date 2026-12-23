/-
A still field is determined by the points that its lines lead to the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckForm

/-!
# Still fields are unique

A still field differs from the aligned field only in thin strips behind the pages, where its
one-form is given in coordinates along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStill.eq`: there is only one still field.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_isStill_eq`: the same for all fine fields.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_field_eq`
-/

open Filter Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- **There is only one still field** for one lift. -/
theorem AlignedField.IsStill.eq {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
    {d : ℝ} {H : Handle w d} {ε δ μ B η : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j)) {x : Fin g ⊕ Fin g → ℝ}
    {G G' : ExactField o} (h : N.IsStill η x G) (h' : N.IsStill η x G') : G = G' := by
  refine ExactField.eq_of_form_eq (h.frame_eq.trans h'.frame_eq.symm) (funext fun y => ?_)
  by_cases hy : y ∈ ⋃ j, N.line j '' N.strip η j
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact ExactField.IsBent.form_eq_of_eq h h' (by cases j <;> simp [zeroSign])
      (N.isLineStrip_strip hN j) hp rfl
  · exact (h.form_eq y hy).trans (h'.form_eq y hy).symm

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **Fine fields have only one still field** for each lift. -/
theorem IsAligning.holds_isStill_eq (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsForFineFields F w A P ν ε δ fun η N =>
      ∀ x G G', N.IsStill η x G → N.IsStill η x G' → G = G' := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => ?_⟩
  filter_upwards [hA.eventually_le] with n hn
  refine .of_forall fun α H' _ _ => ?_
  filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1)] with B hB
  obtain ⟨η₀, hη₀, h⟩ := AlignedField.exists_forall_mem_strip (F := F n) (A := A n) (ε := ε n) hw
    (hA.pos_right n) (fun j => (hA.isSqueeze j).mono hn) hB
  filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη
  filter_upwards [self_mem_nhdsWithin] with μ hμ N _ x G G' hG hG'
  exact hG.eq (fun j p hp => (h μ hμ N j p ⟨hp.1, hp.2.trans_le (mul_le_mul_of_nonneg_right hη.2
    (neckHeight_pos H'.stretch_pos (ne_of_gt hμ) _).le)⟩).1) hG'

/-- **Still fields for one lift are equal.** -/
theorem IsAligning.holds_field_eq (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    HoldsForFineFields F w A P ν ε δ fun η N =>
      ∀ x G G', N.IsStill η x G → N.IsStill η x G' → G.field = G'.field :=
  (hA.holds_isStill_eq hw).mono fun _ _ _ h x G G' hG hG' =>
    congrArg ExactField.field (h x G G' hG hG')

end SeibergWitten.HeegaardPlug
