import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient

/-!
# Changes of radius of space

An increasing change of radius that is prescribed on an interval and fixes every radius outside a
larger one is the end of an ambient isotopy of space which keeps every ray from the origin and
rests off the shell over the larger interval.

## Main results

* `Canon.AmbientIsotopy.exists_radial`
-/

noncomputable section

open Set Metric
open scoped ContDiff

namespace Canon

namespace AmbientIsotopy

/-- An increasing function on the interval `[a, b]` with values inside `(l, r)` is, for radii in
the interval, the change of radius at time one of an isotopy of space along the rays from the
origin, which rests off the shell between the radii `l` and `r`. -/
theorem exists_radial {a b l r : ℝ} (hl : 0 < l) (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x) (ha : l < g a) (hb : g b < r) :
    ∃ (A : AmbientIsotopy) (h : ℝ → ℝ), (∀ x ∈ Icc a b, h x = g x) ∧
      (∀ x ∉ Ioo l r, h x = x) ∧ StrictMono h ∧
      (∀ s v, ‖v‖ ∉ Ioo l r → A.toFun s v = v) ∧
      (∀ v, ‖A.toFun 1 v‖ = h ‖v‖) ∧ ∀ v, A.toFun 1 v = (h ‖v‖ / ‖v‖) • v := by
  have hid : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
  obtain ⟨f, hf, hf', hfl, hfr⟩ := exists_increasing_join hla contDiff_id hg hid hg' ha
  obtain ⟨h, hh, hh', hhl, hhr⟩ := exists_increasing_join hbr hf contDiff_id hf' hid
    (by rw [hfr b hab]; exact hb)
  have hfix : ∀ x ∉ Ioo l r, h x = x := fun x hx => by
    rcases not_and_or.1 hx with hx | hx <;> rw [not_lt] at hx
    · rw [hhl x (by linarith), hfl x hx, id]
    · exact hhr x hx
  obtain ⟨G, hG, hout, hn, hsmul⟩ := exists_radial_family (0 : EuclideanSpace ℝ (Fin 3)) hl hh hh'
    hfix
  simp only [sub_zero, zero_add] at hout hn hsmul
  obtain ⟨A, hA⟩ := AmbientIsotopy.exists_of_supported (g := G) hG.smooth
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r)
    (fun s v hv => hout s v fun h' => hv (mem_closedBall_zero_iff.2 h'.2.le))
    (fun v => congrFun hG.zero v) hG.injective hG.injective_fderiv
  exact ⟨A, h, fun x hx => by rw [hhl x hx.2, hfr x hx.1], hfix, strictMono_of_deriv_pos hh',
    fun s v hv => by rw [hA]; exact hout s v hv, fun v => by rw [hA]; exact hn v,
    fun v => by rw [hA]; exact hsmul v⟩

end AmbientIsotopy

end Canon

end
