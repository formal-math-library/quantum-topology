/-
Gauge transformations of the flat three-torus and flat gauge fields.
-/
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.Manifold.TorusProductRule

/-!
# Gauge transformations of the flat three-torus

A gauge transformation `γ` of the flat three-torus changes the gauge field by `2 γ⁻¹ dγ`, and
the periods of `γ⁻¹ dγ / i` are integral multiples of `2 π`.  So if two gauge transformations
carry two configurations to the same configuration, and the one-forms of the two configurations
differ by a constant along a coordinate field, that constant lies in `4 π ℤ`
(`SeibergWitten.exists_int_of_isGaugeImage_torusFrame`).
-/

open scoped Manifold ContDiff Real
open Set Quaternion Manifold MeasureTheory Manifold.FlatTorus

noncomputable section

namespace SeibergWitten

/-- **Gauge transformations of the flat three-torus and flat gauge fields.**  Let two gauge
transformations `γ` and `γ'` of the flat three-torus carry configurations `c` and `c'` to one
and the same configuration.  If the components along the `j`-th coordinate field of the
one-forms of `c` and `c'` differ by a constant `t` almost everywhere, then `t` is an integral
multiple of `4 π`: the function `conj γ * γ'` is then a character of the torus. -/
theorem exists_int_of_isGaugeImage_torusFrame {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    {γ γ' : FlatTorus 3 → ℂ} {c c' r : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hγ : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ)
    (hγ' : IsGaugeTransformation (isLocalFrameOn_torusFrame (d := 3)) γ')
    (h : IsGaugeImage isLocalFrameOn_torusFrame u γ c r)
    (h' : IsGaugeImage isLocalFrameOn_torusFrame u γ' c' r) {j : Fin 3} {t : ℝ}
    (ht : ∀ᵐ q ∂haar 3, (c.1 q).1.2 j - (c'.1 q).1.2 j = t) :
    ∃ m : ℤ, t = 4 * π * m := by
  obtain ⟨dγ, hd, hcar⟩ := h
  obtain ⟨dγ', hd', hcar'⟩ := h'
  have hn := hγ.2
  have hn' := hγ'.2
  have hae : ae (frameVolume (torusFrame (d := 3))) = ae (haar 3) := by
    rw [frameVolume_torusFrame_eq_haar]
  rw [hae] at hcar hcar' hn hn'
  have hb : ∀ᵐ q ∂haar 3, ((γ' q)⁻¹ * dγ' j q).im - ((γ q)⁻¹ * dγ j q).im = t / 2 := by
    filter_upwards [hcar, hcar', ht] with q hq hq' htq
    have h1 := hq.2 j
    have h2 := hq'.2 j
    linarith
  obtain ⟨m, hm⟩ := exists_int_of_memFrameL2Sobolev_of_im_inv_mul_sub_eq_const hγ'.1.of_succ
    hγ.1.of_succ hn' hn (hd' j) (hd j) hb
  exact ⟨m, by linarith⟩

end SeibergWitten
