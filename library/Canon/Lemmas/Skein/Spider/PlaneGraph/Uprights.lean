/-
The labels along the straight ends of a labelled plane graph.
-/
import Canon.Lemmas.Skein.Spider.Drawing.CarriedEdges

/-!
# Labels along straight ends

A homeomorphism of the plane carries an end of a labelled plane graph onto an upright line that goes
down for ever. If the colours are right far below, then they are right along the whole end.

## Main results

* `Skein.PlanarWebSignature.eventually_eq_of_upright`: the labels along the end.
-/

open Set Topology Filter

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {φ : ℂ ≃ₜ ℂ} {G : Set ℂ} {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)}
  {a b x : ℝ} {c : S.Colour}

/-- **The labels along a straight end** are right if they are right far below. -/
theorem eventually_eq_of_upright
    (hG : ∀ u : ℂ, u.re = x → u.im < a → ∀ᶠ w in 𝓝 u, φ.symm w ∈ G ↔ w.re = x)
    (hE : ∀ u : ℂ, u.re = x → u.im < a → IsEdgePoint S.dual G ν (φ.symm u))
    (hb : ∀ u : ℂ, u.re = x → u.im < b → ∀ᶠ w in 𝓝[G] φ.symm u, ν (φ.symm u) w =
      {e | u.im < (φ w).im ∧ e = .inl c ∨ (φ w).im < u.im ∧ e = .inl (S.dual c)})
    {z : ℂ} (hz : (φ z).re = x) (hz' : (φ z).im < a) :
    ∀ᶠ w in 𝓝[G] z, ν z w =
      {e | (φ z).im < (φ w).im ∧ e = .inl c ∨ (φ w).im < (φ z).im ∧ e = .inl (S.dual c)} := by
  let V (z w : ℂ) : Set (S.Colour ⊕ S.Vertex) :=
    {e | (φ z).im < (φ w).im ∧ e = .inl c ∨ (φ w).im < (φ z).im ∧ e = .inl (S.dual c)}
  let A : Set ℂ := φ.symm '' {u | u.re = x ∧ u.im < a}
  have hA : IsPreconnected A :=
    ((convex_hyperplane Complex.reLm.isLinear x).inter
      (convex_halfSpace_im_lt a)).isPreconnected.image _ φ.symm.continuous.continuousOn
  have hAG : A ⊆ G := by
    rintro _ ⟨u, ⟨h, h'⟩, rfl⟩
    exact (hG u h h').self_of_nhds.2 h
  have hV (w : ℂ) (hw : w ∈ A) : IsEdgePoint S.dual G V w := by
    obtain ⟨u, ⟨h, h'⟩, rfl⟩ := hw
    refine ⟨fun w => (φ w).im, fun r => φ.symm ⟨x, r⟩, univ, c, by fun_prop, ?_, by simp,
      isLowerSet_univ, ?_, .of_forall fun _ => .of_forall fun _ => rfl⟩
    · exact φ.symm.continuous.comp
        (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun r => (x, r)))
    · have ht : Tendsto φ (𝓝 (φ.symm u)) (𝓝 u) := by
        simpa using φ.continuous.tendsto (φ.symm u)
      filter_upwards [ht.eventually (hG u h h')] with w hw
      rw [φ.symm_apply_apply] at hw
      rw [hw, φ.symm_apply_eq, Complex.ext_iff]
      simp [eq_comm]
  have hu : min a b - 1 < a ∧ min a b - 1 < b := lt_min_iff.1 (sub_one_lt _)
  have hm : φ.symm ⟨x, min a b - 1⟩ ∈ A := ⟨_, ⟨rfl, hu.1⟩, rfl⟩
  have hM : Meets (.refl ℂ) G ν V (φ.symm ⟨x, min a b - 1⟩) := by
    refine (((hE _ rfl hu.1).frequently_ne (hAG hm)).and_eventually (hb _ rfl hu.2)).mono
      fun w hw => ⟨hw.1, hw.2.trans ?_⟩
    simp [V]
  refine (hM.eventually_eq S.dual_dual (image_id _) hA hAG (fun w hw => ⟨?_, hV w hw⟩) hm
    ⟨_, ⟨hz, hz'⟩, φ.symm_apply_apply z⟩).2
  obtain ⟨u, ⟨h, h'⟩, rfl⟩ := hw
  exact hE u h h'

end Skein.PlanarWebSignature
