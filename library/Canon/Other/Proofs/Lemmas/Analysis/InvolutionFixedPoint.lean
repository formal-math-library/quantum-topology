import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Isolated fixed points of involutions

At an isolated fixed point the derivative of a differentiable involution is minus the identity:
averaging linearises the involution there, so a fixed vector of the derivative would give nearby
fixed points.
-/

open Filter
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At an isolated fixed point the derivative of an involution of class `C^1` is `-1`. -/
theorem fderiv_eq_neg_id_of_involutive {f : E → E} {a : E} (hf : ContDiffAt ℝ 1 f a)
    (hinv : ∀ᶠ x in 𝓝 a, f (f x) = x) (ha : f a = a) (hiso : ∀ᶠ x in 𝓝 a, f x = x → x = a) :
    fderiv ℝ f a = -ContinuousLinearMap.id ℝ E := by
  set A := fderiv ℝ f a with hAdef
  have hA : HasStrictFDerivAt f A a := hf.hasStrictFDerivAt one_ne_zero
  have hAA : A.comp A = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt f A (f a) := ha.symm ▸ hA.hasFDerivAt
    have h2 := h1.comp a hA.hasFDerivAt
    exact h2.unique ((hasFDerivAt_id a).congr_of_eventuallyEq hinv)
  have hAA' : ∀ v, A (A v) = v := fun v => DFunLike.congr_fun hAA v
  -- the average `h` conjugates `f` to `A` near `a`
  set h : E → E := fun x => (1 / 2 : ℝ) • ((x - a) + A (f x - a)) with hh
  have hd : HasStrictFDerivAt h
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) a := by
    have := ((hasStrictFDerivAt_id a).sub_const a).add
      (A.hasStrictFDerivAt.comp a (hA.sub_const a))
    refine (this.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp [hAA', ← add_smul]
    norm_num
  have hconj : ∀ x, f (f x) = x → h (f x) = A (h x) := fun x hx => by
    simp only [hh, map_smul, map_add, hx, hAA']
    rw [add_comm]
  let e := hd.toOpenPartialHomeomorph h
  have hea : a ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hcoe : ⇑e = h := hd.toOpenPartialHomeomorph_coe
  refine ContinuousLinearMap.ext fun v => ?_
  show A v = -v
  suffices hw : v + A v = 0 from eq_neg_of_add_eq_zero_right hw
  set w := v + A v
  have hAw : A w = w := by simp [w, hAA', add_comm]
  have h0 : h a = 0 := by simp [hh, ha]
  -- the points over the line of `w` are fixed
  have ht : Tendsto (fun t : ℝ => e.symm (t • w)) (𝓝 0) (𝓝 a) := by
    have hs : e.symm 0 = a := by rw [← h0, ← hcoe]; exact e.left_inv hea
    have hc := (e.continuousAt_symm (x := 0)
      (by rw [← h0, ← hcoe]; exact e.map_source hea)).tendsto
    rw [hs] at hc
    exact hc.comp (Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ w))
  have hlim : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ w)
  have h0t : (0 : E) ∈ e.target := by rw [← h0, ← hcoe]; exact e.map_source hea
  have htarget : ∀ᶠ t : ℝ in 𝓝 0, t • w ∈ e.target :=
    hlim.eventually (e.open_target.mem_nhds h0t)
  have hsource : ∀ᶠ t : ℝ in 𝓝 0, f (e.symm (t • w)) ∈ e.source :=
    ((hf.continuousAt.tendsto.congr' EventuallyEq.rfl).comp ht).eventually
      (e.open_source.mem_nhds (ha.symm ▸ hea))
  obtain ⟨t, ⟨⟨⟨ht1, ht2⟩, ht3, ht4⟩, ht0⟩⟩ :=
    ((((htarget.and hsource).and (ht.eventually (hiso.and hinv))).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  set x := e.symm (t • w)
  have hx : h x = t • w := by rw [← hcoe]; exact e.right_inv ht1
  have hfx : f x = x := e.injOn ht2 (e.map_target ht1) (by
    rw [hcoe, hconj x ht4, hx, map_smul, hAw])
  have hxa : t • w = 0 := by rw [← hx, ht3 hfx, h0]
  exact (smul_eq_zero.1 hxa).resolve_left ht0

end Canon
