import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PushOff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Linking numbers are invariants of isotopy
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- A composite with a change of parameter that preserves the circle is periodic. -/
lemma periodic_comp_circleReparam {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1)
    (h : CircleReparam) : Function.Periodic (fun t => f (h.toFun t)) 1 := fun t => by
  simp [h.map_add_one, hf _]

/-- The path of reparametrisations from the identity to `h`. -/
def CircleReparam.path (h : CircleReparam) (u : ℝ) : CircleReparam where
  toFun t := (1 - Real.smoothTransition u) * t + Real.smoothTransition u * h.toFun t
  smooth := (contDiff_const.mul contDiff_id).add (contDiff_const.mul h.smooth)
  deriv_pos t := by
    have hd : deriv (fun t => (1 - Real.smoothTransition u) * t +
        Real.smoothTransition u * h.toFun t) t =
        1 - Real.smoothTransition u + Real.smoothTransition u * deriv h.toFun t := by
      simpa [Pi.add_def] using (((hasDerivAt_id t).const_mul (1 - Real.smoothTransition u)).add
        ((h.differentiable t).hasDerivAt.const_mul _)).deriv
    rw [hd]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases eq_or_lt_of_le h1 with e | e
    · rw [e]; linarith [h.deriv_pos t]
    · nlinarith [h.deriv_pos t]
  map_add_one t := by rw [h.map_add_one]; ring

lemma CircleReparam.contDiff_path (h : CircleReparam) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (h.path p.1).toFun p.2 :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (h.smooth.comp contDiff_snd))

/-- The data of an isotopy of links carry the pairwise linking numbers along. -/
theorem Link.linkingNumber_eq_of_isotopy {L L' : Link}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (g : Fin L.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t))
    {i j : Fin L.numComponents} (hij : i ≠ j) :
    L'.linkingNumber (e.injective.ne hij) = L.linkingNumber hij := by
  have hc : ∀ {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ (Function.uncurry f) →
      Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧ Continuous fun p : ℝ × ℝ => deriv (f p.1) p.2 :=
    fun hf => ⟨hf.continuous, (contDiff_deriv_snd hf).continuous⟩
  have hA : ∀ k, ContDiff ℝ ∞ (Function.uncurry fun u t => ψ.toFun u (L.curve k t)) := fun k =>
    ψ.smooth.comp (contDiff_fst.prodMk ((L.smooth k).comp contDiff_snd))
  have hB : ∀ k, ContDiff ℝ ∞
      (Function.uncurry fun u t => L'.curve (e k) (((g k).path u).toFun t)) := fun k =>
    (L'.smooth _).comp (g k).contDiff_path
  have hdA : ∀ u, AreDisjointLoops (fun t => ψ.toFun u (L.curve i t))
      fun t => ψ.toFun u (L.curve j t) := fun u =>
    ⟨((hA i).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      ((hA j).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      (L.periodic i).comp _, (L.periodic j).comp _,
      fun s t e => hij (L.eq_imp i j s t (by simpa [ψ.left_inv] using congrArg (ψ.invFun u) e)).1⟩
  have hdB : ∀ u, AreDisjointLoops (fun t => L'.curve (e i) (((g i).path u).toFun t))
      fun t => L'.curve (e j) (((g j).path u).toFun t) := fun u =>
    ⟨((hB i).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      ((hB j).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      periodic_comp_circleReparam (L'.periodic _) _,
      periodic_comp_circleReparam (L'.periodic _) _,
      fun s t e' => hij (e.injective (L'.eq_imp _ _ _ _ e').1)⟩
  have h1 := gaussLinkingIntegral_eq_of_homotopy (hc (hA i)).1 (hc (hA i)).2 (hc (hA j)).1
    (hc (hA j)).2 hdA 0 1
  have h2 := gaussLinkingIntegral_eq_of_homotopy (hc (hB i)).1 (hc (hB i)).2 (hc (hB j)).1
    (hc (hB j)).2 hdB 0 1
  simp only [ψ.map_zero, H] at h1
  simp only [CircleReparam.path, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero,
    sub_self, one_mul, zero_mul, add_zero, zero_add] at h2
  apply Int.cast_injective (α := ℝ)
  simp only [Link.linkingNumber, linkingNumber_cast]
  exact h2.trans h1.symm

/-- The pairwise linking numbers are carried along by an isotopy of links. -/
theorem Link.IsIsotopic.exists_linkingNumber_eq {L L' : Link} (hL : L.IsIsotopic L') :
    ∃ e : Fin L.numComponents ≃ Fin L'.numComponents,
      ∀ i j (h : i ≠ j), L'.linkingNumber (e.injective.ne h) = L.linkingNumber h :=
  let ⟨e, ψ, g, H⟩ := hL
  ⟨e, fun _ _ h => Link.linkingNumber_eq_of_isotopy e ψ g H h⟩

end Canon
