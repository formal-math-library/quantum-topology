import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfOpenArcs
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage

/-!
# Prescribed parameters on components of a link

Closed curves that lie apart on a link and run its way can be taken as its components: the link
keeps its points and the directions in which it runs along arcs.

## Main results

* `Canon.Link.exists_curves_eq`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Link

/-- A link has new parameters in which given closed curves on it, each with the direction of the
link at one point, are components. -/
theorem exists_curves_eq (K : Link) {κ : Type*} (c : κ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ k, ContDiff ℝ ∞ (c k)) (hp : ∀ k, Periodic (c k) 1) (hd : ∀ k t, deriv (c k) t ≠ 0)
    (hinj : ∀ k k' s t, c k s = c k' t → k = k' ∧ ∃ n : ℤ, t = s + n)
    (hsub : ∀ k, range (c k) ⊆ K.image)
    (hdir : ∀ k, ∃ i u s, K.curve i u = c k s ∧
      ∃ r : ℝ, 0 < r ∧ deriv (K.curve i) u = r • deriv (c k) s) :
    ∃ K' : Link, K'.image = K.image ∧ (∀ k, ∃ i, K'.curve i = c k) ∧
      ∀ γ I d, K.RunsAlong γ I d → K'.RunsAlong γ I d := by
  classical
  choose m hm using fun k => K.exists_subset_range (isPreconnected_range (hc k).continuous)
    (range_nonempty _) (hsub k)
  have hg : ∀ k, ∃ g : CircleReparam, ∀ t, c k t = K.curve (m k) (g.toFun t) := fun k => by
    obtain ⟨r, g, hg⟩ := exists_circleReparam (hc k) (K.smooth (m k)) (hp k) (K.periodic (m k))
      (hd k) (K.deriv_ne_zero (m k)) (fun s t h => (hinj k k s t h).2)
      (fun s t h => (K.eq_imp _ _ s t h).2) (hm k)
    cases r
    · exact ⟨g, fun t => by simpa using hg t⟩
    exfalso
    obtain ⟨i, u, s, e, ρ, hρ, hv⟩ := hdir k
    obtain ⟨w, hw⟩ := hm k ⟨s, rfl⟩
    obtain ⟨rfl, -⟩ := K.eq_imp _ _ _ _ (hw.trans e.symm)
    obtain ⟨n, hn⟩ := (K.eq_imp _ _ (g.toFun (-s)) u (by
      have := hg (-s)
      simp only [if_true, neg_neg] at this
      exact this.symm.trans e.symm)).2
    have hh := ((K.smooth (m k)).differentiable (by simp) (g.toFun (-s))).hasDerivAt.scomp s
      ((g.differentiable (-s)).hasDerivAt.comp s (hasDerivAt_neg s))
    have hf : (K.curve (m k) ∘ (g.toFun ∘ Neg.neg)) = c k := funext fun v => by
      simpa using (hg (-v)).symm
    have hper : deriv (K.curve (m k)) u = deriv (K.curve (m k)) (g.toFun (-s)) := by
      have : (fun v => K.curve (m k) (v + (n : ℝ))) = K.curve (m k) := funext fun v => by
        simpa using (K.periodic (m k)).int_mul n v
      rw [hn, ← deriv_comp_add_const (K.curve (m k)) (n : ℝ), this]
    rw [hf] at hh
    rw [hh.deriv, hper, smul_smul] at hv
    have h1 : (1 : ℝ) = ρ * (deriv g.toFun (-s) * -1) :=
      smul_left_injective ℝ (K.deriv_ne_zero (m k) (g.toFun (-s)))
        ((one_smul ℝ _).trans hv)
    nlinarith [g.deriv_pos (-s)]
  choose g hg using hg
  have hmi : Injective m := fun k k' h => by
    obtain ⟨t, ht⟩ := (g k').surjective ((g k).toFun 0)
    exact (hinj k k' 0 t (by rw [hg, hg, h, ht])).1
  set G : Fin K.numComponents → CircleReparam := fun i =>
    if h : ∃ k, m k = i then g h.choose else .id
  refine ⟨{ numComponents := K.numComponents
            curve := fun i t => K.curve i ((G i).toFun t)
            smooth := fun i => (K.smooth i).comp (G i).smooth
            periodic := fun i t => by simp only [(G i).map_add_one, K.periodic i _]
            deriv_ne_zero := fun i t e => by
              have h := ((K.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
                ((G i).differentiable t).hasDerivAt
              exact smul_ne_zero ((G i).deriv_pos t).ne' (K.deriv_ne_zero i _)
                (h.deriv.symm.trans e)
            eq_imp := fun a b s t e => by
              obtain ⟨rfl, n, hn⟩ := K.eq_imp a b _ _ e
              exact ⟨rfl, n, (G a).strictMono.injective (by rw [(G a).map_add_int, hn])⟩ },
    iUnion_congr fun i => ((G i).surjective.range_comp (K.curve i)), fun k => ⟨m k, funext fun t =>
      ?_⟩, fun γ I d hγ i u t ht e => ?_⟩
  · have h : ∃ k', m k' = m k := ⟨k, rfl⟩
    simp only [G, dif_pos h, hmi h.choose_spec, ← hg]
  · obtain ⟨r, hr, hv⟩ := hγ i ((G i).toFun u) t ht e
    have h := ((K.smooth i).differentiable (by simp) _).hasDerivAt.scomp u
      ((G i).differentiable u).hasDerivAt
    refine ⟨deriv (G i).toFun u * r, ?_, by rw [← smul_smul, ← hv]; exact h.deriv⟩
    cases d
    · simp only [Bool.false_eq_true, if_false] at hr ⊢
      exact mul_neg_of_pos_of_neg ((G i).deriv_pos u) hr
    · simp only [if_true] at hr ⊢
      exact mul_pos ((G i).deriv_pos u) hr

end Canon.Link

end
