/-
Links in thickened surfaces carried onto each other by maps of product form.
-/
import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Virtual.TwoMeridiansCoherent
import Canon.Lemmas.Virtual.UnorientedMoves

/-!
# Links carried by maps of product form

## Main results

* `Published3.orientedStablyEquivalent_of_map`: an orientation-preserving diffeomorphism of the
  surfaces that carries one oriented link onto another makes them stably equivalent.
-/

open scoped Manifold ContDiff
open Virtual Virtual.SurfaceLink Virtual.Witnesses

namespace Published3

/-- If `f × id` carries the oriented link of `P` onto that of `Q`, up to a renumbering `e` and a
reparametrization, for an orientation-preserving diffeomorphism `f` of the surfaces, then the two
oriented links are stably equivalent. -/
theorem orientedStablyEquivalent_of_map {P Q : SurfaceLink} (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S)
    (hf : P.orientation.Preserves Q.orientation f)
    {L : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) Q.n} (e : Fin Q.n ≃ Fin P.n)
    (hL : ∀ i t, L i t = (f (P.link (e i) t).1, (P.link (e i) t).2))
    (hr : L.IsReparametrization Q.link) : OrientedStablyEquivalent P Q := by
  have hn : P.n = Q.n := by simpa using (Fintype.card_congr e).symm
  set τ : Equiv.Perm (Fin Q.n) := (finCongr hn.symm).trans e.symm
  have hLτ : ∀ i t, L.reindex τ (Fin.cast hn i) t = (f (P.link i t).1, (P.link i t).2) := by
    intro i t
    have h1 : e (τ (Fin.cast hn i)) = i := e.apply_symm_apply _
    exact (hL _ t).trans (congrArg (fun j => (f (P.link j t).1, (P.link j t).2)) h1)
  have h₁ : ∀ i t, ((L.reindex τ i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun i t => by
    have h2 := hLτ (Fin.cast hn.symm i) t
    rw [Fin.cast_cast, Fin.cast_eq_self] at h2
    rw [h2]
    exact P.mem_interior _ t
  have hrep : (L.reindex τ).IsReparametrization Q.link :=
    (Knot.Link.isReparametrization_reindex L τ).symm.trans hr
  have h₂ : ∀ x : Q.S × unitInterval, ∃ i t, L.reindex τ i t ∈ connectedComponent x := fun x => by
    obtain ⟨i, t, hit⟩ := Q.meets x
    obtain ⟨σ, θ, hθ⟩ := hrep
    exact ⟨σ i, θ i t, (hθ i).2.2.2 t ▸ hit⟩
  exact .trans _ (Q.withLink (L.reindex τ) h₁ h₂) _ (.rel _ _ (Or.inr (Or.inl ⟨f, hn, hf, hLτ⟩)))
    (.rel _ _ (Or.inl ⟨Q.link, Q.mem_interior, Q.meets, hrep.equivalent, rfl⟩))

/-- The inversion of both coordinates of the torus, its rotation by half a turn. -/
noncomputable def torusInv : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) where
  toEquiv := (Equiv.inv Circle).prodCongr (Equiv.inv Circle)
  contMDiff_toFun := (contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_inv (𝓡 1) ∞)
  contMDiff_invFun := (contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_inv (𝓡 1) ∞)

/-- The rotation of the torus by half a turn preserves orientation. -/
theorem preserves_torusInv :
    Surface.torusOrientation.Preserves Surface.torusOrientation torusInv := by
  have h := Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
    Surface.reverses_circleOrientation_inv ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero)
    ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero)
  rw [Manifold.Orientation.neg_prod_neg] at h
  exact h

/-- Reversing all components at once does not turn two parallel circles over the longitude of the
torus into the same circles with one of them run backwards. -/
theorem not_orientedStablyEquivalent_reorient_twoMeridiansPair (b : Bool) :
    ¬ OrientedStablyEquivalent (twoMeridiansPair.reorient fun _ => b) twoMeridiansPairReversed := by
  intro h
  cases b
  · exact not_orientedStablyEquivalent_twoMeridiansPair_reversed h
  · have hinv : IsProductIsomorphic twoMeridiansPair (twoMeridiansPair.reorient fun _ => true) := by
      refine ⟨torusInv, rfl, preserves_torusInv, fun i t => ?_⟩
      revert i
      intro (i : Fin 3)
      fin_cases i
      · exact Prod.ext (Prod.ext inv_one.symm (Circle.exp_neg t)) rfl
      · exact Prod.ext (Prod.ext (Circle.exp_neg t) inv_one.symm) rfl
      · exact Prod.ext (Prod.ext (Circle.exp_neg t) (inv_neg_one).symm) rfl
    exact not_orientedStablyEquivalent_twoMeridiansPair_reversed
      (.trans _ _ _ (.rel _ _ (Or.inr (Or.inl hinv))) h)

end Published3
