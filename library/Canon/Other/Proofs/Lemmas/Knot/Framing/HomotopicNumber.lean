import Canon.Other.Proofs.Lemmas.Knot.Framing
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber

/-!
# Homotopic framings have one framing number

The framing number of a component depends on its own framing only up to deformation.

## Main results

* `Canon.SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic`
-/

noncomputable section

namespace Canon.SpatialFramedLink

/-- Homotopic framings of one component have one framing number. -/
theorem framingNumber_eq_of_areFramingsHomotopic {G : Link}
    {v w : Fin G.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hv : ∀ i, IsFraming (G.curve i) (v i)} {hw : ∀ i, IsFraming (G.curve i) (w i)}
    {k : Fin G.numComponents} (h : AreFramingsHomotopic (G.curve k) (v k) (w k)) :
    framingNumber ⟨G, v, hv⟩ k = framingNumber ⟨G, w, hw⟩ k := by
  classical
  set u := Function.update v k (w k)
  have hu : ∀ i, IsFraming (G.curve i) (u i) := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · simpa [u] using hw i
    · simpa [u, hi] using hv i
  refine (framingNumber_eq_of_isotopy (F := ⟨G, v, hv⟩) (G := ⟨G, u, hu⟩) (Equiv.refl _) .refl
    (fun _ => .id) (fun i t => rfl) (fun i => ?_) k).symm.trans ?_
  · show AreFramingsHomotopic (G.curve i) _ (u i)
    simp only [AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.id_apply]
    rcases eq_or_ne i k with rfl | hi
    · simpa [u] using h
    · simpa [u, hi] using (hv i).homotopic_refl
  · refine congrArg round (congrArg (Filter.limUnder _) (funext fun a => congrArg
      (gaussLinkingIntegral (G.curve k)) (funext fun t => ?_)))
    simp [pushOff, u]

end Canon.SpatialFramedLink

end
