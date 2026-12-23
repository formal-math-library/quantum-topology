/-
Homotopy invariance of the skein class at `A = -1`.
-/
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.Homotopy.Unframed

/-!
# Homotopy invariance of the skein class

At `A = -1` a twist of the framing does not change the class of a framed link in the skein module of
an oriented three-manifold.  So the class depends only on the free homotopy classes of the core
curves.

## Main results

* `Skein.Homotopy.mk_eq_of_isFraming`: two framings of the same cores have the same class.
* `Skein.Homotopy.mk_eq_of_hasCores_of_homotopic`: framed links with freely homotopic core
  curves have the same class at `A = -1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Framings do not matter at `A = -1`.**  Two framed links which are framings of the same
curves have the same class in the skein module at `A = -1`. -/
theorem mk_eq_of_isFraming [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] {n : ℕ} {c : Fin n → ℝ → M}
    {L L' : FramedLink I M} (h : IsFraming I L c) (h' : IsFraming I L' c) :
    SkeinModule.mk o R (-1) L = SkeinModule.mk o R (-1) L' := by
  obtain ⟨b, hb, hL, hbc⟩ := h
  obtain ⟨b', hb', hL', hbc'⟩ := h'
  obtain ⟨k, hk⟩ := exists_zpow_smul_mk_eq_of_core_eq o hE R (-1 : Rˣ) hb hb'
    (fun i s => (hbc' i s).trans (hbc i s).symm) hL hL'
  have h1 : (-((-1 : Rˣ) ^ 3)) = 1 := by
    rw [show ((-1 : Rˣ)) ^ 3 = -1 from by
      rw [pow_succ, pow_two, neg_one_mul, neg_neg, one_mul]]
    exact neg_neg 1
  rw [h1, one_zpow, Units.val_one, one_smul] at hk
  exact hk.symm

/-- **Homotopy invariance of the skein class at `A = -1`**: two framed links in an oriented
three-manifold whose core curves are freely homotopic, one by one, have the same class in the
skein module at `A = -1`. -/
theorem mk_eq_of_hasCores_of_homotopic [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] {k : ℕ}
    {L L' : FramedLink I M} {c c' : Fin k → C(Circle, M)} (hL : L.HasCores c)
    (hL' : L'.HasCores c') (h : ∀ i, (c i).Homotopic (c' i)) :
    SkeinModule.mk o R (-1) L = SkeinModule.mk o R (-1) L' :=
  IsUnframed.eq_of_homotopic (T := .id) (fun _ _ _ _ => mk_eq_of_isFraming o hE R) hE hL hL' h

end Skein.Homotopy
