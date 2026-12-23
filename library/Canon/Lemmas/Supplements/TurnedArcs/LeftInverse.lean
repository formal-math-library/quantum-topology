/-
The skein module of directed bands is a direct summand of the relative skein module.
-/
import Canon.Lemmas.Supplements.TurnedArcs.Directions
import Canon.Lemmas.Supplements.TurnedArcs.Flip
import Canon.Lemmas.FurtherNotions.LinkDirections.Turn
import Canon.Lemmas.FurtherNotions.TransverseEnds.Signs

/-!
# The skein module of directed bands in the relative skein module

The rectangles of a relative framed link are turned by half turns to rectangles which respect given
directions of the framed points.  If their number is even, the half turns are full turns in all, and
each of them multiplies the class by `-A³`.  Without these factors the class does not depend on the
half turns.  So there is a linear map from the relative skein module to the skein module of directed
bands.

## Main results

* `Supplements.TurnedArcs.exists_leftInverse`: a linear map from the relative skein module to the
  skein module of directed bands which keeps the classes of the links that respect the directions.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **The class without the factors of the full turns.**  For every choice `δ` of directions of the
framed points there is a linear map from the skein module of the bands which respect `δ` to the
skein module for the given directions.  On a relative framed link whose rectangles, turned by `2 r`
half turns, have the class `x` it has the value `(-A³)⁻ʳ x`, and it vanishes on the links whose
rectangles are turned by an odd number of half turns. -/
theorem exists_linearMap_straighten (hE : Module.finrank ℝ E = 3) (hξ : IsFramedPoints I N ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) {δ : Fin k → ℝ}
    (hδ : ∀ i, |δ i| = 1) :
    ∃ f : Directed.RelSkeinModule o N (fun i t => ξ i (δ i * t)) R A →ₗ[R]
        Directed.RelSkeinModule o N ξ R A,
      ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W},
        IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a → ∃ (z : ℤ) (y : _),
          IsTurned o N ξ R A b a z y ∧ ∀ (r : ℤ) (x : Directed.RelSkeinModule o N ξ R A),
            (IsTurned o N ξ R A b a (2 * r) x →
              f (Directed.RelSkeinModule.mk o N _ R A (bandSet b ∪ arcSet a)) =
                (((-(A ^ 3)) ^ (-r) : Rˣ) : R) • x) ∧
            (IsTurned o N ξ R A b a (2 * r + 1) x →
              f (Directed.RelSkeinModule.mk o N _ R A (bandSet b ∪ arcSet a)) = 0) := by
  obtain ⟨g, hg⟩ := exists_linearMap_isTurned o hE hξ R A hδ
  generalize (Finset.univ.filter fun i => δ i = -1).card = c at hg
  obtain ⟨q, hq⟩ | ⟨q, hq⟩ := c.even_or_odd
  · refine ⟨(((-(A ^ 3)) ^ (-(q : ℤ)) : Rˣ) : R) • g, fun {n m b a} h => ⟨_, _, hg h, fun r x =>
      ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
    · obtain ⟨r', hr, rfl⟩ := (hg h).unique hE hξ h hx
      rw [LinearMap.smul_apply, smul_smul, ← Units.val_mul, ← zpow_add]
      congr 3
      omega
    · obtain ⟨r', hr, -⟩ := (hg h).unique hE hξ h hx
      omega
  · refine ⟨0, fun {n m b a} h => ⟨_, _, hg h, fun r x => ⟨fun hx => ?_, fun hx => rfl⟩⟩⟩
    obtain ⟨r', hr, -⟩ := (hg h).unique hE hξ h hx
    omega

/-- **The relative skein module maps back to the skein module of directed bands.** -/
theorem exists_leftInverse (hE : Module.finrank ℝ E = 3) (hξ : IsFramedPoints I N ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ P : RelSkeinModule o N ξ R A →ₗ[R] Directed.RelSkeinModule o N ξ R A,
      ∀ L, IsRelLink I N ξ L → Directed.IsRelLink I N ξ L →
        P (RelSkeinModule.mk o N ξ R A L) = Directed.RelSkeinModule.mk o N ξ R A L := by
  classical
  choose! f hf using fun (δ : Fin k → ℝ) (hδ : ∀ i, |δ i| = 1) =>
    exists_linearMap_straighten hE hξ o R A hδ
  obtain ⟨P, hP⟩ := RelSkeinModule.exists_linearMap_of_signs hξ f fun δ δ' hδ hδ' L _ hL hL' => by
    obtain ⟨n, m, b, a, hp, rfl⟩ := hL
    obtain ⟨σ, hσ, hj⟩ := FurtherNotions.LinkDirections.exists_turn hξ hδ hδ' hp hL'
    have hp' := FurtherNotions.LinkDirections.isRelLinkParam_turn hξ hδ hp hσ hj
    obtain ⟨z, x, hx, h⟩ := hf δ hδ hp
    obtain ⟨-, -, -, h'⟩ := hf δ' hδ' hp'
    rw [arcSet_turn _ hσ] at h'
    have hx' := hx.flip hp hσ
    obtain ⟨r, rfl | rfl⟩ := z.even_or_odd'
    · rw [(h r x).1 hx, (h' r x).1 hx']
    · rw [(h r x).2 hx, (h' r x).2 hx']
  refine ⟨P, fun L hL h => ?_⟩
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  have hp' : IsRelLinkParam I N (fun i t => ξ i ((fun _ => 1 : Fin k → ℝ) i * t)) b a := by
    simpa using hp
  obtain ⟨-, -, -, h⟩ := hf (fun _ => 1) (fun _ => abs_one) hp'
  rw [hP (fun _ => 1) (fun _ => abs_one) _ hL ⟨n, m, b, a, hp', rfl⟩, (h 0 _).1 (isTurned_mk hp)]
  simp

end Supplements.TurnedArcs
