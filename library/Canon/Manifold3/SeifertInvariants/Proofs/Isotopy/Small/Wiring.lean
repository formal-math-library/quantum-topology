/-
The small case from the step of the descent.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.GenusTwoSides
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Band
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Compress
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Count
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Curve
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Closed
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ClosedUncrossed
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Flip
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Framed
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Level
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.LevelSporadic
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Model
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridMain

/-!
# The small case from the step of the descent

The level with its sporadic triples, the curve, the pair and the descent are put into the
assembly of the small case, with the step of the descent as hypothesis.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopic_core_of_descentStep`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {hβ : ∀ i, 0 < β i} {I : SeifertSymbol} {ε : ℝ}

/-- **The small case, from the step of the descent.** -/
theorem exists_isotopic_core_of_descentStep (hI : I.IsNormalised)
    (hB : (B.fibration hβ).HasInvariants o I) (hsmall : I.IsSmallBase) (hβ2 : ∀ i, 2 ≤ β i)
    (hβ3 : ∀ i, i ≠ 0 → 3 ≤ β i) (hres : ∀ j, HasUnitResidue β b j → HasUnitResidue β b 0)
    (hs : B.IsSweep ε) (hε : ε ≤ 1 / 1000) (hg : IsSaddleProfile (SeifertBlocks.Sweep.profile ε))
    (f : M ≃ₜ M)
    (hstep : ∀ (L A A' E E' γ : Set M) (X : LevelBlocks o L A A') (D F : Set M),
      IsPairCurve L A A' E E' γ → X.IsReady E E' → X.IsFramed D F →
      (∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X →
        Y.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard) →
      (D ∩ E ∩ L).Nonempty →
      (∀ (Y : LevelBlocks o L A A') (D₁ F₁ : Set M), Y.IsReady E E' → Y.CoresIn X →
        Y.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E) →
      ∃ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsReady E E' ∧ X'.CoresIn X ∧
        X'.IsFramed D' F' ∧ (D' ∩ E ∩ L).encard < (D ∩ E ∩ L).encard) :
    ∃ V W : (B.fibration hβ).FibredTube, V.α = W.α ∧ ∃ k : M ≃ₜ M,
      Homeomorph.IsotopicThrough ⊤ k 1 ∧ k '' (f '' V.core) = W.core := by
  refine exists_isotopic_core_of_sweep hI hB hsmall hβ2 hs hres f
    (fun i hi => exists_isotopic_core_level hs f i (B.isBandMap_coreBand hβ (hβ2 i))
      fun Ψ hΨ hP => ?_)
    (fun i hi k _ => exists_sideDisc_disjoint hI hB hsmall hβ2 hβ3 hs hε hg f i hi k) ?_ ?_
    (fun hres => exists_isotopic_subset_torus_of_pair hs ⟨hε.trans (by norm_num), hg⟩ hβ2 hβ3 hres
      (fun _ _ _ X => LevelBlocks.exists_isFramed X) (fun _ _ _ X => X.exists_flip)
      (fun L A A' E E' γ X D F hp hr hX hd => hp.1.2.2.2.elim
        (fun hv => hr.2.elim (fun hc => X.liesAboutCore_of_disjoint_crossed hp hX hc hd)
          fun hn => X.liesAboutCore_of_disjoint_uncrossed hp hr hv hn hX hd)
        fun hc => X.liesAboutCore_of_disjoint_crossed hp hX hc hd)
      (fun _ _ _ _ _ _ X _ _ hp _ hX hv hd => X.liesAboutCore_of_disjoint_top hp hX hv hd)
      hstep)
  · by_cases hc : ∃ j, j ≠ i ∧ (β i = 4 ∧ β j = 2 ∨ β i = 3 ∧ (β j = 2 ∨ β j = 3))
    · obtain ⟨j, hj, hc⟩ := hc
      exact isImprovable_of_partner hI hB hsmall hβ2 hβ3 hs ⟨hε.trans (by norm_num), hg⟩ hi hj hc Ψ
        _ _ rfl rfl hP
    · exact isImprovable_of_returns hs i hP fun t ht htr hreg =>
        exists_returning_arc hI hB hsmall hβ2 hs ⟨hε.trans (by norm_num), hg⟩
          (hi.three_le (hβ3 1 (by decide))) (fun j hj hj' => hc ⟨j, hj, hj'⟩) Ψ ht htr hreg
  · intro i _ k hk t ht hkt A hA D hD hDd
    exact exists_curve_of_steps hI hB hsmall hs hβ2
      (fun t ht => hs.genusTwoSides hε hg ht) f i k hk ht hkt hA hD hDd
  intro W hW k hk t ht hsub hp hp' E E' hE hE' hd
  have hγ : k '' (f '' W.core) = f.trans k '' W.core := by rw [image_image]; rfl
  exact exists_isPair_of_sideDiscs hI hB hsmall hs hW (f.trans k) ht rfl rfl rfl hγ hsub hp
    (hs.genusTwoSides hε hg ht) hE hE' hd

end Manifold3.SeifertIsotopy

end
