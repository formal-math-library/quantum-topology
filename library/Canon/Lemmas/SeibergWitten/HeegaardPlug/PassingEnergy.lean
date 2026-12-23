/-
Lines for a field that does not move which pass a page outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide

/-!
# Lines that pass a page

We consider solutions for larger and larger multiples of a field that does not move, which pass a
page outside the plug. Off the handles and the lines behind the pages they solve the equations for
the field of the plug, and their energies in unit intervals of time are at most a multiple of the
strength of the field.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.PassesPage.exists_forall_isFieldSequence`
* `SeibergWitten.HeegaardPlug.IsAligning.exists_integral_energyDensity_le_page`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set Topology
open SymmetricProductSpace
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {d : M → Fin 3 → ℝ} {ε₀ D R : ℝ}
  {x : SymmetricProductSpace S g} {k : ℕ}

namespace PathSequence.PassesPage

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {ε : ℝ}
  {Q : PathSequence o} (h : Q.PassesPage F A d ε₀ D R x k) (hAF : Disjoint A (F.inner ε))
include h hAF

omit [T2Space M] [RiemannSurface S] in
/-- Lines that pass a page solve the equations over the pages, outside the plug and near the short
orbit. -/
theorem eventually_isPathOn_inner : ∀ᶠ i in atTop, ∀ S, LargeField.IsPathOn (Q.field i).isFrame
    (fun y => (Q.field i).vector (Q.direction y) y) (Q.field i).field 0 (Q.strength i) D S
      (F.inner ε) (Q.path i) := by
  filter_upwards [h.eventually_isPathOn, Q.tendsto_strength.eventually_ge_atTop 0] with i hi hr S
  exact (hi (max S 1)).mono hr le_rfl hAF.subset_compl_left (le_max_left S 1) (by simp)

/-- **Lines that pass a page** are exact lines for one field, with any moves of the times. -/
theorem exists_forall_isFieldSequence (hFA : F.handles ⊆ A)
    (hp : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.IsProductAt F.height F.page q)
    (hD : IsPlugDiagram a b c T) (hε : ε < 3 / 8) (hF : F.IsFine ε₀)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) :
    ∃ N, ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ), (∀ i, N ≤ φ i) →
      IsFieldSequence F (F.inner ε)ᶜ ε D ((Q.comp hφ).shift s) :=
  HeegaardPlug.exists_forall_isFieldSequence h.field_eq (hAF.mono_left hFA) hp
    (h.eventually_isPathOn_inner hAF) hD hε hF hx hx h.eventually_isNearLabel

end PathSequence.PassesPage

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {w δ₀ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The lines for a static field that pass a page** are exact lines for the field of the plug off
the set `A n`, where the two fields agree. Their energy in unit intervals of time is at most a
multiple of the strength. -/
theorem IsAligning.exists_integral_energyDensity_le_page (hA : IsAligning F w A P ν ε δ δ₀)
    (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hw : 0 < w)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (k : ℕ)
    (hfine : (F 0).IsFine ε₀) (C D R : ℝ) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      ∀ ⦃v : (y : M) → TangentSpace (𝓡 3) y⦄ ⦃x' : Fin g ⊕ Fin g → ℝ⦄ ⦃G : ExactField o⦄,
        direction N.isFrame v = d → (∀ j, P j (x' j) ∈ points x ∧ |x' j| ≤ C) → N.IsStill η x' G →
      ∀ ⦃z : ℕ → ℝ → MonopoleFloer.Field M⦄ ⦃Q : PathSequence o⦄,
        Q.PassesPage (F n) (A n) d ε₀ D R x k →
        (∀ i, Q.path i = MovingPath.scaledPath (Q.strength i) (z i)) →
        (∀ i, IsFlowOn N.isFrame v (fun _ _ => (Q.strength i • G.field, 0)) univ (z i)) →
        (∀ i s t, s ≤ t →
          ∫ t in s..t, fieldNorm N.frame 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D * Q.strength i) →
        A n ⊆ ((F n).inner (ε n))ᶜ ∧
        LargeField.IsSameOn N.isFrame (F n).isFrame v (fun y => (F n).vector (Q.direction y) y)
          G.field (F n).field (A n)ᶜ ∧
        (∃ N₀, ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ), (∀ i, N₀ ≤ φ i) →
          IsFieldSequence (F n) ((F n).inner (ε n))ᶜ (ε n) D ((Q.comp hφ).shift s)) ∧
        ∃ C, ∀ᶠ i in atTop, ∀ t, ∫ p in Icc t (t + 1) ×ˢ univ, MovingPath.energyDensity N.isFrame v
          (fun _ => Q.strength i • G.field) (z i) p.1 p.2 ∂(volume.prod (frameVolume N.frame)) ≤
            C * Q.strength i := by
  have h1 : HoldsForFineFields F w A P ν ε δ fun {n _ H μ B} _ _ =>
      (∀ q ∈ (F n).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
        (F n).IsProductAt (F n).height (F n).page q) ∧
      Disjoint (A n) ((F n).inner (ε n)) ∧ ε n < 3 / 8 ∧ 0 < μ ∧ H.radius 0 < B := by
    refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    filter_upwards [hA.eventually_isProductAt, hA.eventually_disjoint_inner hF hD hshort
      (hA.eventually_isProductAt.mono fun n h q hq hq2 => (h q hq hq2).1),
      hA.tendsto.eventually_lt_const (show (0 : ℝ) < 3 / 8 by norm_num)] with n h1 h2 h3
    rw [← hF.page_eq n, ← hF.height_eq n] at h1
    refine .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
      .of_forall fun _ => ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ N hN
      using ⟨fun q hq hq2 => (h1 q hq hq2).2, h2, h3, hμ, hB⟩
  refine ((h1.and (hA.holds_isGuided_const hD hw one_pos one_pos (C := fun _ => |C|)
    fun _ => abs_nonneg C)).and ((hA.holds_runsForward hF hD hw hshort).and
      (hF.exists_eventually_integral_energyDensity_le_of_runsForward hD hw hA ht hpos hshort))).mono
        fun {n _ _ _ _} η N _ h => ?_
  obtain ⟨⟨⟨hprod, hdis, hε, hμ, hB⟩, K, hK⟩, hrun, henergy⟩ := h
  intro v x' G hv hx' hG z Q hQ hQz hflow hE
  obtain ⟨-, hmove, hguid⟩ := hK x x' G hx (fun j => ⟨(hx' j).1, (hx' j).2.trans (le_abs_self C)⟩)
    hG
  have hfine' := (hF.isFine_iff n).2 hfine
  refine ⟨hdis.subset_compl_right, ⟨(hA.isClosed n).isOpen_compl, fun y hy => N.frame_eq y hy,
    fun y _ => ?_, fun y hy => ((hguid.eventually_field_eq_of_notMem hμ hy).self_of_nhds 0).trans
      (N.field_eq_of_notMem (hA.isClosed n) hB hy).1⟩, hQ.exists_forall_isFieldSequence hdis
      ((hA.handles_subset n).trans interior_subset) hprod hD hε hfine' hx, ?_⟩
  · have h2 : ∑ j, d y j ^ 2 = 1 := by simpa only [dotProduct, ← sq] using hd1 y
    rw [hv, hQ.direction_eq, (F n).direction_vector, h2, Real.sqrt_one, inv_one, one_smul]
  · obtain ⟨C', hC'⟩ := hrun hguid hmove
    obtain ⟨D', h3, -⟩ := hmove.exists_isMeanField_self (hguid.frame_eq 0)
    exact henergy N.isFrame hC' (by rwa [hv]) (by rwa [hv]) hQ.field_eq
      (hQ.eventually_isPathOn_inner hdis) hfine' hx hx hQ.eventually_isNearLabel (z := z) (s := 0)
      (fun _ => h3) (fun i t => by rw [hQz i, Pi.zero_apply, add_zero]) hflow hE

end SeibergWitten.HeegaardPlug
