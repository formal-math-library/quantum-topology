/-
The monopoles and flow lines of flat data form a rigid system.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionalDrop
import Canon.Lemmas.SeibergWitten.VortexSurface.LineEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.CurrentLine
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.LineLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.SameLine
import Canon.Lemmas.SeibergWitten.VortexSurface.UniqueLimits

/-!
# The rigid system of flat data

For large perturbations the monopoles of bounded energy belong to the generators of embedded contact
homology, and each rigid current has one flow line. Flow lines of flow at most one between the
monopoles converge to rigid currents, so there are no others.

## Main result

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isRigidSystem`
-/

open EmbeddedContact EmbeddedContact.Flat Filter FarFloer.Taubes Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}
  {d : FarFloer.Taubes.OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hL' : ∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L)
  (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k)
  (hJ : IsRegularStructure α J) (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)
include hα hn hP hL hL' hc hx hJ

/-- **The rigid system** of the monopoles and the flow lines, for large perturbations. -/
theorem IsFlatPath.exists_isRigidSystem : ∃ (D : ℝ)
    (z : Fin R.card → ℝ → ℝ → MonopoleFloer.Field Y),
    (∀ k, IsCurrentLine P α' v x (R.upper k) (R.lower k) (R.current k).toCurrent (z k)) ∧
    ∀ᶠ r in atTop, (P.datum r).IsRigidSystem (D * r) (x r) R.lower R.upper fun k => z k r := by
  have : Finite (GeneratorBelow α Γ L) :=
    have := (EmbeddedContact.finite_setOf_action_le hα hn L).to_subtype
    .of_injective (fun m => (⟨m.1.1, m.1.2.1.1, m.2.le⟩ :
      {q | Manifold3.IsOrbitSet α q ∧ EmbeddedContact.action α q ≤ L})) fun m m' h =>
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  obtain ⟨D, hD⟩ := hP.exists_functional_lt hα hn hx
  choose z hz hz' using hP.exists_isCurrentLine hα hn hL hL' hc hx hJ R
  refine ⟨D, z, hz, ?_⟩
  have h1 := eventually_all.2 hx.eventually_isMonopole
  have h2 : ∀ᶠ r in atTop, ∀ m, reebEnergy P α' c (x r m) < L :=
    eventually_all.2 fun m => (hx.tendsto_reebEnergy m).eventually_lt_const m.2
  have h3 : ∀ᶠ r in atTop, ∀ m m', ∀ g ∈ gaugeGroup Y,
      gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g (x r m) = x r m' → m = m' := by
    filter_upwards [h1, h2, hx.eventually_existsUnique] with r h1 h2 h3 m m' g hg h
    exact (h3 (x r m') (h1 m').1 (h2 m').le).unique ⟨g, hg, h⟩
      ⟨_, ⟨contMDiff_const, by simp⟩, gaugeField_one _⟩
  have h4 := eventually_all.2 fun k => (hz k).eventually_isLineBetween
  have h5 := hP.eventually_exists_tendsToField hα hn hL hc hx D
  have h6 : ∀ᶠ r in atTop, ∀ m p y, (∃ f ≤ 1, IsLineBetween P r (x r m) (x r p) f y) →
      (∀ t, (P.datum r).functional (x r m) ≤ (P.datum r).functional (y t) + D * r) →
        (∃ t, y t ≠ x r m) → ∃ k, IsSameLine P r y (z k r) := by
    refine eventually_all.2 fun m => eventually_all.2 fun p => ?_
    by_contra h
    obtain ⟨r, hr, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
    simp only [not_forall, exists_prop] at h
    choose y hy hyD hy0 hyz using h
    obtain ⟨φ, k, hφ, rfl, rfl, hk⟩ :=
      hP.exists_hasCurrentLimit hα hn hL hc hx hJ R hr hy hyD hy0
    obtain ⟨n, hn⟩ := (hz' k (r ∘ φ) (y ∘ φ) (hr.comp hφ.tendsto_atTop)
      (fun n => (hy (φ n)).imp fun _ h => h.2) hk).exists
    exact hyz _ ⟨k, hn⟩
  have h7 : ∀ᶠ r in atTop, ∀ i k, IsSameLine P r (z i r) (z k r) → i = k := by
    refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
    by_contra h
    obtain ⟨r, hr, h⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 h).and_eventually (h1.and (h3.and h4)))
    simp only [Classical.not_imp] at h
    obtain ⟨⟨g, hg, hl⟩, g', hg', hu⟩ := (h 0).1.1.exists_gaugeField_eq ((h 0).2.2.2 i).1
      ((h 0).2.2.2 k).1 ((h 0).2.1 _).1.smooth ((h 0).2.1 _).1.smooth
    have hl := (h 0).2.2.1 _ _ g hg hl
    have hu := (h 0).2.2.1 _ _ g' hg' hu
    have h8 (p m) (hp : R.upper i = p) (hm : R.lower i = m) :
        HasCurrentLimit P α' v r (fun n => z i (r n)) p.1.1 m.1.1 (R.current i).toCurrent := by
      subst hp hm
      exact (hz i).hasCurrentLimit r hr fun n => ((h n).2.2.2 i).1
    obtain ⟨a, ha⟩ := hP.exists_eq_translate
      (fun n => ((h n).2.2.2 k).1.choose_spec.2.1.smooth) (fun n => (h n).1.1)
      ((hz k).hasCurrentLimit r hr fun n => ((h n).2.2.2 k).1) (h8 _ _ hu.symm hl.symm)
    exact (h 0).1.2 (R.eq_of_toCurrent_eq i k a hu.symm hl.symm ha)
  filter_upwards [h1, h3, hD, h4, h5, h6, h7] with r h1 h3 hD h4 h5 h6 h7
  exact {
    isMonopole m := (h1 m).1
    isNondegenerate m := (h1 m).2.1
    eq_of_gaugeField hg h := h3 _ _ _ hg h
    functional_lt hg h := hD _ _ _ hg (by rw [h]; exact zero_le_one)
    isFlowLine k := (h4 k).1
    isRegularWithin k := (h4 k).2
    exists_tendsToField := h5 _ _
    existsUnique := by
      intro m m' g y hg hy hyD hf h0
      have hs := isSmoothField_slice hy.smooth
      have hF : Antitone fun t => (P.datum r).functional (y t) := fun s t hst =>
        SliceDatum.functional_le_of_isFlowOn hst ⟨hy.smooth, fun r _ => hy.flow r⟩
      have hg' := isSmoothField_gaugeField (SeibergWitten.contMDiff_direction
        (P.datum r).isLocalFrameOn (P.datum r).field (P.datum r).contMDiff_field
          (P.datum r).field_ne_zero) hg (h1 m').1.smooth
      obtain ⟨k, hk⟩ := h6 m m' y ⟨_, hf, g, hg, hy, rfl⟩ (fun t => hyD.trans
        (add_le_add_left (hF.le_of_tendsto ((P.datum r).tendsto_functional hs hg'
          ((tendsToField_iff (P.datum r).isLocalFrameOn hs hg').1 hy.tendsto_atTop)) t) _)) h0
      exact ⟨k, hk, fun i hi => h7 i k (IsSameLine.symm hi |>.trans hk)⟩ }

end SeibergWitten.VortexSurface
