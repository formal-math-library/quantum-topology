/-
The degrees of monopoles that move with the strength of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ComplexExists
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Stable.Flow
import Canon.Lemmas.MonopoleFloer.Stable.Monopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growing

/-!
# Degrees and the strength of the perturbation

Let the perturbation of the monopole equations be a multiple of a one-form.  If in some open region
there is only one monopole for each multiple, up to gauge transformations, and it is nondegenerate,
then it moves with the multiple, and its degree does not change, modulo the period of the degrees.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_degree_eq`: this statement.
* `SeibergWitten.HeegaardPlug.IsFieldPath.exists_forall_degree_eq`: the data of an exact field.
-/

open Filter Manifold MonopoleFloer Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The degrees of monopoles** that move with the multiple of a one-form do not change. -/
theorem exists_forall_degree_eq {D : SliceDatum} {v : D.Slice → Fin 3 → ℝ}
    (hv : ∀ r : ℝ, IsTame D.isLocalFrameOn D.field fun _ => (r • v, 0)) {R : ℝ}
    {L : ℝ → Set (MonopoleFloer.Field D.Slice)}
    (hL : ∀ r ≥ R, ∃ x ∈ L r, (D.perturb (hv r)).IsNondegenerate x ∧ ∀ y ∈ L r,
      IsStationary D.isLocalFrameOn D.field (fun _ => (r • v, 0)) y → ∃ g ∈ gaugeGroup D.Slice,
        gaugeField D.isLocalFrameOn D.field g x = y)
    (hLo : ∀ r ≥ R, ∀ x ∈ L r, IsSmoothField x → ∃ k, ∃ δ > 0, ∀ r' ≥ R, |r' - r| < δ → ∀ y,
      IsSmoothField y → fieldNorm D.frame k (y - x) < δ → y ∈ L r') {N : ℕ}
    (hN : D.HasDegreePeriod N) : ∃ d : ZMod N, ∀ r ≥ R, ∀ x ∈ L r,
      IsStationary D.isLocalFrameOn D.field (fun _ => (r • v, 0)) x → ∀ k,
        (D.perturb (hv r)).HasDegree x k → (k : ZMod N) = d := by
  choose! x hxL hx hxg using hL
  have hdeg (r : ℝ) (hr : r ≥ R) : ∃ k, (D.perturb (hv r)).HasDegree (x r) k :=
    exists_hasFlow (zeroPart_mem_symmOps (D := D.perturb (hv r)) (hx r hr).1.smooth)
  choose! d hd using hdeg
  -- the monopoles for one multiple have the same degree
  have h1 {r : ℝ} (hr : r ≥ R) {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
      (hq : IsTame D.isLocalFrameOn D.field q) (hqr : q = fun _ => (r • v, 0))
      {y : MonopoleFloer.Field D.Slice} (hy : y ∈ L r)
      (hys : IsStationary D.isLocalFrameOn D.field q y) {k : ℤ}
      (hk : (D.perturb hq).HasDegree y k) : (k : ZMod N) = d r := by
    subst hqr
    obtain ⟨g, hg, rfl⟩ := hxg r hr y hy hys
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
      (hN.perturb (hv r) _ _ _ g (hx r hr).1.smooth hg (hd r hr) hk)
  obtain ⟨Q, hQ⟩ := (show IsTame D.isLocalFrameOn D.field fun _ => (v, 0) by
    simpa using hv 1).exists_tameFamily
  -- it is locally constant
  have key (r : ℝ) (hr : r ∈ Ici R) : ∀ᶠ r' in 𝓝[Ici R] r, (d r : ZMod N) = d r' := by
    refine eventually_iff_seq_eventually.2 fun s hs => ?_
    obtain ⟨hs, hsR⟩ := tendsto_nhdsWithin_iff.1 hs
    have hε : Tendsto (fun n => s n - r) atTop (𝓝 0) := by simpa using hs.sub_const r
    obtain ⟨x', hx's, hx'x, hx'N, -⟩ :=
      IsNondegenerate.exists_tendsto (D := D.perturb (hv r)) (Q := Q) hε (hx r hr)
    obtain ⟨k, δ, hδ, h2⟩ := hLo r hr _ (hxL r hr) (hx r hr).1.smooth
    filter_upwards [IsNondegenerate.eventually_hasDegree (D := D.perturb (hv r)) (Q := Q) hε
      (hx r hr) hx's hx'x, hx'N, hsR, (hx'x k).eventually_lt_const hδ,
      (tendsto_zero_iff_norm_tendsto_zero.1 hε).eventually_lt_const hδ] with n h3 h4 h5 h6 h7
    refine h1 h5 _ ?_ (h2 _ h5 h7 _ (hx's n) h6) h4.1.toIsStationary (h3 _ (hd r hr))
    funext y
    change (r • v, 0) + Q.map (s n - r) y = _
    rw [hQ]
    simp [← add_smul]
  refine ⟨d R, fun r hr y hy hys k hk => (h1 hr (hv r) rfl hy hys hk).trans ?_⟩
  exact isPreconnected_Ici.induction₂ (fun a b => (d a : ZMod N) = d b) key
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hr self_mem_Ici

end FurtherProofs.MonopoleKnot.SliceDatum

open FurtherProofs.MonopoleKnot

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **The degrees of monopoles** that move with the strength of the perturbation do not change. -/
theorem IsFieldPath.exists_forall_degree_eq {o : Manifold.Orientation (𝓡 3) Y} {G : ExactField o}
    {Q : DataPath Y} (hQ : IsFieldPath Q G) {v : Y → Fin 3 → ℝ}
    (hv : ∀ r, IsTame (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
      fun _ => (r • v, 0)) {R : ℝ} {L : ℝ → Set (MonopoleFloer.Field Y)}
    (hL : ∀ r ≥ R, ∃ x ∈ L r, ((Q.opposite.datum r).perturb (hv r)).IsNondegenerate x ∧ ∀ y ∈ L r,
      IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
        (fun _ => (r • v, 0)) y → ∃ g ∈ gaugeGroup Y,
          gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field g x = y)
    (hLo : ∀ r ≥ R, ∀ x ∈ L r, IsSmoothField x → ∃ k, ∃ δ > 0, ∀ r' ≥ R, |r' - r| < δ → ∀ y,
      IsSmoothField y → fieldNorm (Q.opposite.datum 0).frame k (y - x) < δ → y ∈ L r') {N : ℕ}
    (hN : (Q.datum 0).HasDegreePeriod N) : ∃ d : ZMod N, ∀ r ≥ R, ∀ x ∈ L r,
      IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
        (fun _ => (r • v, 0)) x → ∀ k, (Q.opposite.datum r).HasDegree x k → (k : ZMod N) = d := by
  have hN' : (Q.opposite.datum 0).HasDegreePeriod N :=
    VortexSurface.hasPeriod_of_conjugate (h := 1) contMDiff_const (by simp) (fun y => by
      simp [DataPath.opposite]) hN
  have hf : Q.opposite.frame = fun _ => Q.opposite.frame 0 := funext fun t => by
    simp only [DataPath.opposite, hQ.frame_eq]
  generalize Q.opposite = P at *
  obtain ⟨frame, h1, h2, n, h3, h4, form, h5, h6⟩ := P
  obtain ⟨f, rfl⟩ : ∃ f, frame = fun _ => f := ⟨_, hf⟩
  obtain ⟨d, hd⟩ := SliceDatum.exists_forall_degree_eq hv hL hLo hN'
  exact ⟨d, fun r hr x hx hxs k hk => hd r hr x hx hxs k
    ((SliceDatum.hasDegree_iff_of_const rfl (hv r) hxs.smooth).2 hk)⟩

end SeibergWitten.HeegaardPlug
