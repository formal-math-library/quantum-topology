/-
The lists of a cut manifold on long necks from the limits of monopoles and the glued signs.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.LimitPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Data
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Finite

/-!
# The lists from limits and signs

Let a closed connected manifold be cut along at least one seam.  If, for the glued configurations
of all tuples, sequences of monopoles on growing necks approach one of the tuples after
conjugation and gauge, and the signs at the glued configurations are the products of the signs,
then the tuples list the monopoles of long necks.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.Neck.HasGluedLimits`: the limits of monopoles.
* `SeibergWitten.TorsionSide.TorusCut.Neck.HasGluedSigns`: the signs at glued configurations.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.hasTupleLists_of_limits_of_signs`: the lists.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Module Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [∀ a, ConnectedSpace (P a).carrier] [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  (N : C.Neck d)

/-- For the glued configurations of all tuples, sequences of monopoles on growing necks of a field
with the direction of the necks have subsequences which approach, after conjugation and gauge, the
configurations of a tuple with its structure. -/
def HasGluedLimits (h : C.IsMatched d r) (κ : M.carrier → Fin 3 → ℝ)
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (v : (∀ a, (d a).Zero) → M.Field) : Prop :=
  ∀ R hR F D N₀ j δ χ χ' ψ c, N.IsGluedTuples h p R hR F D N₀ j δ χ χ' ψ c →
  ∀ u : M.Field,
    (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) →
    (∀ x, u x ≠ 0) →
    (∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x) →
    ∀ (φ : ℕ → ℝ) (m : ∀ k, Configuration
      ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k)))),
      Tendsto φ atTop atTop →
      (∀ k, IsMonopole
        ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k))) u
        (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
          (cappedProfile (φ k))) (m k)) →
      ∃ (θ : ℕ → ℕ) (z : ∀ a, (d a).Zero) (g : ℕ → M.carrier → ℍ[ℝ])
        (q l : ∀ k, Configuration
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (θ k))))),
        StrictMono θ ∧ SmoothEulerStructure.Homologous (𝓡 3) (v z) u ∧
        (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (g k) ∧ (∀ x, normSq (g k x) = 1) ∧
          (∀ x, imQ (direction N.isFrame (v z) x) =
            star (g k x) * imQ (direction N.isFrame u x) * g k x) ∧
          (∀ᵐ x ∂frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (φ (θ k))) N.frame),
            ((q k).1 x).1 = (((m (θ k)).1 x).1.1 * g k x, ((m (θ k)).1 x).1.2 + conjugationForm
              ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (θ k))))
              u (g k) x)) ∧
          GaugeEquivalent
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (θ k))))
            (v z) (q k) (l k)) ∧
        Tendsto (fun k => ‖l k - c z (φ (θ k))‖) atTop (𝓝 0)

/-- At the glued configurations of every tuple the sign is `σ` times the product of the signs. -/
def HasGluedSigns (h : C.IsMatched d r)
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (v : (∀ a, (d a).Zero) → M.Field) (sgn : ∀ a, (d a).Zero → ℤ) (σ : ℤ) : Prop :=
  ∀ R hR F D N₀ j δ χ χ' ψ c, N.IsGluedTuples h p R hR F D N₀ j δ χ χ' ψ c →
  ∀ z, ∀ᶠ a in atTop, monopoleSign
    ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) (v z) (c z a) =
      σ * ∏ i, sgn i (z i)

/-- **The tuples list the monopoles**, given the limits and the signs. -/
theorem hasTupleLists_of_limits_of_signs (h : C.IsMatched d r) (hM : M.numEnds = 0)
    (hseam : 0 < C.numSeams) {nM : ℕ} {bM : Basis (Fin nM) ℤ M.H} (dM : M.Data bM)
    {m : ∀ a, (P a).H} (hm : ∀ a, (P a).IsCentre (m a)) {mM : M.H} (hmM : M.IsCentre mM) {s : M.H}
    (hs : 2 • s + mM = ∑ a, TorusManifold.mapH (C.incl a) (m a)) {β : M.H →+ ℤ}
    (hfinite : ∀ a k,
      {z | β (TorusManifold.mapH (C.incl a) ((d a).relClass (m a) z)) ≤ k}.Finite)
    {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
    (hκp : ∀ a z, κ (C.pushed d a z) = N.pieceForm a z)
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (hp : ∀ a z, Quot.mk _ (p a z) = z)
    (hpdir : ∀ a z x, 1 < (d a).exhaustion x →
      direction (d a).isFrame (p a z).1.1 x = direction (d a).isFrame (d a).endField x)
    (hplim : ∀ a z, Tendsto (fun x => (p a z).1.2 x - (d a).reference x)
      (comap (d a).exhaustion atTop) (𝓝 0))
    {v : (∀ a, (d a).Zero) → M.Field}
    (hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0)
    (hvU : ∀ z, ∀ x ∈ C.seamRegion d 1,
      direction N.isFrame (v z) x = direction N.isFrame N.field x)
    (hvdir : ∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
      direction (N.isFrame_piece a) (p a (z a)).1.1 x)
    (sgn : ∀ a, (d a).Zero → ℤ) (σ : ℤ)
    (hlim : N.HasGluedLimits h κ p v) (hsign : N.HasGluedSigns h p v sgn σ) :
    N.HasTupleLists h κ v sgn σ := by
  have : Nonempty ι := ⟨(C.side (⟨0, hseam⟩, false)).1⟩
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  obtain ⟨R, hR, F, D, N₀, j, δ, χ, χ', ψ, c, hg⟩ := N.exists_glued_tuples h p hpdir
  exact N.hasTupleLists_of_glued h hκ hκU hR hv hvU hg.contMDiff hg.jet_eq hg.cutoff
    hg.eventually_one hg.isGlued p hp hvdir hg.apply_pushed
    ((d a₀).strength_pos.trans_eq (h.strength_eq a₀)) hκp hg.reference_eq hpdir hplim
    (fun a z => form_eq_form_endField hseam a _)
    (N.finite_setOf_homologous_tuples h hM dM hm hmM hs hfinite p hp hv hvU hvdir) hg.tendsto_bound
    sgn σ
    (hlim R hR F D N₀ j δ χ χ' ψ c hg) (hsign R hR F D N₀ j δ χ χ' ψ c hg)

end SeibergWitten.TorsionSide.TorusCut.Neck

end
