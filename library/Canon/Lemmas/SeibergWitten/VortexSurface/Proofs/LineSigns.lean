/-
The signs of the flow lines of rigid currents.
-/
import Canon.Lemmas.MonopoleFloer.Stable.SignedCount
import Canon.Lemmas.SeibergWitten.VortexSurface.LineCounts
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.SignedLines
import Canon.Lemmas.SeibergWitten.VortexSurface.RegularSigns

/-!
# Signs of the flow lines of currents

For flat data of a contact form and large perturbations, each rigid current has one flow line. For
regular data nearby, the official sign of this line is that of the current, up to a sign for each
monopole.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.eventually_isSignOf_iff`
* `SeibergWitten.VortexSurface.hasLineCounts_int`: the signed numbers of the flow lines.
-/

open EmbeddedContact Filter MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}
  {d : FarFloer.Taubes.OrientationData α J}

/-- **The signs of the flow lines** of regular data nearby are those of the currents, up to a sign
for each monopole. -/
theorem IsFlatPath.eventually_isSignOf_iff (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (hL' : ∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L) (hc : IsZeroEnergy P α' v c)
    (hx : IsVortexFamily P α' v c T g x k) (hJ : IsRegularStructure α J)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)
    {z : Fin R.card → ℝ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ k, IsCurrentLine P α' v x (R.upper k) (R.lower k) (R.current k).toCurrent (z k)) :
    ∀ᶠ r in atTop, ∃ η > 0, ∀ {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (hq : IsTame (P.datum r).isLocalFrameOn (P.datum r).field q)
      (d' : ((P.datum r).perturb hq).OrientationData) {A : ℝ}
      {x' : GeneratorBelow α Γ L → MonopoleFloer.Field Y}
      {z' : Fin R.card → ℝ → MonopoleFloer.Field Y}
      {w : GeneratorBelow α Γ L → ((P.datum r).perturb hq).BlownUpClass},
      IsAdmissiblePerturbation (P.datum r).isLocalFrameOn (P.datum r).field q →
      ((P.datum r).perturb hq).IsRigidSystem A x' R.lower R.upper z' →
      (∀ m, (w m).IsRepresentedBy _ _ _ (blowUp (P.datum r).frame (x' m))) →
      (∀ k, IsNearPath (P.datum r).isLocalFrameOn (P.datum r).field η (z k r) (z' k) ∧
        ∀ t h, IsSmoothField h → fieldNorm (P.datum r).frame 0
          (fieldDerivative (q - fun _ => (P.form r, 0)) ![h] (z' k t)) ≤
            η * fieldNorm (P.datum r).frame 0 h) →
      ∃ ε : GeneratorBelow α Γ L → ℤˣ, ∀ k s,
        d'.IsSignOf (fun γ β => IsRigidBorder (P.datum r).isLocalFrameOn (P.datum r).field q γ β ∧
            β.m = 0) (w (R.lower k)) (w (R.upper k))
          (unparametrisedOrbit (P.datum r).isLocalFrameOn (P.datum r).field fun t =>
            blowUp (P.datum r).frame (z' k t)) s ↔
          s = ε (R.upper k) * ε (R.lower k) * (R.current k).sign := by
  borelize Y
  obtain ⟨δ, a, F, F', ζ, ha, hF, hS⟩ := hP.exists_isSignedSystem hα hn hL hL' hc hx hJ R hz
  choose χ b s₀ hS using hS
  filter_upwards [eventually_all.2 hS, eventually_all.2 fun k => (hz k).eventually_isLineBetween,
    eventually_all.2 fun k => hx.eventually_isMonopole (R.lower k),
    eventually_all.2 fun k => hx.eventually_isMonopole (R.upper k)] with r hS hz hx₀ hx₁
  exact SliceDatum.exists_isSignOf_iff_of_isSignedSystem (D := P.datum r) rfl (fun _ => trivial)
    (fun k => (hx₀ k).1.smooth) (fun k => (hx₁ k).1.smooth)
    (fun k => (hz k).1.imp fun g h => ⟨h.1, h.2.1⟩) hP.isReebFrame.contMDiff
    hP.isReebFrame.dotProduct_self ha hF fun k =>
      have ⟨g, hg, t₀, K, 𝒮, h⟩ := hS k
      ⟨g, hg, t₀, s₀ k, K, χ k, b k, 𝒮, h⟩

/-- **The signed numbers of the flow lines** are those of the currents. -/
theorem hasLineCounts_int (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
    (hJ : IsRegularStructure α J) : HasLineCounts o d Γ ℤ := by
  classical
  intro P α' v L L₁ c ι _ T g x k hP hL hL' hc hx C z hz
  filter_upwards [hP.eventually_isSignOf_iff hα hn hL hL' hc hx hJ C hz] with r ⟨η, hη, hs⟩
  refine ⟨η, hη, fun {q} hq d' A x' z' w hqa hsys hw h => ?_⟩
  obtain ⟨ε, hε⟩ := hs hq d' hqa hsys hw h
  refine ⟨ε, fun p m => ?_⟩
  rw [Int.cast_id, Int.cast_id, hsys.integralRigid_eq hqa (hw m) (hw p)
    (s := fun i => ε p * ε m * (C.current i).sign) fun i hi hi' n => hi ▸ hi' ▸ hε i n,
    ← C.sum_sign, Finset.mul_sum, ← finsum_mem_coe_finset, Finset.coe_filter_univ]
  simp only [and_comm]

end SeibergWitten.VortexSurface
