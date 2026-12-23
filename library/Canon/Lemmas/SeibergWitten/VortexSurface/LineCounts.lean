/-
The numbers of the flow lines of rigid currents.
-/
import Canon.Lemmas.MonopoleFloer.ModTwo.Counts
import Canon.Lemmas.MonopoleFloer.Stable.Trajectories
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath

/-!
# The numbers of the flow lines of currents

For flat data of a contact form and large perturbations each rigid current has one flow line, also
for regular data nearby.  So these data have as many trajectories as there are currents.  With signs
this is a statement over the integers, and modulo two no signs are seen.

## Main definitions

* `SeibergWitten.VortexSurface.HasLineCounts R o d Γ`: over the ring `R`, the signed numbers of the
  flow lines are those of the currents.
* `SeibergWitten.VortexSurface.IsCurveCount`: a matrix of curves counts trajectories.

## Main result

* `SeibergWitten.VortexSurface.hasLineCounts_modTwo`: the numbers modulo two.
-/

open EmbeddedContact FarFloer.Taubes Filter MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The critical classes `w m` of the datum `D` belong to the generators `m` of action `A m` at most
`L`. They have representatives of degree `k m` and of nearly this energy, and all monopoles of
energy at most `L` represent one of them. Over the ring `R` the signed numbers of trajectories from
`w m` to `w p` are `n p m`, up to the signs `ε` of the generators. -/
structure IsCurveCount {R G : Type*} [CommRing R] (A : G → ℝ) (n : G → G → R) (k : G → ℤ) (L η : ℝ)
    (D : SliceDatum) (d : D.OrientationData) (E : MonopoleFloer.Field D.Slice → ℝ)
    (w : G → D.BlownUpClass) (ε : G → Rˣ) : Prop where
  injOn : Set.InjOn w {m | A m ≤ L}
  exists_isMonopole {m : G} (hm : A m ≤ L) :
    ∃ x, FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field D.perturbation x ∧
      (w m).IsRepresentedBy _ _ _ (blowUp D.frame x) ∧ D.HasDegree x (k m) ∧ |E x - A m| ≤ η
  exists_isRepresentedBy {x : MonopoleFloer.Field D.Slice}
    (hx : FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (h : E x ≤ L) : ∃ m, A m ≤ L ∧ (w m).IsRepresentedBy _ _ _ (blowUp D.frame x)
  integralRigid_eq {p m : G} (hp : A p ≤ L) (hm : A m ≤ L) :
    (integralRigid d (w m) (w p) : R) = ε p * ε m * n p m

variable [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {d : FarFloer.Taubes.OrientationData α J}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}

variable (o d Γ) in
/-- Over the ring `R` the signed numbers of the flow lines are those of the currents, up to a sign
for each monopole: for flat data of the contact form `α`, large perturbations `r` and regular data
near those of `r`. -/
def HasLineCounts (R : Type*) [CommRing R] : Prop :=
  ∀ {P : DataPath Y} {α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
    {L L₁ c : ℝ} {ι : Type} [Fintype ι] {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
    {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ},
    IsFlatPath P o α α' v L₁ T → L < L₁ → (∀ q : ι → ℕ, ∑ i, q i * (T i).period ≠ L) →
    IsZeroEnergy P α' v c → IsVortexFamily P α' v c T g x k →
    ∀ (C : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T)
      {z : Fin C.card → ℝ → ℝ → MonopoleFloer.Field Y},
      (∀ k, IsCurrentLine P α' v x (C.upper k) (C.lower k) (C.current k).toCurrent (z k)) →
      ∀ᶠ r in atTop, ∃ η > 0, ∀ {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
        (hq : IsTame (P.datum r).isLocalFrameOn (P.datum r).field q)
        (d' : ((P.datum r).perturb hq).OrientationData) {A : ℝ}
        {x' : GeneratorBelow α Γ L → MonopoleFloer.Field Y}
        {z' : Fin C.card → ℝ → MonopoleFloer.Field Y}
        {w : GeneratorBelow α Γ L → ((P.datum r).perturb hq).BlownUpClass},
        IsAdmissiblePerturbation (P.datum r).isLocalFrameOn (P.datum r).field q →
        ((P.datum r).perturb hq).IsRigidSystem A x' C.lower C.upper z' →
        (∀ m, (w m).IsRepresentedBy _ _ _ (blowUp (P.datum r).frame (x' m))) →
        (∀ k, IsNearPath (P.datum r).isLocalFrameOn (P.datum r).field η (z k r) (z' k) ∧
          ∀ t h, IsSmoothField h → fieldNorm (P.datum r).frame 0
            (fieldDerivative (q - fun _ => (P.form r, 0)) ![h] (z' k t)) ≤
              η * fieldNorm (P.datum r).frame 0 h) →
        ∃ ε : GeneratorBelow α Γ L → Rˣ, ∀ p m,
          (integralRigid d' (w m) (w p) : R) = ε p * ε m * integralCount d Γ p.1 m.1

/-- **Modulo two** the numbers of flow lines are those of the currents. -/
theorem hasLineCounts_modTwo : HasLineCounts o d Γ (ZMod 2) := by
  classical
  intro P α' v L L₁ c ι _ T g x k _ _ _ _ _ C z _
  refine .of_forall fun r => ⟨1, one_pos, fun {q} hq d' A x' z' w hqa hsys hw _ =>
    ⟨1, fun p m => ?_⟩⟩
  have h1 := hsys.bijOn_rigidTrajectories hqa (hw m) (hw p)
  have h2 (k : Fin C.card) : ((C.current k).sign : ZMod 2) = 1 := by
    rcases Int.isUnit_iff.1 (C.current k).hasCurrentSign.1.1 with h | h <;> rw [h] <;> rfl
  rw [intCast_integralRigid hq hqa d', parity, ← h1.image_eq, h1.injOn.ncard_image, ← C.sum_sign,
    Int.cast_sum, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, nsmul_one,
    ← ncard_coe_finset, Finset.coe_filter_univ]
  simp [and_comm]

end SeibergWitten.VortexSurface
