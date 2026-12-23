/-
Orientations of the critical classes near a hill.
-/
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum

/-!
# Orientations near a hill

Orientations of the critical classes of a datum give orientations of their lifts to the data with
hills.  They are such that trajectories between lifts have the signs of the trajectories to which
they tend, and that the trajectory from the first to the second lift of an unstable class is
positive.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidSign`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsCutSign`: the signs of trajectories in the counts.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsOriented`: orientations of lifts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

section

variable (D : SliceDatum) (d : D.OrientationData) (a b : D.BlownUpClass)
  (P : Set (ℝ → BlownUp D.Slice)) (s : ℤ)

open Classical in
/-- The integer `s` is the sign of the rigid trajectory `P` in the counts. -/
def IsRigidSign : Prop :=
  if a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _ then
    d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
      IsCompleted γ β) a b P (borderParity (d.framing a) * s)
  else d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ β.m = 0)
    a b P s

open Classical in
/-- The integer `s` is the sign of the trajectory `P` in the counts of the zeros of `σ`. -/
def IsCutSign (σ : BlownUp D.Slice → ℂ) : Prop :=
  if a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _ then
    d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧
      IsCompleted γ β) a b P (-borderParity (d.framing a) * s)
  else d.IsSignOf (fun γ β => IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧ β.m = 0)
    a b P s

end

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (P : D.Push p σ k)

/-- The orientations `d'` of the lifts belong to those `d` of the classes in `Q`: trajectories of
the data with hills have the signs of the trajectories to which they tend, and those from the first
to the second lift of a class are positive. -/
structure Push.IsOriented (d : D.OrientationData) (d' : ∀ n, (P.datum n).OrientationData)
    (Q : Set D.BlownUpClass) (i j : ∀ n, D.BlownUpClass → (P.datum n).BlownUpClass) : Prop where
  isRigidSign_iff {a b : D.BlownUpClass} {y : ∀ n, (P.datum n).BlownUpClass}
    {γ : ℝ → BlownUp D.Slice} {γ' : ℕ → ℝ → BlownUp D.Slice} {T} : a ∈ Q → b ∈ Q →
    y = (fun n => i n b) ∨ b ∈ unstableClasses _ _ _ ∧ y = (fun n => j n b) →
    P.IsLiftable (fun n => i n a) y a b γ T →
    HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 1 →
    MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ →
    (∀ᶠ n in atTop, IsTrajectory _ _ _ (i n a) (y n) (γ' n)) → ∀ᶠ n in atTop, ∀ s,
      (P.datum n).IsRigidSign (d' n) (i n a) (y n)
        (unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) s ↔
      D.IsRigidSign d a b (unparametrisedOrbit D.isLocalFrameOn D.field γ) s
  isCutSign_iff {a b : D.BlownUpClass} {y : ∀ n, (P.datum n).BlownUpClass}
    {γ : ℝ → BlownUp D.Slice} {γ' : ℕ → ℝ → BlownUp D.Slice} {T} : a ∈ Q → b ∈ Q →
    y = (fun n => i n b) ∨ b ∈ unstableClasses _ _ _ ∧ y = (fun n => j n b) →
    P.IsLiftable (fun n => i n a) y a b γ T →
    HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 2 → σ (γ 0) = 0 →
    MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ →
    (∀ᶠ n in atTop, IsTrajectory _ _ _ (i n a) (y n) (γ' n) ∧ (P.cut n).1 (γ' n 0) = 0) →
    ∀ᶠ n in atTop, ∀ s,
      (P.datum n).IsCutSign (d' n) (i n a) (y n)
        (gaugeOrbit D.isLocalFrameOn D.field (γ' n)) s (P.cut n) ↔
      D.IsCutSign d a b (gaugeOrbit D.isLocalFrameOn D.field γ) s σ
  isRigidSign_iff_eq_one {a : D.BlownUpClass} {c : BlownUp D.Slice}
    {γ' : ℕ → ℝ → BlownUp D.Slice} : a ∈ Q ∩ unstableClasses _ _ _ → a.IsRepresentedBy _ _ _ c →
    MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' (fun _ => c) →
    (∀ᶠ n in atTop, IsTrajectory _ _ _ (i n a) (j n a) (γ' n)) → ∀ᶠ n in atTop, ∀ s,
      (P.datum n).IsRigidSign (d' n) (i n a) (j n a)
        (unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) s ↔ s = 1

end FurtherProofs.MonopoleKnot.SliceDatum
