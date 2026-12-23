/-
Data of monopole Floer theory with hills.
-/
import Canon.Lemmas.MonopoleFloer.CriticalKinds
import Canon.Lemmas.MonopoleFloer.Push.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Regular data with hills

A datum of monopole Floer theory for a torsion class has reducible critical points.  Next to it
there are data with hills.  All its critical points which matter in a range of degrees go over into
irreducible ones, which lie on the slopes of the hill and beyond.  Small further perturbations make
the data regular, and sections of the line bundle of a basepoint are made generic for them.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.degree`: the degree of a class, a spectral flow.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsHillFor`: the profiles of hills which suit a datum.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push`: a sequence of regular data with hills.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsRange`: sets of classes on and beyond the hill.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.disjoint_classes`: a critical class is irreducible,
  boundary stable or boundary unstable, but not two of these.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer
open FarTopology.InstantonClosed (boundedFlow diracL isFrameChange_one)
open SeibergWitten (direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- Sections of the line bundle of the basepoint `p` which depend smoothly on a parameter. -/
structure IsSectionFamily {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Y)
    (S : F → BlownUp Y → ℂ) : Prop where
  isBasepointSection (κ : F) : IsBasepointSection e (direction he u) p (S κ)
  contDiff (l : ℕ) (κ : (Fin l → ℝ) → F) (c : (Fin l → ℝ) → BlownUp Y) :
    ContDiff ℝ ∞ κ → IsSmoothPointFamily c → ContDiff ℝ ∞ fun x => S (κ x) (c x)

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The datum `D` with another perturbation. -/
abbrev perturb {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (h : IsTame D.isLocalFrameOn D.field q) : SliceDatum :=
  { D with perturbation := q, isTame := h }

/-- The classes of the critical points on the blow-up, reducible or not. -/
abbrev BlownUpClass : Type := MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation

/-- **A critical class has one kind.** -/
theorem disjoint_classes :
    Disjoint (irreducibleClasses D.isLocalFrameOn D.field D.perturbation) (stableClasses _ _ _) ∧
    Disjoint (irreducibleClasses D.isLocalFrameOn D.field D.perturbation) (unstableClasses _ _ _) ∧
    Disjoint (stableClasses D.isLocalFrameOn D.field D.perturbation) (unstableClasses _ _ _) :=
  MonopoleFloer.disjoint_classes D.contMDiff_field D.field_ne_zero D.isTame

/-- The degree of a critical class: the spectral flow from the extended Hessian at a representative
to the operator without a part of order zero. -/
def degree (a : D.BlownUpClass) : ℤ :=
  boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
    (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one)
    (D.zeroPart (Quot.out a).1.blowDown) 0

/-- The function `k` is the profile of a hill of height and depth at least `R`, and no critical
point on the boundary becomes degenerate or lies at the top or the end of the inner slope. -/
structure IsHillFor (R : ℝ) (k : ℝ → ℝ) : Prop where
  exists_isHillProfile : ∃ C K, R ≤ C ∧ R ≤ K ∧ IsHillProfile k C K
  rate_ne (c : BlownUp D.Slice) :
    IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c → c.radius = 0 →
      ∀ x ∈ ({0, 1 / 4, 1 / 2} : Set ℝ), rate D.isLocalFrameOn D.field D.perturbation c ≠ -k x

/-- Regular data which tend to `D`, with sections which are generic for them and tend to `σ`.  The
perturbations have hills of the profile `k`, whose radii tend to zero and which do not reach the
irreducible critical points.  They are made regular by small members of one family, which keep the
critical points and the Hessians there. -/
structure Push (p : D.Slice) (σ : BlownUp D.Slice → ℂ) (k : ℝ → ℝ) where
  /-- The radii of the hills. -/
  radius : ℕ → ℝ
  /-- The perturbations with hills. -/
  hill : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice
  isPush : IsPush D.frame k D.perturbation radius hill
  radius_le (n : ℕ) (c : BlownUp D.Slice) :
    IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c → 0 < c.radius → radius n ≤ c.radius
  /-- The family of the small perturbations. -/
  family : TameFamily D.isLocalFrameOn D.field (lp (fun _ : ℕ => ℝ) 1)
  /-- The parameters of the small perturbations. -/
  small : ℕ → lp (fun _ : ℕ => ℝ) 1
  tendsto_small : Tendsto small atTop (𝓝 0)
  isTame (n : ℕ) : IsTame D.isLocalFrameOn D.field (hill n + family.map (small n))
  isAdmissiblePerturbation (n : ℕ) :
    IsAdmissiblePerturbation D.isLocalFrameOn D.field (hill n + family.map (small n))
  isCriticalPoint_iff (n : ℕ) (c : BlownUp D.Slice) :
    IsCriticalPoint D.isLocalFrameOn D.field (hill n + family.map (small n)) c ↔
      IsCriticalPoint D.isLocalFrameOn D.field (hill n) c
  fieldDerivative_family {n : ℕ} {c : BlownUp D.Slice} {h : MonopoleFloer.Field D.Slice} :
    IsCriticalPoint D.isLocalFrameOn D.field (hill n) c → IsSmoothField h →
      fieldDerivative (family.map (small n)) ![h] c.blowDown = 0
  /-- The family of the sections. -/
  sections : lp (fun _ : ℕ => ℝ) 1 → BlownUp D.Slice → ℂ
  isSectionFamily : IsSectionFamily D.isLocalFrameOn D.field p sections
  sections_zero : sections 0 = σ
  /-- The parameters of the sections. -/
  parameter : ℕ → lp (fun _ : ℕ => ℝ) 1
  tendsto_parameter : Tendsto parameter atTop (𝓝 0)
  isGenericSection (n : ℕ) : IsGenericSection D.isLocalFrameOn D.field
    (hill n + family.map (small n)) p (sections (parameter n))

namespace Push

variable {D} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} (P : D.Push p σ k)

/-- The data with hills. -/
abbrev datum (n : ℕ) : SliceDatum := D.perturb (P.isTame n)

/-- The generic sections for the data with hills. -/
def cut (n : ℕ) : {σ : BlownUp (P.datum n).Slice → ℂ //
    IsGenericSection (P.datum n).isLocalFrameOn (P.datum n).field (P.datum n).perturbation p σ} :=
  ⟨P.sections (P.parameter n), P.isGenericSection n⟩

/-- The set `A` of classes lies on and beyond the inner slope, and it contains all classes there
whose rate without the hill is at most `R`. -/
def IsRange (R : ℝ) {n : ℕ} (A : Set (P.datum n).BlownUpClass) : Prop :=
  ∀ x : (P.datum n).BlownUpClass, ((∃ c, x.IsRepresentedBy _ _ _ c ∧ P.radius n / 2 ≤ c.radius ∧
      rate D.isLocalFrameOn D.field D.perturbation c ≤ R) → x ∈ A) ∧
    (x ∈ A → ∃ c, x.IsRepresentedBy _ _ _ c ∧ P.radius n / 2 ≤ c.radius)

end Push

end FurtherProofs.MonopoleKnot.SliceDatum
