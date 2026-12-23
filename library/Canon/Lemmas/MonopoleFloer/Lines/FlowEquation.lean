/-
The monopole equations of flows on moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LineFlows
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation

/-!
# The equations of flows on moving cylinders

A path of pairs on the slices of a moving cylinder which moves against the gradients is a monopole
in temporal gauge.  This file writes its equations in the frame of one slice, where the metric of
the cylinder is a change of the constant one.  So the theory of solutions for families of metrics
applies to such paths.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.stretchAlong`: the metric in the frame of one slice.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsLineFlow.equation_eq_zero`: the equations.
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable {D : SliceDatum} {G : D.metric.cylinder.Stretch}
  {A : ℝ → D.Slice → Matrix (Fin 3) (Fin 3) ℝ} (hG : ∀ p, G.toFun p = cylinderTurn (A p.1 p.2))
include hG

/-- A path of pairs in moving frames. -/
private theorem stretchPair_pathEquiv (z : ℝ → MonopoleFloer.Field D.Slice) :
    stretchPair G (D.pathEquiv (0, z)) =
      D.pathEquiv (0, fun t => (fun y => A t y *ᵥ (z t).1 y, (z t).2)) :=
  stretchPair_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hG 0 z

/-- Paths which move against the gradient solve the equations at a time at which the metric is that
of the cylinder. -/
private theorem equation_stretch_add_eq_zero
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × D.Slice => A p.1 p.2 i j) {t : ℝ}
    (ht : ∀ y, A t y = 1) {x : ℝ → MonopoleFloer.Field D.Slice}
    (hx : D.spinc.pairs.IsSmooth (D.pathEquiv (0, x))) {w : MonopoleFloer.Field D.Slice}
    (h : timeDeriv 1 x t = (0, fun y => rateTerm (fun i j => deriv (fun s => A s y i j) t) *
      (x t).2 y) - gradient D.isLocalFrameOn D.field (fun _ => w) (x t)) (y : D.Slice) :
    (D.spinc.stretch G).equation (stretchPair G (D.pathEquiv (0, x))) (t, y) +
      D.pathEquiv (0, fun _ => w) (t, y) = 0 := by
  set R : MonopoleFloer.Field D.Slice :=
    (0, fun y => rateTerm (fun i j => deriv (fun s => A s y i j) t) * (x t).2 y)
  have h1 : (D.spinc.stretch G).equation (stretchPair G (D.pathEquiv (0, x))) (t, y) =
      D.spinc.equation (D.pathEquiv (0, x)) (t, y) - WithLp.toLp 2 (0,
        rateTerm (fun i j => deriv (fun s => A s y i j) t) * (D.pathEquiv (0, x) (t, y)).snd) :=
    equation_cylinderSpinors_stretch D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hG hA ht hx
      y
  have h2 : WithLp.toLp 2 (0, rateTerm (fun i j => deriv (fun s => A s y i j) t) *
      (D.pathEquiv (0, x) (t, y)).snd) = D.pathEquiv (0, fun _ => R) (t, y) := by
    obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero y
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
    · exact Fin.cases rfl (fun i => (zero_div _).symm) i
    · exact (congrArg (_ * ·) (hr _)).trans ((mul_assoc _ _ _).symm.trans (hr R.2).symm)
  have h3 : D.spinc.equation (D.pathEquiv (0, x)) (t, y) + D.pathEquiv (0, fun _ => w) (t, y) =
      D.pathEquiv (0, fun _ => timeDeriv 1 x t + gradient D.isLocalFrameOn D.field (fun _ => w)
        (x t) + orbitDirection D.isLocalFrameOn D.field (x t) 0) (t, y) :=
    congrFun (D.equation_path (p := fun _ => w) hx) (t, y)
  rw [h, sub_add_cancel, orbitDirection_zero, add_zero] at h3
  rw [h1, h2, sub_add_eq_add_sub, h3, sub_self]

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (t : V)

private theorem turn_cylinder (k : (P.datum t).metric.cylinder.Index) (p : ℝ × Y) :
    (P.datum t).metric.cylinder.turn k p = 1 := by
  refine (congrArg cylinderTurn (sliceCover_turn _ _ _ k p.2)).trans ?_
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]

omit [ConnectedSpace Y] in
/-- The matrices of the frames at smooth times. -/
private theorem contMDiff_cylinderTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) {g : M → Y}
    (hg : ContMDiff I (𝓡 3) ∞ g) (i j : Fin 4) : ContMDiff I 𝓘(ℝ) ∞ fun x =>
      cylinderTurn (frameMatrix (P.isLocalFrameOn t) (P.frame (f x)) (g x)) i j := by
  have h (i j : Fin 3) := (P.contMDiff_frameMatrix t i j).comp (hf.prodMk hg)
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [contMDiff_const, contMDiff_const, contMDiff_const, h i j]

/-- The frames at the times `σ r` on the slices of the cylinder, in terms of those at the time
`t`. -/
def stretchAlong {σ : ℝ → V} (hσ : ContDiff ℝ ∞ σ) : (P.datum t).metric.cylinder.Stretch where
  toFun p := cylinderTurn (frameMatrix (P.isLocalFrameOn t) (P.frame (σ p.1)) p.2)
  det_pos p := (det_cylinderTurn _).symm ▸ P.det_frameMatrix_pos _ _ p.2
  contMDiffOn k i j := (P.contMDiff_cylinderTurn t (hσ.contMDiff.comp contMDiff_fst) contMDiff_snd i
    j).contMDiffOn.congr fun p _ => by
      rw [turn_cylinder, Matrix.transpose_one, one_mul, mul_one]
      rfl

/-- The metrics for a smooth family of times. -/
theorem isSmoothFamily_stretchAlong {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {σ : Λ → ℝ → V} (hσ : ContDiff ℝ ∞ fun q : Λ × ℝ => σ q.1 q.2)
    (hσ' : ∀ l, ContDiff ℝ ∞ (σ l)) :
    MetricFrame.IsSmoothFamily fun l => P.stretchAlong t (hσ' l) := fun k i j =>
  (P.contMDiff_cylinderTurn t (hσ.comp_contMDiff (contMDiff_fst.prodMk_space
    (contMDiff_fst.comp contMDiff_snd))) (contMDiff_snd.comp contMDiff_snd) i j).contMDiffOn.congr
      fun z _ => by
        rw [MetricFrame.Stretch.turned, turn_cylinder, Matrix.transpose_one, one_mul, mul_one]
        rfl

variable {σ : ℝ → V} (hσ : ContDiff ℝ ∞ σ)

/-- The frames at the times `σ r` in terms of the frame at the time `t`. -/
private theorem frame_stretchAlong (i : Fin 4) (p : ℝ × Y) :
    ((P.datum t).metric.cylinder.stretch (P.stretchAlong t hσ)).frame i p =
      cylinderFrame (P.frame (σ p.1)) i p := by
  refine (sum_smul_cylinderFrame (e := P.frame t) _ p).trans ?_
  refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl ?_) i
  · show ∑ j, (0 : ℝ) • (P.frame t j p.2 : EuclideanSpace ℝ (Fin 3)) = 0
    simp only [zero_smul, Finset.sum_const_zero]
  · exact sum_frameMatrix_smul (P.isLocalFrameOn t) (P.frame (σ p.1)) i p.2

/-- A path of pairs in the frames at the times `σ r`. -/
private theorem stretchPair_stretchAlong (z : ℝ → MonopoleFloer.Field Y) :
    stretchPair (P.stretchAlong t hσ)
      ((P.datum t).pathEquiv (0, fun r => P.transfer (σ r) t (z r))) =
        (P.datum t).pathEquiv (0, z) := by
  refine (SliceDatum.stretchPair_pathEquiv (D := P.datum t) (G := P.stretchAlong t hσ)
    (A := fun r y => frameMatrix (P.isLocalFrameOn t) (P.frame (σ r)) y) (fun _ => rfl) _).trans ?_
  refine congrArg (fun z => (P.datum t).pathEquiv (0, z)) (funext fun r => ?_)
  exact (transfer_transfer (P := P) (r := σ r) (s := t) (t := σ r)).trans transfer_self

variable {P hσ}

/-- **Flows on moving cylinders** solve the monopole equations.  The equations are written in the
frame at the time `t`. -/
theorem IsLineFlow.equation_eq_zero {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {I : Set ℝ} {z : ℝ → MonopoleFloer.Field Y} (h : (P.comp hσ).IsLineFlow p I z) (t : V) {r : ℝ}
    (hr : r ∈ I) (y : Y) : (P.datum t).spinc.theory.equation (P.stretchAlong t hσ)
      ((P.datum t).pathEquiv (0, fun r => P.transfer (σ r) t (z r))) (r, y) +
        (P.datum t).pathEquiv (0, fun r => p r (z r)) (r, y) = 0 := by
  have hs (t : V) : (P.datum t).spinc.pairs.IsSmooth ((P.datum t).pathEquiv (0, z)) :=
    SliceDatum.isSmooth_path.2 ⟨contMDiff_const, h.1⟩
  have he (z : ℝ → MonopoleFloer.Field Y) :
      (P.datum t).pathEquiv (0, z) = (P.datum (σ r)).pathEquiv (0, z) :=
    congrFun (congrArg DFunLike.coe (pathEquiv_datum (P := P) (Q := P) rfl t (σ r))) _
  have h1 := SliceDatum.equation_stretch_add_eq_zero (D := P.datum (σ r))
    (G := P.stretchAlong (σ r) hσ)
    (A := fun s y => frameMatrix (P.isLocalFrameOn (σ r)) (P.frame (σ s)) y) (fun _ => rfl)
    ((P.comp hσ).contMDiff_frameMatrix r) (SeibergWitten.frameMatrix_self (P.isLocalFrameOn (σ r)))
    (SpincBundle.isSmooth_of_stretchPair (G := P.stretchAlong (σ r) hσ)
      ((P.stretchPair_stretchAlong (σ r) hσ z).symm ▸ hs (σ r))) (w := p r (z r)) (by
        rw [transfer_self]
        exact h.2 r hr) y
  rw [stretchPair_stretchAlong, ← he z] at h1
  have h2 := (isIdentification_stretch_stretch (P.isLocalFrameOn t) (P.isLocalFrameOn (σ r))
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero (P.datum (σ r)).contMDiff_field
    (P.datum (σ r)).field_ne_zero (funext fun y => (direction_datum (P := P) (σ r) y).trans
      (direction_datum (P := P) t y).symm) (G := P.stretchAlong t hσ)
    (G' := P.stretchAlong (σ r) hσ) isOpen_univ fun p _ i =>
      (P.frame_stretchAlong (σ r) hσ i p).trans (P.frame_stretchAlong t hσ i p).symm).1
  have h3 : ((P.datum t).spinc.stretch (P.stretchAlong t hσ)).equation
      (stretchPair (P.stretchAlong t hσ)
        ((P.datum t).pathEquiv (0, fun r => P.transfer (σ r) t (z r)))) (r, y) =
          ((P.datum (σ r)).spinc.stretch (P.stretchAlong (σ r) hσ)).equation
            ((P.datum t).pathEquiv (0, z)) (r, y) := by
    rw [stretchPair_stretchAlong]
    exact (SpincBundle.equation_comp h2 (x := (r, y)) (mem_univ _)
      ((SpincBundle.isSmooth_pairs_stretch.2 (hs t)).isDiffAt _)).symm
  exact (congrArg₂ (· + ·) h3 (congrFun (he fun r => p r (z r)) (r, y))).trans h1

end DataPath

end FurtherProofs.MonopoleKnot
