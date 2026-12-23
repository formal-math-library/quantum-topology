/-
The diagram swept by a profile of cables.
-/
import Canon.Models.StatementNotions.Shapes.Lift
import Canon.Models.StatementNotions.Shapes.Profile

/-!
# Diagrams of profiles

Each curve of a profile sweeps an annulus along its component.  The annuli are disjoint, the
vector `I` of the disc is nowhere tangent to them, and at the radii `r` and `1` they cross the
spheres in the two cables.  So every profile has a lasagna diagram with its shape.  The same
holds between any two framed links made of parallels of the tube at given places.

## Main results

* `Lasagna.Shape.exists_surface`: the surface swept by curves of pairs.
* `Lasagna.Shape.IsPlaced T K cmp place dir`: `K` is made of parallels of the tube.
* `Lasagna.Shape.IsPlaced.crosses`: swept curves cross a sphere in such a link.
* `Lasagna.Shape.exists_diagram_of_placed`: the diagram of curves between two such links.
* `Lasagna.Shape.IsProfile.exists_diagram`: the diagram of a profile.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace Canon.Models.Annulus
open Metric Module Canon.Models.Annulus Set

noncomputable section

namespace Lasagna

open SeifertSurface.Hemisphere (E2 E4)

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] AnnulusCopies.charted AnnulusCopies.isManifold

namespace Ring

/-- A basis at a point of the ring is positive when its determinant in the chart is. -/
theorem orientation_eq_iff_det_pos (x : Ann) (B : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)) :
    B.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (orientation.toFun x) ↔
      0 < (show E2 from B 0) 0 * (show E2 from B 1) 1 -
        (show E2 from B 0) 1 * (show E2 from B 1) 0 := by
  obtain ⟨e, he, h0, h1⟩ := exists_basis x (a := 1) (b := 1) (by norm_num)
  rw [← he, eq_comm, Basis.orientation_eq_iff_det_pos]
  have hr : ∀ v : TangentSpace (𝓡∂ 2) x,
      e.repr v 0 = (show E2 from v) 0 ∧ e.repr v 1 = (show E2 from v) 1 := fun v => by
    have hv : v = ((show E2 from v) 0) • e 0 + ((show E2 from v) 1) • e 1 := by
      have key : ∀ w : E2, w = w 0 • vec2 1 0 + w 1 • vec2 0 1 := fun w => by
        ext j
        fin_cases j <;> simp
      rw [h0, h1]
      exact key v
    refine ⟨?_, ?_⟩ <;> conv_lhs => rw [hv]
    all_goals simp
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply]
  rw [(hr _).1, (hr _).2, (hr _).1, (hr _).2]
  constructor <;> intro h <;> linarith

/-- Two vectors of positive determinant in the chart form a positive basis. -/
theorem exists_basis_of_det_pos (x : Ann) (u v : E2) (h : 0 < u 0 * v 1 - u 1 * v 0) :
    ∃ B : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x),
      B.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (orientation.toFun x) ∧
      B 0 = u ∧ B 1 = v := by
  let e : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hd : e.det ![u, v] = u 0 * v 1 - u 1 * v 0 := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, e]
    ring
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det e).2 (isUnit_iff_ne_zero.2 (hd ▸ h.ne'))
  refine ⟨Basis.mk hli hsp.ge, ?_, Basis.mk_apply hli hsp.ge 0, Basis.mk_apply hli hsp.ge 1⟩
  rw [orientation_eq_iff_det_pos]
  have h0 : (Basis.mk hli hsp.ge) 0 = u := Basis.mk_apply hli hsp.ge 0
  have h1 : (Basis.mk hli hsp.ge) 1 = v := Basis.mk_apply hli hsp.ge 1
  exact h.trans_eq (congrArg₂ (fun a b : E2 => a 0 * b 1 - a 1 * b 0) h0.symm h1.symm)

end Ring

namespace Shape

variable {m : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L')

/-- The differential of the shell coordinates is periodic. -/
theorem fderiv_shellMap_periodic (i : Fin m) (ρ t : ℝ) (z : ℂ) :
    fderiv ℝ (shellMap T i) (ρ, t + 2 * Real.pi, z) = fderiv ℝ (shellMap T i) (ρ, t, z) := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [fderiv_shellMap, fderiv_shellMap, BraidShell.chart_periodic, BraidShell.fderiv_chart_add]

/-- The shell coordinates of the annulus of a curve of pairs. -/
def annulusPoint (c : ℝ → ℝ × ℂ) (q : ℝ × ℝ) : ℝ × ℝ × ℂ :=
  ((c (2 * q.1 - 1)).1, q.2, (c (2 * q.1 - 1)).2)

/-- The annulus swept by a curve of pairs along a component. -/
def annulus (i : Fin m) (c : ℝ → ℝ × ℂ) (q : ℝ × ℝ) : E4 := shellMap T i (annulusPoint c q)

/-- Its framing, the vector `I` of the disc. -/
def annulusField (i : Fin m) (c : ℝ → ℝ × ℂ) (q : ℝ × ℝ) : E4 :=
  fderiv ℝ (shellMap T i) (annulusPoint c q) (0, 0, Complex.I)

/-- The framing on the annulus with its charts. -/
def pieceField (i : Fin m) (c : ℝ → ℝ × ℂ) (x : Ann) : TangentBundle (𝓡 4) E4 :=
  ⟨ShellSweep.sweep (annulus T i c) x, ShellSweep.sweep (annulusField T i c) x⟩

variable {c : ℝ → ℝ × ℂ} (hc : ContDiff ℝ ∞ c) (i : Fin m)

/-- The parameters of a point of the annulus. -/
theorem annulusPoint_sweep (x : Ann) :
    annulusPoint c ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) =
      ((c x.2).1, 2 * Real.pi * Canon.Models.Annulus.L 0 x.1, (c x.2).2) := by
  rw [annulusPoint, show 2 * ((1 + (x.2 : ℝ)) / 2) - 1 = x.2 by ring]

include hc in
theorem contDiff_annulusPoint : ContDiff ℝ ∞ (annulusPoint c) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => c (2 * q.1 - 1) :=
    hc.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  exact h.fst.prodMk (contDiff_snd.prodMk h.snd)

include hc in
theorem contDiff_annulus : ContDiff ℝ ∞ (annulus T i c) :=
  (contDiff_shellMap T i).comp (contDiff_annulusPoint hc)

include hc in
theorem contDiff_annulusField : ContDiff ℝ ∞ (annulusField T i c) :=
  ((contDiff_shellMap T i).fderiv_right (m := ∞) le_rfl |>.comp
    (contDiff_annulusPoint hc)).clm_apply contDiff_const

theorem periodic_annulus (ρ t : ℝ) :
    annulus T i c (ρ, t + 2 * Real.pi) = annulus T i c (ρ, t) :=
  congrArg ((c (2 * ρ - 1)).1 • ·) (BraidShell.chart_periodic T i t _)

theorem periodic_annulusField (ρ t : ℝ) :
    annulusField T i c (ρ, t + 2 * Real.pi) = annulusField T i c (ρ, t) :=
  DFunLike.congr_fun (fderiv_shellMap_periodic T i _ t _) _

include hc in
/-- The differential of a swept annulus: velocity and direction of the component. -/
theorem mfderiv_piece (x : Ann) (w : E2) :
    mfderiv (𝓡∂ 2) (𝓡 4) (ShellSweep.sweep (annulus T i c)) x w =
      fderiv ℝ (shellMap T i) ((c x.2).1, 2 * Real.pi * Canon.Models.Annulus.L 0 x.1, (c x.2).2)
        (Ring.sign x * w 0 * (deriv c x.2).1, Ring.sign x * w 1 * (2 * Real.pi),
          (Ring.sign x * w 0) • (deriv c x.2).2) := by
  have hP := periodic_annulus T i (c := c)
  refine (DFunLike.congr_fun (ShellSweep.mfderiv_sweep hP (contDiff_annulus T hc i) x) w).trans ?_
  refine (ShellSweep.dSweep_apply hP (contDiff_annulus T hc i) x w).trans ?_
  set t := 2 * Real.pi * Canon.Models.Annulus.L 0 x.1
  have hu : HasFDerivAt (fun q : ℝ × ℝ => c (2 * q.1 - 1))
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv c x.2))
      ((1 + (x.2 : ℝ)) / 2, t) := by
    have hd := ((hc.differentiable (by simp)) (x.2 : ℝ)).hasDerivAt
    have hl : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.1 - 1)
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 + (x.2 : ℝ)) / 2, t) :=
      (hasFDerivAt_fst.const_mul 2).sub_const 1
    have hd' : HasFDerivAt c (ContinuousLinearMap.toSpanSingleton ℝ (deriv c x.2))
        (2 * ((1 + (x.2 : ℝ)) / 2) - 1) := by
      rw [show 2 * ((1 + (x.2 : ℝ)) / 2) - 1 = x.2 by ring]
      exact hd.hasFDerivAt
    refine (HasFDerivAt.comp ((1 + (x.2 : ℝ)) / 2, t) (f := fun q : ℝ × ℝ => 2 * q.1 - 1) hd'
      hl).congr_fderiv ?_
    ext <;> simp
  have hA : HasFDerivAt (annulusPoint c)
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
          (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv c x.2))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
          (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv c x.2)))))
      ((1 + (x.2 : ℝ)) / 2, t) :=
    hu.fst.prodMk (hasFDerivAt_snd.prodMk hu.snd)
  have h := ((contDiff_shellMap T i).differentiable (by simp) _).hasFDerivAt.comp _ hA
  rw [show annulus T i c = shellMap T i ∘ annulusPoint c from rfl, h.fderiv, annulusPoint_sweep]
  simp only [ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

include hc in
theorem contMDiff_pieceField : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ (pieceField T i c) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨ShellSweep.contMDiff_sweep (periodic_annulus T i) (contDiff_annulus T hc i) x, ?_⟩
  exact (ShellSweep.contMDiff_sweep (periodic_annulusField T i)
    (contDiff_annulusField T hc i) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp [pieceField])

/-- Every point of the parameters is a point of the annulus with its charts. -/
theorem exists_piecePoint {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∃ x : Ann, (x.2 : ℝ) = u ∧ ∃ n : ℤ,
      2 * Real.pi * Canon.Models.Annulus.L 0 x.1 = t + n * (2 * Real.pi) := by
  refine ⟨((t / (2 * Real.pi) : ℝ), ⟨u, hu⟩), rfl, -toIcoDiv one_pos 0 (t / (2 * Real.pi)), ?_⟩
  dsimp only
  rw [L_coe_eq, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  push_cast
  ring

/-- The shell coordinates and their differential after whole turns. -/
theorem shellVector_add_int (p : ℝ × ℂ) (t : ℝ) (n : ℤ) (w : ℝ × ℝ × ℂ) :
    shellVector T i p (t + n * (2 * Real.pi)) w = shellVector T i p t w := by
  refine Bundle.TotalSpace.ext (shellMap_periodic T i _ _ _ n) (heq_of_eq ?_)
  exact DFunLike.congr_fun ((Function.Periodic.int_mul
    (f := fun s => fderiv ℝ (shellMap T i) (p.1, s, p.2))
    (fun s => fderiv_shellMap_periodic T i _ s _) n) t) w

variable {κ : Type} [Fintype κ] {comp : κ → Fin m} {curve : κ → ℝ → ℝ × ℂ}

/-- **Curves of pairs sweep a surface.** -/
theorem exists_surface (hs : ∀ α, ContDiff ℝ ∞ (curve α))
    (hpos : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (curve α u).1)
    (hre : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (deriv (curve α) u).1 = 0 → (deriv (curve α) u).2.re ≠ 0)
    (hinj : ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
      curve α u = curve β v → α = β ∧ u = v) :
    ∃ S : Surface (𝓡 4) E4, S.HasShape T (ofCurves comp curve) ∧
      S.boundary = {z | ∃ (α : κ) (u t : ℝ), (u = 0 ∨ u = 1) ∧
        z = shellMap T (comp α) ((curve α u).1, t, (curve α u).2)} := by
  let n := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let f : Fin n → Ann → E4 := fun j => ShellSweep.sweep (annulus T (comp (e j)) (curve (e j)))
  have hsm : ∀ j, ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (f j) := fun j =>
    ShellSweep.contMDiff_sweep (periodic_annulus T _) (contDiff_annulus T (hs _) _)
  let ι : AnnulusCopies.Copies n → E4 := fun q => f q.1 q.2
  let ν : AnnulusCopies.Copies n → TangentBundle (𝓡 4) E4 := fun q =>
    pieceField T (comp (e q.1)) (curve (e q.1)) q.2
  let pt : AnnulusCopies.Copies n → ℝ × ℝ × ℂ := fun p =>
    ((curve (e p.1) p.2.2).1, 2 * Real.pi * Canon.Models.Annulus.L 0 p.2.1,
      (curve (e p.1) p.2.2).2)
  have hpt : ∀ p, ι p = shellMap T (comp (e p.1)) (pt p) := fun p =>
    congrArg (shellMap T _) (annulusPoint_sweep p.2)
  have hν : ∀ p, ν p = shellVector T (comp (e p.1)) (curve (e p.1) p.2.2)
      (2 * Real.pi * Canon.Models.Annulus.L 0 p.2.1) (0, 0, Complex.I) := fun p => by
    refine Bundle.TotalSpace.ext (hpt p) (heq_of_eq ?_)
    show fderiv ℝ (shellMap T _) (annulusPoint (curve (e p.1)) _) _ = _
    rw [annulusPoint_sweep]
    rfl
  have hd : ∀ (p : AnnulusCopies.Copies n) (w : E2), mfderiv (𝓡∂ 2) (𝓡 4) ι p w =
      fderiv ℝ (shellMap T (comp (e p.1))) (pt p)
        (Ring.sign p.2 * w 0 * (deriv (curve (e p.1)) p.2.2).1,
          Ring.sign p.2 * w 1 * (2 * Real.pi),
          (Ring.sign p.2 * w 0) • (deriv (curve (e p.1)) p.2.2).2) := fun p w =>
    (AnnulusCopies.mfderiv_glue hsm p w).trans (mfderiv_piece T (hs _) _ _ _)
  have hvec : ∀ (p : AnnulusCopies.Copies n) (w : E2),
      (⟨ι p, mfderiv (𝓡∂ 2) (𝓡 4) ι p w⟩ : TangentBundle (𝓡 4) E4) =
        shellVector T (comp (e p.1)) (curve (e p.1) p.2.2)
          (2 * Real.pi * Canon.Models.Annulus.L 0 p.2.1)
          (Ring.sign p.2 * w 0 * (deriv (curve (e p.1)) p.2.2).1,
            Ring.sign p.2 * w 1 * (2 * Real.pi),
            (Ring.sign p.2 * w 0) • (deriv (curve (e p.1)) p.2.2).2) := fun p w =>
    Bundle.TotalSpace.ext (hpt p) (heq_of_eq (hd p w))
  have hinjD : ∀ p : AnnulusCopies.Copies n,
      Function.Injective (fderiv ℝ (shellMap T (comp (e p.1))) (pt p)) := fun p =>
    injective_fderiv_shellMap T _ (hpos _ _ p.2.2.2).ne'
  let o : Manifold.Orientation (𝓡∂ 2) (AnnulusCopies.Copies n) := AnnulusCopies.orientation
  let S : Surface (𝓡 4) E4 :=
    { carrier := Set.range ι
      boundary := ι '' (𝓡∂ 2).boundary (AnnulusCopies.Copies n)
      frames := {q | ∃ (s : AnnulusCopies.Copies n)
          (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ∧
        q = (⟨ι s, mfderiv (𝓡∂ 2) (𝓡 4) ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) (𝓡 4) ι s (b 1)⟩)}
      normal := Set.range ν
      exists_parametrization' := by
        refine ⟨AnnulusCopies.Copies n, inferInstance, inferInstance, inferInstance,
          AnnulusCopies.charted n, AnnulusCopies.isManifold n, o, ι, ν,
          AnnulusCopies.contMDiff_glue hsm, fun p q hpq => ?_, fun p u v huv => ?_,
          AnnulusCopies.contMDiff_glue (f := fun j => pieceField T (comp (e j)) (curve (e j)))
            fun j => contMDiff_pieceField T (hs _) _,
          fun _ => rfl, fun p v hv => ?_, rfl, rfl, rfl, rfl⟩
        · rw [hpt, hpt] at hpq
          obtain ⟨hi, h1, h2, k, hk⟩ :=
            eq_of_shellMap_eq T (hpos _ _ p.2.2.2) (hpos _ _ q.2.2.2) hpq
          obtain ⟨he, hu⟩ := hinj _ _ _ p.2.2.2 _ q.2.2.2 hi (Prod.ext h1 h2)
          refine Prod.ext (e.injective he) (Prod.ext ?_ (Subtype.ext hu))
          rw [← coe_L 0 p.2.1, ← coe_L 0 q.2.1,
            show Canon.Models.Annulus.L 0 p.2.1 = Canon.Models.Annulus.L 0 q.2.1 + k from
              mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith [hk]),
            AddCircle.coe_add, intCast_circ, add_zero]
        · have h := hinjD p ((hd p u).symm.trans (huv.trans (hd p v)))
          simp only [Prod.ext_iff] at h
          obtain ⟨h1, h2, h3⟩ := h
          refine PiLp.ext fun j => ?_
          fin_cases j
          · by_cases hv1 : (deriv (curve (e p.1)) p.2.2).1 = 0
            · simpa [Ring.sign_ne, hre _ _ p.2.2.2 hv1] using congrArg Complex.re h3
            · simpa [Ring.sign_ne, hv1] using h1
          · simpa [Ring.sign_ne, Real.pi_ne_zero] using h2
        · rw [hν] at hv
          replace hv := hv.trans (hvec p v)
          have h := hinjD p (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hv).2)
          simp only [Prod.ext_iff] at h
          obtain ⟨h1, -, h3⟩ := h
          rcases mul_eq_zero.1 h1.symm with h0 | h0
          · simp [h0] at h3
          · have h4 := congrArg Complex.re h3
            simp [Ring.sign_ne, hre _ _ p.2.2.2 h0] at h4
            have h5 := congrArg Complex.im h3
            simp [h4] at h5 }
  refine ⟨S, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, _, _, ⟨e p.1, _, p.2.2.2, 1, one_pos, rfl⟩, _, hpt p⟩
    · rintro ⟨i, q, v, ⟨α, u, hu, c, -, h⟩, t, rfl⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      obtain ⟨x, hxu, k, hk⟩ := exists_piecePoint hu t
      refine ⟨(e.symm α, x), ?_⟩
      rw [hpt, show pt (e.symm α, x) = ((curve α u).1, t + k * (2 * Real.pi), (curve α u).2) by
        simp [pt, hxu, hk], Equiv.apply_symm_apply, shellMap_periodic]
  · ext z
    constructor
    · rintro ⟨p, B, hB, rfl⟩
      rw [AnnulusCopies.orientation_toFun] at hB
      replace hB := (Ring.orientation_eq_iff_det_pos p.2 B).1 hB
      refine ⟨_, _, deriv (curve (e p.1)) p.2.2, ⟨e p.1, _, p.2.2.2, 1, one_pos,
        by rw [one_smul]⟩, _, _, _, _, _, ?_, Prod.ext (hvec p (B 0)) (hvec p (B 1))⟩
      calc (0 : ℝ) < (Ring.sign p.2) ^ 2 * (2 * Real.pi) *
            ((show E2 from B 0) 0 * (show E2 from B 1) 1 -
              (show E2 from B 0) 1 * (show E2 from B 1) 0) := by
            have := Ring.sign_ne p.2
            positivity
        _ = _ := by ring
    · rintro ⟨i, q, v, ⟨α, u, hu, c, hc, h⟩, t, a, b, c', d, hdet, rfl⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨x, hxu, k, hk⟩ := exists_piecePoint hu t
      have hσ := Ring.sign_ne x
      have hπ : (2 : ℝ) * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      obtain ⟨B, hB, h0, h1⟩ := Ring.exists_basis_of_det_pos x
        (Ring.vec2 (a * c / Ring.sign x) (b / (Ring.sign x * (2 * Real.pi))))
        (Ring.vec2 (c' * c / Ring.sign x) (d / (Ring.sign x * (2 * Real.pi)))) (by
          simp only [Ring.vec2_zero, Ring.vec2_one]
          rw [show a * c / Ring.sign x * (d / (Ring.sign x * (2 * Real.pi))) -
              b / (Ring.sign x * (2 * Real.pi)) * (c' * c / Ring.sign x) =
            c * (a * d - b * c') / (Ring.sign x ^ 2 * (2 * Real.pi)) by field_simp]
          positivity)
      refine ⟨(e.symm α, x), B, ?_, ?_⟩
      · rw [AnnulusCopies.orientation_toFun]
        exact hB
      · refine (Prod.ext ((hvec _ (B 0)).trans ?_) ((hvec _ (B 1)).trans ?_)).symm <;>
        · simp only [Equiv.apply_symm_apply, hxu, hk, shellVector_add_int, h0, h1, Ring.vec2_zero,
            Ring.vec2_one, mul_div_cancel₀ _ hσ]
          refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> field_simp
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, _, _, ⟨e p.1, _, p.2.2.2, 1, one_pos, rfl⟩, _, hν p⟩
    · rintro ⟨i, q, v, ⟨α, u, hu, c, -, h⟩, t, rfl⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      obtain ⟨x, hxu, k, hk⟩ := exists_piecePoint hu t
      refine ⟨(e.symm α, x), ?_⟩
      rw [hν]
      simp [hxu, hk, shellVector_add_int]
  · have hbp : ∀ p : AnnulusCopies.Copies n,
        (𝓡∂ 2).IsBoundaryPoint p ↔ (p.2.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 1 := fun p => by
      show _ ∈ _ ↔ _
      rw [show extChartAt (𝓡∂ 2) p p = extChartAt (𝓡∂ 2) p.2 p.2 from
        AnnulusCopies.extChartAt_copy p.1 p.2 p.2]
      show p.2 ∈ (𝓡∂ 2).boundary Ann ↔ _
      rw [boundary_ann]
      rfl
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p.1, _, _, (hbp p).1 hp, hpt p⟩
    · rintro ⟨α, u, t, hu, rfl⟩
      have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
      obtain ⟨x, hxu, k, hk⟩ := exists_piecePoint hu' t
      refine ⟨(e.symm α, x), (hbp _).2 (by rw [hxu]; exact hu), ?_⟩
      rw [hpt, show pt (e.symm α, x) = ((curve α u).1, t + k * (2 * Real.pi), (curve α u).2) by
        simp [pt, hxu, hk], Equiv.apply_symm_apply, shellMap_periodic]

omit [Fintype κ] in
/-- The framed link is **made of parallels of the tube**: for each index the parallel at a place
of the disc of a component, run in a direction and framed by the vector `I` of the disc. -/
structure IsPlaced (T : Knot.Tube L') (K : SphereLink) {σ : Type} (cmp : σ → Fin m)
    (place : σ → ℂ) (dir : σ → ℝ) : Prop where
  /-- The directions are `1` or `-1`. -/
  dir_sq : ∀ a, dir a * dir a = 1
  /-- The places of one component differ. -/
  place_injective : ∀ a b, cmp a = cmp b → place a = place b → a = b
  /-- The directions of the link are those of the parallels. -/
  tangents_eq : K.tangents = {v | ∃ a, ∃ t c : ℝ, 0 < c ∧ v = ⟨T (cmp a) (dir a * t, place a),
    c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T (cmp a) (dir a * s, place a)) t (1 : ℝ)⟩}
  /-- The framing is the vector `I` of the disc. -/
  framing_eq : K.framing = {v | ∃ a t, v = T.parallelField (place a) Complex.I (cmp a) t}

omit [Fintype κ] in
/-- A cable is made of its strands. -/
theorem isPlaced_cable (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    IsPlaced T (cable T k) (fun a : Strand k => a.1) Strand.point Strand.direction :=
  ⟨fun a => by rcases a.direction_eq with h | h <;> simp [h], fun _ _ => Strand.point_injective,
    rfl, rfl⟩

variable {T} {σ : Type} {cmp : σ → Fin m} {place : σ → ℂ} {dir : σ → ℝ} {K : SphereLink}

omit [Fintype κ] in
/-- The points of a link made of parallels. -/
theorem IsPlaced.carrier_eq (h : IsPlaced T K cmp place dir) :
    K.carrier = {x | ∃ a, ∃ t : ℝ, x = T (cmp a) (t, place a)} := by
  ext x
  rw [OrientedFramedLink.carrier, h.tangents_eq]
  constructor
  · rintro ⟨_, ⟨a, t, c, -, rfl⟩, rfl⟩
    exact ⟨a, _, rfl⟩
  · rintro ⟨a, t, rfl⟩
    refine ⟨_, ⟨a, dir a * t, 1, one_pos, rfl⟩, ?_⟩
    show T (cmp a) (dir a * (dir a * t), place a) = _
    rw [← mul_assoc, h.dir_sq, one_mul]

omit [Fintype κ] in
/-- **Swept curves cross a sphere in a link made of parallels**, if those of their points at this
radius are at the places, each of them, and run forwards with the growing radius. -/
theorem IsPlaced.crosses (h : IsPlaced T K cmp place dir) {S : Surface (𝓡 4) E4}
    (hS : S.HasShape T (ofCurves comp curve))
    (hpos : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (curve α u).1) {ρ : ℝ} (hρ : 0 < ρ)
    {b : Ball (Manifold.Orientation.euclidean 4)} (hb : ∀ q, b.toFun q = ρ • q)
    (hends : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (curve α u).1 = ρ → ∃ a,
      comp α = cmp a ∧ curve α u = (ρ, place a) ∧ 0 < dir a * (deriv (curve α) u).1)
    (hall : ∀ a, ∃ α, ∃ u ∈ Icc (0 : ℝ) 1, comp α = cmp a ∧ curve α u = (ρ, place a)) :
    S.Crosses b K := by
  have hbs : b.sphereMap = fun q : sphere (0 : E4) 1 => ρ • (q : E4) := funext fun q => hb q
  have hall' : ∀ a, ∃ v : ℝ × ℂ, (cmp a, (ρ, place a), v) ∈ ofCurves comp curve ∧
      0 < dir a * v.1 := fun a => by
    obtain ⟨α, u, hu, hc, he⟩ := hall a
    obtain ⟨a', ha, hea, hd⟩ := hends α u hu (by rw [he])
    obtain rfl : a = a' := h.place_injective _ _ (hc.symm.trans ha)
      (congrArg Prod.snd (he.symm.trans hea))
    exact ⟨deriv (curve α) u, ⟨α, u, hu, 1, one_pos, by rw [one_smul, hc, he]⟩, hd⟩
  refine ⟨?_, fun w hw => ?_, ?_⟩
  · rw [hS.carrier_eq, hbs, h.carrier_eq]
    ext z
    constructor
    · rintro ⟨⟨i, q, v, ⟨α, u, hu, c, -, e⟩, t, rfl⟩, y, hy⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      have hn := congrArg norm hy
      simp only [shellMap, norm_smul, BraidShell.norm_chart, norm_eq_of_mem_sphere, mul_one,
        Real.norm_eq_abs, abs_of_pos hρ, abs_of_pos (hpos α u hu)] at hn
      obtain ⟨a, ha, he, -⟩ := hends α u hu hn.symm
      refine ⟨T (cmp a) (t, place a), ⟨a, t, rfl⟩, ?_⟩
      rw [he, ha]
      rfl
    · rintro ⟨_, ⟨a, t, rfl⟩, rfl⟩
      obtain ⟨v, hv, -⟩ := hall' a
      exact ⟨⟨_, _, _, hv, t, rfl⟩, mem_range_self _⟩
  · rw [h.tangents_eq] at hw
    obtain ⟨a, t, c, hc, rfl⟩ := hw
    obtain ⟨v, hv, hd⟩ := hall' a
    set p : sphere (0 : E4) 1 := T (cmp a) (dir a * t, place a) with hp
    set D := fderiv ℝ (BraidShell.chart T (cmp a)) (dir a * t, place a) with hD
    refine ⟨(dir a * v.1 / ρ) • (p : E4) + D (0, dir a • v.2), ?_, ?_⟩
    · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
        show (p : E4) = BraidShell.chart T (cmp a) (dir a * t, place a) from rfl,
        real_inner_comm _ (D _), hD, BraidShell.inner_chart]
      simpa using div_pos hd hρ
    · rw [hS.frames_eq]
      refine ⟨cmp a, (ρ, place a), v, hv, dir a * t, dir a, 0, 0, c * dir a,
        by rw [mul_comm c, ← mul_assoc, h.dir_sq]; simpa using hc, ?_⟩
      have hbf : HasFDerivAt b.toFun (ρ • ContinuousLinearMap.id ℝ E4) (p : E4) := by
        rw [show b.toFun = fun q => ρ • q from funext hb]
        exact (hasFDerivAt_id (𝕜 := ℝ) _).const_smul ρ
      have hm : (show E4 from mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) p
          (c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T (cmp a) (dir a * s, place a)) t (1 : ℝ))) =
          c • D (dir a, 0) := by
        rw [hD, BraidShell.fderiv_chart, ← T.mfderiv_parallel_apply]
        exact map_smul _ _ _
      rw [hbs, Ring.tangentMap_smul_coe, hb, mfderiv_eq_fderiv, hbf.fderiv, hm]
      refine Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
        (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
      · show ρ • ((dir a * v.1 / ρ) • (p : E4) + D (0, dir a • v.2)) =
          fderiv ℝ (shellMap T (cmp a)) (ρ, dir a * t, place a) (dir a * v.1, 0, dir a • v.2)
        rw [fderiv_shellMap, smul_add, smul_smul, mul_div_cancel₀ _ hρ.ne', hD]
        rfl
      · show ρ • c • D (dir a, 0) = fderiv ℝ (shellMap T (cmp a)) (ρ, dir a * t, place a)
          (0 * v.1, c * dir a, (0 : ℝ) • v.2)
        rw [fderiv_shellMap, zero_mul, zero_smul, zero_add, zero_smul, ← map_smul (c := c)]
        simp [hD]
  · rw [h.framing_eq]
    rintro _ ⟨_, ⟨a, t, rfl⟩, rfl⟩
    obtain ⟨v, hv, -⟩ := hall' a
    rw [hS.normal_eq, hbs, Ring.tangentMap_smul_coe]
    refine ⟨cmp a, (ρ, place a), v, hv, t, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
    show ρ • _ = fderiv ℝ (shellMap T (cmp a)) _ _
    rw [fderiv_shellMap, zero_smul, zero_add]
    exact congrArg (ρ • ·) (BraidShell.field_eq T (cmp a) (place a) Complex.I t)

variable {τ : Type} {cmp' : τ → Fin m} {place' : τ → ℂ} {dir' : τ → ℝ} {K' : SphereLink} {r : ℝ}

/-- **Curves between links made of parallels have a diagram**: smooth curves in the shell outside
the radius `r`, embedded and disjoint over each component, with the vector `I` nowhere tangent,
whose ends are the places of the two links, each of them, run forwards with the growing radius. -/
theorem exists_diagram_of_placed (hK : IsPlaced T K cmp place dir)
    (hK' : IsPlaced T K' cmp' place' dir') (hr : r ∈ Ioo (0 : ℝ) 1)
    (hsm : ∀ α, ContDiff ℝ ∞ (curve α))
    (hIcc : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (curve α u).1 ∈ Icc r 1)
    (hIoo : ∀ α, ∀ u ∈ Ioo (0 : ℝ) 1, (curve α u).1 ∈ Ioo r 1)
    (hre : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (deriv (curve α) u).1 = 0 →
      (deriv (curve α) u).2.re ≠ 0)
    (hinj : ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
      curve α u = curve β v → α = β ∧ u = v)
    (hends : ∀ α, ∀ u : ℝ, u = 0 ∨ u = 1 →
      (∃ a, comp α = cmp a ∧ curve α u = (r, place a) ∧ 0 < dir a * (deriv (curve α) u).1) ∨
      ∃ a, comp α = cmp' a ∧ curve α u = (1, place' a) ∧ 0 < dir' a * (deriv (curve α) u).1)
    (hinner : ∀ a, ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = cmp a ∧ curve α u = (r, place a))
    (houter : ∀ a, ∃ α, ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ comp α = cmp' a ∧ curve α u = (1, place' a)) :
    ∃ E : Diagram (fun _ : Unit => K) K',
      (∀ q, (E.ball ()).toFun q = r • q) ∧ E.surface.HasShape T (ofCurves comp curve) := by
  have hpos : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (curve α u).1 := fun α u hu =>
    hr.1.trans_le (hIcc α u hu).1
  have hin : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, (curve α u).1 = r ∨ (curve α u).1 = 1 → u = 0 ∨ u = 1 :=
    fun α u hu he => by
      by_contra hne
      have h' := hIoo α u ⟨hu.1.lt_of_ne fun e => hne (.inl e.symm),
        hu.2.lt_of_ne fun e => hne (.inr e)⟩
      rcases he with he | he <;> linarith [h'.1, h'.2]
  have hI : ∀ u : ℝ, u = 0 ∨ u = 1 → u ∈ Icc (0 : ℝ) 1 := by rintro u (rfl | rfl) <;> simp
  obtain ⟨S, hS, hbd⟩ := exists_surface T hsm hpos hre hinj
  let b : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 r hr.1
  have hb : ∀ q, b.toFun q = r • q := fun q => by simp [b, Ball.affine]
  have hstd : ∀ q, Ball.standard.toFun q = (1 : ℝ) • q := fun q => (one_smul ℝ q).symm
  have hk : S.Crosses b K := by
    refine hK.crosses hS hpos hr.1 hb (fun α u hu he => ?_) fun a => ?_
    · rcases hends α u (hin α u hu (.inl he)) with h' | ⟨a, -, ha, -⟩
      · exact h'
      · rw [ha] at he; exact absurd he hr.2.ne'
    · obtain ⟨α, u, hu, h'⟩ := hinner a
      exact ⟨α, u, hI u hu, h'⟩
  have hl : S.Crosses Ball.standard K' := by
    refine hK'.crosses hS hpos one_pos hstd (fun α u hu he => ?_) fun a => ?_
    · rcases hends α u (hin α u hu (.inr he)) with ⟨a, -, ha, -⟩ | h'
      · rw [ha] at he; exact absurd he hr.2.ne
      · exact h'
    · obtain ⟨α, u, hu, h'⟩ := houter a
      exact ⟨α, u, hI u hu, h'⟩
  have hnorm : ∀ z ∈ S.carrier, r ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
    rw [hS.carrier_eq]
    rintro z ⟨i, q, v, ⟨α, u, hu, c, -, e⟩, t, rfl⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs,
      abs_of_pos (hpos α u hu)]
    exact hIcc α u hu
  have hinter : S.carrier ∩ b.image = b.sphereMap '' K.carrier := by
    refine Subset.antisymm ?_ (hk.1 ▸ inter_subset_inter_right _ ?_)
    · rintro z ⟨hz, q, hq, rfl⟩
      have hq1 := (hnorm _ hz).1
      rw [hb, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1] at hq1
      have hqs : q ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hq) (by nlinarith [hr.1]))
      exact hk.1 ▸ ⟨hz, ⟨q, hqs⟩, rfl⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, sphere_subset_closedBall q.2, rfl⟩
  refine ⟨⟨fun _ => b, S, fun _ _ hne => absurd rfl hne, fun _ => hinter, fun _ => hk, fun _ => ?_,
    fun z hz => mem_closedBall_zero_iff.2 (hnorm z hz).2, hl, ?_⟩, hb, hS⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, hb, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hq)).trans_lt hr.2
  · rw [hbd, Set.iUnion_const, hK.carrier_eq, hK'.carrier_eq]
    ext z
    constructor
    · rintro ⟨α, u, t, hu, rfl⟩
      rcases hends α u hu with ⟨a, ha, he, -⟩ | ⟨a, ha, he, -⟩
      · exact .inr ⟨_, ⟨a, t, rfl⟩, (hb _).trans (by rw [ha, he]; rfl)⟩
      · exact .inl ⟨_, ⟨a, t, rfl⟩, (hstd _).trans (by rw [ha, he]; rfl)⟩
    · rintro (⟨_, ⟨a, t, rfl⟩, rfl⟩ | ⟨_, ⟨a, t, rfl⟩, rfl⟩)
      · obtain ⟨α, u, hu, hc, he⟩ := houter a
        exact ⟨α, u, t, hu, by rw [hc, he]; exact hstd _⟩
      · obtain ⟨α, u, hu, hc, he⟩ := hinner a
        exact ⟨α, u, t, hu, by rw [hc, he]; exact hb _⟩

variable {k l : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Every profile has a diagram.** -/
theorem IsProfile.exists_diagram (T : Knot.Tube L') (hr : r ∈ Ioo (0 : ℝ) 1)
    (h : IsProfile r k l comp curve) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T l),
      (∀ q, (E.ball ()).toFun q = r • q) ∧ E.surface.HasShape T (ofCurves comp curve) :=
  exists_diagram_of_placed (isPlaced_cable T k) (isPlaced_cable T l) hr h.contDiff h.mem_Icc
    h.mem_Ioo h.re_ne_zero h.injective h.exists_strand h.exists_inner h.exists_outer

end Shape

end Lasagna

end
