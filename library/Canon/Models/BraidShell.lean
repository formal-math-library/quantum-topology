/-
The cobordism in the shell of the 4-ball drawn by moving strands of a cable.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Models.AnnulusCopies
import Canon.Models.RingDiagram

/-!
# Moving strands in the shell

Paths of the disc coordinates of the strands of a cable that never meet give disjoint annuli in
the shell `1/2 ≤ ρ ≤ 1`.  With the ball of radius `1/2` they form a lasagna diagram from the
cable to itself: every geometric braid of the strands has its cobordism.

## Main results

* `Lasagna.BraidShell.exists_diagram`: this diagram.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace Canon.Models.Annulus
open Metric Module Canon.Models.Annulus Set

noncomputable section

namespace Lasagna.BraidShell

open SeifertSurface.Hemisphere (E2 E4)

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] AnnulusCopies.charted AnnulusCopies.isManifold

variable {m : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L') (i : Fin m)

/-- A solid torus of the tube in `ℝ⁴`. -/
def chart (q : ℝ × ℂ) : E4 := T i q

theorem contMDiff_chart : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (chart T i) :=
  (contMDiff_coe_sphere (m := ∞)).comp (T.contMDiff i)

theorem contDiff_chart : ContDiff ℝ ∞ (chart T i) := by
  have h := contMDiff_chart T i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

theorem fderiv_chart (q v : ℝ × ℂ) : fderiv ℝ (chart T i) q v =
    (show E4 from mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (T i q)
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q v)) := by
  have h : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (chart T i) q
      ((mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (T i q)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q)) :=
    (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _).hasMFDerivAt.comp q
      (((T.contMDiff i).mdifferentiable (by simp)) q).hasMFDerivAt
  have h' : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (chart T i) q = fderiv ℝ (chart T i) q := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  exact (DFunLike.congr_fun (h'.symm.trans h.mfderiv) v)

theorem norm_chart (q : ℝ × ℂ) : ‖chart T i q‖ = 1 := norm_eq_of_mem_sphere _

theorem inner_chart (q v : ℝ × ℂ) : ⟪chart T i q, fderiv ℝ (chart T i) q v⟫ = 0 := by
  rw [fderiv_chart]
  exact Ring.inner_coe _ _

/-- A point and the differential at it are independent. -/
theorem independent (q v : ℝ × ℂ) (a : ℝ)
    (h : a • chart T i q + fderiv ℝ (chart T i) q v = 0) : a = 0 ∧ v = 0 := by
  have ha : a = 0 := by
    have := congrArg (fun z => ⟪chart T i q, z⟫) h
    simpa [inner_add_right, real_inner_smul_right, norm_chart, inner_chart] using this
  refine ⟨ha, T.mfderiv_injective i q ?_⟩
  rw [ha, zero_smul, zero_add, fderiv_chart] at h
  exact (injective_mvfderiv_subtypeVal_sphere (n := 3) _ (h.trans (map_zero _).symm)).trans
    (map_zero _).symm

theorem chart_periodic (t : ℝ) (w : ℂ) : chart T i (t + 2 * Real.pi, w) = chart T i (t, w) :=
  congrArg Subtype.val (T.periodic i t w)

theorem fderiv_chart_add (t : ℝ) (w : ℂ) :
    fderiv ℝ (chart T i) (t + 2 * Real.pi, w) = fderiv ℝ (chart T i) (t, w) := by
  have e : (fun y : ℝ × ℂ => chart T i (y + (2 * Real.pi, 0))) = chart T i := funext fun y => by
    have he : y + ((2 * Real.pi : ℝ), (0 : ℂ)) = (y.1 + 2 * Real.pi, y.2) := by ext <;> simp
    rw [he]
    exact chart_periodic T i y.1 y.2
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := chart T i) (x := (t, w))
    ((2 * Real.pi : ℝ), (0 : ℂ))
  rw [e, Prod.mk_add_mk, add_zero] at h
  exact h.symm

theorem field_eq (p w : ℂ) (t : ℝ) :
    Ring.field T i p w t = fderiv ℝ (chart T i) (t, p) (0, w) :=
  (fderiv_chart T i _ _).symm

/-- A parallel field scaled to the sphere of radius `ρ`. -/
theorem radialField_parallelField (p w : ℂ) (t ρ : ℝ) :
    radialField ρ (T.parallelField p w i t) =
      ⟨ρ • chart T i (t, p), ρ • fderiv ℝ (chart T i) (t, p) (0, w)⟩ := by
  rw [← field_eq]
  have h : HasMFDerivAt (𝓡 4) (𝓡 4) (fun q : E4 => ρ • q)
      (T i (t, p) : E4) (ρ • ContinuousLinearMap.id ℝ E4) :=
    ((hasFDerivAt_id (𝕜 := ℝ) _).const_smul ρ).hasMFDerivAt
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun h.mfderiv _

theorem periodic_direction (d : ℝ) (hd : d = 1 ∨ d = -1) {α : Type*} {g : ℝ → α}
    (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (fun t => g (d * t)) (2 * Real.pi) := fun t => by
  rcases hd with rfl | rfl
  · simpa using hg t
  · simpa [sub_eq_add_neg, add_comm] using hg.sub_eq (-t)

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} (γ : Strand k → ℝ → ℂ) (a : Strand k)

/-- The annulus of a moving strand, in the parameters radius and time along the cable. -/
def annulus (q : ℝ × ℝ) : E4 := q.1 • chart T a.1 (a.direction * q.2, γ a q.1)

/-- Its framing. -/
def annulusField (q : ℝ × ℝ) : E4 :=
  q.1 • fderiv ℝ (chart T a.1) (a.direction * q.2, γ a q.1) (0, Complex.I)

variable {γ}

theorem periodic_annulus (ρ t : ℝ) :
    annulus T γ a (ρ, t + 2 * Real.pi) = annulus T γ a (ρ, t) :=
  congrArg (ρ • ·) (periodic_direction a.direction a.direction_eq
    (g := fun u => chart T a.1 (u, γ a ρ)) (fun u => chart_periodic T a.1 u (γ a ρ)) t)

theorem periodic_annulusField (ρ t : ℝ) :
    annulusField T γ a (ρ, t + 2 * Real.pi) = annulusField T γ a (ρ, t) :=
  congrArg (fun D : ℝ × ℂ →L[ℝ] E4 => ρ • D (0, Complex.I))
    (periodic_direction a.direction a.direction_eq
      (g := fun u => fderiv ℝ (chart T a.1) (u, γ a ρ))
      (fun u => fderiv_chart_add T a.1 u (γ a ρ)) t)

variable (hγ : ContDiff ℝ ∞ (γ a))

include hγ in
theorem contDiff_point :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (a.direction * q.2, γ a q.1) :=
  (contDiff_const.mul contDiff_snd).prodMk (hγ.comp contDiff_fst)

include hγ in
theorem contDiff_annulus : ContDiff ℝ ∞ (annulus T γ a) :=
  contDiff_fst.smul ((contDiff_chart T a.1).comp (contDiff_point a hγ))

include hγ in
theorem contDiff_annulusField : ContDiff ℝ ∞ (annulusField T γ a) :=
  contDiff_fst.smul (((contDiff_chart T a.1).fderiv_right (m := ∞) le_rfl |>.comp
    (contDiff_point a hγ)).clm_apply contDiff_const)

include hγ in
theorem fderiv_annulus (ρ t : ℝ) :
    fderiv ℝ (annulus T γ a) (ρ, t) (1, 0) = chart T a.1 (a.direction * t, γ a ρ) +
        ρ • fderiv ℝ (chart T a.1) (a.direction * t, γ a ρ) (0, deriv (γ a) ρ) ∧
      fderiv ℝ (annulus T γ a) (ρ, t) (0, 1) =
        ρ • fderiv ℝ (chart T a.1) (a.direction * t, γ a ρ) (a.direction, 0) := by
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ => (a.direction * q.2, γ a q.1))
      ((a.direction • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (γ a) ρ)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) (ρ, t) :=
    (hasFDerivAt_snd.const_mul a.direction).prodMk
      (((hγ.differentiable (by simp)) ρ).hasDerivAt.hasFDerivAt.comp _ hasFDerivAt_fst)
  have h₂ := ((contDiff_chart T a.1).differentiable (by simp) _).hasFDerivAt.comp _ h₁
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (ρ, t))).fun_smul h₂
  rw [show annulus T γ a = fun q : ℝ × ℝ =>
    q.1 • (chart T a.1 ∘ fun q : ℝ × ℝ => (a.direction * q.2, γ a q.1)) q from rfl, h.fderiv]
  constructor <;> simp [add_comm]

variable {σ : CablePerm k} (hb : IsBraidPath σ γ)

/-- The annulus of a strand on the annulus with its charts. -/
def piece : Ann → E4 := ShellSweep.sweep (annulus T γ a)

/-- Its field. -/
def pieceField (x : Ann) : TangentBundle (𝓡 4) E4 :=
  ⟨piece T (γ := γ) a x, ShellSweep.sweep (annulusField T γ a) x⟩

include hγ in
theorem contMDiff_piece : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (piece T (γ := γ) a) :=
  ShellSweep.contMDiff_sweep (periodic_annulus T a) (contDiff_annulus T a hγ)

include hγ in
theorem contMDiff_pieceField : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ (pieceField T (γ := γ) a) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiff_piece T a hγ x, ?_⟩
  exact (ShellSweep.contMDiff_sweep (periodic_annulusField T a) (contDiff_annulusField T a hγ) x)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [pieceField])

include hγ in
theorem mfderiv_piece (x : Ann) (v : E2) :
    mfderiv (𝓡∂ 2) (𝓡 4) (piece T (γ := γ) a) x v =
      (Ring.sign x * v 0 / 2) •
          fderiv ℝ (annulus T γ a) ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) (1, 0) +
        (Ring.sign x * v 1 * (2 * Real.pi)) •
          fderiv ℝ (annulus T γ a) ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) (0, 1) :=
  (DFunLike.congr_fun (ShellSweep.mfderiv_sweep (periodic_annulus T a)
    (contDiff_annulus T a hγ) x) v).trans
    (ShellSweep.dSweep_apply (periodic_annulus T a) (contDiff_annulus T a hγ) x v)

include hγ in
theorem mfderiv_piece_injective (x : Ann) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4) (piece T (γ := γ) a) x) := by
  intro u v h
  have h' : mfderiv (𝓡∂ 2) (𝓡 4) (piece T (γ := γ) a) x ((show E2 from u) - (show E2 from v)) =
      0 := (map_sub _ _ _).trans (sub_eq_zero.2 h)
  rw [mfderiv_piece T a hγ, (fderiv_annulus T a hγ _ _).1, (fderiv_annulus T a hγ _ _).2,
    smul_add, smul_smul, smul_smul, ← map_smul, ← map_smul, add_assoc, ← map_add] at h'
  obtain ⟨h0, h1⟩ := independent T a.1 _ _ _ h'
  have hr : (0 : ℝ) < 1 + x.2 := by linarith [x.2.2.1]
  refine (sub_eq_zero (a := (show E2 from u)) (b := (show E2 from v))).1
    (PiLp.ext fun j => ?_)
  fin_cases j
  · simpa [Ring.sign_ne, PiLp.zero_apply] using h0
  · have := congrArg Prod.fst h1
    simpa [Ring.sign_ne, Real.pi_ne_zero, hr.ne', a.direction_ne_zero, PiLp.zero_apply] using this

include hγ in
theorem pieceField_ne (x : Ann) (v : TangentSpace (𝓡∂ 2) x) :
    pieceField T (γ := γ) a x ≠
      ⟨piece T (γ := γ) a x, mfderiv (𝓡∂ 2) (𝓡 4) (piece T (γ := γ) a) x v⟩ := fun h => by
  have h2 : ShellSweep.sweep (annulusField T γ a) x =
      mfderiv (𝓡∂ 2) (𝓡 4) (piece T (γ := γ) a) x v :=
    eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  replace h2 := h2.trans (mfderiv_piece T a hγ x v)
  rw [(fderiv_annulus T a hγ _ _).1, (fderiv_annulus T a hγ _ _).2, ShellSweep.sweep,
    annulusField] at h2
  set ρ : ℝ := (1 + (x.2 : ℝ)) / 2 with hρ
  set u : ℝ := 2 * Real.pi * Canon.Models.Annulus.L 0 x.1
  set A : ℝ := Ring.sign x * (show E2 from v) 0 / 2
  set B : ℝ := Ring.sign x * (show E2 from v) 1 * (2 * Real.pi)
  set D := fderiv ℝ (chart T a.1) (a.direction * u, γ a ρ) with hD
  dsimp only at h2
  have key : A • chart T a.1 (a.direction * u, γ a ρ) +
      D ((A * ρ) • (0, deriv (γ a) ρ) + (B * ρ) • (a.direction, 0) - ρ • (0, Complex.I)) = 0 := by
    rw [map_sub, map_add, map_smul, map_smul, map_smul, h2]
    module
  obtain ⟨hA, hv⟩ := independent T a.1 _ _ _ key
  have h4 := congrArg Prod.snd hv
  have hr : (0 : ℝ) < ρ := by linarith [x.2.2.1]
  simp [hA, hr.ne'] at h4

theorem exists_height {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (t : ℝ) :
    ∃ x : Ann, (1 + (x.2 : ℝ)) / 2 = ρ ∧ ∀ F : ℝ × ℝ → E4,
      (∀ r s, F (r, s + 2 * Real.pi) = F (r, s)) → ShellSweep.sweep F x = F (ρ, t) := by
  refine ⟨((t / (2 * Real.pi) : ℝ), ⟨2 * ρ - 1, by linarith [hρ.1], by linarith [hρ.2]⟩),
    by ring, fun F hF => ?_⟩
  rw [ShellSweep.sweep_coe hF, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  ring_nf

include hb in
theorem pieces_injective {e f : Strand k} {x y : Ann}
    (h : piece T (γ := γ) e x = piece T (γ := γ) f y) : e = f ∧ x = y := by
  have hr : ∀ z : Ann, 0 < (1 + (z.2 : ℝ)) / 2 := fun z => by linarith [z.2.2.1]
  have h2 := congrArg norm h
  simp only [piece, ShellSweep.sweep, annulus, norm_smul, norm_chart, Real.norm_eq_abs,
    abs_of_pos (hr _), mul_one] at h2
  simp only [piece, ShellSweep.sweep, annulus] at h
  rw [h2] at h
  obtain ⟨hi, hp, n, hn⟩ := T.injective (Subtype.ext (smul_right_injective E4 (hr y).ne' h))
  obtain rfl := hb.2.2.2 e f _ (Ring.height_mem y) hi hp
  refine ⟨rfl, Prod.ext ?_ (Subtype.ext (by linarith))⟩
  rw [← coe_L 0 x.1, ← coe_L 0 y.1]
  rcases e.direction_eq with hd | hd <;> rw [hd] at hn
  · rw [show Canon.Models.Annulus.L 0 x.1 = Canon.Models.Annulus.L 0 y.1 + n from
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith), AddCircle.coe_add, intCast_circ,
      add_zero]
  · rw [show Canon.Models.Annulus.L 0 y.1 = Canon.Models.Annulus.L 0 x.1 + n from
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith), AddCircle.coe_add, intCast_circ,
      add_zero]

theorem onStrands_fst (σ : CablePerm k) (e : Strand k) :
    (σ.onStrands e).1 = e.1 ∧ (σ.onStrands e).direction = e.direction := by
  obtain ⟨i, j | j⟩ := e <;> exact ⟨rfl, rfl⟩

theorem carrier_cable_eq :
    (cable T k).carrier = {x | ∃ (e : Strand k) (t : ℝ), x = strandCurve T e t} := by
  ext x
  constructor
  · rintro ⟨v, ⟨e, t, c, -, rfl⟩, rfl⟩
    exact ⟨e, t, rfl⟩
  · rintro ⟨e, t, rfl⟩
    exact ⟨_, ⟨e, t, 1, one_pos, rfl⟩, rfl⟩

theorem coe_strandCurve (e : Strand k) (t : ℝ) :
    (strandCurve T e t : E4) = chart T e.1 (e.direction * t, e.point) := rfl

theorem mfderiv_coe_strandCurve (e : Strand k) (t c : ℝ) :
    (show E4 from mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (strandCurve T e t)
      (c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T e) t (1 : ℝ))) =
      c • fderiv ℝ (chart T e.1) (e.direction * t, e.point) (e.direction, 0) := by
  rw [fderiv_chart, ← T.mfderiv_parallel_apply]
  exact map_smul _ _ _

include hb in
/-- The moving strands form a surface, with the orientations of the cable at both ends. -/
theorem exists_surface :
    ∃ S : Surface (𝓡 4) E4, S.carrier = strandCylinders T γ ∧
      S.normal = strandCylinderField T γ ∧
      S.boundary = {z | ∃ (e : Strand k) (t : ℝ), z = (strandCurve T e t : E4)} ∪
        {z | ∃ (e : Strand k) (t : ℝ), z = (1 / 2 : ℝ) • (strandCurve T e t : E4)} ∧
      ∀ (e : Strand k) (t c ρ : ℝ), 0 < c → ρ = 1 / 2 ∨ ρ = 1 →
        ((⟨annulus T γ e (ρ, t), fderiv ℝ (annulus T γ e) (ρ, t) (ρ, 0)⟩ :
            TangentBundle (𝓡 4) E4),
          (⟨annulus T γ e (ρ, t), c • fderiv ℝ (annulus T γ e) (ρ, t) (0, 1)⟩ :
            TangentBundle (𝓡 4) E4)) ∈ S.frames := by
  let n := Fintype.card (Strand k)
  let st : Fin n → Strand k := (Fintype.equivFin (Strand k)).symm
  have hst : Function.Surjective st := (Fintype.equivFin (Strand k)).symm.surjective
  have hsm : ∀ j, ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (piece T (γ := γ) (st j)) := fun j =>
    contMDiff_piece T _ (hb.1 _)
  let ι : AnnulusCopies.Copies n → E4 := fun q => piece T (γ := γ) (st q.1) q.2
  let ν : AnnulusCopies.Copies n → TangentBundle (𝓡 4) E4 := fun q =>
    pieceField T (γ := γ) (st q.1) q.2
  have hd : ∀ (p : AnnulusCopies.Copies n) (v : E2), mfderiv (𝓡∂ 2) (𝓡 4) ι p v =
      mfderiv (𝓡∂ 2) (𝓡 4) (piece T (γ := γ) (st p.1)) p.2 v := AnnulusCopies.mfderiv_glue hsm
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
          AnnulusCopies.contMDiff_glue hsm, fun p q hpq => ?_, fun p => ?_,
          AnnulusCopies.contMDiff_glue fun j => contMDiff_pieceField T _ (hb.1 _),
          fun _ => rfl, fun p v h => ?_, rfl, rfl, rfl, rfl⟩
        · obtain ⟨he, hx⟩ := pieces_injective T hb hpq
          exact Prod.ext ((Fintype.equivFin (Strand k)).symm.injective he) hx
        · intro u v huv
          exact mfderiv_piece_injective T _ (hb.1 _) _ ((hd p u).symm.trans (huv.trans (hd p v)))
        · refine pieceField_ne T (st p.1) (hb.1 _) p.2 v (h.trans ?_)
          exact Bundle.TotalSpace.ext rfl (heq_of_eq (hd p v)) }
  have hcar : S.carrier = strandCylinders T γ := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, _, _, Ring.height_mem p.2, rfl⟩
    · rintro ⟨e, t, ρ, hρ, rfl⟩
      obtain ⟨j, rfl⟩ := hst e
      obtain ⟨x, -, hx⟩ := exists_height hρ ((st j).direction * t)
      refine ⟨(j, x), ?_⟩
      show ShellSweep.sweep _ x = _
      rw [hx _ (periodic_annulus T _), annulus, ← mul_assoc]
      rcases (st j).direction_eq with hd | hd <;> simp [hd, chart]
  have hnor : S.normal = strandCylinderField T γ := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨st p.1, (st p.1).direction * (2 * Real.pi * L 0 p.2.1), _, Ring.height_mem p.2, ?_⟩
      rw [radialField_parallelField]
      rfl
    · rintro ⟨e, t, ρ, hρ, rfl⟩
      obtain ⟨j, rfl⟩ := hst e
      obtain ⟨x, -, hx⟩ := exists_height hρ ((st j).direction * t)
      refine ⟨(j, x), ?_⟩
      show (⟨ShellSweep.sweep _ x, ShellSweep.sweep _ x⟩ : TangentBundle (𝓡 4) E4) = _
      rw [hx _ (periodic_annulus T _), hx _ (periodic_annulusField T _),
        radialField_parallelField, annulus, annulusField,
        show (st j).direction * ((st j).direction * t) = t by
          rcases (st j).direction_eq with hd | hd <;> simp [hd]]
  -- the frames at the two ends
  have hfr : ∀ (e : Strand k) (t c ρ : ℝ), 0 < c → ρ = 1 / 2 ∨ ρ = 1 →
      ((⟨annulus T γ e (ρ, t), fderiv ℝ (annulus T γ e) (ρ, t) (ρ, 0)⟩ : TangentBundle (𝓡 4) E4),
        (⟨annulus T γ e (ρ, t), c • fderiv ℝ (annulus T γ e) (ρ, t) (0, 1)⟩ :
          TangentBundle (𝓡 4) E4)) ∈ S.frames := by
    intro e t c ρ hc hρ
    obtain ⟨j, rfl⟩ := hst e
    obtain ⟨x, hxρ, hx⟩ := exists_height
      (show ρ ∈ Icc (1 / 2 : ℝ) 1 by rcases hρ with rfl | rfl <;> norm_num) t
    have hper := periodic_annulus T (γ := γ) (st j)
    have hder : ∀ r : ℝ, fderiv ℝ (annulus T γ (st j))
        ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) (r, 0) =
          fderiv ℝ (annulus T γ (st j)) (ρ, t) (r, 0) ∧
        fderiv ℝ (annulus T γ (st j))
          ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) (0, r) =
            fderiv ℝ (annulus T γ (st j)) (ρ, t) (0, r) := fun r => by
      have key : ∀ v : ℝ × ℝ, Function.Periodic
          (fun s => fderiv ℝ (annulus T γ (st j)) (ρ, s) v) (2 * Real.pi) := fun v s => by
        have e : (fun y : ℝ × ℝ => annulus T γ (st j) (y + (0, 2 * Real.pi))) =
            annulus T γ (st j) := funext fun y => by
          have he : y + ((0 : ℝ), 2 * Real.pi) = (y.1, y.2 + 2 * Real.pi) := by ext <;> simp
          rw [he]
          exact hper y.1 y.2
        have h := fderiv_comp_add_right (𝕜 := ℝ) (f := annulus T γ (st j)) (x := (ρ, s))
          ((0 : ℝ), 2 * Real.pi)
        rw [e, Prod.mk_add_mk, add_zero] at h
        exact DFunLike.congr_fun h.symm v
      have hv : ∀ v : ℝ × ℝ, fderiv ℝ (annulus T γ (st j))
          (ρ, 2 * Real.pi * L 0 x.1) v = fderiv ℝ (annulus T γ (st j)) (ρ, t) v := fun v => by
        have hP := key v
        have hG := hx (fun q => fderiv ℝ (annulus T γ (st j)) (ρ, q.2) v) fun _ s => hP s
        simpa [ShellSweep.sweep] using hG
      rw [hxρ]
      exact ⟨hv _, hv _⟩
    have hs : Ring.sign x = if ρ = 1 then -1 else 1 := by
      rcases hρ with rfl | rfl
      · rw [Ring.sign, show side x = false from decide_eq_false (by linarith)]
        norm_num
      · rw [Ring.sign, show side x = true from decide_eq_true (by linarith)]
        simp
    obtain ⟨B, hB, h0, h1⟩ := Ring.exists_basis x
      (a := if ρ = 1 then -2 else 1) (b := (if ρ = 1 then -1 else 1) * (c / (2 * Real.pi)))
      (by rcases hρ with rfl | rfl <;> norm_num <;> positivity)
    refine ⟨(j, x), B, ?_, ?_⟩
    · rw [AnnulusCopies.orientation_toFun]
      exact hB
    · have hp : annulus T γ (st j) (ρ, t) = ι (j, x) := (hx _ hper).symm
      rw [hp]
      refine Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
        (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
      · refine Eq.trans ?_ ((hd (j, x) (B 0)).trans
          ((congrArg _ h0).trans (mfderiv_piece T _ (hb.1 _) x _))).symm
        rw [(hder _).1, (hder _).2, Ring.vec2_zero, Ring.vec2_one, hs]
        rw [show ((ρ, 0) : ℝ × ℝ) = ρ • (1, 0) by simp, map_smul]
        rcases hρ with rfl | rfl <;> norm_num <;> rfl
      · refine Eq.trans ?_ ((hd (j, x) (B 1)).trans
          ((congrArg _ h1).trans (mfderiv_piece T _ (hb.1 _) x _))).symm
        rw [(hder _).1, (hder _).2, Ring.vec2_zero, Ring.vec2_one, hs]
        rcases hρ with rfl | rfl <;> norm_num <;> congr 1
  have hbd : S.boundary =
      {z | ∃ (e : Strand k) (t : ℝ), z = (strandCurve T e t : E4)} ∪
        {z | ∃ (e : Strand k) (t : ℝ), z = (1 / 2 : ℝ) • (strandCurve T e t : E4)} := by
    have hbp : ∀ p : AnnulusCopies.Copies n,
        (𝓡∂ 2).IsBoundaryPoint p ↔ (𝓡∂ 2).IsBoundaryPoint p.2 := fun p => by
      show _ ∈ _ ↔ _ ∈ _
      rw [show extChartAt (𝓡∂ 2) p p = extChartAt (𝓡∂ 2) p.2 p.2 from
        AnnulusCopies.extChartAt_copy p.1 p.2 p.2]
    have hmem : ∀ x : Ann, (𝓡∂ 2).IsBoundaryPoint x ↔ (x.2 : ℝ) = 0 ∨ (x.2 : ℝ) = 1 := fun x => by
      show x ∈ (𝓡∂ 2).boundary Ann ↔ _
      rw [boundary_ann]
      rfl
    show ι '' _ = _
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases (hmem _).1 ((hbp p).1 hp) with h | h
      · refine Or.inr ⟨st p.1, 2 * Real.pi * L 0 p.2.1, ?_⟩
        show (_ : ℝ) • _ = _
        rw [coe_strandCurve, ← (hb.2.1 _).1]
        norm_num [h]
      · refine Or.inl ⟨σ.onStrands (st p.1), 2 * Real.pi * L 0 p.2.1, ?_⟩
        show (_ : ℝ) • _ = _
        rw [coe_strandCurve, ← (hb.2.1 _).2, (onStrands_fst σ _).2, (onStrands_fst σ _).1]
        norm_num [h]
    · rintro (⟨e, t, rfl⟩ | ⟨e, t, rfl⟩)
      · obtain ⟨j, hj⟩ := hst (σ.onStrands.symm e)
        obtain ⟨x, hxρ, hx⟩ := exists_height (ρ := 1) ⟨by norm_num, le_rfl⟩ t
        refine ⟨(j, x), (hbp _).2 ((hmem x).2 (Or.inr (by linarith))), ?_⟩
        show ShellSweep.sweep _ x = _
        rw [hx _ (periodic_annulus T _), annulus, hj, one_smul, (hb.2.1 _).2, coe_strandCurve]
        simp only [Equiv.apply_symm_apply]
        rw [← (onStrands_fst σ (σ.onStrands.symm e)).2, ← (onStrands_fst σ _).1,
          Equiv.apply_symm_apply]
      · obtain ⟨j, hj⟩ := hst e
        obtain ⟨x, hxρ, hx⟩ := exists_height (ρ := 1 / 2) ⟨le_rfl, by norm_num⟩ t
        refine ⟨(j, x), (hbp _).2 ((hmem x).2 (Or.inl (by linarith))), ?_⟩
        show ShellSweep.sweep _ x = _
        rw [hx _ (periodic_annulus T _), annulus, hj, (hb.2.1 _).1, coe_strandCurve]
  exact ⟨S, hcar, hnor, hbd, hfr⟩

include hb in
/-- A point of a moving strand at one of the two spheres is a point of the cable. -/
theorem mem_cable_of_end (e : Strand k) (t ρ : ℝ) (q : sphere (0 : E4) 1)
    (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (r : ℝ) (hr : r = 1 / 2 ∨ r = 1)
    (h : ρ • (T e.1 (t, γ e ρ) : E4) = r • (q : E4)) : q ∈ (cable T k).carrier := by
  have h' := congrArg norm h
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) hρ.1),
    abs_of_nonneg (by rcases hr with rfl | rfl <;> norm_num)] at h'
  subst h'
  have hq : (T e.1 (t, γ e ρ) : E4) = q :=
    smul_right_injective E4 (by linarith [hρ.1] : ρ ≠ 0) h
  have hdd : e.direction * (e.direction * t) = t := by
    rcases e.direction_eq with hd | hd <;> simp [hd]
  rw [carrier_cable_eq]
  rcases hr with rfl | rfl
  · refine ⟨e, e.direction * t, (Subtype.ext hq).symm.trans ?_⟩
    rw [strandCurve, ← (hb.2.1 e).1, hdd]
  · refine ⟨σ.onStrands e, e.direction * t, (Subtype.ext hq).symm.trans ?_⟩
    rw [strandCurve, ← (hb.2.1 e).2, (onStrands_fst σ e).1, (onStrands_fst σ e).2, hdd]

include hb in
/-- At the inner sphere the surface runs from the cable, radius first. -/
theorem frames_inner {S : Surface (𝓡 4) E4}
    (hfr : ∀ (e : Strand k) (t c ρ : ℝ), 0 < c → ρ = 1 / 2 ∨ ρ = 1 →
      ((⟨annulus T γ e (ρ, t), fderiv ℝ (annulus T γ e) (ρ, t) (ρ, 0)⟩ :
          TangentBundle (𝓡 4) E4),
        (⟨annulus T γ e (ρ, t), c • fderiv ℝ (annulus T γ e) (ρ, t) (0, 1)⟩ :
          TangentBundle (𝓡 4) E4)) ∈ S.frames)
    (e : Strand k) (t c : ℝ) (hc : 0 < c) :
    ∃ u : E4, 0 < ⟪u, (strandCurve T e t : E4)⟫ ∧
      ((⟨(1 / 2 : ℝ) • (strandCurve T e t : E4), (1 / 2 : ℝ) • u⟩ : TangentBundle (𝓡 4) E4),
        (⟨(1 / 2 : ℝ) • (strandCurve T e t : E4), (1 / 2 : ℝ) •
          (c • fderiv ℝ (chart T e.1) (e.direction * t, e.point) (e.direction, 0))⟩ :
            TangentBundle (𝓡 4) E4)) ∈ S.frames := by
  refine ⟨fderiv ℝ (annulus T γ e) (1 / 2, t) (1, 0), ?_, ?_⟩
  · rw [(fderiv_annulus T e (hb.1 e) _ _).1, (hb.2.1 e).1, coe_strandCurve, inner_add_left,
      real_inner_smul_left, real_inner_comm _ (fderiv ℝ _ _ _), inner_chart,
      real_inner_self_eq_norm_sq, norm_chart]
    norm_num
  · have h := hfr e t c (1 / 2) hc (Or.inl rfl)
    rw [show annulus T γ e (1 / 2, t) = (1 / 2 : ℝ) • (strandCurve T e t : E4) by
      rw [annulus, (hb.2.1 e).1]; rfl, (fderiv_annulus T e (hb.1 e) _ _).2,
      show (((1 / 2 : ℝ), 0) : ℝ × ℝ) = (1 / 2 : ℝ) • (1, 0) by simp, map_smul,
      smul_comm c, (hb.2.1 e).1] at h
    exact h

include hb in
/-- At the outer sphere the surface runs to the cable, radius first. -/
theorem frames_outer {S : Surface (𝓡 4) E4}
    (hfr : ∀ (e : Strand k) (t c ρ : ℝ), 0 < c → ρ = 1 / 2 ∨ ρ = 1 →
      ((⟨annulus T γ e (ρ, t), fderiv ℝ (annulus T γ e) (ρ, t) (ρ, 0)⟩ :
          TangentBundle (𝓡 4) E4),
        (⟨annulus T γ e (ρ, t), c • fderiv ℝ (annulus T γ e) (ρ, t) (0, 1)⟩ :
          TangentBundle (𝓡 4) E4)) ∈ S.frames)
    (e : Strand k) (t c : ℝ) (hc : 0 < c) :
    ∃ u : E4, 0 < ⟪u, (strandCurve T e t : E4)⟫ ∧
      ((⟨(strandCurve T e t : E4), u⟩ : TangentBundle (𝓡 4) E4),
        (⟨(strandCurve T e t : E4),
          c • fderiv ℝ (chart T e.1) (e.direction * t, e.point) (e.direction, 0)⟩ :
            TangentBundle (𝓡 4) E4)) ∈ S.frames := by
  obtain ⟨a, rfl⟩ := σ.onStrands.surjective e
  have hch : chart T a.1 (a.direction * t, γ a 1) = strandCurve T (σ.onStrands a) t := by
    rw [coe_strandCurve, (hb.2.1 a).2, (onStrands_fst σ a).1, (onStrands_fst σ a).2]
  refine ⟨fderiv ℝ (annulus T γ a) (1, t) (1, 0), ?_, ?_⟩
  · rw [(fderiv_annulus T a (hb.1 a) _ _).1, ← hch, inner_add_left, real_inner_smul_left,
      real_inner_comm _ (fderiv ℝ _ _ _), inner_chart, real_inner_self_eq_norm_sq, norm_chart]
    norm_num
  · have h := hfr a t c 1 hc (Or.inr rfl)
    rw [show annulus T γ a (1, t) = (strandCurve T (σ.onStrands a) t : E4) by
        rw [annulus, one_smul, hch], (fderiv_annulus T a (hb.1 a) _ _).2, one_smul,
      (hb.2.1 a).2] at h
    rw [(onStrands_fst σ a).1, (onStrands_fst σ a).2]
    exact h

include hb in
/-- The framing of the moving strands restricts to that of the cable at both ends. -/
theorem framing_ends (r : ℝ) (hr : r = 1 / 2 ∨ r = 1)
    (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) (hv : v ∈ (cable T k).framing) :
    tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : E4) 1 => r • (q : E4)) v ∈
      strandCylinderField T γ := by
  obtain ⟨e, t, rfl⟩ := hv
  rw [Ring.tangentMap_smul_coe]
  rcases hr with rfl | rfl
  · refine ⟨e, t, _, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [radialField_parallelField, (hb.2.1 e).1, ← field_eq]
    rfl
  · obtain ⟨a, rfl⟩ := σ.onStrands.surjective e
    refine ⟨a, t, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [radialField_parallelField, (hb.2.1 a).2, ← (onStrands_fst σ a).1, ← field_eq]
    rfl

include hb in
/-- **The cobordism of a geometric braid exists**: the moving strands are a diagram from the
cable to itself over the ball of radius `1/2`. -/
theorem exists_diagram :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k),
      (∀ q, (E.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
        E.surface.carrier = strandCylinders T γ ∧ E.surface.normal = strandCylinderField T γ := by
  obtain ⟨S, hcar, hnor, hbd, hfr⟩ := exists_surface T hb
  let b : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 (1 / 2) (by norm_num)
  have hb2 : ∀ q, b.toFun q = (1 / 2 : ℝ) • q := fun q => by simp [b, Ball.affine]
  have hbs : b.sphereMap = fun q : sphere (0 : E4) 1 => (1 / 2 : ℝ) • (q : E4) :=
    funext fun q => hb2 q
  have hstd : Ball.standard.sphereMap = fun q : sphere (0 : E4) 1 => (1 : ℝ) • (q : E4) :=
    funext fun q => (one_smul ℝ _).symm
  have hnorm : ∀ z ∈ S.carrier, 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
    rw [hcar]
    rintro z ⟨e, t, ρ, hρ, rfl⟩
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) hρ.1)]
    exact hρ
  have hmem : ∀ q ∈ (cable T k).carrier, ∀ r : ℝ, r = 1 / 2 ∨ r = 1 →
      r • (q : E4) ∈ S.carrier := by
    rw [carrier_cable_eq, hcar]
    rintro q ⟨e, u, rfl⟩ r (rfl | rfl)
    · exact ⟨e, e.direction * u, _, ⟨le_rfl, by norm_num⟩, by rw [(hb.2.1 e).1]; rfl⟩
    · refine ⟨σ.onStrands.symm e, e.direction * u, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [(hb.2.1 _).2, ← (onStrands_fst σ (σ.onStrands.symm e)).1, Equiv.apply_symm_apply]
      rfl
  have hin : S.carrier ∩ b.image = b.sphereMap '' (cable T k).carrier := by
    rw [hbs]
    ext z
    constructor
    · rintro ⟨hz, q, hq, rfl⟩
      have hq1 := (hnorm _ hz).1
      rw [hb2, norm_smul] at hq1
      norm_num at hq1
      have hqs : q ∈ sphere (0 : E4) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hq) (by linarith))
      rw [hcar] at hz
      obtain ⟨e, t, ρ, hρ, h⟩ := hz
      rw [hb2] at h ⊢
      exact ⟨⟨q, hqs⟩, mem_cable_of_end T hb e t ρ ⟨q, hqs⟩ hρ _ (Or.inl rfl) h.symm, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hmem q hq _ (Or.inl rfl), _, sphere_subset_closedBall q.2, hb2 _⟩
  have hrange : S.carrier ∩ Set.range b.sphereMap = b.sphereMap '' (cable T k).carrier := by
    refine subset_antisymm ((Set.inter_subset_inter_right _ ?_).trans_eq hin)
      (Set.subset_inter (hin ▸ Set.inter_subset_left) (Set.image_subset_range _ _))
    rintro _ ⟨q, rfl⟩
    exact ⟨q, sphere_subset_closedBall q.2, rfl⟩
  refine ⟨⟨fun _ => b, S, fun _ _ h => absurd rfl h, fun _ => hin, fun _ => ⟨hrange, ?_, ?_⟩,
    fun _ => ?_, fun z hz => mem_closedBall_zero_iff.2 (hnorm z hz).2, ⟨?_, ?_, ?_⟩, ?_⟩,
    hb2, hcar, hnor⟩
  · rintro v ⟨e, t, c, hc, rfl⟩
    obtain ⟨u, hu, hf⟩ := frames_inner T hb hfr e t c hc
    refine ⟨u, hu, ?_⟩
    have hbf : HasFDerivAt b.toFun ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4)
        (strandCurve T e t : E4) := by
      rw [show b.toFun = fun q => (1 / 2 : ℝ) • q from funext hb2]
      exact (hasFDerivAt_id (𝕜 := ℝ) _).const_smul (1 / 2 : ℝ)
    rw [hbs, Ring.tangentMap_smul_coe, hb2, mfderiv_eq_fderiv, hbf.fderiv,
      mfderiv_coe_strandCurve]
    exact hf
  · rintro _ ⟨v, hv, rfl⟩
    rw [hnor, hbs]
    exact framing_ends T hb _ (Or.inl rfl) v hv
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, hb2, norm_smul]
    have := mem_closedBall_zero_iff.1 hq
    norm_num
    linarith
  · rw [hstd]
    ext z
    constructor
    · rintro ⟨hz, q, rfl⟩
      rw [hcar] at hz
      obtain ⟨e, t, ρ, hρ, h⟩ := hz
      exact ⟨q, mem_cable_of_end T hb e t ρ q hρ _ (Or.inr rfl) h.symm, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hmem q hq _ (Or.inr rfl), _, rfl⟩
  · rintro v ⟨e, t, c, hc, rfl⟩
    obtain ⟨u, hu, hf⟩ := frames_outer T hb hfr e t c hc
    refine ⟨u, hu, ?_⟩
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id, hstd, Ring.tangentMap_smul_coe,
      mfderiv_coe_strandCurve, one_smul, one_smul]
    exact hf
  · rintro _ ⟨v, hv, rfl⟩
    rw [hnor, hstd]
    exact framing_ends T hb _ (Or.inr rfl) v hv
  · rw [hbd, carrier_cable_eq, hbs, Set.iUnion_const]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨e, t, rfl⟩ | ⟨e, t, rfl⟩)
      · exact Or.inl ⟨_, ⟨e, t, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨e, t, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨e, t, rfl⟩, rfl⟩ | ⟨_, ⟨e, t, rfl⟩, rfl⟩)
      · exact Or.inl ⟨e, t, rfl⟩
      · exact Or.inr ⟨e, t, rfl⟩

end Lasagna.BraidShell

end
