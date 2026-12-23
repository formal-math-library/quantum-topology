import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DipoleAngle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeTwist

/-!
# Surgery on dipoles of parallel circles in tubes

In each tube of a system take the circles over two poles of the disc, framed with one turn in
opposite senses. Surgery on them gives the manifold back: off the cores the gluing is the twist of
the tubes by the turn of the dipole, so a curve across a tube between the poles is carried to one
that goes once round it.

## Main definitions

* `Canon.dipoleTubes`, `Canon.dipoleDuals`: the tubes of the surgery and the new ones.

## Main results

* `Canon.IsTubeSystem.isSurgeryExchange_dipole`: the surgery.
* `Canon.IsTubeSystem.preservesOrientationAt_dipoleTubes`: its tubes are positive.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

namespace Dipole

/-- A point of the circle at an integer distance. -/
theorem unitPoint_add_int (t : ℝ) (k : ℤ) : unitPoint (t + k) = unitPoint t :=
  congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨k, by ring⟩)

/-- The disc about a pole, its coordinate turning `m` times along the circle. -/
def rim (c : ℂ) (m : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, c + squeeze 1 p.2 * unitPoint (m * p.1))

theorem rim_snd_mem (c : ℂ) (m : ℝ) (p : ℝ × ℂ) : ‖(rim c m p).2 - c‖ < 1 := by
  rw [rim, add_sub_cancel_left, norm_mul, norm_unitPoint, mul_one]
  exact norm_squeeze_lt one_pos _

/-- The disc about a pole is a chart. -/
theorem isLocalDiffeomorphAt_rim (c : ℂ) (m : ℝ) (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (rim c m) p := by
  have hu : ∀ s : ℝ, unitPoint (m * s) * unitPoint (-(m * s)) = 1 := fun s => by
    rw [mul_comm, unitPoint_neg_mul_self]
  let R : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ ℝ × ℂ :=
    { toFun := fun q => (q.1, c + q.2 * unitPoint (m * q.1))
      invFun := fun q => (q.1, (q.2 - c) * unitPoint (-(m * q.1)))
      left_inv := fun q => Prod.ext rfl (by simp [mul_assoc, hu])
      right_inv := fun q => Prod.ext rfl (by
        show c + (q.2 - c) * unitPoint (-(m * q.1)) * unitPoint (m * q.1) = q.2
        rw [mul_assoc, unitPoint_neg_mul_self, mul_one, add_sub_cancel])
      contMDiff_toFun := (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.mul
        (contDiff_unitPoint.comp (contDiff_const.mul contDiff_fst))))).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).mul
        (contDiff_unitPoint.comp (contDiff_const.mul contDiff_fst).neg))).contMDiff }
  exact (isLocalDiffeomorphAt_squeeze one_pos p).comp _ _ (R.isLocalDiffeomorph _)

/-- At the middle of the disc the squeeze has the identity as differential. -/
theorem hasFDerivAt_squeeze_snd (t : ℝ) :
    HasFDerivAt (fun q : ℝ × ℂ => squeeze 1 q.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) (t, 0) := by
  have h : HasFDerivAt (squeeze 1) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hc : DifferentiableAt ℝ (fun z : ℂ => (1 : ℝ) * (√(1 + ‖z‖ ^ 2))⁻¹) 0 := by
      have h : DifferentiableAt ℝ (fun z : ℂ => ‖z‖ ^ 2) 0 := differentiableAt_id.norm_sq ℝ
      exact ((h.const_add 1).sqrt (by simp)).inv (by simp) |>.const_mul 1
    refine ((hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => squeeze_eq one_pos z)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  simpa using! HasFDerivAt.comp (g := squeeze 1) (f := Prod.snd) (t, (0 : ℂ)) h hasFDerivAt_snd

/-- The rim is positive at the middle of its core. -/
theorem preservesOrientationAt_rim (c : ℂ) (m : ℝ) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation SolidTorus.coverManifoldOrientation
      (rim c m) 0 := by
  have hs : HasFDerivAt (fun q : ℝ × ℂ => squeeze 1 q.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) 0 :=
    hasFDerivAt_squeeze_snd 0
  have hu : DifferentiableAt ℝ (fun q : ℝ × ℂ => unitPoint (m * q.1)) 0 :=
    (contDiff_unitPoint.differentiable (by simp) _).comp _
      (differentiableAt_fst.const_mul m)
  have hD : HasFDerivAt (rim c m) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) 0 := by
    refine (hasFDerivAt_fst.prodMk ((hs.mul hu.hasFDerivAt).const_add c)).congr_fderiv ?_
    ext v <;> simp [squeeze_zero, unitPoint]
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (rim c m) 0).toLinearMap
    SolidTorus.coverOrientation SolidTorus.coverOrientation
  rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (rim c m) 0 = ContinuousLinearMap.id ℝ _ from
    mfderiv_eq_fderiv.trans hD.fderiv]
  exact preservesOrientation_id _

/-- The angle of a point seen from the second pole, in turns. -/
def angleB (z : ℂ) : ℝ := (poleB - z).arg / (2 * Real.pi)

/-- The angle of a point seen from the first pole, in turns. -/
def angleA (z : ℂ) : ℝ := (z - poleA).arg / (2 * Real.pi)

/-- The new disc about the first pole. -/
def dualA (p : ℝ × ℂ) : ℝ × ℂ :=
  (fun q : ℝ × ℂ => (1 * q.1 + (-angleB q.2 - 1 / 2), q.2)) (rim poleA 1 (p.1, conj p.2))

/-- The new disc about the second pole. -/
def dualB (p : ℝ × ℂ) : ℝ × ℂ :=
  (fun q : ℝ × ℂ => (-1 * q.1 + angleA q.2, q.2)) (rim poleB 1 p)

/-- Near each pole the other one lies to one side. -/
theorem mem_slitPlane_of_near {z : ℂ} :
    (‖z - poleA‖ < 1 → poleB - z ∈ Complex.slitPlane ∧ ‖z‖ ≤ 3) ∧
      (‖z - poleB‖ < 1 → z - poleA ∈ Complex.slitPlane ∧ ‖z‖ ≤ 3) := by
  constructor <;> intro h <;> refine ⟨Complex.mem_slitPlane_iff.2 (.inl ?_), ?_⟩
  · have := (Complex.abs_re_le_norm (z - poleA)).trans_lt h
    rw [abs_lt] at this
    simp [poleA, poleB] at this ⊢
    linarith
  · linarith [norm_sub_norm_le z poleA, norm_pole_lt.1]
  · have := (Complex.abs_re_le_norm (z - poleB)).trans_lt h
    rw [abs_lt] at this
    simp [poleA, poleB] at this ⊢
    linarith
  · linarith [norm_sub_norm_le z poleB, norm_pole_lt.2]

theorem isLocalDiffeomorphAt_dualA (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ dualA p := by
  let C : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (rim poleA 1 ∘ C) p :=
    (C.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorphAt_rim poleA 1 _)
  refine h₁.comp (K := 𝓘(ℝ, ℝ × ℂ)) (P := ℝ × ℂ)
    (g := fun q : ℝ × ℂ => (1 * q.1 + (-angleB q.2 - 1 / 2), q.2)) ?_
  exact isLocalDiffeomorphAt_coverShear (U := Metric.ball poleA 1) (by norm_num) Metric.isOpen_ball
    (((contDiffOn_arg_comp (contDiff_const.sub contDiff_id).contDiffOn fun z hz =>
      (mem_slitPlane_of_near.1 (mem_ball_iff_norm.1 hz)).1).div_const _).neg.sub contDiffOn_const)
    (mem_ball_iff_norm.2 (rim_snd_mem _ _ _))

theorem isLocalDiffeomorphAt_dualB (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ dualB p := by
  refine (isLocalDiffeomorphAt_rim poleB 1 p).comp (K := 𝓘(ℝ, ℝ × ℂ)) (P := ℝ × ℂ)
    (g := fun q : ℝ × ℂ => (-1 * q.1 + angleA q.2, q.2)) ?_
  exact isLocalDiffeomorphAt_coverShear (U := Metric.ball poleB 1) (by norm_num) Metric.isOpen_ball
    ((contDiffOn_arg_comp (contDiff_id.sub contDiff_const).contDiffOn fun z hz =>
      (mem_slitPlane_of_near.2 (mem_ball_iff_norm.1 hz)).1).div_const _)
    (mem_ball_iff_norm.2 (rim_snd_mem _ _ _))

/-- The turn at a point in polar coordinates about both poles. -/
theorem exp_eq_turn {z : ℂ} (hz : ‖z‖ ≤ 3) {ρ σ x y : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (ha : z - poleA = ρ * unitPoint x) (hb : z - poleB = σ * unitPoint y) :
    Circle.exp (2 * Real.pi * (x - y)) = turn z := by
  have hu : ∀ t : ℝ, unitPoint t ≠ 0 := fun t => Circle.coe_ne_zero _
  have ha0 : z ≠ poleA := fun e => mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (hu x)
    (ha.symm.trans (sub_eq_zero.2 e))
  have hb0 : z ≠ poleB := fun e => mul_ne_zero (Complex.ofReal_ne_zero.2 hσ.ne') (hu y)
    (hb.symm.trans (sub_eq_zero.2 e))
  refine Subtype.ext ?_
  show unitPoint (x - y) = (turn z : ℂ)
  have he : unitPoint (x - y) * unitPoint y = unitPoint x := by
    rw [← unitPoint_add, sub_add_cancel]
  rw [coe_turn hz ha0 hb0, quotient, ha, hb, norm_div, norm_mul, norm_mul, norm_unitPoint,
    norm_unitPoint, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hρ, abs_of_pos hσ]
  have := Complex.ofReal_ne_zero.2 hρ.ne'
  have := Complex.ofReal_ne_zero.2 hσ.ne'
  have := hu y
  push_cast
  field_simp
  linear_combination he

end Dipole

open Dipole

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {J : Fin n → ℝ × ℂ → M}

/-- The tubes about the two circles in each tube, framed with one turn in opposite senses. -/
def dipoleTubes (J : Fin n → ℝ × ℂ → M) : Fin (n + n) → ℝ × ℂ → M :=
  Fin.append (fun i => J i ∘ rim poleA (-1)) fun i => J i ∘ rim poleB 1

/-- The tubes of the surgered manifold. -/
def dipoleDuals (J : Fin n → ℝ × ℂ → M) : Fin (n + n) → ℝ × ℂ → M :=
  Fin.append (fun i => J i ∘ dualA) fun i => J i ∘ dualB

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Both families have as cores the circles over the poles. -/
theorem mem_tubeCores_dipole {x : M} :
    (x ∈ tubeCores (dipoleTubes J) ↔
        ∃ i u, x = J i (u, poleA) ∨ x = J i (u, poleB)) ∧
      (x ∈ tubeCores (dipoleDuals J) ↔
        ∃ i u, x = J i (u, poleA) ∨ x = J i (u, poleB)) := by
  simp only [dipoleTubes, dipoleDuals, tubeCores_append, mem_union]
  simp only [tubeCores, mem_iUnion, mem_range, comp_apply, rim, dualA, dualB, squeeze_zero,
    zero_mul, add_zero, map_zero]
  constructor <;> constructor
  · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
    exacts [⟨i, t, .inl rfl⟩, ⟨i, t, .inr rfl⟩]
  · rintro ⟨i, u, rfl | rfl⟩
    exacts [.inl ⟨i, u, rfl⟩, .inr ⟨i, u, rfl⟩]
  · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
    exacts [⟨i, _, .inl rfl⟩, ⟨i, _, .inr rfl⟩]
  · rintro ⟨i, u, rfl | rfl⟩
    · exact .inl ⟨i, u + angleB poleA + 1 / 2, congrArg (J i) (Prod.ext (by ring) rfl)⟩
    · exact .inr ⟨i, angleA poleB - u, congrArg (J i) (Prod.ext (by ring) rfl)⟩

namespace IsTubeSystem

/-- A periodic chart of the cover, injective up to the period, carries tubes to tubes. -/
theorem comp_cover (h : IsTubeSystem J) {P : ℝ × ℂ → ℝ × ℂ}
    (hP : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ P p)
    (hper : ∀ t z, ∃ k : ℤ, P (t + 1, z) = ((P (t, z)).1 + k, (P (t, z)).2))
    (hinj : ∀ p q, (P p).2 = (P q).2 → ∀ k : ℤ, (P q).1 = (P p).1 + k →
      p.2 = q.2 ∧ ∃ l : ℤ, q.1 = p.1 + l) :
    IsTubeSystem fun i => J i ∘ P where
  isLocalDiffeomorph i p := (hP p).comp _ _ (h.isLocalDiffeomorph i _)
  periodic i t z := by
    obtain ⟨k, hk⟩ := hper t z
    simp only [comp_apply, hk, h.periodic_int]
  eq_imp i j p q e := by
    obtain ⟨hij, hz, k, hk⟩ := h.eq_imp i j _ _ e
    exact ⟨hij, hinj p q hz k hk⟩

theorem isTubeSystem_rim (h : IsTubeSystem J) (c : ℂ) {m : ℤ} :
    IsTubeSystem fun i => J i ∘ rim c m := by
  refine h.comp_cover (isLocalDiffeomorphAt_rim c m) (fun t z => ⟨1, ?_⟩) fun p q hz k hk => ?_
  · simp only [rim, Int.cast_one, mul_add, mul_one, unitPoint_add_int]
  · refine ⟨?_, k, hk⟩
    simp only [rim] at hz hk
    rw [hk, mul_add, ← Int.cast_mul, unitPoint_add_int, add_right_inj] at hz
    exact squeeze_injective (mul_right_cancel₀ (Circle.coe_ne_zero _) hz)

theorem isTubeSystem_dualA (h : IsTubeSystem J) : IsTubeSystem fun i => J i ∘ dualA := by
  refine h.comp_cover isLocalDiffeomorphAt_dualA (fun t z => ⟨1, ?_⟩) fun p q hz k hk => ?_
  · simp only [dualA, rim, one_mul, Int.cast_one, unitPoint_add_one]
    exact Prod.ext (by ring) rfl
  · simp only [dualA, rim, one_mul] at hz hk
    rw [← hz] at hk
    have hl : q.1 = p.1 + k := by linarith
    rw [hl, unitPoint_add_int, add_right_inj] at hz
    exact ⟨(starRingEnd ℂ).injective
      (squeeze_injective (mul_right_cancel₀ (Circle.coe_ne_zero _) hz)), k, hl⟩

theorem isTubeSystem_dualB (h : IsTubeSystem J) : IsTubeSystem fun i => J i ∘ dualB := by
  refine h.comp_cover isLocalDiffeomorphAt_dualB (fun t z => ⟨-1, ?_⟩) fun p q hz k hk => ?_
  · simp only [dualB, rim, one_mul, Int.cast_one, Int.cast_neg, unitPoint_add_one]
    exact Prod.ext (by ring) rfl
  · simp only [dualB, rim, one_mul] at hz hk
    rw [← hz] at hk
    have hl : q.1 = p.1 + ((-k : ℤ) : ℝ) := by push_cast; linarith
    rw [hl, unitPoint_add_int, add_right_inj] at hz
    exact ⟨squeeze_injective (mul_right_cancel₀ (Circle.coe_ne_zero _) hz), -k, hl⟩

theorem disjoint_rims (h : IsTubeSystem J) {P Q : ℝ × ℂ → ℝ × ℂ}
    (hP : ∀ p, ‖(P p).2 - poleA‖ < 1) (hQ : ∀ p, ‖(Q p).2 - poleB‖ < 1) (i j : Fin n) :
    Disjoint (range (J i ∘ P)) (range (J j ∘ Q)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, e⟩
  obtain ⟨-, hz, -⟩ := h.eq_imp j i _ _ e
  have h1 := (Complex.abs_re_le_norm _).trans_lt (hP p)
  have h2 := (Complex.abs_re_le_norm _).trans_lt (hQ q)
  rw [hz] at h2
  rw [abs_lt] at h1 h2
  simp [poleA, poleB] at h1 h2
  linarith

/-- The tubes of the dipoles form a system. -/
theorem isTubeSystem_dipoleTubes (h : IsTubeSystem J) : IsTubeSystem (dipoleTubes J) := by
  have hA := h.isTubeSystem_rim poleA (m := -1)
  have hB := h.isTubeSystem_rim poleB (m := 1)
  push_cast at hA hB
  exact hA.append hB (h.disjoint_rims (rim_snd_mem _ _) (rim_snd_mem _ _))

/-- The new tubes form a system. -/
theorem isTubeSystem_dipoleDuals (h : IsTubeSystem J) : IsTubeSystem (dipoleDuals J) :=
  h.isTubeSystem_dualA.append h.isTubeSystem_dualB
    (h.disjoint_rims (fun _ => rim_snd_mem _ _ _) fun _ => rim_snd_mem _ _ _)

variable [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- The tubes of the dipoles are positive. -/
theorem preservesOrientationAt_dipoleTubes (h : IsTubeSystem J)
    (hpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation o (J i) p)
    (d : Fin (n + n)) (p : ℝ × ℂ) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation o (dipoleTubes J d) p := by
  have hd := h.isTubeSystem_dipoleTubes
  refine PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
    (fun y _ => ((hd.isLocalDiffeomorph d y).contMDiffAt).of_le (by simp))
    (fun y _ => bijective_differential (hd.isLocalDiffeomorph d y) (by simp)) trivial ?_ trivial
  induction d using Fin.addCases <;> simp only [dipoleTubes, Fin.append_left, Fin.append_right] <;>
    exact (hpos _ _).comp (preservesOrientationAt_rim _ _)
      ((h.isLocalDiffeomorph _ _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_rim _ _ _).mdifferentiableAt (by simp))

/-- **Surgery on dipoles gives the manifold back**, by the twist of the tubes. -/
theorem isSurgeryExchange_dipole [T2Space M] (h : IsTubeSystem J)
    (hpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation o (J i) p) :
    IsSurgeryExchange o o (dipoleTubes J) (dipoleDuals J) (tubeTwist J turn) := by
  have hlift : ∀ {x : M}, x ∉ tubeCores (dipoleTubes J) → ∀ i p, J i p = x →
      p.2 ≠ poleA ∧ p.2 ≠ poleB := fun {x} hx i p hp => by
    constructor <;> intro e <;> refine hx (mem_tubeCores_dipole.1.2 ⟨i, p.1, ?_⟩) <;>
      rw [← hp, ← e] <;> simp
  have hinv : ∀ {f : ℂ → Circle} {x : M}, x ∉ tubeCores (dipoleTubes J) →
      tubeTwist J f x ∉ tubeCores (dipoleTubes J) := fun {f x} hx hm => by
    by_cases hq : ∃ q : Fin n × (ℝ × ℂ), J q.1 q.2 = x
    · obtain ⟨⟨i, u, z⟩, rfl⟩ := hq
      obtain ⟨v, hv⟩ := Circle.exp_surjective (f z)
      rw [h.tubeTwist_lift i u z (v := v / (2 * Real.pi))
        (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hv])] at hm
      obtain ⟨j, w, e | e⟩ := mem_tubeCores_dipole.1.1 hm <;>
        obtain ⟨-, hz, -⟩ := h.eq_imp _ _ _ _ e
      · exact (hlift hx i (u, z) rfl).1 hz
      · exact (hlift hx i (u, z) rfl).2 hz
    · rw [tubeTwist, dif_neg hq] at hm
      exact hx hm
  have hout : ∀ z : ℂ, 4 ≤ ‖z‖ → turn z = 1 := fun z => turn_eq_one
  have hcores : tubeCores (dipoleDuals J) = tubeCores (dipoleTubes J) :=
    Set.ext fun x => mem_tubeCores_dipole.2.trans mem_tubeCores_dipole.1.symm
  refine ⟨h.isTubeSystem_dipoleTubes, h.isTubeSystem_dipoleDuals, fun x hx => ?_,
    fun x hx y hy e => ?_, ?_, fun x hx => ?_, fun d t u r hr => ?_⟩
  · exact h.isLocalDiffeomorphAt_tubeTwist hout fun i p hp =>
      exists_lift (hlift hx i p hp).1 (hlift hx i p hp).2
  · have e' := congrArg (tubeTwist J turn⁻¹) e
    rwa [h.tubeTwist_tubeTwist, h.tubeTwist_tubeTwist, mul_inv_cancel,
      h.tubeTwist_eq_self (fun _ _ _ => rfl), h.tubeTwist_eq_self (fun _ _ _ => rfl)] at e'
  · rw [hcores]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hinv hx) fun y hy =>
      ⟨tubeTwist J turn⁻¹ y, hinv hy, ?_⟩
    rw [h.tubeTwist_tubeTwist, inv_mul_cancel, h.tubeTwist_eq_self fun _ _ _ => rfl]
  · exact h.preservesOrientationAt_tubeTwist hpos hout fun i p hp =>
      exists_lift (hlift hx i p hp).1 (hlift hx i p hp).2
  · obtain ⟨s, hs, hsq⟩ : ∃ s : ℝ, 0 < s ∧ ∀ x, squeeze 1 (r * unitPoint x) = s * unitPoint x := by
      refine ⟨(√(1 + r ^ 2))⁻¹ * r, by positivity, fun x => ?_⟩
      rw [squeeze_eq one_pos, norm_mul, norm_unitPoint, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, one_mul, mul_one, Complex.real_smul]
      push_cast
      ring
    have hconj : conj ((r : ℂ) * unitPoint u) = r * unitPoint (-u) := by
      rw [map_mul, Complex.conj_ofReal, unitPoint_eq_exp, unitPoint_eq_exp, ← Complex.exp_conj]
      congr 2
      simp [map_ofNat]
    induction d using Fin.addCases with
    | left i =>
      simp only [dipoleTubes, dipoleDuals, Fin.append_left, comp_apply]
      set z : ℂ := poleA + s * unitPoint (t - u) with hz
      have hd : ‖z - poleA‖ < 1 := by
        have h1 := rim_snd_mem poleA (-1) (u, r * unitPoint t)
        simp only [rim] at h1
        rwa [hsq, mul_assoc, ← unitPoint_add, show t + -1 * u = t - u by ring, ← hz] at h1
      obtain ⟨hslit, h3⟩ := mem_slitPlane_of_near.1 hd
      have hb0 : (0 : ℝ) < ‖poleB - z‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hslit)
      have hv := exp_eq_turn (z := z) h3 hs hb0 (x := t - u) (y := angleB z + 1 / 2)
        (by rw [hz, add_sub_cancel_left]) (by
          rw [unitPoint_add, unitPoint_half, ← mul_assoc, angleB, norm_mul_unitPoint_arg]
          ring)
      rw [show rim poleA (-1) (u, r * unitPoint t) = (u, z) from Prod.ext rfl (by
        show poleA + squeeze 1 (r * unitPoint t) * unitPoint (-1 * u) = z
        rw [hsq, mul_assoc, ← unitPoint_add, hz, show t + -1 * u = t - u by ring]),
        h.tubeTwist_lift i u z hv]
      refine congrArg (J i) ?_
      have hz' : (rim poleA 1 (t, conj ((r : ℂ) * unitPoint u))).2 = z := by
        show poleA + squeeze 1 (conj ((r : ℂ) * unitPoint u)) * unitPoint (1 * t) = z
        rw [hconj, hsq, mul_assoc, ← unitPoint_add, hz, show -u + 1 * t = t - u by ring]
      exact Prod.ext (by
        show 1 * t + (-angleB (rim poleA 1 (t, conj ((r : ℂ) * unitPoint u))).2 - 1 / 2) = _
        rw [hz']
        ring) hz'
    | right i =>
      simp only [dipoleTubes, dipoleDuals, Fin.append_right, comp_apply]
      set z : ℂ := poleB + s * unitPoint (t + u) with hz
      have hd : ‖z - poleB‖ < 1 := by
        have h1 := rim_snd_mem poleB 1 (u, r * unitPoint t)
        rwa [rim, hsq, mul_assoc, ← unitPoint_add, one_mul, ← hz] at h1
      obtain ⟨hslit, h3⟩ := mem_slitPlane_of_near.2 hd
      have ha0 : (0 : ℝ) < ‖z - poleA‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hslit)
      have hv := exp_eq_turn (z := z) h3 ha0 hs (x := angleA z) (y := t + u)
        (by rw [angleA, norm_mul_unitPoint_arg]) (by rw [hz, add_sub_cancel_left])
      rw [show rim poleB 1 (u, r * unitPoint t) = (u, z) from Prod.ext rfl (by
        show poleB + squeeze 1 (r * unitPoint t) * unitPoint (1 * u) = z
        rw [hsq, mul_assoc, ← unitPoint_add, hz, one_mul]),
        h.tubeTwist_lift i u z hv]
      refine congrArg (J i) ?_
      have hz' : (rim poleB 1 (t, (r : ℂ) * unitPoint u)).2 = z := by
        show poleB + squeeze 1 ((r : ℂ) * unitPoint u) * unitPoint (1 * t) = z
        rw [hsq, mul_assoc, ← unitPoint_add, hz, one_mul, add_comm u t]
      exact Prod.ext (by
        show -1 * t + angleA (rim poleB 1 (t, (r : ℂ) * unitPoint u)).2 = _
        rw [hz']
        ring) hz'

end IsTubeSystem

end Canon

end
