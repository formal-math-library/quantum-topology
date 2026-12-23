/-
The degenerations of the projection of a moving link, as degenerations of plane curves.
-/
import Canon.Lemmas.Links3.PlaneCurve.Contact
import Canon.Lemmas.Manifold.CircleExp
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Degenerations
import Canon.Published3.PlaneCurve.Cusp
import Canon.Published3.PlaneCurve.Degeneration

/-!
# Degenerations of the projection of a moving link

The proofs list the degenerations that a moving link in general position avoids, each by linear
equations on the jets of its projection at a few parameters.  At a fixed time the projection is a
plane curve on a union of circles, and the equations say that this curve has the official
degeneration at the points with these parameters.

## Main results

* `Published3.Links.PlaneDegeneration.isOsculation_iff`, `isTangencyOnBranch_iff`,
  `hasTwoTangencies_iff`, `hasTangencyAndTriplePoint_iff`, `isQuadruplePoint_iff`: several branches;
* `Published3.Links.PlaneDegeneration.threeLeMultiplicity_iff`, `isDegenerateCusp_iff`: cusps.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Canon Canon.CurveFamily Published3.PlaneCurve

namespace Published3.Links.PlaneDegeneration

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {m k q n : ℕ}

/-- At the time `τ` the jets at the parameters `p` solve the equations. -/
def Occurs (f : Fin m → ℝ × ℝ → ℝ × ℝ) (E : Equations k q n) (τ : ℝ) (p : Fin k → Fin m × ℝ) :
    Prop :=
  ∃ μ : Fin q → ℝ, ∀ r, E μ r (fun l => planeJet (f (p l).1) (τ, (p l).2)) = 0

/-- The parameters stand for different points of the link. -/
def AreDistinct (p : Fin k → Fin m × ℝ) : Prop :=
  ∀ l l', l < l' → ¬SameParam (p l) (p l')

/-- A moving curve avoids a degeneration when this does not occur at any interior time. -/
theorem avoids_iff {f : Fin m → ℝ × ℝ → ℝ × ℝ} {E : Equations k q n} :
    Avoids f E ↔ ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ p, AreDistinct p → ¬Occurs f E τ p :=
  forall₂_congr fun _ _ => forall₂_congr fun _ _ => not_exists.symm

/-- The model of a union of circles. -/
abbrev circles := 𝓘(ℝ, PUnit.{1}).prod (𝓡 1)

/-- The point of the circles with a given parameter. -/
def point (p : Fin m × ℝ) : Fin m × Circle := (p.1, Circle.exp (2 * π * p.2))

theorem point_eq_iff {p p' : Fin m × ℝ} : point p = point p' ↔ SameParam p p' := by
  rw [point, point, Prod.mk.injEq, Circle.exp_eq_exp]
  refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩
  · have := mul_left_cancel₀ two_pi_pos.ne' (hk.trans (by ring : _ = 2 * π * (p'.2 + k)))
    push_cast
    linarith
  · rw [hk]
    push_cast
    ring

theorem injective_point_iff {p : Fin k → Fin m × ℝ} :
    Function.Injective (fun l => point (p l)) ↔ AreDistinct p := by
  refine ⟨fun h l l' hl hs => hl.ne (h (point_eq_iff.2 hs)), fun h l l' he => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact h _ _ hl (point_eq_iff.1 he)
  · exact h _ _ hl (point_eq_iff.1 he.symm)

variable (G : CurveFamily) (τ : ℝ)

/-- The projection of a moving link at the time `τ`, as a plane curve on circles. -/
def curve (x : Fin G.numComponents × Circle) : ℝ × ℝ :=
  G.plane x.1 (τ, (2 * π)⁻¹ * Complex.arg x.2)

theorem curve_point (p : Fin G.numComponents × ℝ) : curve G τ (point p) = G.plane p.1 (τ, p.2) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * p.2)))
  have : (2 * π)⁻¹ * Complex.arg (Circle.exp (2 * π * p.2)) = p.2 + k := by
    rw [hk]
    field_simp
  exact (congrArg (fun t => G.plane p.1 (τ, t)) this).trans (G.plane_add_int _ _ _ _)

/-- A smooth path in the circles has a smooth parameter near a given time. -/
theorem exists_lift {φ : ℝ → Fin m × Circle} {p : Fin m × ℝ} (h0 : φ 0 = point p)
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ) circles ∞ φ 0) :
    ∃ c : ℝ → ℝ, c 0 = p.2 ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c 0 ∧
      φ =ᶠ[𝓝 0] fun u => point (p.1, c u) := by
  obtain ⟨Φ, hs, hΦ⟩ := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) two_pi_pos.ne' p.2
  have h2 : (φ 0).2 = Φ p.2 := (congrArg Prod.snd h0).trans (hΦ hs)
  have ht : (φ 0).2 ∈ Φ.target := h2 ▸ Φ.map_source hs
  have hφ2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun u => (φ u).2) 0 := hφ.snd
  refine ⟨fun u => Φ.symm (φ u).2, ?_, ?_, ?_⟩
  · exact (congrArg Φ.symm h2).trans (Φ.left_inv hs)
  · exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)).comp 0 hφ2
  · have h1 : ∀ᶠ u in 𝓝 0, (φ u).1 = p.1 :=
      hφ.continuousAt.fst.eventually (p := (· = p.1))
        (mem_nhds_discrete.2 (congrArg Prod.fst h0))
    filter_upwards [h1, hφ2.continuousAt.eventually (Φ.open_target.mem_nhds ht)] with u hu hu'
    refine Prod.ext hu ?_
    exact ((hΦ (Φ.map_target hu')).trans (Φ.right_inv hu')).symm

/-- The branches at two points of the circles have contact of order at least `n` exactly when the
curves in the plane have it at the parameters of these points. -/
theorem hasContact_point_iff (n : ℕ) (p p' : Fin G.numComponents × ℝ) :
    HasContact circles (curve G τ) n (point p) (point p') ↔
      ∃ φ ψ : ℝ → ℝ, φ 0 = p.2 ∧ ψ 0 = p'.2 ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ 0 ∧
        ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ 0 ∧
        ContDiffAt ℝ ∞ ((fun t => G.plane p.1 (τ, t)) ∘ φ) 0 ∧
        ContDiffAt ℝ ∞ ((fun t => G.plane p'.1 (τ, t)) ∘ ψ) 0 ∧
        deriv ((fun t => G.plane p.1 (τ, t)) ∘ φ) 0 ≠ 0 ∧
        deriv ((fun t => G.plane p'.1 (τ, t)) ∘ ψ) 0 ≠ 0 ∧
        ∀ j ≤ n, iteratedDeriv j ((fun t => G.plane p.1 (τ, t)) ∘ φ) 0 =
          iteratedDeriv j ((fun t => G.plane p'.1 (τ, t)) ∘ ψ) 0 := by
  have key : ∀ (i : Fin G.numComponents) (c : ℝ → ℝ), (curve G τ ∘ fun u => point (i, c u)) =
      (fun t => G.plane i (τ, t)) ∘ c := fun i c => funext fun u => curve_point G τ _
  constructor
  · rintro ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    obtain ⟨c, hc, hcs, hce⟩ := exists_lift h1 h3
    obtain ⟨d, hd, hds, hde⟩ := exists_lift h2 h4
    have ec := hce.fun_comp (curve G τ)
    have ed := hde.fun_comp (curve G τ)
    rw [key] at ec ed
    refine ⟨c, d, hc, hd, hcs, hds, h5.congr_of_eventuallyEq ec.symm,
      h6.congr_of_eventuallyEq ed.symm, ec.deriv_eq ▸ h7, ed.deriv_eq ▸ h8, fun j hj => ?_⟩
    rw [← ec.iteratedDeriv_eq, ← ed.iteratedDeriv_eq]
    exact h9 j hj
  · rintro ⟨φ, ψ, h1, h2, h3, h4, h⟩
    have hs : ∀ (i : Fin G.numComponents) (c : ℝ → ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c 0 →
        ContMDiffAt 𝓘(ℝ, ℝ) circles ∞ (fun u => point (i, c u)) 0 := fun i c hc =>
      contMDiffAt_const.prodMk
        (((Manifold.isLocalDiffeomorph_circleExp_mul two_pi_pos.ne').contMDiff _).comp 0 hc)
    refine ⟨fun u => point (p.1, φ u), fun u => point (p'.1, ψ u),
      congrArg (fun t => point (p.1, t)) h1, congrArg (fun t => point (p'.1, t)) h2, hs _ _ h3,
      hs _ _ h4, ?_⟩
    rw [key, key]
    exact h

/-- Contact does not depend on the order of the two branches. -/
theorem hasContact_comm {x y : Fin G.numComponents × Circle} :
    HasContact circles (curve G τ) n x y ↔ HasContact circles (curve G τ) n y x := by
  constructor <;> exact fun ⟨φ, ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨ψ, φ, h2, h1, h4, h3, h6, h5, h8, h7, fun j hj => (h9 j hj).symm⟩

variable {G}

theorem contDiff_plane_param (i : Fin G.numComponents) : ContDiff ℝ ∞ fun t => G.plane i (τ, t) :=
  (G.contDiff_plane i).comp (contDiff_const.prodMk contDiff_id)

variable {τ}

theorem deriv_param {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    deriv (fun t => f (τ, t)) = fun t => partialParam f (τ, t) :=
  funext fun _ => (hasDerivAt_param (hf.differentiable (by simp) _)).deriv

theorem iteratedDeriv_two_param {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv 2 (fun t => f (τ, t)) = fun t => partialParam (partialParam f) (τ, t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_param hf, deriv_param (contDiff_partialParam hf)]

theorem iteratedDeriv_three_param {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv 3 (fun t => f (τ, t)) =
      fun t => partialParam (partialParam (partialParam f)) (τ, t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_param hf,
    deriv_param (contDiff_partialParam (contDiff_partialParam hf))]

/-- The branches at two parameters are tangent when they meet with parallel velocities that do not
vanish. -/
theorem isTangency_point_iff {p p' : Fin G.numComponents × ℝ} :
    IsTangency circles (curve G τ) (point p) (point p') ↔
      ¬SameParam p p' ∧ partialParam (G.plane p.1) (τ, p.2) ≠ 0 ∧
        G.plane p.1 (τ, p.2) = G.plane p'.1 (τ, p'.2) ∧ ∃ μ : ℝ,
          partialParam (G.plane p.1) (τ, p.2) = μ • partialParam (G.plane p'.1) (τ, p'.2) := by
  rw [IsTangency, Ne, point_eq_iff, hasContact_comm, hasContact_point_iff,
    exists_contact_one_iff (contDiff_plane_param τ _) (contDiff_plane_param τ _)]
  simp only [deriv_param (G.contDiff_plane _)]
  refine and_congr_right fun _ => ⟨fun ⟨h0, h1, c, hc, h⟩ => ?_, fun ⟨h1, h0, c, h⟩ => ?_⟩
  · exact ⟨h ▸ smul_ne_zero hc h1, h0.symm, c, h⟩
  · rw [h, smul_ne_zero_iff] at h1
    exact ⟨h0.symm, h1.2, c, h1.1, h⟩

/-- **Osculation.** The projection has an osculation at two points exactly when their parameters
solve the equations of `Canon.CurveFamily.osculation` and the velocity does not vanish there. -/
theorem isOsculation_iff {p : Fin 2 → Fin G.numComponents × ℝ} :
    IsOsculation circles (curve G τ) (point (p 0)) (point (p 1)) ↔
      AreDistinct p ∧ partialParam (G.plane (p 0).1) (τ, (p 0).2) ≠ 0 ∧
        Occurs G.plane osculation τ p := by
  rw [IsOsculation, Ne, point_eq_iff, hasContact_comm, hasContact_point_iff,
    exists_contact_two_iff (contDiff_plane_param τ _) (contDiff_plane_param τ _)]
  simp only [deriv_param (G.contDiff_plane _), iteratedDeriv_two_param (G.contDiff_plane _)]
  have hp : AreDistinct p ↔ ¬SameParam (p 0) (p 1) := by simp [AreDistinct, Fin.forall_fin_two]
  rw [hp]
  refine and_congr_right fun _ => ⟨fun ⟨h0, h1, c, d, hc, h, h'⟩ => ⟨h ▸ smul_ne_zero hc h1,
    ![c, d], ?_⟩, fun ⟨h1, μ, h⟩ => ?_⟩
  · simp [Fin.forall_fin_succ, osculation, planeJet, h0, h, h']
  · simp [Fin.forall_fin_succ, osculation, planeJet, sub_eq_zero] at h
    obtain ⟨h0, h, h'⟩ := h
    rw [h, smul_ne_zero_iff] at h1
    exact ⟨h0.symm, h1.2, μ 0, μ 1, h1.1, h, sub_eq_iff_eq_add'.1 h'⟩

/-- The curve takes the same value at several points when it does at their parameters. -/
theorem isMultiplePoint_point_iff {p : Fin (k + 1) → Fin G.numComponents × ℝ} :
    IsMultiplePoint (curve G τ) (fun l => point (p l)) ↔ AreDistinct p ∧
      ∀ l, G.plane (p l).1 (τ, (p l).2) = G.plane (p 0).1 (τ, (p 0).2) := by
  simp only [IsMultiplePoint, injective_point_iff, curve_point]
  exact and_congr_right fun _ => ⟨fun h l => h l 0, fun h l l' => (h l).trans (h l').symm⟩

/-- **Quadruple points.** The projection has a quadruple point exactly when the parameters solve the
equations of `Canon.CurveFamily.quadruplePoint`. -/
theorem isQuadruplePoint_iff {p : Fin 4 → Fin G.numComponents × ℝ} :
    IsQuadruplePoint (curve G τ) (fun l => point (p l)) ↔
      AreDistinct p ∧ Occurs G.plane quadruplePoint τ p := by
  rw [IsQuadruplePoint, isMultiplePoint_point_iff]
  simp [Occurs, Fin.forall_fin_succ, quadruplePoint, planeJet, sub_eq_zero]

/-- **A tangency on a third branch.** It occurs exactly when the parameters solve the equations of
`Canon.CurveFamily.tangencyOnBranch` and the velocity does not vanish at the point of tangency. -/
theorem isTangencyOnBranch_iff {p : Fin 3 → Fin G.numComponents × ℝ} :
    IsTangencyOnBranch circles (curve G τ) (fun l => point (p l)) ↔
      AreDistinct p ∧ partialParam (G.plane (p 0).1) (τ, (p 0).2) ≠ 0 ∧
        Occurs G.plane tangencyOnBranch τ p := by
  rw [IsTangencyOnBranch, isMultiplePoint_point_iff, isTangency_point_iff]
  constructor
  · rintro ⟨⟨hp, h⟩, -, h1, -, c, hc⟩
    exact ⟨hp, h1, ![c], by simp [Fin.forall_fin_succ, tangencyOnBranch, planeJet, hc, h 1, h 2]⟩
  · rintro ⟨hp, h1, μ, h⟩
    simp [Fin.forall_fin_succ, tangencyOnBranch, planeJet, sub_eq_zero] at h
    refine ⟨⟨hp, ?_⟩, hp 0 1 (by decide), h1, h.1, μ 0, h.2.1⟩
    simp [Fin.forall_fin_succ, h.1, h.2.2]

/-- **Two tangencies.** They occur exactly when the parameters solve the equations of
`Canon.CurveFamily.twoTangencies` and the velocity does not vanish at the points of tangency. -/
theorem hasTwoTangencies_iff {p : Fin 4 → Fin G.numComponents × ℝ} :
    HasTwoTangencies circles (curve G τ) (fun l => point (p l)) ↔
      AreDistinct p ∧ partialParam (G.plane (p 0).1) (τ, (p 0).2) ≠ 0 ∧
        partialParam (G.plane (p 2).1) (τ, (p 2).2) ≠ 0 ∧ Occurs G.plane twoTangencies τ p := by
  rw [HasTwoTangencies, injective_point_iff, isTangency_point_iff, isTangency_point_iff]
  refine and_congr_right fun hp => ⟨?_, ?_⟩
  · rintro ⟨⟨-, h1, h, c, hc⟩, -, h1', h', c', hc'⟩
    exact ⟨h1, h1', ![c, c'],
      by simp [Fin.forall_fin_succ, twoTangencies, planeJet, hc, hc', h, h']⟩
  · rintro ⟨h1, h1', μ, h⟩
    simp [Fin.forall_fin_succ, twoTangencies, planeJet, sub_eq_zero] at h
    exact ⟨⟨hp 0 1 (by decide), h1, h.1, _, h.2.1⟩, hp 2 3 (by decide), h1', h.2.2.1, _, h.2.2.2⟩

/-- **A tangency and a triple point.** They occur exactly when the parameters solve the equations of
`Canon.CurveFamily.tangencyWithTriple` and the velocity does not vanish at the point of tangency. -/
theorem hasTangencyAndTriplePoint_iff {p : Fin 5 → Fin G.numComponents × ℝ} :
    HasTangencyAndTriplePoint circles (curve G τ) (fun l => point (p l)) ↔
      AreDistinct p ∧ partialParam (G.plane (p 0).1) (τ, (p 0).2) ≠ 0 ∧
        Occurs G.plane tangencyWithTriple τ p := by
  rw [HasTangencyAndTriplePoint, injective_point_iff, isTangency_point_iff]
  have h3 : (![point (p 2), point (p 3), point (p 4)] : Fin 3 → Fin G.numComponents × Circle) =
      fun l => point (![p 2, p 3, p 4] l) := funext fun l => by fin_cases l <;> rfl
  rw [h3, isMultiplePoint_point_iff]
  refine and_congr_right fun hp => ⟨?_, ?_⟩
  · rintro ⟨⟨-, h1, h, c, hc⟩, -, h'⟩
    have h3 : G.plane (p 3).1 (τ, (p 3).2) = G.plane (p 2).1 (τ, (p 2).2) := h' 1
    have h4 : G.plane (p 4).1 (τ, (p 4).2) = G.plane (p 2).1 (τ, (p 2).2) := h' 2
    exact ⟨h1, ![c], by simp [Fin.forall_fin_succ, tangencyWithTriple, planeJet, hc, h, h3, h4]⟩
  · rintro ⟨h1, μ, h⟩
    simp [Fin.forall_fin_succ, tangencyWithTriple, planeJet, sub_eq_zero] at h
    refine ⟨⟨hp 0 1 (by decide), h1, h.1, _, h.2.1⟩, ?_, ?_⟩
    · simp [AreDistinct, Fin.forall_fin_succ, hp 2 3 (by decide), hp 2 4 (by decide),
        hp 3 4 (by decide)]
    · simp [Fin.forall_fin_succ, h.2.2]

/-- **Points of multiplicity at least three.** A strand has one exactly when the parameter solves
the equations of `Canon.CurveFamily.flatCusp`. -/
theorem threeLeMultiplicity_iff {p : Fin 1 → Fin G.numComponents × ℝ} :
    ThreeLeMultiplicity (fun t => G.plane (p 0).1 (τ, t)) (p 0).2 ↔
      Occurs G.plane flatCusp τ p := by
  rw [ThreeLeMultiplicity, deriv_param (G.contDiff_plane _),
    iteratedDeriv_two_param (G.contDiff_plane _)]
  simp [Occurs, Fin.forall_fin_succ, flatCusp, planeJet, (contDiff_plane_param τ _).contDiffAt]

/-- Two vectors are linearly dependent when the first vanishes or the second is a multiple of it. -/
theorem not_linearIndependent_pair_iff {u v : ℝ × ℝ} :
    ¬LinearIndependent ℝ ![u, v] ↔ u = 0 ∨ ∃ c : ℝ, v = c • u := by
  rcases eq_or_ne u 0 with hu | hu
  · exact iff_of_true (fun h => h.ne_zero 0 hu) (.inl hu)
  · simp [LinearIndependent.pair_iff' hu, hu, eq_comm]

/-- **Degenerate cusps.** A strand has a degenerate cusp exactly when the parameter solves the
equations of `Canon.CurveFamily.degenerateCusp` or those of `Canon.CurveFamily.flatCusp`. -/
theorem isDegenerateCusp_iff {p : Fin 1 → Fin G.numComponents × ℝ} :
    IsDegenerateCusp (fun t => G.plane (p 0).1 (τ, t)) (p 0).2 ↔
      Occurs G.plane flatCusp τ p ∨ Occurs G.plane degenerateCusp τ p := by
  rw [← threeLeMultiplicity_iff, ThreeLeMultiplicity, IsDegenerateCusp,
    not_linearIndependent_pair_iff, deriv_param (G.contDiff_plane _),
    iteratedDeriv_two_param (G.contDiff_plane _),
    iteratedDeriv_three_param (G.contDiff_plane _), ← and_assoc, and_or_left, and_assoc]
  refine or_congr_right ⟨fun ⟨⟨_, h⟩, c, hc⟩ => ⟨![c], ?_⟩, fun ⟨μ, h⟩ => ?_⟩
  · simp [Fin.forall_fin_succ, degenerateCusp, planeJet, h, hc]
  · simp [Fin.forall_fin_succ, degenerateCusp, planeJet, sub_eq_zero] at h
    exact ⟨⟨(contDiff_plane_param τ _).contDiffAt, h.1⟩, μ 0, h.2⟩

/-- Where the second derivative of a strand does not vanish, the equations of
`Canon.CurveFamily.degenerateCusp` alone say that it has a degenerate cusp. -/
theorem isDegenerateCusp_iff_of_ne {p : Fin 1 → Fin G.numComponents × ℝ}
    (h : partialParam (partialParam (G.plane (p 0).1)) (τ, (p 0).2) ≠ 0) :
    IsDegenerateCusp (fun t => G.plane (p 0).1 (τ, t)) (p 0).2 ↔
      Occurs G.plane degenerateCusp τ p := by
  refine isDegenerateCusp_iff.trans (or_iff_right fun ⟨_, hf⟩ => h ?_)
  simpa [flatCusp, planeJet] using hf 1

end Published3.Links.PlaneDegeneration
