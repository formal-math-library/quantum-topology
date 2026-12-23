/-
The degree of the turns of the handle.
-/
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.Compatible
import Canon.Lemmas.TopologicalTheories.CG.PieceP.Degree
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceComplement

/-!
# The degree of the turns of the handle

A cocycle on the complement of the sphere that reads the phase of the zero surgery on the
boundary counts the turns round the core of the handle: the turns slide off the sphere to the
meridian of the new solid torus.

## Main results

* `FarTopology.CG.apply_ofPath_eq_of_freeHomotopy`: values on freely homotopic loops.
* `FarTopology.CG.apply_ofPath_eq_of_handleTurn`: the value of the turns.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open AlgebraicTopology SingularSimplex SingularHomology
open Knot.CassonGordon
open scoped Manifold Real unitInterval

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- **Freely homotopic loops.**  A cocycle takes the same value on the ends of a family of
loops. -/
theorem apply_ofPath_eq_of_freeHomotopy {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]
    {φ : singularCochain Y A 1} (hφ : φ ∈ singularCocyclesB ℤ Y A 1) (K : C(I × I, Y))
    (hK : ∀ r, K (r, 0) = K (r, 1)) {x x' : Y} (γ : Path x x) (γ' : Path x' x')
    (h₀ : ∀ s, γ s = K (0, s)) (h₁ : ∀ s, γ' s = K (1, s)) :
    φ (ofPath γ) = φ (ofPath γ') := by
  have hφ' := (singularCocycles_one_eq ℤ Y A).le hφ
  let δ : Path x x' :=
    { toFun := fun r => K (r, 0)
      continuous_toFun := by fun_prop
      source' := by rw [← h₀ 0, γ.source]
      target' := by rw [← h₁ 0, γ'.source] }
  have h := FundamentalGroup.transport_of_freeHomotopy K hK γ γ' δ h₀ h₁ fun r => rfl
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk] at h
  have h1 := SingularCochain.map_ofPath_eq_of_homotopic hφ' (Path.Homotopic.Quotient.exact h)
  rw [SingularCochain.map_ofPath_trans hφ', SingularCochain.map_ofPath_trans hφ',
    SingularCochain.map_ofPath_symm hφ'] at h1
  rw [← h1]
  abel

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

omit [CompactSpace Q] in
/-- **The value of the turns.**  A cocycle on the complement of the sphere that reads on the
boundary the phase of the zero surgery is `d` on the loops of `d` turns round the core. -/
theorem apply_ofPath_eq_of_handleTurn (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    {eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus)}
    (hext : ∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x))
    (hnew : ∀ q, eP (T.newTorus q) = inrMap _ _ (newTorusPoint q))
    {U : C(T.ZeroSurgerySpace, Circle)} (hU : ∀ q, U (T.newTorus q) = q.2)
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (haS : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    (hphase : ∀ iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ), (∀ x, (iS x).1 = eP x) →
      ∀ {x : T.ZeroSurgerySpace} (γ : Path x x),
        aS (ofPath (γ.map iS.continuous)) = phaseCochain U (ofPath γ))
    (d : ℤ) (p₀ : PuncturedHandle) {x : ↥(traceSphere T e D)ᶜ} (c : Path x x)
    (hc : ∀ s, (c s).1 = inrMap _ _ (handleTurn d (s, p₀)).1) :
    aS (ofPath c) = d := by
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hrS : ∀ p : Handle, p.1.1 ≠ 0 → r p ∉ traceSphere T e D := fun p hp =>
    mt (inrMap_mem_traceSphere_iff hQ he heb hD p).1 hp
  have heP : ∀ z, eP z ∈ (traceSphere T e D)ᶜ := fun z => by
    rcases T.surgery_cases z with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · rw [hext]
      exact mt (inlMap_mem_traceSphere_iff he heb hD _).1
        (mt (mem_disc_iff he heb hD _).1 (notMem_carrier_of_mem_exterior T y.2))
    · rw [hnew]
      exact hrS _ (Circle.coe_ne_zero q.2)
  let iS : C(T.ZeroSurgerySpace, ↥(traceSphere T e D)ᶜ) :=
    ⟨fun z => ⟨eP z, heP z⟩, eP.continuous.subtype_mk _⟩
  set a : ℂ := p₀.1.1.1 with ha
  set b : ℂ := p₀.1.1.2 with hb
  have hna : 0 < ‖a‖ := p₀.2.1
  -- the meridian of the new solid torus
  let v : I → Circle := fun s => Circle.exp (2 * π * d * (s : ℝ)) * Complex.circleArg a
  have hv : ∀ s : I, (v s : ℂ) =
      (‖a‖⁻¹ : ℝ) * ((Circle.exp (2 * π * d * (s : ℝ)) : ℂ) * a) := fun s => by
    rw [Circle.coe_mul, Complex.coe_circleArg (norm_pos_iff.1 hna), Complex.ofReal_inv]
    ring
  let m : Path (T.newTorus (⟨0, mem_closedBall_self zero_le_one⟩, v 0))
      (T.newTorus (⟨0, mem_closedBall_self zero_le_one⟩, v 0)) :=
    { toFun := fun s => T.newTorus (⟨0, mem_closedBall_self zero_le_one⟩, v s)
      continuous_toFun := T.newTorus.continuous.comp (continuous_const.prodMk (by fun_prop))
      source' := rfl
      target' := by simp [v, mul_comm (2 * π) (d : ℝ)] }
  have hm : phaseCochain U (ofPath m) = d := by
    refine (phaseCochain_ofPath_eq_iff U m rfl
      ⟨fun s : I => 2 * π * d * (s : ℝ) + Complex.arg a, by fun_prop⟩ (fun s => ?_) d).2 ?_
    · show Circle.exp (_ + _) = U (T.newTorus _)
      rw [hU, Circle.exp_add]
      rfl
    · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one]
      ring
  -- the slide
  let ρ : I → ℝ := fun u => (1 - (u : ℝ)) + (u : ℝ) * ‖a‖⁻¹
  have hρ : ∀ u, 0 < ρ u ∧ ρ u * ‖a‖ ≤ 1 := fun u => by
    refine ⟨?_, ?_⟩
    · rcases u.2.1.lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 u.2.2) (mul_pos h (inv_pos.2 hna))
      · simp [ρ, ← h]
    · rw [add_mul, mul_assoc, inv_mul_cancel₀ hna.ne', mul_one]
      nlinarith [mul_le_mul_of_nonneg_left (norm_fst_handle p₀.1) (sub_nonneg.2 u.2.2)]
  let F : I × I → ℂ × ℂ := fun q =>
    ((ρ q.1 : ℂ) * ((Circle.exp (2 * π * d * (q.2 : ℝ)) : ℂ) * a),
      ((1 - (q.1 : ℝ) : ℝ) : ℂ) * b)
  have hn1 : ∀ q, ‖(F q).1‖ = ρ q.1 * ‖a‖ := fun q => by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ q.1).1,
      Circle.norm_coe, one_mul]
  have hF : ∀ q, F q ∈ closedBall (0 : ℂ × ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, hn1]
    refine max_le (hρ q.1).2 ?_
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
    exact mul_le_one₀ (sub_le_self _ q.1.2.1) (norm_nonneg _) (norm_snd_handle p₀.1)
  have hFS : ∀ q, r ⟨F q, hF q⟩ ∈ (traceSphere T e D)ᶜ := fun q => hrS _ fun h => by
    have h1 := (hn1 q).symm.trans (norm_eq_zero.2 h)
    exact (mul_pos (hρ q.1).1 hna).ne' h1
  let K : C(I × I, ↥(traceSphere T e D)ᶜ) :=
    ⟨fun q => ⟨r ⟨F q, hF q⟩, hFS q⟩,
      (r.continuous.comp ((by fun_prop : Continuous F).subtype_mk hF)).subtype_mk hFS⟩
  have hK : ∀ u, K (u, 0) = K (u, 1) := fun u => by
    refine Subtype.ext (congrArg r (Subtype.ext (Prod.ext ?_ rfl)))
    simp [F, mul_comm (2 * π) (d : ℝ)]
  rw [← hm, ← hphase iS (fun _ => rfl) m]
  refine apply_ofPath_eq_of_freeHomotopy haS K hK c (m.map iS.continuous) (fun s => ?_) fun s => ?_
  · refine Subtype.ext ((hc s).trans (congrArg r (Subtype.ext ?_)))
    rw [coe_handleTurn]
    simp [F, ρ, a, b]
  · refine Subtype.ext ((hnew _).trans (congrArg r (Subtype.ext (Prod.ext ?_ ?_))))
    · show (v s : ℂ) = _
      rw [hv]
      simp [F, ρ]
    · show (0 : ℂ) = _
      simp [F]

end FarTopology.CG
