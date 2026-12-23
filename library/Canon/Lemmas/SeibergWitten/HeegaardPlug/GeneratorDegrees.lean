/-
The degrees of the monopoles near the generators of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegreesExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StrengthDegree

/-!
# The degrees of the generators

If there is one monopole near each generator of a plug for each large multiple of a field, up to
gauge transformations, and it is nondegenerate, its degree does not depend on the multiple, modulo
the period of the degrees.  So the degrees in the labels do not depend on it, either.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_forall_mem_labelSet`: pairs near a generator stay
  near it.
* `SeibergWitten.HeegaardPlug.IsFieldPath.exists_degree_eq`: **the degrees of the generators**.
-/

open ContinuousLog Filter HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- **The pairs near a generator** stay near it if they and the strength of the perturbation move a
little. -/
theorem PlugField.exists_forall_mem_labelSet [MeasurableSpace M] [BorelSpace M]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : M → Fin 3 → ℝ} {r : ℝ}
    (hr : 0 < r) {q : SymmetricProductSpace S g} {k : ℕ} {x : MonopoleFloer.Field M}
    (hx : IsSmoothField x) (hxq : x ∈ F.labelSet n ε r q k) : ∃ δ > 0, ∀ r', |r' - r| < δ → ∀ w,
      IsSmoothField w → fieldNorm e 2 (w - x) < δ → w ∈ F.labelSet n ε r' q k := by
  obtain ⟨x', hx', hL, hxx'⟩ := hxq
  obtain ⟨δ, hδ, hδx⟩ : ∃ δ > 0, ∀ z, ‖(√r)⁻¹ • x.2 z - x'.2 z‖ ≤ 1 / 32 - δ := by
    obtain ⟨z₀, -, h1⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      ((hx.2.continuous.const_smul (√r)⁻¹).sub hx'.2.continuous).norm.continuousOn
    exact ⟨_, sub_pos.2 (hxx' z₀), fun z => (h1 (mem_univ z)).trans_eq (sub_sub_cancel _ _).symm⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ z, ‖x.2 z‖ ≤ B := by
    obtain ⟨z₀, -, h1⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty hx.2.continuous.norm.continuousOn
    exact ⟨_, fun z => h1 (mem_univ z)⟩
  obtain ⟨C, -, hC⟩ := exists_norm_le_fieldNorm he
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, 0),
      |(√p.1)⁻¹ - (√r)⁻¹| * B + |(√p.1)⁻¹| * (C * p.2) < δ := by
    have h2 : ContinuousAt (fun p : ℝ × ℝ =>
        |(√p.1)⁻¹ - (√r)⁻¹| * B + |(√p.1)⁻¹| * (C * p.2)) (r, 0) := by
      fun_prop (disch := positivity)
    exact h2.eventually_lt_const (by simpa using hδ)
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨η, hη, fun r' hr' w hw hwx => ⟨x', hx', hL, fun z => ?_⟩⟩
  have h0 : 0 ≤ fieldNorm e 2 (w - x) := Real.sqrt_nonneg _
  have h2 := h1 (y := (r', fieldNorm e 2 (w - x)))
    (max_lt hr' ((Real.dist_0_eq_abs _).trans_lt ((abs_of_nonneg h0).trans_lt hwx)))
  have h3 := (hC (w - x) ⟨hw.1.sub hx.1, hw.2.sub hx.2⟩ z).2
  have h4 : (√r')⁻¹ • w.2 z - x'.2 z = ((√r')⁻¹ - (√r)⁻¹) • x.2 z +
      (√r')⁻¹ • (w - x).2 z + ((√r)⁻¹ • x.2 z - x'.2 z) := by
    change _ = _ + (√r')⁻¹ • (w.2 z - x.2 z) + _
    module
  have h5 := norm_add₃_le (a := ((√r')⁻¹ - (√r)⁻¹) • x.2 z) (b := (√r')⁻¹ • (w - x).2 z)
    (c := (√r)⁻¹ • x.2 z - x'.2 z)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h5
  rw [h4]
  have h6 := mul_le_mul_of_nonneg_left (hB z) (abs_nonneg ((√r')⁻¹ - (√r)⁻¹))
  have h7 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (√r')⁻¹)
  dsimp only at h2
  linarith [hδx z]

/-- **The degrees of the generators** do not depend on the strength of the perturbation. -/
theorem IsFieldPath.exists_degree_eq {Q : DataPath M} {G : ExactField o} (hQ : IsFieldPath Q G)
    (hε : F.IsFine ε) {K : Set S} (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    (hd1 : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) {J : Type*} {y : J → SymmetricProductSpace S g}
    (hy : Function.Injective y)
    (hyT : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    {v : J → M → Fin 3 → ℝ}
    (hv : ∀ j r, IsTame (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
      fun _ => (r • v j, 0))
    (hU : ∀ᶠ r in atTop, ∀ j, ∀ k : ℕ, k < T → ∃ z ∈ F.labelSet Q.direction ε r (y j) k,
      ((Q.opposite.datum r).perturb (hv j r)).IsNondegenerate z ∧
        ∀ z' ∈ F.labelSet Q.direction ε r (y j) k, IsStationary (Q.opposite.datum r).isLocalFrameOn
          (Q.opposite.datum r).field (fun _ => (r • v j, 0)) z' → ∃ γ ∈ gaugeGroup M,
            gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ z = z')
    {N : ℕ} (hN : (Q.datum 0).HasDegreePeriod N) : ∃ d : J × ℕ → ZMod N, ∀ᶠ r in atTop,
      (∀ j k z i, F.IsReference Q y v ε r (y j, k) z i → ((-i : ℤ) : ZMod N) = d (j, k)) ∧
        ∀ E, F.HasLabelDegrees Q y v ε r K E → ∀ c₀ l x, l.label.2 < T →
          x ∈ F.gradedSet Q.direction ε r c₀ E y l → IsSmoothField x →
            (l.degree : ZMod N) = d l.label := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hU.and (eventually_gt_atTop 0))
  have key (q : J × ℕ) : ∃ d : ZMod N, (q.2 : ℝ) < T → ∀ r ≥ R,
      ∀ x ∈ F.labelSet Q.direction ε r (y q.1) q.2, IsStationary (Q.opposite.datum r).isLocalFrameOn
        (Q.opposite.datum r).field (fun _ => (r • v q.1, 0)) x → ∀ m,
          (Q.opposite.datum r).HasDegree x m → (m : ZMod N) = d := by
    by_cases hq : (q.2 : ℝ) < T
    · obtain ⟨d, hd⟩ := hQ.exists_forall_degree_eq (hv q.1) (R := R)
        (L := fun r => F.labelSet Q.direction ε r (y q.1) q.2)
        (fun r hr => (hR r hr).1 q.1 q.2 hq) (fun r hr x hx hxs => by
          borelize M
          obtain ⟨δ, hδ, h1⟩ :=
            F.exists_forall_mem_labelSet (Q.opposite.isLocalFrameOn 0) (hR r hr).2 hxs hx
          exact ⟨2, δ, hδ, fun r' _ => h1 r'⟩) hN
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose d hd using key
  refine ⟨d, eventually_atTop.2 ⟨R, fun r hr => ⟨?_, fun E hE c₀ l x hl hx hxs => ?_⟩⟩⟩
  · rintro j k z i ⟨hk, j', hj, x, hxL, ⟨h, hx⟩, hm, -⟩
    obtain rfl := hy hj
    exact hd (j', k) hk r hr x hxL hx.1.toIsStationary _ hm
  · obtain ⟨k, e, -, hk, he, hE⟩ := hE
    obtain ⟨-, hxL, hEx⟩ := hx
    obtain ⟨z, hzL, hz, -⟩ := (hR r hr).1 l.label.1 l.label.2 hl
    obtain ⟨m, hm⟩ : ∃ m, (Q.opposite.datum r).HasDegree z m :=
      SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hz.1.smooth)
    have hclear {w : MonopoleFloer.Field M} (hw : IsSmoothField w)
        (hwL : w ∈ F.labelSet Q.direction ε r (y l.label.1) l.label.2) :
        F.IsClear Q.direction K (w.1, (√r)⁻¹ • w.2) := by
      obtain ⟨w', -, hL, hww'⟩ := hwL
      exact hL.isClear Q.contMDiff_direction hd1 hε hK1 hK2 (hyT _)
        ⟨hw.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ _).contMDiff.comp hw.2⟩
        fun p => (hww' p).le.trans (by norm_num)
    have h1 := (hE (y l.label.1, l.label.2) _ _ (hclear hxs hxL) (hclear hz.1.smooth hzL)).1 (-m)
      ⟨hl, l.label.1, rfl, z, hzL, ⟨hv _ r, hz⟩, by rwa [neg_neg], rfl⟩
    obtain ⟨⟨γ, hγ, heγ⟩, -⟩ := he (F.phaseClass Q.direction K (x.1, (√r)⁻¹ • x.2)
      (z.1, (√r)⁻¹ • z.2))
    have hN' : (Q.opposite.datum r).HasDegreePeriod N :=
      VortexSurface.hasPeriod_of_conjugate (h := 1) contMDiff_const (by simp) (fun y => by
        simp [DataPath.opposite]) hN
    have h2 := hN' z m _ γ hz.1.smooth hγ hm (hk γ hγ z m hz.1.smooth hm)
    rw [hEx, heγ] at h1
    rw [← hd l.label hl r hr z hzL hz.1.toIsStationary m hm]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    rwa [show l.degree = m - k γ by omega]

end SeibergWitten.HeegaardPlug
