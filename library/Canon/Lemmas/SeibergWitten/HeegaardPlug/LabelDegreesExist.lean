/-
Degrees near the generators of a plug exist.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegrees

/-!
# Existence of the degrees near the generators

A gauge transformation changes the degrees of all pairs by the same number. So the pairs near the
generators of a plug have degrees, if there is at most one monopole near each generator, up to gauge
transformations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_hasDegree_gaugeField`: the numbers of the
  gauge transformations.
* `SeibergWitten.HeegaardPlug.PlugField.IsReference.exists_mem_gaugeGroup`: references are unique.
* `SeibergWitten.HeegaardPlug.PlugField.IsThin.exists_hasLabelDegrees`: the degrees of the pairs.
-/

open ContinuousLog Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

/-- **Gauge transformations change all degrees** by the same number. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_hasDegree_gaugeField
    (D : SliceDatum) : ∃ k : (D.Slice → ℂ) → ℤ,
      (∀ γ ∈ gaugeGroup D.Slice, ∀ γ' ∈ gaugeGroup D.Slice, k (fun y => γ y * γ' y) = k γ + k γ') ∧
      ∀ γ ∈ gaugeGroup D.Slice, ∀ x m, IsSmoothField x → D.HasDegree x m →
        D.HasDegree (gaugeField D.isLocalFrameOn D.field γ x) (m - k γ) := by
  have hs {γ} (hγ : γ ∈ gaugeGroup D.Slice) {x} (hx : IsSmoothField x) :
      IsSmoothField (gaugeField D.isLocalFrameOn D.field γ x) :=
    isSmoothField_gaugeField (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
      D.contMDiff_field D.field_ne_zero) hγ hx
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have hk {γ} (hγ : γ ∈ gaugeGroup D.Slice) {x} (hx : IsSmoothField x) :
      D.flow x (gaugeField D.isLocalFrameOn D.field γ x) =
        D.flow 0 (gaugeField D.isLocalFrameOn D.field γ 0) := by
    have h1 := SliceDatum.flow_gaugeField_gaugeField hγ h0 hx
    have h2 := SliceDatum.flow_add h0 hx (hs hγ hx)
    have h3 := SliceDatum.flow_add h0 (hs hγ h0) (hs hγ hx)
    omega
  refine ⟨fun γ => D.flow 0 (gaugeField D.isLocalFrameOn D.field γ 0), fun γ hγ γ' hγ' => ?_,
    fun γ hγ x m hx hm => ?_⟩
  · beta_reduce
    rw [← gaugeField_gaugeField D.field_ne_zero hγ' hγ, ← hk hγ' (hs hγ h0),
      SliceDatum.flow_add h0 (hs hγ h0) (hs hγ' (hs hγ h0))]
  · obtain ⟨l, hl⟩ : ∃ l, D.HasDegree (gaugeField D.isLocalFrameOn D.field γ x) l :=
      SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps (hs hγ hx))
    beta_reduce
    rwa [← hk hγ hx, ← hm.sub_eq_flow hl hx (hs hγ hx), sub_sub_cancel]

namespace SeibergWitten.HeegaardPlug

/-- The phase of a multiple. -/
private theorem phase_eq_mul {M : Type*} {v n : M → Fin 3 → ℝ} {y : M} (hn : n y ⬝ᵥ n y = 1)
    {w w' : MonopoleFloer.Field M} {z : ℂ} (h : w.2 y = spinorSMul (n y) z (w'.2 y)) :
    LargeField.phase v n w w' y = z * LargeField.phase v n w' w' y := by
  have h1 : ((z.re : ℍ[ℝ]) - z.im • imQ (n y)) * imQ (n y) =
      imQ (n y) * ((z.re : ℍ[ℝ]) - z.im • imQ (n y)) := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Quaternion.coe_commutes]
  have h2 : alphaPart (v y) (n y) (w.2 y) =
      spinorSMul (n y) z (alphaPart (v y) (n y) (w'.2 y)) := by
    rw [h, alphaPart, alphaPart, spinorSMul, spinorSMul, smul_mul_assoc, sub_mul,
      ← mul_assoc (imQ _), mul_assoc (imQ _ * _), h1, ← mul_assoc]
  rw [LargeField.phase, LargeField.phase, h2, spinorInner_eq_spinorQuotient,
    spinorInner_eq_spinorQuotient, spinorQuotient_spinorSMul hn]

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The phase of a gauge transform relative to the pair. -/
theorem PlugField.phaseClass_eq_logClass {d : M → Fin 3 → ℝ} {K : Set S} (hF : F.IsThin)
    (hK : c.symm 0 ∉ K) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) (hd : Continuous d) {γ : M → ℂ}
    (hγ : γ ∈ gaugeGroup M) {z w : MonopoleFloer.Field M} (hw : F.IsClear d K w)
    (h : ∀ x, z.2 x = spinorSMul (d x) (γ x) (w.2 x)) :
    F.phaseClass d K z w = logClass K (fun p => γ (F.page (p, 3 / 2))) := by
  have h1 (p : S) : F.pagePhase d z w p = γ (F.page (p, 3 / 2)) * F.pagePhase d w w p :=
    phase_eq_mul (hd1 _) (h _)
  rw [PlugField.phaseClass, funext h1, logClass_mul
    (fun p _ => norm_ne_zero_iff.1 ((hγ.2 _).trans_ne one_ne_zero))
    fun p hp => hw.pagePhase_ne_zero hF hK hd1 hw hp,
    logClass_eq_one (hw.hasLogOn_self hF hK hd1 hd), mul_one]

variable {Q : DataPath M} {r : ℝ}

/-- Gauge transformations multiply the spinors. -/
theorem gaugeField_opposite_snd (hQ : ∀ x, Q.direction x ⬝ᵥ Q.direction x = 1) (γ : M → ℂ)
    (x : MonopoleFloer.Field M) (p : M) :
    (gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x).2 p =
      spinorSMul (Q.direction p) (γ p) (x.2 p) := by
  have h1 : ∑ j, Q.opposite.direction p j ^ 2 = 1 :=
    (Finset.sum_congr rfl fun j _ => sq _).trans (hQ p)
  have h2 := Q.opposite.direction_datum r p
  rw [h1, Real.sqrt_one, inv_one, one_smul] at h2
  exact congrArg (fun n => spinorSMul n (γ p) (x.2 p)) h2

/-- **References are unique** up to gauge transformations, if the monopoles are. -/
theorem PlugField.IsReference.exists_mem_gaugeGroup (hF : F.IsThin) {K : Set S} (hK : c.symm 0 ∉ K)
    (hQ : ∀ x, Q.direction x ⬝ᵥ Q.direction x = 1) {k : (M → ℂ) → ℤ}
    (hk : ∀ γ ∈ gaugeGroup M, ∀ x m, IsSmoothField x → (Q.opposite.datum r).HasDegree x m →
      (Q.opposite.datum r).HasDegree (gaugeField (Q.opposite.datum r).isLocalFrameOn
        (Q.opposite.datum r).field γ x) (m - k γ))
    {J : Type*} {y : J → SymmetricProductSpace S g} (hy : Function.Injective y)
    {v : J → M → Fin 3 → ℝ} {ε : ℝ} (hU : ∀ j, ∀ k : ℕ, k < T → ∀ x x',
      x ∈ F.labelSet Q.direction ε r (y j) k → x' ∈ F.labelSet Q.direction ε r (y j) k →
      (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • v j, 0)) h).IsNondegenerate x) →
      (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • v j, 0)) h).IsNondegenerate x') →
        ∃ γ ∈ gaugeGroup M,
          gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x = x')
    {q : SymmetricProductSpace S g × ℕ} {z z' : MonopoleFloer.Field M} {i i' : ℤ}
    (h : F.IsReference Q y v ε r q z i) (h' : F.IsReference Q y v ε r q z' i')
    (hz' : F.IsClear Q.direction K z') : ∃ γ ∈ gaugeGroup M, F.phaseClass Q.direction K z z' =
      logClass K (fun p => γ (F.page (p, 3 / 2))) ∧ i = i' + k γ := by
  obtain ⟨hq, j, hj, x, hx, hxn, hm, hw⟩ := h
  obtain ⟨-, j', hj', x', hx', hxn', hm', hw'⟩ := h'
  obtain rfl := hy (hj'.trans hj.symm)
  obtain ⟨γ, hγ, rfl⟩ := hU _ q.2 hq x' x (hj ▸ hx') (hj ▸ hx) hxn' hxn
  have h1 := (hk γ hγ x' _ hxn'.choose_spec.1.smooth hm').eq hm
  refine ⟨γ, hγ, phaseClass_eq_logClass hF hK hQ Q.contMDiff_direction.continuous hγ hz'
    fun p => ?_, by omega⟩
  rw [hw, hw']
  exact (congrArg ((√r)⁻¹ • ·) (gaugeField_opposite_snd hQ γ x' p)).trans
    (spinorSMul_smul _ _ _ _).symm

/-- **The degrees near the generators** exist, if there is at most one monopole near each of
them. -/
theorem PlugField.IsThin.exists_hasLabelDegrees (hF : F.IsThin) {K : Set S} (hK : c.symm 0 ∉ K)
    (hQ : ∀ x, Q.direction x ⬝ᵥ Q.direction x = 1)
    (hK' : ∀ γ ∈ gaugeGroup M, HasLogOn (fun p => γ (F.page (p, 3 / 2))) K → ∀ x k,
      IsSmoothField x → (Q.opposite.datum r).HasDegree x k → (Q.opposite.datum r).HasDegree
        (gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x) k)
    {J : Type*} {y : J → SymmetricProductSpace S g} (hy : Function.Injective y)
    {v : J → M → Fin 3 → ℝ} {ε : ℝ} (hU : ∀ j, ∀ k : ℕ, k < T → ∀ x x',
      x ∈ F.labelSet Q.direction ε r (y j) k → x' ∈ F.labelSet Q.direction ε r (y j) k →
      (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • v j, 0)) h).IsNondegenerate x) →
      (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • v j, 0)) h).IsNondegenerate x') →
        ∃ γ ∈ gaugeGroup M,
          gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x = x') :
    ∃ E, F.HasLabelDegrees Q y v ε r K E := by
  obtain ⟨k, hk, hk'⟩ := (Q.opposite.datum r).exists_forall_hasDegree_gaugeField
  obtain ⟨e, E, he1, he, hE⟩ := exists_phaseDegree (F := F) (d := Q.direction) (A := K)
    (Ref := F.IsReference Q y v ε r) hF hK hQ Q.contMDiff_direction.continuous hk
    (fun γ hγ h1 => by
      have h0 : IsSmoothField (0 : MonopoleFloer.Field M) := ⟨contMDiff_const, contMDiff_const⟩
      obtain ⟨m, hm⟩ : ∃ m, (Q.opposite.datum r).HasDegree 0 m :=
        SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps h0)
      have h2 := (hk' γ hγ 0 m h0 hm).eq (hK' γ hγ h1 0 m h0 hm)
      omega)
    fun _ _ _ _ _ h h' _ hw' => h.exists_mem_gaugeGroup hF hK hQ hk' hy hU h' hw'
  exact ⟨E, k, e, he1, hk', he, hE⟩

end SeibergWitten.HeegaardPlug
