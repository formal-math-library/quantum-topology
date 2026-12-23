/-
The monopoles near the generators of a plug for two perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegreesExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Labelling
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The monopoles near the generators for two perturbations

Near each generator of a plug there is one monopole for each of two perturbations, up to gauge
transformations. If the degrees of these monopoles differ like the numbers of all pairs, whatever
these numbers are, then the monopoles have the same degrees if they have the same phases.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_gaugeField_eq`: gauge transforms of one pair.
* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.apply_eq`: pairs with the same spinor.
* `SeibergWitten.HeegaardPlug.PlugField.IsReference.exists_gaugeField`: gauge transforms.
* `SeibergWitten.HeegaardPlug.PlugField.IsThin.exists_isReference`: **two perturbations**.
-/

open ContinuousLog HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

/-- If some pairs are gauge transforms of one pair, they are gauge transforms of each other. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.exists_gaugeField_eq {D : SliceDatum}
    {A : Set (MonopoleFloer.Field D.Slice)} {P : MonopoleFloer.Field D.Slice → Prop}
    {x₀ x x' : MonopoleFloer.Field D.Slice}
    (h : ∀ x ∈ A, P x → ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ x₀ = x)
    (hx : x ∈ A) (hP : P x) (hx' : x' ∈ A) (hP' : P x') :
    ∃ γ ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field γ x = x' := by
  obtain ⟨γ, hγ, rfl⟩ := h x hx hP
  obtain ⟨γ', hγ', rfl⟩ := h x' hx' hP'
  have h1 := mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ) hγ'
  refine ⟨_, h1, (gaugeField_gaugeField D.field_ne_zero h1 hγ x₀).trans ?_⟩
  congr 1
  exact funext fun y => mul_inv_cancel_left₀ (norm_ne_zero_iff.1 ((hγ.2 _).trans_ne one_ne_zero)) _

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε r : ℝ}
  {F : PlugField o ι a b c thin T L} {Q : DataPath M} {K : Set S} {J : Type*}
  {y : J → SymmetricProductSpace S g} {v v' : J → M → Fin 3 → ℝ}
  {q : SymmetricProductSpace S g × ℕ} {z z' : MonopoleFloer.Field M} {i : ℤ}
  (hd1 : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1)
include hd1

/-- The number of a pair depends only on its spinor. -/
theorem HasLabelDegrees.apply_eq {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (hE : F.HasLabelDegrees Q y v ε r K E) (hF : F.IsThin) (hK : c.symm 0 ∉ K)
    (hz : F.IsClear Q.direction K z) (h : z'.2 = z.2) (q) : E q z = E q z' := by
  obtain ⟨_, -, h1⟩ := hE.exists_forall_eq
  refine (h1 q z z' hz ⟨h ▸ hz.continuous, h ▸ hz.ne_zero⟩).2 ?_
  rw [← phaseClass_self hF hK hd1 Q.contMDiff_direction.continuous hz]
  exact congrArg (logClass K) (funext fun p => by
    rw [pagePhase, pagePhase, LargeField.phase, LargeField.phase, h])

variable (hε : F.IsFine ε) (hK1 : Disjoint K (c.symm '' closedBall 0 1))
  (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
  (hyT : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (hF : F.IsThin)
include hε hK1 hK2 hyT hF

/-- **Gauge transforms** of references. -/
theorem IsReference.exists_gaugeField {k : (M → ℂ) → ℤ}
    (hk : ∀ γ ∈ gaugeGroup M, ∀ x m, IsSmoothField x → (Q.opposite.datum r).HasDegree x m →
      (Q.opposite.datum r).HasDegree (gaugeField (Q.opposite.datum r).isLocalFrameOn
        (Q.opposite.datum r).field γ x) (m - k γ))
    (h : F.IsReference Q y v ε r q z i) {γ : M → ℂ} (hγ : γ ∈ gaugeGroup M) :
    ∃ z', F.IsReference Q y v ε r q z' (i + k γ) ∧
      F.phaseClass Q.direction K z' z = logClass K (fun p => γ (F.page (p, 3 / 2))) := by
  have hz := h.isClear hd1 hε hK1 hK2 hyT
  obtain ⟨hq, j, hj, x, hxL, ⟨ht, hx⟩, hm, hzx⟩ := h
  have h1 := hF.gaugeField_mem_gradedSet hd1 Q.contMDiff_direction hK1 hK2 (E := fun _ _ => 0)
    (k := fun _ => 0) (fun _ _ _ _ _ _ _ _ => rfl) (Q.opposite.datum r).isLocalFrameOn hyT hε hγ
    hx.1.smooth (l := ⟨(j, q.2), 0⟩) ⟨le_rfl, by rwa [hj], rfl⟩
  refine ⟨(0, (√r)⁻¹ • (gaugeField (Q.opposite.datum r).isLocalFrameOn
    (Q.opposite.datum r).field γ x).2), ⟨hq, j, hj, _, hj ▸ h1.2.1, ⟨ht, ?_⟩, ?_, rfl⟩, ?_⟩
  · exact SliceDatum.IsNondegenerate.gaugeField (D := (Q.opposite.datum r).perturb ht) hx hγ
  · rw [neg_add]
    exact hk γ hγ x _ hx.1.smooth hm
  · refine phaseClass_eq_logClass hF (fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩) hd1
      Q.contMDiff_direction.continuous hγ hz fun p => ?_
    rw [hzx]
    exact (congrArg ((√r)⁻¹ • ·) (gaugeField_opposite_snd hd1 γ x p)).trans
      (spinorSMul_smul _ _ _ _).symm

/-- **The monopoles near the generators for two perturbations** have the same degrees if they have
the same phases, for all numbers of zeros near the short orbit. It is enough that the degrees differ
like the numbers of all pairs if there are no such zeros, whatever these numbers are, and that one
more zero changes the degrees by two. -/
theorem IsThin.exists_isReference (hy : Function.Injective y) (hT : 0 < T)
    (hU : ∀ u ∈ ({v, v'} : Set (J → M → Fin 3 → ℝ)), ∀ j, ∀ k : ℕ, k < T →
      ∃ x ∈ F.labelSet Q.direction ε r (y j) k,
        (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • u j, 0)) h).IsNondegenerate x) ∧
          ∀ x' ∈ F.labelSet Q.direction ε r (y j) k, IsStationary
            (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
              (fun _ => (r • u j, 0)) x' → ∃ γ ∈ gaugeGroup M,
                gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x = x')
    (hstep : ∀ u ∈ ({v, v'} : Set (J → M → Fin 3 → ℝ)), ∀ j, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < T →
      ∃ z₀ z₁ i, F.IsReference Q y u ε r (y j, k) z₀ i ∧
        F.IsReference Q y u ε r (y j, k + 1) z₁ (i - 2) ∧ F.phaseClass Q.direction K z₀ z₁ = 1)
    {J₀ : Type*} [IsEmpty J₀] {x₀ : J₀ → SymmetricProductSpace S g} {v₀ : J₀ → M → Fin 3 → ℝ}
    (hE : ∃ E, F.HasLabelDegrees Q x₀ v₀ ε r K E)
    (h0 : ∀ E, F.HasLabelDegrees Q x₀ v₀ ε r K E → ∀ j z i z' i',
      F.IsReference Q y v' ε r (y j, 0) z i → F.IsReference Q y v ε r (y j, 0) z' i' →
        E (y j, 0) z - i = E (y j, 0) z' - i')
    (j : J) (l : ℕ) (h : F.IsReference Q y v' ε r (y j, l) z i) :
    ∃ z', F.IsReference Q y v ε r (y j, l) z' i ∧ F.phaseClass Q.direction K z z' = 1 := by
  classical
  obtain ⟨E, k, e, he1, hk, he, hE⟩ := hE
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have hd := Q.contMDiff_direction.continuous
  have hc {u : J → M → Fin 3 → ℝ} {q z i} (h : F.IsReference Q y u ε r q z i) :=
    h.isClear hd1 hε hK1 hK2 hyT
  have hmul {x z w} := phaseClass_mul_phaseClass (F := F) (z := x) (w := z) (x := w) hF hK0 hd1 hd
  -- references are unique
  have huniq {u} (hu : u ∈ ({v, v'} : Set (J → M → Fin 3 → ℝ))) {q z i z' i'}
      (h : F.IsReference Q y u ε r q z i) (h' : F.IsReference Q y u ε r q z' i') :=
    h.exists_mem_gaugeGroup hF hK0 hd1 hk hy (fun j l hl x x' hx hx' hxn hxn' => by
      obtain ⟨x₀, -, -, h⟩ := hU u hu j l hl
      exact SliceDatum.exists_gaugeField_eq (D := Q.opposite.datum r) h hx
        hxn.choose_spec.1.toIsStationary hx' hxn'.choose_spec.1.toIsStationary) h' (hc h')
  -- phases relative to a given reference
  have hdiv {u u' u'' : J → M → Fin 3 → ℝ} {q q' q'' z z' w i i' j}
      (h : F.IsReference Q y u ε r q z i) (h' : F.IsReference Q y u' ε r q' z' i')
      (hw : F.IsReference Q y u'' ε r q'' w j) : F.phaseClass Q.direction K z z' =
        F.phaseClass Q.direction K z w / F.phaseClass Q.direction K z' w :=
    eq_div_of_mul_eq' (hmul (hc h) (hc h') (hc hw))
  induction l generalizing z i with
  | zero =>
    obtain ⟨x, hxL, ⟨ht, hx⟩, -⟩ := hU v (by simp) j 0 (by simpa)
    obtain ⟨m, hm⟩ : ∃ m, (Q.opposite.datum r).HasDegree x m :=
      SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hx.1.smooth)
    have hw : F.IsReference Q y v ε r (y j, 0) (x.1, (√r)⁻¹ • x.2) (-m) :=
      ⟨by simpa, j, rfl, x, hxL, ⟨ht, hx⟩, by rwa [neg_neg], rfl⟩
    set w : MonopoleFloer.Field M := (x.1, (√r)⁻¹ • x.2)
    let p (γ : M → ℂ) : LogClasses K := logClass K fun p => γ (F.page (p, 3 / 2))
    have hpm {γ γ'} (hγ : γ ∈ gaugeGroup M) (hγ' : γ' ∈ gaugeGroup M) :
        p (fun y => γ y * γ' y) = p γ * p γ' :=
      logClass_mul (fun q _ => norm_ne_zero_iff.1 ((hγ.2 _).trans_ne one_ne_zero))
        fun q _ => norm_ne_zero_iff.1 ((hγ'.2 _).trans_ne one_ne_zero)
    -- the phase relative to the reference is that of a gauge transformation
    obtain ⟨γ, hγ, h2⟩ : ∃ γ ∈ gaugeGroup M, p γ = F.phaseClass Q.direction K z w := by
      by_contra h2
      have hp1 : p (fun _ => 1) = 1 := logClass_eq_one (hasLogOn_const one_ne_zero K)
      have hR {γ} (hγ : γ ∈ gaugeGroup M) (φ : LogClasses K) :
          (∃ γ' ∈ gaugeGroup M, p γ' = p γ * φ) ↔ ∃ γ' ∈ gaugeGroup M, p γ' = φ := by
        have hi := inv_mem_gaugeGroup hγ
        refine ⟨fun ⟨γ', hγ', h3⟩ => ⟨_, mul_mem_gaugeGroup hi hγ', ?_⟩,
          fun ⟨γ', hγ', h3⟩ => ⟨_, mul_mem_gaugeGroup hγ hγ', by rw [hpm hγ hγ', h3]⟩⟩
        have h4 : (fun y => (γ y)⁻¹ * γ y) = fun _ => 1 := funext fun y =>
          inv_mul_cancel₀ (norm_ne_zero_iff.1 ((hγ.2 _).trans_ne one_ne_zero))
        rw [hpm hi hγ', h3, ← mul_assoc, ← hpm hi hγ, h4, hp1, one_mul]
      have h3 := h0 E ⟨k, e, he1, hk, he, hE⟩ j z i w (-m) h hw
      have h4 := h0 (fun q z => E q z +
        if ∃ γ ∈ gaugeGroup M, p γ = F.phaseClass Q.direction K z w then 0 else 1)
        ⟨k, e, he1, hk, he, fun q z w' hz hw' => ⟨fun δ hδ => isEmptyElim hδ.2.choose,
          fun γ hγ (h5 : _ = p γ) => ?_⟩⟩ j z i w (-m) h hw
      · rw [if_neg h2, if_pos ⟨_, const_mem_gaugeGroup norm_one,
          hp1.trans (phaseClass_self hF hK0 hd1 hd (hc hw)).symm⟩] at h4
        omega
      · beta_reduce
        rw [← hmul hz hw' (hc hw), h5, (hE q z w' hz hw').2 γ hγ h5]
        simp only [hR hγ]
        exact add_right_comm _ _ _
    obtain ⟨z', hz', h3⟩ := hw.exists_gaugeField hd1 hε hK1 hK2 hyT hF hk hγ
    have h4 : F.phaseClass Q.direction K z z' = 1 := by
      rw [hdiv h hz' hw, ← h2, h3, div_self']
    have h5 : F.HasLabelDegrees Q x₀ v₀ ε r K E := ⟨k, e, he1, hk, he, hE⟩
    obtain ⟨_, -, h6⟩ := h5.exists_forall_eq
    have h7 := h0 E h5 j z i z' _ h hz'
    rw [(h6 _ _ _ (hc h) (hc hz')).2 h4] at h7
    exact ⟨z', by convert hz' using 1; omega, h4⟩
  | succ l ih =>
    obtain ⟨z₀, z₁, n, h1, h2, h3⟩ := hstep v' (by simp) j l h.1
    obtain ⟨y₀, y₁, m, h4, h5, h6⟩ := hstep v (by simp) j l h.1
    obtain ⟨y', h7, h8⟩ := ih h1
    obtain ⟨γ, hγ, h9, rfl⟩ := huniq (by simp) h7 h4
    obtain ⟨γ', hγ', h10, rfl⟩ := huniq (by simp) h h2
    obtain ⟨z'', h11, h12⟩ := h5.exists_gaugeField hd1 hε hK1 hK2 hyT hF hk hγ
    obtain ⟨z', h13, h14⟩ := h11.exists_gaugeField hd1 hε hK1 hK2 hyT hF hk hγ'
    refine ⟨z', by convert h13 using 1; ring, ?_⟩
    rw [hdiv h1 h2 h4, div_eq_one] at h3
    rw [hdiv h4 h5 h4, div_eq_one] at h6
    rw [hdiv h1 h7 h4, div_eq_one] at h8
    rw [hdiv h7 h4 h4, div_eq_iff_eq_mul] at h9
    rw [hdiv h h2 h4, div_eq_iff_eq_mul] at h10
    rw [hdiv h11 h5 h4, div_eq_iff_eq_mul] at h12
    rw [hdiv h13 h11 h4, div_eq_iff_eq_mul] at h14
    rw [hdiv h h13 h4, div_eq_one, h10, ← h3, h8, h9, h14, h12, h6]

end SeibergWitten.HeegaardPlug.PlugField
