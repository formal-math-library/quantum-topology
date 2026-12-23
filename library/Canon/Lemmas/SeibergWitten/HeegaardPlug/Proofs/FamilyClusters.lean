/-
The clusters of the monopoles for families of variants of the field of a plug.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterFamilies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ClusterLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineMaps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SameSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantValues

/-!
# The monopoles of families of variants

We change the field of a plug on the handles, by a smooth family of variants. For large multiples of
these fields the monopoles have the same labels over each compact set of the family. Those with
labels have small values, and reducible ones large values.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_forall_isClusterLabelling_of_isVariantFamily`: the
  labels.
* `SeibergWitten.HeegaardPlug.exists_holds_hasClusters`: the data of a family have clusters.
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
  {a : ℝ} (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm hm1

/-- **The labels of the monopoles** for all fields of a family of variants. -/
theorem exists_holds_forall_isClusterLabelling_of_isVariantFamily :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) → (∀ p ∈ Manifold3.circleSet E.upper ∩
        Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ η > 0, η ≤ 1 → a + η ≤ L → (∀ (x : E.spinGenerators s) (k : ℕ),
        (F 0).action x.1.1 + k ≤ a ∨ a + η < (F 0).action x.1.1 + k) → ∀ μ : ℝ,
      (E.genus + 1 - 1 : ℕ) * μ < η → ∀ C : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} ξ N =>
        ∀ G G₀ Q, N.IsStar ξ x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
          ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : V → ExactField (-o)},
            (F n).IsVariantFamily (A n) L μ Z → ∀ {X : Set V}, IsCompact X → ∀ᶠ r in atTop, ∀ p ∈ X,
            ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
              (fun x => (G x).field) ε₁ r K D → ∀ b, (Z p).IsZeroEnergy m b →
              ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (P' : DataPath Y W) q,
                P'.frame q = (fun k y => -(Z p).frame k y) → P'.direction = m →
                (P'.datum q).IsClusterLabelling
                  ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1)
                  (fun _ => r • (Z p).field) (Real.pi * r)⁻¹ (fun _ => b) a η (C * r) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_forall_isClusterLabelling (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT (fun x => (hx x).trans_lt haL) hm hm1 (a := a)
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hKlog η hη hη1 hηL hgap μ hμη C =>
    (h ε₁ hε₁ hfine K hK hK1 hK2 hKlog η hη hη1 hηL hgap μ hμη C).mono
      fun ξ N _ h G G₀ Q hG hQm hmild hs V _ _ Z hZ X hX => ?_⟩
  refine LargeField.eventually_forall_mem_of_forall_contDiff hX fun γ hγ _ => ?_
  exact (h G G₀ Q hG hQm hmild hs (Z ∘ γ) (hZ.isMildPath hγ) fun t _ => hZ.isVariant (γ t)).mono
    fun r h t ht D hD b hb W _ _ P' q hP hPm =>
      h.2 D hD t ht b hb (P'.comp (σ := fun _ => q) contDiff_const) 0 hP hPm

include ha

/-- **The data of families of variants** have clusters with the same labels. -/
theorem exists_holds_hasClusters [Nonempty (E.spinGenerators s)] :
    ∃ γ η C : ℝ, 0 < η ∧ ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) → (∀ p ∈ Manifold3.circleSet E.upper ∩
        Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ μ : ℝ, (E.genus + 1 - 1 : ℕ) * μ < η →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} ξ N =>
        ∀ G G₀ Q, N.IsStar ξ x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
          ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : V → ExactField (-o)},
            (F n).IsVariantFamily (A n) L μ Z → ∀ {X : Set V}, IsCompact X → ∀ {b : V → ℝ},
            (∀ p ∈ X, (Z p).IsZeroEnergy m (b p)) → ∀ᶠ r in atTop, ∀ D,
              (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
              (fun x => (G x).field) ε₁ r K D → ∀ P' : DataPath Y V, P'.direction = m →
              (∀ p ∈ X, P'.frame p = (fun k y => -(Z p).frame k y) ∧ P'.form p = r • (Z p).field) →
                P'.HasClusters X ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1) a
                  (Real.pi * r)⁻¹ b γ η (C * r) ((F n).reducibleValue (A n) / 4 * r ^ 2) := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  obtain ⟨γ, hγ, hgap⟩ := exists_gap (fun x : E.spinGenerators s => (F 0).action x.1.1) ha
  obtain ⟨η, hη, hη0, hη1, hηL, hgap'⟩ :=
    exists_gap_above (fun x : E.spinGenerators s => (F 0).action x.1.1) haL
      (by positivity : 0 < min (γ / 10) (1 / 2))
  obtain ⟨hηγ, hη2⟩ := le_min_iff.1 hη0
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_forall_isClusterLabelling_of_isVariantFamily (s := s) hE hD hz
    hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm hm1
  refine ⟨γ, η, 256 * Real.pi * (|a| + 4) + 256, hη, ε₀, hε₀,
    fun ε₁ hε₁ hfine K hK hK1 hK2 hKlog μ hμ => ?_⟩
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn)
  refine ((h ε₁ hε₁ hfine K hK hK1 hK2 hKlog η hη hη1 hηL hgap' μ hμ
    (256 * Real.pi * (|a| + 4) + 256)).and hthin).mono
    fun {n _ _ _ _} ξ N _ h G G₀ Q hG hQm hmild hs V _ _ Z hZ X hX b hb => ?_
  obtain ⟨h, hthin⟩ := h
  have hi := div_pos ((F n).reducibleValue_pos (A n)) (by norm_num : (0 : ℝ) < 4)
  have hi4 : 4 * ((F n).reducibleValue (A n) / 4) = (F n).reducibleValue (A n) := by ring
  set i := (F n).reducibleValue (A n) / 4
  have hm0 (y : Y) (h : m y = 0) : False := by simpa [h] using hm1 y
  obtain ⟨β, hβ, hβ0⟩ :=
    IsMildPath.exists_continuous_isZeroEnergy (fun hγ => hZ.isMildPath hγ) hm hm1
  have hbβ : EqOn b β X := fun p hp => (hb p hp).eq
    ((hZ.isMildPath (contDiff_const (c := p))).hasMildZeros 0 ⟨le_rfl, zero_le_one⟩) hm hm0 (hβ0 p)
  -- the values
  have hval := LargeField.eventually_forall_mem_of_forall_contDiff hX (p := fun p r =>
    ∀ (P' : DataPath Y) t, P'.frame t = (fun k y => -(Z p).frame k y) → P'.direction = m →
      HasFlatConnection (P'.isLocalFrameOn t) (P'.datum t).field →
      ∀ {lab : GradedLabel (fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
          Set (MonopoleFloer.Field Y)} {C : ℝ} (h : (P'.datum t).IsClusterLabelling lab
            (fun _ => r • (Z p).field) (Real.pi * r)⁻¹ (fun _ => β p) a η C) {x},
        IsStationary (P'.datum t).isLocalFrameOn (P'.datum t).field
          (fun _ => (r • (Z p).field, 0)) x → (∀ {l}, x ∈ lab l →
            (F n).action l.label.1.1.1 + l.label.2 ≤ a →
              ((P'.datum t).perturb (h.isTame 0)).value x 0 ≤ i / 2 * r ^ 2) ∧
          (x.2 = 0 → 4 * i * r ^ 2 ≤ ((P'.datum t).perturb (h.isTame 0)).value x 0))
    fun c hc _ => by
      have h1 := hZ.isMildPath hc
      filter_upwards [h1.eventually_value_le hm hm1 (hβ.comp hc.continuous).continuousOn
          (A := fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) a η (half_pos hi),
        h1.eventually_reducibleValue_le (fun t _ => hZ.isVariant (c t)) hm hm0]
        with r h2 h3 t ht P' t' hP hPm hf lab C h x hx
      exact ⟨h2 t ht P' t' hP hPm hf h hx, hi4 ▸ h3 t ht P' t' hP hPm hf (h.isTame 0) x hx⟩
  have hfactor : ∀ᶠ r in atTop, (Real.pi * r)⁻¹ * (200 + 20 * Real.pi ^ 2) ≤ γ := by
    have h : Tendsto (fun r => (Real.pi * r)⁻¹ * (200 + 20 * Real.pi ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop Real.pi_pos)).mul_const
        (200 + 20 * Real.pi ^ 2)
    exact h.eventually_le_const hγ
  filter_upwards [h G G₀ Q hG hQm hmild hs hZ hX, hval, hfactor, eventually_ge_atTop 1]
    with r hlab hval hfactor hr D hD P' hPm hP
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 {p : V} (hp : p ∈ X) := hlab p hp D hD (β p) (hβ0 p) P' p (hP p hp).1 hPm
  exact {
    continuousOn := hβ.continuousOn.congr hbβ
    isClusterLabelling := fun {p} hp => by
      rw [hbβ hp, (hP p hp).2]
      exact h1 hp
    transfer_mem_iff := fun {p q} _ _ {x} hx l => by
      subst hQm
      exact hD.transfer_mem_gradedSet_iff hm1 hthin ((hF.isFine_iff _).2 hfine) hK1 hK2
        (fun x => ⟨x.1.2.2, x.1.2.1⟩) P' p q hx l
    value := fun {p} hp hf x hx => by
      have h2 := hval p hp (P'.comp (σ := fun _ : ℝ => p) contDiff_const) 0 (hP p hp).1 hPm
      have h3 := h1 hp
      rw [← (hP p hp).2] at h2 h3
      obtain ⟨h4, h5⟩ := h2 hf h3 hx
      exact ⟨fun ⟨l, hl, hla⟩ => (h4 hl hla).trans_eq (by ring),
        fun h => (mul_assoc 4 i _).symm.trans_le (h5 h)⟩
    pos := by positivity
    exists_lt := by
      obtain ⟨x₀⟩ := ‹Nonempty (E.spinGenerators s)›
      obtain ⟨k, hk⟩ := exists_nat_gt (a - (F n).action x₀.1.1)
      exact ⟨(x₀, k), sub_lt_iff_lt_add'.1 hk⟩
    factor_pos := by positivity
    gap_pos := hγ
    gap := by
      simp only [hF.action_eq n]
      exact hgap
    error_le := by linarith
    error_le_one := by linarith
    factor_le := hfactor
    le_energy := by
      rw [div_inv_eq_mul]
      linarith }

end SeibergWitten.HeegaardPlug
