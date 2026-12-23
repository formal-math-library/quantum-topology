/-
Bounds for sequences of solutions over compact sets.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreMean
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurves

/-!
# Sequences of solutions over compact sets

The masses of a sequence of solutions over a compact set are bounded if they are bounded near each
point, and the spinors are not small there for late solutions if they are not small near each point.
The isolated points of the limit over a parameter are seen in the mean.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.eventually_forall_notMem`,
  `SeibergWitten.HeegaardPlug.PathSequence.exists_mass_le`: compact sets.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.exists_forall_le_setIntegral`: points of the
  limit are seen in the mean.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o}

/-- The spinors are not small on a compact set if they are not small near each of its points. -/
theorem eventually_forall_notMem {K : Set (ℝ × M)} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 y, z.2 ∉ P.smallSet z.1) :
    ∀ᶠ n in atTop, ∀ y ∈ K, y ∉ P.smallSet n := by
  have h1 : ∀ᶠ z : ℕ × (ℝ × M) in atTop ×ˢ 𝓝ˢ K, z.2 ∉ P.smallSet z.1 :=
    hK.mem_prod_nhdsSet_of_forall h
  exact h1.curry.mono fun n hn => hn.self_of_nhdsSet

/-- The small set in terms of the field. -/
theorem smallSet_eq (P : PathSequence o) {n : ℕ} {G : ExactField o}
    (h : P.field n = G) : P.smallSet n =
      LargeField.smallSet G.isFrame (fun x => G.vector (P.direction x) x) G.field (P.path n) := by
  subst h
  rfl

variable [MeasurableSpace M] [BorelSpace M]

/-- The mass in terms of the field. -/
theorem mass_eq (P : PathSequence o) {n : ℕ} {G : ExactField o} (h : P.field n = G)
    (s : ℝ) (K : Set M) : P.mass n s K = LargeField.mass G.isFrame
      (fun x => G.vector (P.direction x) x) G.field (P.strength n) (P.path n) s K := by
  subst h
  rfl

variable [CompactSpace M]

/-- The mass over a compact set is bounded if it is bounded near each point. -/
theorem exists_mass_le {K : Set M} (hK : IsCompact K) (h : ∀ x ∈ K, P.IsBoundedAt x)
    (hs : ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (P.path n)) {s : ℝ} (hs0 : 0 ≤ s) :
    ∃ C, ∀ᶠ n in atTop, P.mass n s K ≤ C := by
  have hr := P.tendsto_strength.eventually_ge_atTop 0
  refine hK.induction_on (p := fun K => ∃ C, ∀ᶠ n in atTop, P.mass n s K ≤ C)
    ⟨0, .of_forall fun n => by simp [mass, LargeField.mass]⟩ (fun K U hKU ⟨C, hC⟩ => ⟨C, ?_⟩)
    (fun K U ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C + C', ?_⟩) fun x hx => ?_
  · filter_upwards [hC, hs, hr] with n h1 h2 h3
    exact (LargeField.mass_mono (P.contMDiff_direction_field n) (P.field n).contMDiff h2 h3 hKU
      le_rfl hs0).trans h1
  · filter_upwards [hC, hC', hs, hr] with n h1 h2 h3 h4
    refine le_trans ?_ (add_le_add h1 h2)
    exact LargeField.integral_union_le (he := (P.field n).isFrame) (U := K) (K := U)
      (F := fun p : ℝ × M => P.strength n * |1 - ‖LargeField.alphaPath (P.field n).isFrame
        (fun x => (P.field n).vector (P.direction x) x) (P.field n).field (P.path n) p.1 p.2‖ ^ 2|)
      (continuous_const.mul (continuous_const.sub ((LargeField.isSmoothFunctionFamily_alphaPath
        (P.contMDiff_direction_field n) (P.field n).contMDiff h3).continuous.norm.pow 2)).abs)
      (fun _ => mul_nonneg h4 (abs_nonneg _)) hs0
  · obtain ⟨U, hU, C, hC⟩ := h x hx s
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, C, hC⟩

variable [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {D : ℝ}
  {N : ℂ → S → ℕ∞} {Φ : ℂ × S → ℝ × M} {q : ℂ × S} {κ : OpenPartialHomeomorph S ℂ}

/-- **Isolated points** of the limit over a parameter are seen in the mean. -/
theorem TendstoAt.exists_forall_le_setIntegral (h : P.TendstoAt Φ N q) (hΦ : P.IsBoxAt Φ q)
    (hs : P.IsSteadyAt D (Φ q).2) (hb : P.IsBoundedAt (Φ q).2)
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ κ.source) (h0 : N q.1 q.2 ≠ 0)
    (h1 : N q.1 q.2 ≠ ⊤) {O : Set (ℂ × ℂ)} (hO : O ∈ 𝓝 (q.1, κ q.2)) :
    ∃ B ⊆ O, MeasurableSet B ∧ ∃ c > 0, ∀ᶠ n in atTop,
      c ≤ ∫ x in B, boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n) x ![(0, 1), (0, I)] := by
  obtain ⟨W, f, hW, hqW, -, hf, hN⟩ := h.exists_tendstoZeros hκ hq
  obtain ⟨W', hW', hqW', C, hC⟩ := exists_isThickCurve hΦ hs hb hκ hq
  have h2 := hN _ hqW
  rw [κ.left_inv hq] at h2
  rw [h2] at h0 h1
  refine (hf.mono (V := W ∩ W') inter_subset_left).exists_forall_le_setIntegral (hW.inter hW') ?_
    ⟨hqW, hqW'⟩ h0 h1 hO
  filter_upwards [hC] with n hn
  exact ⟨hn.1.contDiffOn.mono inter_subset_right, fun p hp => hn.1.extDeriv_eq_zero p hp.2,
    fun p hp => hn.1.eq_zero p hp.1.2 hp.2⟩

end SeibergWitten.HeegaardPlug.PathSequence
