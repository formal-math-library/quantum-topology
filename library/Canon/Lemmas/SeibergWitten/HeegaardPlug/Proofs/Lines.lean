/-
The lines of a flow with one source and one sink, with a function as parameter.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Clock
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.Height
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems.Planar

/-!
# The lines of a flow

The lines through the middle surface of a flow come from the minimum or from a saddle of index one,
and go to a saddle of index two or to the maximum. With a function that increases along the flow as
parameter they are coordinates of the part of the manifold that they fill.

## Main results

* `SeibergWitten.HeegaardPlug.IsHeight.mem_range_time`: the times of a line.
* `SeibergWitten.HeegaardPlug.IsHeight.exists_line`: the coordinates.
-/

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The range of an increasing function with limits. -/
theorem range_eq_Ioo_of_tendsto {T : ℝ → ℝ} (hm : StrictMono T) (hc : Continuous T) {A B : ℝ}
    (hA : Tendsto T atBot (𝓝 A)) (hB : Tendsto T atTop (𝓝 B)) : range T = Ioo A B := by
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨?_, ?_⟩) fun c hc' => ?_
  · exact (hm.monotone.le_of_tendsto hA (s - 1)).trans_lt (hm (sub_one_lt s))
  · exact (hm (lt_add_one s)).trans_le (hm.monotone.ge_of_tendsto hB (s + 1))
  · obtain ⟨s, hs⟩ := (hA.eventually_lt_const hc'.1).exists
    obtain ⟨t, ht⟩ := (hB.eventually_const_lt hc'.2).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨s, hs.le⟩ ⟨t, ht.le⟩

variable {N : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow N} {m : H.MiddleSurface}
  {f : N.carrier → ℝ} {κ : ℝ} {ρ : ℝ → ℝ}

/-- The field has no zeros in the collar. -/
theorem field_collar_ne_zero (z : m.surface.carrier × ℝ) : H.field (m.collar z) ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := H.exists_mem_zeros _ h
  have := m.flow_collar z.1 z.2 1
  rw [H.flow_zero_eq hi] at this
  exact absurd (congrArg Prod.snd (m.injective this)) (by simp)

/-- The derivative of the time along a line. -/
theorem IsHeight.hasDerivAt_time (hf : IsHeight m f) (hρ : IsClock κ ρ) (p : m.surface.carrier)
    (s : ℝ) : ∃ d, 0 < d ∧ HasDerivAt (fun s => ρ (f (m.collar (p, s)))) d s := by
  have h := hf.hasDerivAt (m.collar (p, 0)) s
  rw [← funext fun t => congrArg f (m.collar_eq_flow p t)] at h
  exact ⟨_, mul_pos (hρ.deriv_pos _) (hf.deriv_pos (field_collar_ne_zero _) s),
    ((hρ.contDiff.differentiable (by simp) _).hasDerivAt).comp s h⟩

/-- **The times of a line.** It begins at the saddle from which it comes, or at the minimum, and
ends at the saddle to which it goes, or at the maximum. -/
theorem IsHeight.mem_range_time (hf : IsHeight m f) (hρ : IsClock κ ρ) (p : m.surface.carrier)
    (t : ℝ) : t ∈ range (fun s => ρ (f (m.collar (p, s)))) ↔ t ∈ Ioo (-1) 4 ∧
      (t ≤ 1 → ∀ q ∈ H.zeros 1, p ∉ m.comingFrom q) ∧
      (2 ≤ t → ∀ q ∈ H.zeros 2, p ∉ m.reverse.comingFrom q) := by
  obtain ⟨hl, hh⟩ := m.mem_range_iff.1 (mem_range_self (p, (0 : ℝ)))
  have hc : Continuous fun x => ρ (f x) := hρ.contDiff.continuous.comp hf.contMDiff.continuous
  have hd := hf.hasDerivAt_time hρ p
  have hm : StrictMono fun s => ρ (f (m.collar (p, s))) := by
    choose d hd0 hd' using hd
    exact strictMono_of_hasDerivAt_pos hd' hd0
  obtain ⟨q₀, hq₀, h0⟩ := Canon.LinearZeroFlow.exists_tendsto_atBot_of_notMem_highGraph hh
  obtain ⟨q₁, hq₁, h1⟩ := Canon.LinearZeroFlow.exists_tendsto_atTop_of_notMem_lowGraph hl
  rw [← funext (m.collar_eq_flow p)] at h0 h1
  rw [range_eq_Ioo_of_tendsto hm (continuous_iff_continuousAt.2 fun s =>
    (hd s).choose_spec.2.continuousAt) ((hc.tendsto q₀).comp h0) ((hc.tendsto q₁).comp h1)]
  have hA : (∀ q ∈ H.zeros 1, p ∉ m.comingFrom q) ∧ ρ (f q₀) = -1 ∨
      (∃ q ∈ H.zeros 1, p ∈ m.comingFrom q) ∧ ρ (f q₀) = 1 := by
    rcases hq₀ with h | h
    · refine .inl ⟨fun q hq hp => ?_, by rw [hf.apply_zero 0 _ h, Nat.cast_zero, hρ.apply_zero]⟩
      have e := hf.apply_zero 1 q hq
      rw [tendsto_nhds_unique hp h0, hf.apply_zero 0 _ h] at e
      norm_num at e
    · exact .inr ⟨⟨q₀, h, h0⟩, by rw [hf.apply_zero 1 _ h, Nat.cast_one, hρ.apply_one]⟩
  have hB : (∀ q ∈ H.zeros 2, p ∉ m.reverse.comingFrom q) ∧ ρ (f q₁) = 4 ∨
      (∃ q ∈ H.zeros 2, p ∈ m.reverse.comingFrom q) ∧ ρ (f q₁) = 2 := by
    rcases hq₁ with h | h
    · refine .inl ⟨fun q hq hp => ?_, by
        rw [hf.apply_zero 3 _ h, Nat.cast_ofNat, hρ.apply_three]⟩
      have e := hf.apply_zero 2 q hq
      rw [tendsto_nhds_unique (hp.comp tendsto_neg_atTop_atBot) (h1.congr fun t => by
        simp [m.reverse_collar]), hf.apply_zero 3 _ h] at e
      norm_num at e
    · exact .inr ⟨⟨q₁, h, h1.comp tendsto_neg_atBot_atTop⟩, by
        rw [hf.apply_zero 2 _ h, Nat.cast_ofNat, hρ.apply_two]⟩
  rcases hA with ⟨hA, eA⟩ | ⟨⟨q, hq, hA⟩, eA⟩ <;> rcases hB with ⟨hB, eB⟩ | ⟨⟨q', hq', hB⟩, eB⟩ <;>
    rw [eA, eB]
  · exact ⟨fun h => ⟨h, fun _ => hA, fun _ => hB⟩, fun h => h.1⟩
  · exact ⟨fun h => ⟨⟨h.1, by linarith [h.2]⟩, fun _ => hA, fun h' => absurd h' (not_le.2 h.2)⟩,
      fun h => ⟨h.1.1, not_le.1 fun h' => h.2.2 h' q' hq' hB⟩⟩
  · exact ⟨fun h => ⟨⟨by linarith [h.1], h.2⟩, fun h' => absurd h' (not_le.2 h.1), fun _ => hB⟩,
      fun h => ⟨not_le.1 fun h' => h.2.1 h' q hq hA, h.1.2⟩⟩
  · exact ⟨fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, fun h' => absurd h' (not_le.2 h.1),
      fun h' => absurd h' (not_le.2 h.2)⟩,
      fun h => ⟨not_le.1 fun h' => h.2.1 h' q hq hA, not_le.1 fun h' => h.2.2 h' q' hq' hB⟩⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ}

/-- **The lines of a flow**, with the time as parameter. -/
theorem IsHeight.exists_line [Nonempty S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (hf : IsHeight m f)
    (hρ : IsClock κ ρ) (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier)
    {a b : Fin n → Circle → S} (e : Fin n ≃ H.zeros 1) (e' : Fin n ≃ H.zeros 2)
    (ha : ∀ i, φ '' range (a i) = m.comingFrom (e i).1)
    (hb : ∀ i, φ '' range (b i) = m.reverse.comingFrom (e' i).1) :
    ∃ l : OpenPartialHomeomorph (S × ℝ) M, IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l ∧
      l.source = pageDomain a b ∅ (-1) 4 ∧
      (∀ p s, (p, ρ (f (m.collar (φ p, s)))) ∈ l.source ∧
        l (p, ρ (f (m.collar (φ p, s)))) = Φ (m.collar (φ p, s))) ∧
      ∀ z ∈ l.source, ∃ s, z.2 = ρ (f (m.collar (φ z.1, s))) := by
  set T : S × ℝ → ℝ := fun z => ρ (f (m.collar (φ z.1, z.2)))
  have hψ : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun z : S × ℝ => m.collar (φ z.1, z.2) := fun z =>
    ((φ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph z).comp (K := 𝓡 3)
      (P := N.carrier) (g := m.collar) (hg := m.isLocalDiffeomorph _)
  have hT : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ T :=
    hρ.contDiff.contMDiff.comp (hf.contMDiff.comp hψ.contMDiff)
  have hm : ∀ p, Injective fun s => T (p, s) := fun p => by
    choose d hd0 hd' using hf.hasDerivAt_time hρ (φ p)
    exact (strictMono_of_hasDerivAt_pos hd' hd0).injective
  have hl : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      fun z : S × ℝ => (z.1, T z) := fun z => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun _ => (contMDiff_fst.prodMk hT).contMDiffAt) ?_
    have h1 := (hT.mdifferentiable (by simp) z).hasMFDerivAt
    rw [((hasMFDerivAt_fst z).prodMk h1).mfderiv]
    let D : ℂ × ℝ →L[ℝ] ℝ := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) T z
    let L : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod D
    change Bijective L
    have hD : 0 < D (0, 1) := by
      obtain ⟨d, hd0, hd⟩ := hf.hasDerivAt_time hρ (φ z.1) z.2
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (T ∘ fun s => (z.1, id s)) z.2 _ :=
        hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 (HasMFDerivAt.comp z.2 h1
        ((hasMFDerivAt_const (I' := 𝓘(ℝ, ℂ)) z.1 z.2).prodMk (hasMFDerivAt_id z.2)))) (1 : ℝ)
      exact hd0.trans_eq ((one_smul ℝ d).symm.trans h3)
    have hi : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hv
      have h4 : v = v.2 • ((0 : ℂ), (1 : ℝ)) :=
        Prod.ext (by simpa using show v.1 = 0 from h2) (by simp)
      have h5 : v.2 * D (0, 1) = 0 := by
        rw [← smul_eq_mul, ← map_smul, ← h4]
        exact h3
      rw [h4, (mul_eq_zero.1 h5).resolve_right hD.ne', zero_smul]
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨C, hC, hCs, hCe⟩ := exists_isSmoothChart (f := fun z : S × ℝ => m.collar (φ z.1, z.2))
    isOpen_univ (fun z _ z' _ h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (m.injective h)
      exact Prod.ext (φ.injective h1) h2) fun z _ => hψ z
  obtain ⟨G, hG, hGs, hGe⟩ := exists_isSmoothChart (f := fun z : S × ℝ => (z.1, T z))
    isOpen_univ (fun z _ z' _ h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨p, s⟩ := z
      obtain ⟨p', s'⟩ := z'
      obtain rfl : p = p' := h1
      rw [hm p h2]) fun z _ => hl z
  have hr : ∀ z, z ∈ G.target ↔ ∃ s, z.2 = T (z.1, s) := fun z => by
    rw [← G.image_source_eq_target, hGs, image_univ, hGe]
    exact ⟨fun ⟨w, hw⟩ => ⟨w.2, by rw [← hw]⟩, fun ⟨s, hs⟩ => ⟨(z.1, s), Prod.ext rfl hs.symm⟩⟩
  have hs : ((G.symm.trans C).trans Φ.toHomeomorph.toOpenPartialHomeomorph).source = G.target := by
    simp [hCs]
  have hA : ∀ p, (∀ q ∈ H.zeros 1, φ p ∉ m.comingFrom q) ↔ ∀ i, p ∉ range (a i) := fun p =>
    ⟨fun h i hp => h _ (e i).2 (ha i ▸ mem_image_of_mem _ hp), fun h q hq hp => by
      have h1 := ha (e.symm ⟨q, hq⟩)
      rw [e.apply_symm_apply] at h1
      exact h _ (φ.injective.mem_set_image.1 (h1 ▸ hp))⟩
  have hB : ∀ p, (∀ q ∈ H.zeros 2, φ p ∉ m.reverse.comingFrom q) ↔ ∀ i, p ∉ range (b i) := fun p =>
    ⟨fun h i hp => h _ (e' i).2 (hb i ▸ mem_image_of_mem _ hp), fun h q hq hp => by
      have h1 := hb (e'.symm ⟨q, hq⟩)
      rw [e'.apply_symm_apply] at h1
      exact h _ (φ.injective.mem_set_image.1 (h1 ▸ hp))⟩
  refine ⟨(G.symm.trans C).trans Φ.toHomeomorph.toOpenPartialHomeomorph,
    (hG.symm.trans hC).trans ⟨Φ.contMDiff.contMDiffOn, Φ.symm.contMDiff.contMDiffOn⟩,
    ?_, fun p s => ⟨?_, ?_⟩, fun z hz => (hr z).1 (hs ▸ hz)⟩
  · ext z
    have h := hf.mem_range_time hρ (φ z.1) z.2
    rw [hA, hB] at h
    rw [hs, hr, pageDomain]
    refine ⟨fun ⟨s, hs⟩ => ⟨notMem_empty _, h.1 ⟨s, hs.symm⟩⟩, fun h' => ?_⟩
    obtain ⟨s, hs⟩ := h.2 h'.2
    exact ⟨s, hs.symm⟩
  · rw [hs]
    exact (hr _).2 ⟨s, rfl⟩
  · change Φ (C (G.symm (p, T (p, s)))) = _
    rw [← congrFun hGe (p, s), G.left_inv (hGs ▸ mem_univ _), hCe]

end SeibergWitten.HeegaardPlug
