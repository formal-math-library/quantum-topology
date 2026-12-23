/-
Circles over which a normal line field is a Möbius band.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.NormalLines.Proofs.Pushes

/-!
# Möbius bands of normal lines

Over a compact part of the surface without singular points a normal line field has a continuous
section without zeros exactly if the pairs of opposite short vectors in its lines have a continuous
selection.

## Main results

* `Geometry.SimplicialComplex.IsNormalLineField.exists_selection_iff`: the equivalence.
-/

noncomputable section

open Set Topology Filter Bundle

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {V : C.space → Type*}
  [TopologicalSpace (TotalSpace ℂ V)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] {Φ : TotalSpace ℂ V → E} {ℓ : ∀ y, Submodule ℝ (V y)}
  {S : Finset (Fin k → ℝ)} {i : (Fin k → ℝ) → ℝ} {G : TotalSpace ℂ V → ℝ}
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]

omit [TopologicalSpace (TotalSpace ℂ V)] [∀ y, TopologicalSpace (V y)] [FiberBundle ℂ V]
  [VectorBundle ℝ ℂ V] in
/-- Two vectors of norm one in a line are equal or opposite. -/
theorem eq_or_eq_neg_of_norm_one {z : C.space}
    (hG : ∀ (b : C.space) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩) {v w : V z}
    (hv : ℓ z = ℝ ∙ v) (h1 : G ⟨z, v⟩ = 1) (hw : w ∈ ℓ z) (hw1 : G ⟨z, w⟩ = 1) :
    w = v ∨ w = -v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hv ▸ hw)
  rw [hG, h1, mul_one] at hw1
  rcases eq_or_eq_neg_of_abs_eq hw1 with rfl | rfl
  · exact .inl (one_smul _ _)
  · exact .inr (by rw [neg_smul, one_smul])

/-- Over a compact set without singular points short opposite vectors in the lines go to different
points, near which the map of the bundle is continuous. -/
theorem IsNormalLineField.eventually_ne (h : IsNormalLineField ω X f Φ ℓ S i) (hGc : Continuous G)
    (hG : ∀ (b : C.space) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩)
    (hG0 : ∀ (b : C.space) (v : V b), v ≠ 0 → 0 < G ⟨b, v⟩) {K : Set C.space} (hK : IsCompact K)
    (hKS : ∀ z ∈ K, ↑z ∉ S) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ K, ∀ w ∈ ℓ z, G ⟨z, w⟩ = 1 → ContinuousAt Φ ⟨z, s • w⟩ ∧
      (s ≠ 0 → Φ ⟨z, s • w⟩ ≠ Φ ⟨z, -(s • w)⟩) := by
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  obtain ⟨v, O, hO, hyO, hv⟩ := h.exists_unit hGc hG hG0 (hKS y hy)
  obtain ⟨-, -, U, -, -, hU, hUc, hUi, -⟩ := h.tube y
  have hT : ∀ σ : ℝ, ∀ᶠ p : ℝ × C.space in 𝓝 (0, y),
      (⟨p.2, (σ * p.1) • v p.2⟩ : TotalSpace ℂ V) ∈ interior U := fun σ => by
    have hc : ContinuousAt (fun p : ℝ × C.space => (⟨p.2, (σ * p.1) • v p.2⟩ : TotalSpace ℂ V))
        (0, y) :=
      continuousAt_totalSpace_smul (b := fun p : ℝ × C.space => p.2) (v := fun p => v p.2)
        (ContinuousAt.comp (g := fun z => (⟨z, v z⟩ : TotalSpace ℂ V)) (hv y hyO).1
          continuousAt_snd)
        (continuousAt_const.mul continuousAt_fst)
    refine hc.preimage_mem_nhds ?_
    simpa using interior_mem_nhds.2 hU
  filter_upwards [hT 1, hT (-1), continuousAt_snd.preimage_mem_nhds (hO.mem_nhds hyO)] with
    ⟨s, z⟩ h1 h2 hz w hw hw1
  have hboth : (⟨z, s • w⟩ : TotalSpace ℂ V) ∈ interior U ∧
      (⟨z, -(s • w)⟩ : TotalSpace ℂ V) ∈ interior U := by
    rw [one_mul] at h1
    rw [neg_one_mul, neg_smul] at h2
    rcases eq_or_eq_neg_of_norm_one hG (hv z hz).2.2 (hv z hz).2.1 hw hw1 with rfl | rfl
    · exact ⟨h1, h2⟩
    · rw [smul_neg, neg_neg]
      exact ⟨h2, h1⟩
  refine ⟨hUc.continuousAt (mem_interior_iff_mem_nhds.1 hboth.1), fun hs e => ?_⟩
  have h3 := TotalSpace.mk_inj.1 (hUi (interior_subset hboth.1) (interior_subset hboth.2) e)
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_smul,
    smul_eq_zero_iff_right (mul_ne_zero two_ne_zero hs)] at h3
  rw [h3, ← zero_smul ℝ (0 : V z), hG, abs_zero, zero_mul] at hw1
  exact zero_ne_one hw1

/-- **Sections and selections**: over a compact part without singular points the lines have a
continuous section without zeros exactly if the pairs of short opposite vectors have a continuous
selection. -/
theorem IsNormalLineField.exists_selection_iff (h : IsNormalLineField ω X f Φ ℓ S i)
    (hGc : Continuous G)
    (hG : ∀ (b : C.space) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩)
    (hG0 : ∀ (b : C.space) (v : V b), v ≠ 0 → 0 < G ⟨b, v⟩) {K : Set (Fin k → ℝ)}
    (hK : IsCompact K) (hKC : K ⊆ C.space) (hKS : ∀ z ∈ K, z ∉ S) :
    (∃ ε > (0 : ℝ), ∃ a : (Fin k → ℝ) × ℝ → E, ContinuousOn a (K ×ˢ Ioc 0 ε) ∧
      ∀ y ∈ K, ∀ s ∈ Ioc (0 : ℝ) ε, a (y, s) ∈ linePair Φ G ℓ y s) ↔ ¬IsMobiusAlong ℓ K := by
  classical
  set K' : Set C.space := Subtype.val ⁻¹' K
  have hK' : IsCompact K' :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hKC)).2 hK
  have hev := h.eventually_ne hGc hG hG0 hK' fun z hz => hKS z hz
  rw [IsMobiusAlong, not_not]
  constructor
  · rintro ⟨ε, hε, a, ha, hpair⟩
    obtain ⟨s, hs, hsε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hε)).exists
    -- the selected vector of norm one
    have hex : ∀ z : C.space, z ∈ K' →
        ∃ w : V z, w ∈ ℓ z ∧ G ⟨z, w⟩ = 1 ∧ a (z, s) = Φ ⟨z, s • w⟩ := fun z hz => by
      obtain ⟨v, O, -, hzO, hv⟩ := h.exists_unit hGc hG hG0 (hKS z hz)
      obtain ⟨-, h1, hl⟩ := hv z hzO
      have h2 := hpair z hz s hsε
      rw [linePair_eq hG hl h1, Sym2.mem_iff] at h2
      have hvl : v z ∈ ℓ z := hl ▸ Submodule.mem_span_singleton_self _
      rcases h2 with h2 | h2
      · exact ⟨v z, hvl, h1, h2⟩
      · exact ⟨-v z, neg_mem hvl, by rw [← neg_one_smul ℝ, hG, h1]; simp, by rw [h2, smul_neg]⟩
    choose! w hwl hw1 hwa using hex
    refine ⟨w, fun z hz => ?_, fun z hz => ⟨fun h0 => ?_, hwl z hz⟩⟩
    · obtain ⟨v, O, hO, hzO, hv⟩ := h.exists_unit hGc hG hG0 (hKS z hz)
      obtain ⟨σ, hσ, hσw⟩ : ∃ σ : ℝ, |σ| = 1 ∧ w z = σ • v z := by
        rcases eq_or_eq_neg_of_norm_one hG (hv z hzO).2.2 (hv z hzO).2.1 (hwl z hz) (hw1 z hz) with
          e | e
        · exact ⟨1, by simp, by rw [e, one_smul]⟩
        · exact ⟨-1, by simp, by rw [e, neg_smul, one_smul]⟩
      have hcont : ∀ c : ℝ, ContinuousAt (fun z => (⟨z, c • v z⟩ : TotalSpace ℂ V)) z := fun c =>
        continuousAt_totalSpace_smul (b := id) (hv z hzO).1 continuousAt_const
      have hac : ContinuousOn (fun z : C.space => a (z, s)) K' :=
        ha.comp (by fun_prop) fun z hz => ⟨hz, hsε⟩
      have hneg : ContinuousAt (fun z => Φ ⟨z, (-(s * σ)) • v z⟩) z := by
        refine ContinuousAt.comp (g := Φ) ?_ (hcont _)
        have := (hs z hz (-w z) (neg_mem (hwl z hz)) (by
          rw [← neg_one_smul ℝ, hG, hw1 z hz]; simp)).1
        rwa [hσw, smul_neg, smul_smul, ← neg_smul] at this
      have hne : a (z, s) ≠ Φ ⟨z, (-(s * σ)) • v z⟩ := by
        have := (hs z hz (w z) (hwl z hz) (hw1 z hz)).2 hsε.1.ne'
        rwa [← hwa z hz, hσw, smul_smul, ← neg_smul] at this
      obtain ⟨A, B, hA, hB, hAB⟩ := t2_separation_nhds hne
      refine (hcont σ).continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [hσw])
      filter_upwards [(hac z hz).tendsto.eventually_mem hA, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hneg.tendsto.eventually_mem hB),
        mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO)] with z' hzA hzK hzB hzO'
      have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
      rcases eq_or_eq_neg_of_norm_one (v := σ • v z') hG (by
        rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hσ0), (hv z' hzO').2.2]) (by
        rw [hG, hσ, (hv z' hzO').2.1, one_mul]) (hwl z' hzK) (hw1 z' hzK) with e | e
      · rw [e]
      · refine absurd ?_ (hAB.ne_of_mem hzA hzB)
        rw [hwa z' hzK, e, smul_neg, smul_smul, neg_smul]
    · have := hw1 z hz
      rw [h0, ← zero_smul ℝ (0 : V z), hG, abs_zero, zero_mul] at this
      exact zero_ne_one this
  · rintro ⟨v, hv, hvl⟩
    obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
    let u : ∀ z, V z := fun z => (G ⟨z, v z⟩)⁻¹ • v z
    have hu : ∀ z ∈ K', u z ∈ ℓ z ∧ G ⟨z, u z⟩ = 1 := fun z hz => by
      have hp := hG0 z (v z) (hvl z hz).1
      exact ⟨Submodule.smul_mem _ _ (hvl z hz).2,
        by rw [hG, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']⟩
    have huc : ContinuousOn (fun z => (⟨z, u z⟩ : TotalSpace ℂ V)) K' := fun z hz =>
      continuousWithinAt_totalSpace_smul (hv z hz) ((hGc.continuousAt.comp_continuousWithinAt
        (hv z hz)).inv₀ (hG0 z (v z) (hvl z hz).1).ne')
    refine ⟨ε, hε, fun p => if h : p.1 ∈ C.space then Φ ⟨⟨p.1, h⟩, p.2 • u ⟨p.1, h⟩⟩ else 0, ?_,
      fun y hy s hs => ?_⟩
    · rintro ⟨y, s⟩ ⟨hy, hs⟩
      have hsε : s ∈ Metric.closedBall (0 : ℝ) ε := by
        rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hs.1.le]
        exact hs.2
      refine (continuousWithinAt_dite (F := fun p => Φ ⟨p.1, p.2 • u p.1⟩) (z := ⟨y, hKC hy⟩)
        (Q := K' ×ˢ Ioc 0 ε) ?_).mono fun p hp => ⟨(⟨p.1, hKC hp.1⟩, p.2), hp, rfl⟩
      refine ContinuousAt.comp_continuousWithinAt (g := Φ)
        (hεs hsε ⟨y, hKC hy⟩ hy _ (hu ⟨y, hKC hy⟩ hy).1 (hu ⟨y, hKC hy⟩ hy).2).1
        (continuousWithinAt_totalSpace_smul (b := fun p : C.space × ℝ => p.1) (v := fun p => u p.1)
          (ContinuousWithinAt.comp (g := fun z => (⟨z, u z⟩ : TotalSpace ℂ V)) (t := K')
            (huc ⟨y, hKC hy⟩ hy) continuousWithinAt_fst fun p hp => hp.1) continuousWithinAt_snd)
    · obtain ⟨z, rfl⟩ : ∃ z : C.space, ↑z = y := ⟨⟨y, hKC hy⟩, rfl⟩
      obtain ⟨w, O, -, hzO, hw⟩ := h.exists_unit hGc hG hG0 (hKS z hy)
      obtain ⟨-, h1, hl⟩ := hw z hzO
      simp only [dif_pos z.2]
      rw [linePair_eq hG hl h1, Sym2.mem_iff]
      rcases eq_or_eq_neg_of_norm_one hG hl h1 (hu z hy).1 (hu z hy).2 with e | e
      · exact .inl (congrArg (fun w => Φ ⟨z, s • w⟩) e)
      · exact .inr ((congrArg (fun w => Φ ⟨z, s • w⟩) e).trans (by rw [smul_neg]))

end Geometry.SimplicialComplex

end
