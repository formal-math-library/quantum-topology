import Canon.Other.Proofs.Lemmas.FiniteType.Box.Thinning
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement

/-!
# Separating two boxes on one link

Two boxes that meet one link in straight strands contain two disjoint thin boxes with the same
property, and putting strands into these gives, up to isotopy, the same links.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {c b m₁ m₂ : ℕ} {e₁ e₂ : V → M} {L : ProperLink J M c b} {o : ManifoldOrientation J M}

/-- Some waved segment across the second box avoids the middle segment across the first. -/
theorem exists_wave (h₁ : SeesBraidIn e₁ ([] : BraidWord m₁) L)
    (h₂ : SeesBraidIn e₂ ([] : BraidWord m₂) L) :
    ∃ (f : ℝ → ℝ) (z₀ : ℝ), ContDiff ℝ ∞ f ∧ (∀ p : Fin m₂, f ((p : ℝ) + 1) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (m₂ + 1), |f t| ≤ 1 / 2) ∧ z₀ ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      ∀ s ∈ Icc (0 : ℝ) (m₁ + 1), ∀ t ∈ Icc (0 : ℝ) (m₂ + 1),
        e₁ !₂[s, 0, 1 / 2] ≠ e₂ !₂[t, f t, z₀] := by
  classical
  set φ : ℝ → ℝ := fun t => ∏ i : Fin m₂, (t - ((i : ℝ) + 1)) with hφdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_prod fun i _ => contDiff_id.sub contDiff_const
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (m₂ : ℝ) + 1)).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  set ι : M → V := invFun e₂
  set τ : ℝ → M := fun s => e₁ !₂[s, 0, 1 / 2] with hτdef
  have hpath : ContDiff ℝ ∞ fun s : ℝ => (!₂[s, 0, 1 / 2] : V) := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  have hτ : ContMDiff 𝓘(ℝ) J ∞ τ := h₁.contMDiff.comp hpath.contMDiff
  set S : Set ℝ := {s | τ s ∈ range e₂ ∧ φ (ι (τ s) 0) ≠ 0}
  have hιs : ∀ s, τ s ∈ range e₂ → ContDiffAt ℝ ∞ (fun s => ι (τ s)) s := fun s hs => by
    obtain ⟨v, hv⟩ := hs
    have hi : ContMDiffAt J (𝓡 3) ∞ ι (τ s) := hv ▸ h₂.contMDiffAt_invFun v
    exact contMDiffAt_iff_contDiffAt.1 (hi.comp s (hτ s))
  set g : ℝ → ℝ × ℝ := fun s => (ι (τ s) 1 / φ (ι (τ s) 0), ι (τ s) 2)
  have hg : ∀ s ∈ S, ContDiffAt ℝ 1 g s := fun s hs => by
    have hk : ∀ k : Fin 3, ContDiffAt ℝ ∞ (fun s => ι (τ s) k) s := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp s (hιs s hs.1)
    exact (((hk 1).div (hφ.contDiffAt.comp s (hk 0)) hs.2).prodMk (hk 2)).of_le (by simp)
  set bad : Set (ℝ × ℝ) := g '' S ∪ ⋃ j : Fin m₁, (fun a => (a, ι (τ ((j : ℝ) + 1)) 2)) '' univ
  have hbad : dimH bad ≤ 1 := by
    simp only [bad, dimH_union, dimH_iUnion, max_le_iff, iSup_le_iff]
    exact ⟨(dimH_image_le_of_contDiffAt hg).trans (by simp), fun j =>
      (dimH_image_le_of_contDiffAt fun a _ => contDiffAt_id.prodMk contDiffAt_const).trans
        (by simp)⟩
  have hd : Dense badᶜ := dense_compl_of_dimH_lt_finrank (hbad.trans_lt (by simp))
  obtain ⟨⟨a, z₀⟩, ⟨ha, hz₀⟩, hnot⟩ := hd.inter_open_nonempty
    (Ioo (-(1 / (2 * (|C| + 1)))) (1 / (2 * (|C| + 1))) ×ˢ Ioo (1 / 4 : ℝ) (1 / 2))
    (isOpen_Ioo.prod isOpen_Ioo) ⟨(0, 3 / 8), ⟨by constructor <;> simp <;> positivity,
      by norm_num⟩⟩
  refine ⟨fun t => a * φ t, z₀, contDiff_const.mul hφ, fun p => ?_, fun t ht => ?_, hz₀,
    fun s hs t ht heq => hnot ?_⟩
  · simp [hφdef, Finset.prod_eq_zero (Finset.mem_univ p)]
  · calc |a * φ t| = |a| * |φ t| := abs_mul _ _
      _ ≤ 1 / (2 * (|C| + 1)) * (|C| + 1) := by
        refine mul_le_mul (abs_le.2 ⟨ha.1.le, ha.2.le⟩) ?_ (abs_nonneg _) (by positivity)
        have := hC t ht
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self C]
      _ = 1 / 2 := by field_simp
  · have hι : ι (τ s) = !₂[t, a * φ t, z₀] := by
      rw [show τ s = e₂ !₂[t, a * φ t, z₀] from heq]
      exact leftInverse_invFun h₂.isOpenEmbedding.injective _
    by_cases h0 : φ t = 0
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (show (∏ i : Fin m₂, (t - ((i : ℝ) + 1))) = 0
          from h0)
      rw [sub_eq_zero] at hi
      have hz : z₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
      have hL : τ s ∈ L.image := by
        rw [show τ s = e₂ (strand ([] : BraidWord m₂) i z₀) by
          rw [show τ s = _ from heq, strand_nil]
          simp only [h0, mul_zero]
          rw [hi]]
        exact (h₂.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨i, z₀, hz, rfl⟩, rfl⟩).1
      obtain ⟨y, hy, hye⟩ := h₁.inter_box.subset ⟨hL, _,
        ⟨by simpa using hs, by simp, by simp; norm_num⟩, rfl⟩
      obtain ⟨j, z, -, rfl⟩ := mem_iUnion.1 hy
      have hsj := congrArg (fun v : V => v 0) (h₁.isOpenEmbedding.injective hye)
      simp [strand_nil] at hsj
      refine Or.inr (mem_iUnion.2 ⟨j, a, trivial, ?_⟩)
      rw [hsj, hι]
      simp
    · refine Or.inl ⟨s, ⟨⟨_, heq.symm⟩, by rw [hι]; simpa using h0⟩, ?_⟩
      simp [g, hι, h0]

/-- Two boxes on one link contain disjoint boxes that carry the same moves. -/
theorem exists_disjoint_boxes (he₁ : Skein.IsPositiveEmbedding o e₁)
    (he₂ : Skein.IsPositiveEmbedding o e₂) (h₁ : SeesBraidIn e₁ ([] : BraidWord m₁) L)
    (h₂ : SeesBraidIn e₂ ([] : BraidWord m₂) L) :
    ∃ d₁ d₂ : V → M, Skein.IsPositiveEmbedding o d₁ ∧ Skein.IsPositiveEmbedding o d₂ ∧
      Disjoint (d₁ '' box m₁) (d₂ '' box m₂) ∧
      ∃ (k₁ : SeesBraidIn d₁ ([] : BraidWord m₁) L) (k₂ : SeesBraidIn d₂ ([] : BraidWord m₂) L),
        (∀ {P : Fin m₁ → ℝ → V} (hP : IsStrands P),
          (k₁.relinkLink hP).IsIsotopic (h₁.relinkLink hP)) ∧
        ∀ {P : Fin m₂ → ℝ → V} (hP : IsStrands P),
          (k₂.relinkLink hP).IsIsotopic (h₂.relinkLink hP) := by
  obtain ⟨f, z₀, hf, hf0, hfb, hz₀, hne⟩ := exists_wave h₁ h₂
  set Q : ℝ → V × V → M × M := fun ε v =>
    (e₁ (thinMap (fun _ => 0) (fun _ => 1 / 2) ε v.1), e₂ (thinMap f (fun _ => z₀) ε v.2))
  have hcont : Continuous (uncurry Q) := by
    have h₁' := h₁.contMDiff.continuous
    have h₂' := h₂.contMDiff.continuous
    have hT : ∀ {g : ℝ → ℝ} {z : ℝ}, Continuous g →
        Continuous fun q : ℝ × V => thinMap g (fun _ => z) q.1 q.2 := fun {g z} hg => by
      unfold thinMap
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      fin_cases j <;> simp <;> fun_prop
    exact (h₁'.comp ((hT continuous_const).comp (continuous_fst.prodMk continuous_snd.fst))).prodMk
      (h₂'.comp ((hT hf.continuous).comp (continuous_fst.prodMk continuous_snd.snd)))
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ box m₁ ×ˢ box m₂, (Q ε v).1 ≠ (Q ε v).2 := by
    refine ((isCompact_box m₁).prod (isCompact_box m₂)).eventually_forall_of_forall_eventually
      (P := fun ε v => (Q ε v).1 ≠ (Q ε v).2) fun v hv => ?_
    refine (hcont.fst.continuousAt).ne_iff_eventually_ne hcont.snd.continuousAt |>.1 ?_
    simpa [Q, thinMap] using hne _ hv.1.1 _ hv.2.1
  obtain ⟨ε, ⟨hε, hε2⟩, hε0⟩ :=
    (((hev.and (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨k₁, hk₁⟩ := h₁.exists_thin he₁ (f := fun _ => 0) (z₀ := 1 / 2) contDiff_const
    (fun _ => rfl) hε0 (fun _ _ => by simp; linarith) (by norm_num) (by linarith)
  obtain ⟨k₂, hk₂⟩ := h₂.exists_thin he₂ (z₀ := z₀) hf hf0 hε0
    (fun t ht => by linarith [hfb t ht]) (by linarith [hz₀.1]) (by linarith [hz₀.2])
  refine ⟨_, _, isPositiveEmbedding_comp_thinMap he₁ contDiff_const contDiff_const hε0.ne',
    isPositiveEmbedding_comp_thinMap he₂ hf contDiff_const hε0.ne', ?_, k₁, k₂, hk₁, hk₂⟩
  rw [disjoint_iff_forall_ne]
  rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
  exact hε (v₁, v₂) ⟨hv₁, hv₂⟩

end Canon.BraidWord
