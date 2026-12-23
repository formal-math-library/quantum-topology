import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement

/-!
# Isotopy extension for families of compatible charts

Finitely many smooth families of charts of space that overlap only by transitions not depending
on the time are carried from one end to the other, near given compact cores, by one ambient
isotopy of compact support.

## Main results

* `Canon.CraneYetter.exists_ambientIsotopy_of_chartFamilies`.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology Manifold

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} {f : ι → ℝ → E → E} {Ω K : ι → Set E}

/-- An ambient isotopy to a small displacement, fixed where the displacement vanishes. -/
private theorem exists_fixingIsotopy {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ ψ : AmbientIsotopy, (∀ x, ψ.toFun 1 x = x + X x) ∧
      ∀ τ x, X x = 0 → ψ.toFun τ x = x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, h₀, h₁, hfix⟩ := exists_isotopy_of_small hX hsmall
  exact ⟨⟨T, U, hT, hU, hUT, hTU, h₀⟩, h₁, hfix⟩

/-- Near the cores two charts that meet at one time move together at all times. -/
private theorem exists_coherent_nhds (hΩ : ∀ i, IsOpen (Ω i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (uncurry (f i)) (univ ×ˢ Ω i)) (hK : ∀ i, IsCompact (K i))
    (hKΩ : ∀ i, K i ⊆ Ω i) (u : ℝ) [Finite ι]
    (hd : ∀ i, ∀ p ∈ K i, Injective (fderiv ℝ (f i u) p))
    (htr : ∀ i j, ∀ p ∈ K i, ∀ q ∈ K j, f i u p = f j u q → (i = j → p ≠ q) →
      ∃ φ : E → E, Tendsto φ (𝓝 p) (𝓝 q) ∧ ∀ᶠ x in 𝓝 p, ∀ v, f i v x = f j v (φ x)) :
    ∃ W : ι → Set E, (∀ i, IsOpen (W i) ∧ K i ⊆ W i ∧ W i ⊆ Ω i ∧
        ∀ x ∈ W i, Injective (fderiv ℝ (f i u) x)) ∧
      ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, f i u x = f j u y → ∀ v, f i v x = f j v y := by
  have hs : ∀ i, ContDiffOn ℝ ∞ (f i u) (Ω i) := fun i =>
    (hf i).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
  have hat : ∀ i, ∀ p ∈ K i, ContDiffAt ℝ ∞ (f i u) p := fun i p hp =>
    (hs i).contDiffAt ((hΩ i).mem_nhds (hKΩ i hp))
  have hinj : ∀ i, ∀ p ∈ K i, ∃ V ∈ 𝓝 p, InjOn (f i u) V := fun i p hp => by
    let A : E ≃L[ℝ] E := ((fderiv ℝ (f i u) p).toLinearMap.linearEquivOfInjective (hd i p hp)
      rfl).toContinuousLinearEquiv
    have hA : HasFDerivAt (f i u) (A : E →L[ℝ] E) p :=
      ((hat i p hp).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    set e := (hat i p hp).toOpenPartialHomeomorph (f i u) hA (by simp)
    exact ⟨e.source,
      e.open_source.mem_nhds ((hat i p hp).mem_toOpenPartialHomeomorph_source hA (by simp)),
      e.injOn⟩
  have hpair : ∀ i j, ∃ U V, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧
      ∀ x ∈ U, ∀ y ∈ V, f i u x = f j u y → ∀ v, f i v x = f j v y := fun i j => by
    have hloc : ∀ z ∈ K i ×ˢ K j, ∀ᶠ w in 𝓝 z,
        f i u w.1 = f j u w.2 → ∀ v, f i v w.1 = f j v w.2 := by
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      have cp : ContinuousAt (fun w : E × E => f i u w.1) (p, q) :=
        (hat i p hp).continuousAt.comp continuousAt_fst
      have cq : ContinuousAt (fun w : E × E => f j u w.2) (p, q) :=
        (hat j q hq).continuousAt.comp continuousAt_snd
      by_cases he : f i u p = f j u q
      · obtain ⟨V, hV, hVinj⟩ := hinj j q hq
        by_cases hpq : i = j → p ≠ q
        · obtain ⟨φ, hφ, hφe⟩ := htr i j p hp q hq he hpq
          filter_upwards [continuousAt_fst.eventually hφe,
            continuousAt_fst.eventually (hφ.eventually_mem hV),
            continuousAt_snd.eventually_mem hV] with w h1 h2 h3 e v
          rw [h1 v]
          rw [h1 u] at e
          rw [hVinj h2 h3 e]
        · push Not at hpq
          obtain ⟨rfl, rfl⟩ := hpq
          filter_upwards [continuousAt_fst.eventually_mem hV,
            continuousAt_snd.eventually_mem hV] with w h2 h3 e v
          rw [hVinj h2 h3 e]
      · filter_upwards [(cp.prodMk cq).eventually (isOpen_ne_fun continuous_fst continuous_snd
          |>.mem_nhds he)] with w hw e using absurd e hw
    obtain ⟨S, hSo, hKS, hS⟩ := eventually_nhdsSet_iff_exists.1
      (eventually_nhdsSet_iff_forall.2 hloc)
    obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := generalized_tube_lemma (hK i) (hK j) hSo hKS
    exact ⟨U, V, hU, hV, hKU, hKV, fun x hx y hy => hS (x, y) (hUV ⟨hx, hy⟩)⟩
  choose U V hU hV hKU hKV hUV using hpair
  have hreg : ∀ i, ∃ R, IsOpen R ∧ K i ⊆ R ∧ R ⊆ Ω i ∧
      ∀ x ∈ R, Injective (fderiv ℝ (f i u) x) := fun i => by
    have hc := (hs i).continuousOn_fderiv_of_isOpen (hΩ i) (by simp)
    exact ⟨_, hc.isOpen_inter_preimage (hΩ i) ContinuousLinearMap.isOpen_injective,
      fun p hp => ⟨hKΩ i hp, hd i p hp⟩, inter_subset_left, fun x hx => hx.2⟩
  choose R hRo hKR hRΩ hRd using hreg
  refine ⟨fun i => R i ∩ ((⋂ j, U i j) ∩ ⋂ j, V j i), fun i => ⟨?_, ?_,
    inter_subset_left.trans (hRΩ i), fun x hx => hRd i x hx.1⟩,
    fun i j x hx y hy => hUV i j x (mem_iInter.1 hx.2.1 j) y (mem_iInter.1 hy.2.2 i)⟩
  · exact (hRo i).inter
      ((isOpen_iInter_of_finite (hU i)).inter (isOpen_iInter_of_finite fun j => hV j i))
  · exact fun p hp => ⟨hKR i hp, mem_iInter.2 fun j => hKU i j hp,
      mem_iInter.2 fun j => hKV j i hp⟩

/-- The displacement of the charts at one time onto their places at another, as one field of
compact support. -/
private theorem exists_chartField (hΩ : ∀ i, IsOpen (Ω i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (uncurry (f i)) (univ ×ˢ Ω i)) (hK : ∀ i, IsCompact (K i))
    (hKΩ : ∀ i, K i ⊆ Ω i) (u : ℝ) [Finite ι]
    (hd : ∀ i, ∀ p ∈ K i, Injective (fderiv ℝ (f i u) p))
    (htr : ∀ i j, ∀ p ∈ K i, ∀ q ∈ K j, f i u p = f j u q → (i = j → p ≠ q) →
      ∃ φ : E → E, Tendsto φ (𝓝 p) (𝓝 q) ∧ ∀ᶠ x in 𝓝 p, ∀ v, f i v x = f j v (φ x)) :
    ∃ (X : ℝ × E → E) (C : Set E), IsCompact C ∧ ContDiff ℝ ∞ X ∧ (∀ y, X (u, y) = 0) ∧
      (∀ v, ∀ y ∉ C, X (v, y) = 0) ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ∀ v, X (v, f i u x) = f i v x - f i u x := by
  classical
  obtain ⟨W, hW, hco⟩ := exists_coherent_nhds hΩ hf hK hKΩ u hd htr
  have hat : ∀ i, ∀ x ∈ W i, ContDiffAt ℝ ∞ (f i u) x := fun i x hx =>
    ((hf i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun p hp => ⟨mem_univ _, hp⟩).contDiffAt ((hΩ i).mem_nhds ((hW i).2.2.1 hx))
  set S : Set E := ⋃ i, f i u '' W i
  let G : ℝ → E → E := fun v y =>
    if h : y ∈ S then f (mem_iUnion.1 h).choose v (mem_iUnion.1 h).choose_spec.choose - y else 0
  have hG : ∀ i, ∀ x ∈ W i, ∀ v, G v (f i u x) = f i v x - f i u x := fun i x hx v => by
    have h : f i u x ∈ S := mem_iUnion.2 ⟨i, x, hx, rfl⟩
    simp only [G, dif_pos h]
    rw [hco _ i _ (mem_iUnion.1 h).choose_spec.choose_spec.1 x hx
      (mem_iUnion.1 h).choose_spec.choose_spec.2 v]
  have hloc : ∀ i, ∀ x ∈ W i, f i u '' W i ∈ 𝓝 (f i u x) ∧
      ∀ v, ContDiffAt ℝ ∞ (uncurry G) (v, f i u x) := fun i x hx => by
    have hgp := hat i x hx
    let A : E ≃L[ℝ] E := ((fderiv ℝ (f i u) x).toLinearMap.linearEquivOfInjective
      ((hW i).2.2.2 x hx) rfl).toContinuousLinearEquiv
    have hA : HasFDerivAt (f i u) (A : E →L[ℝ] E) x :=
      (hgp.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    set e := hgp.toOpenPartialHomeomorph (f i u) hA (by simp)
    have hsrc : x ∈ e.source := hgp.mem_toOpenPartialHomeomorph_source hA (by simp)
    have htgt : f i u x ∈ e.target := hgp.image_mem_toOpenPartialHomeomorph_target hA (by simp)
    have hleft : e.symm (f i u x) = x := e.left_inv hsrc
    have hinv : ContDiffAt ℝ ∞ e.symm (f i u x) :=
      e.contDiffAt_symm htgt (f₀' := A) (by rw [hleft]; exact hA) (by rw [hleft]; exact hgp)
    have hin : ∀ᶠ z in 𝓝 (f i u x), z ∈ e.target ∧ e.symm z ∈ W i :=
      Filter.Eventually.and (e.open_target.mem_nhds htgt)
        (hinv.continuousAt.eventually ((hW i).1.mem_nhds (by rw [hleft]; exact hx)))
    refine ⟨mem_of_superset hin fun z hz => ⟨e.symm z, hz.2, e.right_inv hz.1⟩, fun v => ?_⟩
    have hΦ : ContDiffAt ℝ ∞ (uncurry (f i)) (v, e.symm (f i u x)) := by
      rw [hleft]
      exact (hf i).contDiffAt ((isOpen_univ.prod (hΩ i)).mem_nhds ⟨mem_univ v, (hW i).2.2.1 hx⟩)
    refine ((hΦ.comp (v, f i u x)
      (contDiffAt_fst.prodMk (hinv.comp (v, f i u x) contDiffAt_snd))).sub
      contDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hin] with q hq
    have := hG i _ hq.2 q.1
    rw [show f i u (e.symm q.2) = q.2 from e.right_inv hq.1] at this
    simpa [Function.uncurry] using! this
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact mem_of_superset (hloc i x hx).1 (subset_iUnion (fun j => f j u '' W j) i)
  have hC₀ : IsCompact (⋃ i, f i u '' K i) := isCompact_iUnion fun i =>
    (hK i).image_of_continuousOn fun x hx =>
        (hat i x ((hW i).2.1 hx)).continuousAt.continuousWithinAt
  obtain ⟨C₁, hC₁, h01, h1S⟩ := exists_compact_between hC₀ hSo
    (iUnion_mono fun i => image_mono (hW i).2.1)
  obtain ⟨C₂, hC₂, h12, h2S⟩ := exists_compact_between hC₁ hSo h1S
  obtain ⟨χ, hχd, -, hχt, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    𝓘(ℝ, E) isOpen_interior hC₁.isClosed h12
  have hout : ∀ v, ∀ y ∉ C₂, χ y • G v y = 0 := fun v y hy => by
    have : χ y = 0 := by
      by_contra h0
      exact hy (interior_subset (hχt ▸ mem_support.2 h0 : y ∈ interior C₂))
    simp [this]
  refine ⟨fun q => χ q.2 • G q.1 q.2, C₂, hC₂, ?_, fun y => ?_, hout, fun i => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun ⟨v, y⟩ => ?_
    by_cases h : y ∈ S
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 h
      exact (hχd.contDiff.contDiffAt.comp (v, f i u x) contDiffAt_snd).smul ((hloc i x hx).2 v)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hC₂.isClosed.isOpen_compl.mem_nhds fun hy => h (h2S hy))] with q hq using hout q.1 q.2 hq
  · by_cases h : y ∈ S
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 h
      simp [hG i x hx]
    · simp [G, h]
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have hxW := (hW i).2.1 hx
    filter_upwards [(hW i).1.mem_nhds hxW, (hat i x hxW).continuousAt.eventually_mem
      (isOpen_interior.mem_nhds (h01 (mem_iUnion.2 ⟨i, x, hx, rfl⟩)))] with z hz hz1 v
    simp [hG i z hz, (hχ1 _).1 (interior_subset hz1)]

/-- The extension for families that are defined for all times. -/
private theorem exists_ambientIsotopy_aux [Finite ι] (hΩ : ∀ i, IsOpen (Ω i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (uncurry (f i)) (univ ×ˢ Ω i)) (hK : ∀ i, IsCompact (K i))
    (hKΩ : ∀ i, K i ⊆ Ω i) (hd : ∀ u i, ∀ p ∈ K i, Injective (fderiv ℝ (f i u) p))
    (htr : ∀ u i j, ∀ p ∈ K i, ∀ q ∈ K j, f i u p = f j u q → (i = j → p ≠ q) →
      ∃ φ : E → E, Tendsto φ (𝓝 p) (𝓝 q) ∧ ∀ᶠ x in 𝓝 p, ∀ v, f i v x = f j v (φ x)) :
    ∃ (ψ : AmbientIsotopy) (C : Set E), IsCompact C ∧ (∀ t, ∀ y ∉ C, ψ.toFun t y = y) ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ψ.toFun 1 (f i 0 x) = f i 1 x := by
  let P : ℝ → Prop := fun u => ∃ (ψ : AmbientIsotopy) (C : Set E), IsCompact C ∧
    (∀ t, ∀ y ∉ C, ψ.toFun t y = y) ∧ ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ψ.toFun 1 (f i 0 x) = f i u x
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun u => ?_
    obtain ⟨X, D, hD, hX, hX0, hout, hXf⟩ := exists_chartField hΩ hf hK hKΩ u (hd u) (htr u)
    have hfd : ∀ v y, fderiv ℝ (fun z => X (v, z)) y =
        (fderiv ℝ X (v, y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun v y =>
      ((hX.differentiable (by simp) (v, y)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right v y)).fderiv
    have hev : ∀ᶠ v in 𝓝 u, ∀ y ∈ D, ‖fderiv ℝ (fun z => X (v, z)) y‖₊ < 1 / 2 := by
      refine hD.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun p : ℝ × E => ‖fderiv ℝ (fun z => X (p.1, z)) p.2‖₊ := by
        simp_rw [hfd]
        exact ((hX.continuous_fderiv (by simp)).clm_comp continuous_const).nnnorm
      have hz : fderiv ℝ (fun z => X (u, z)) y = 0 := by simp [hX0]
      exact hc.continuousAt.eventually (gt_mem_nhds (by simp [hz]))
    filter_upwards [hev] with v hv
    have hsmall : ∀ y, ‖fderiv ℝ (fun z => X (v, z)) y‖₊ ≤ 1 / 2 := fun y => by
      by_cases hy : y ∈ D
      · exact (hv y hy).le
      · have he : (fun z => X (v, z)) =ᶠ[𝓝 y] fun _ => (0 : E) := by
          filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hy] with z hz using hout v z hz
        simp [he.fderiv_eq]
    obtain ⟨ψ, hψ, hfix⟩ :=
      exists_fixingIsotopy (hX.comp (contDiff_const.prodMk contDiff_id)) hsmall
    have hfix' : ∀ t, ∀ y ∉ D, ψ.toFun t y = y := fun t y hy => hfix t y (hout v y hy)
    have hinv : ∀ t, ∀ y ∉ D, ψ.invFun t y = y := fun t y hy => by
      conv_lhs => rw [← hfix' t y hy]
      exact ψ.left_inv t y
    have hψ' : ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ψ.toFun 1 (f i u x) = f i v x := fun i =>
      (hXf i).mono fun x hx => by rw [hψ]; simp [hx v]
    refine propext ⟨fun ⟨φ, C, hC, hCf, hφ⟩ => ⟨φ.trans ψ.symm, C ∪ D, hC.union hD,
      fun t y hy => ?_, fun i => ?_⟩, fun ⟨φ, C, hC, hCf, hφ⟩ => ⟨φ.trans ψ, C ∪ D, hC.union hD,
      fun t y hy => ?_, fun i => ?_⟩⟩
    · show ψ.invFun t (φ.toFun t y) = y
      rw [hCf t y fun h => hy (.inl h), hinv t y fun h => hy (.inr h)]
    · filter_upwards [hφ i, hψ' i] with x h1 h2
      show ψ.invFun 1 (φ.toFun 1 _) = _
      rw [h1, ← h2, ψ.left_inv]
    · show ψ.toFun t (φ.toFun t y) = y
      rw [hCf t y fun h => hy (.inl h), hfix' t y fun h => hy (.inr h)]
    · filter_upwards [hφ i, hψ' i] with x h1 h2
      show ψ.toFun 1 (φ.toFun 1 _) = _
      rw [h1, h2]
  exact (hP.apply_eq_of_preconnectedSpace 0 1).mp
    ⟨.refl, ∅, isCompact_empty, fun _ _ _ => rfl, fun _ => Eventually.of_forall fun _ => rfl⟩

/-- Families of charts that meet only by transitions independent of the time are carried from
the time `0` to the time `1`, near their cores, by an ambient isotopy of compact support. -/
theorem exists_ambientIsotopy_of_chartFamilies [Finite ι] (hΩ : ∀ i, IsOpen (Ω i))
    (hf : ∀ i, ContDiffOn ℝ ∞ (uncurry (f i)) (univ ×ˢ Ω i)) (hK : ∀ i, IsCompact (K i))
    (hKΩ : ∀ i, K i ⊆ Ω i)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ p ∈ K i, Injective (fderiv ℝ (f i u) p))
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ p ∈ K i, ∀ q ∈ K j, f i u p = f j u q →
      (i = j → p ≠ q) → ∃ φ : E → E, Tendsto φ (𝓝 p) (𝓝 q) ∧
        ∀ᶠ x in 𝓝 p, ∀ v ∈ Icc (0 : ℝ) 1, f i v x = f j v (φ x)) :
    ∃ (ψ : AmbientIsotopy) (C : Set E), IsCompact C ∧ (∀ t, ∀ y ∉ C, ψ.toFun t y = y) ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ψ.toFun 1 (f i 0 x) = f i 1 x := by
  have hmem : ∀ v, Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  obtain ⟨ψ, C, hC, hfix, hψ⟩ := exists_ambientIsotopy_aux
    (f := fun i v => f i (Real.smoothTransition v)) hΩ
    (fun i => (hf i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩)
    hK hKΩ (fun u => hd _ (hmem u)) fun u i j p hp q hq e hne => by
      obtain ⟨φ, hφ, he⟩ := htr _ (hmem u) i j p hp q hq e hne
      exact ⟨φ, hφ, he.mono fun x hx v => hx _ (hmem v)⟩
  refine ⟨ψ, C, hC, hfix, fun i => ?_⟩
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using hψ i

end Canon.CraneYetter

end
