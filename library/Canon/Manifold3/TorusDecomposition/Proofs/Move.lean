/-
A filled pinch is removed by a smooth isotopy of the tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Moved
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Setting
import Canon.Manifold3.TorusDecomposition.Proofs.SlideParallel
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# Removing a filled pinch by a smooth isotopy

A pinch with a filling between a set and a family of tori, the region of which meets the family
in the paired part alone, is removed by a smooth move of the torus that carries the paired part:
the torus slides to a smooth copy on the side away from the region, and from there, along the
image of the collar under the topological push made regular near the torus, to a smooth torus
that meets the set outside the region only.

Route: topological push across the region, straightening of handles relative to the fixed set,
and slides along smooth products; no uniqueness of collars is used.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isMovedTo_of_filling_torus`: one torus and a closed rest.
* `NormalSurfaces.TorusUniqueness.exists_isMovedTo_of_filling`: the tori of a decomposition.
-/

noncomputable section

open Set Function Topology Filter Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

/-- A filled region that meets the second set in the paired part alone lies, near that set, on
the positive side of its band. -/
private theorem exists_band_side {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X}
    {C : Canon.Crossing S T O} {P : C.Pinch} {h : ↥(S ∩ O) × ℝ → X} (hh : P.IsFilling h)
    (hY : Canon.HasPlaneCharts ↥(S ∩ O)) (hOo : IsOpen O) (hO : Canon.HasSpaceChartsOn O)
    (hmeet : ∀ q ∈ P.region, h q ∈ T → q.2 = P.depth q.1) {A : Set ↥(T ∩ O)} (hA : IsCompact A) :
    ∃ ε > 0, ∀ a ∈ A, ∀ t : Ioo (-1 : ℝ) 1, -ε < (t : ℝ) → (t : ℝ) < 0 →
      C.right (a, t) ∉ h '' P.region := by
  have hflip : Continuous fun p : Ioo (-1 : ℝ) 1 × ↥(T ∩ O) => C.right (p.2, p.1) :=
    C.isOpenEmbedding_right.continuous.comp continuous_swap
  have loc : ∀ a : ↥(T ∩ O), ∀ᶠ p : Ioo (-1 : ℝ) 1 × ↥(T ∩ O) in 𝓝 (⟨0, by simp⟩, a),
      (p.1 : ℝ) < 0 → C.right (p.2, p.1) ∉ h '' P.region := by
    intro a
    by_cases ha : (a : X) ∈ h '' P.region
    swap
    · filter_upwards [(hh.isClosed_image.isOpen_compl.preimage hflip).mem_nhds
        (show C.right (a, ⟨0, by simp⟩) ∉ h '' P.region by rwa [C.right_zero])] with p hp _
      exact hp
    obtain ⟨⟨y, z⟩, hq, hqa⟩ := ha
    obtain rfl : z = P.depth y := hmeet _ hq (hqa ▸ a.2.1)
    have hy : y ∈ P.part := P.mem_part_of_mem_region hq
    rw [hh.apply_depth y hy] at hqa
    obtain ⟨U, hUo, hUd, hUi, hUO, hUg, hUiff⟩ := hh.exists_sides hY hOo hO
    have hw := P.width_pos
    have hw' := P.width_le
    have hd : Continuous fun w : ↥(S ∩ O) × ℝ => P.depth w.1 :=
      P.continuous_depth.comp continuous_fst
    let V : Set (↥(S ∩ O) × ℝ) := {w | |P.depth w.1 - w.2| < P.width / 64 ∧
      (P.depth w.1 / 2 < w.2 ∨ |P.depth w.1| < P.width / 64 ∧ |w.2| < P.width / 64)}
    have hVo : IsOpen V := (isOpen_lt (hd.sub continuous_snd).abs continuous_const).inter
      ((isOpen_lt (hd.div_const 2) continuous_snd).union
        ((isOpen_lt hd.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)))
    have hyV : (y, P.depth y) ∈ V := by
      refine ⟨by simp; linarith, ?_⟩
      rcases (show 0 ≤ P.depth y from hq.1).eq_or_lt with h0 | h0
      · exact .inr ⟨by simp [← h0]; linarith, by simp [← h0]; linarith⟩
      · exact .inl (by simp; linarith)
    have hcoord : ∀ w ∈ V, ∃ a', P.model w =
        C.right (a', Canon.halfClamp (P.depth w.1 - w.2)) := by
      rintro w ⟨hw1, hw2⟩
      by_cases hz : P.depth w.1 / 2 < w.2
      · exact ⟨_, if_neg (not_le.2 hz)⟩
      · obtain ⟨hw3, hw4⟩ := hw2.resolve_left hz
        obtain ⟨p, -, -, e⟩ := P.model_of_abs_depth_le (q := w) (by linarith)
          (.inl (by linarith)) (.inl (by linarith))
        exact ⟨_, e.trans (C.right_crossRight (p, _) _).symm⟩
    have himg : P.model '' (U ∩ V) ∈ 𝓝 (a : X) := by
      refine (Canon.isOpen_image_of_spaceCharts
        (fun q _ => Canon.hasSpaceChartsOn_prod_real hY q (mem_univ q)) hO (hUo.inter hVo)
        (P.continuousOn_model.mono (inter_subset_left.trans hUd)) (hUi.mono inter_subset_left)
        fun w hw => hUO hw.1).mem_nhds ⟨(y, P.depth y), ⟨(hUg y hy).2, hyV⟩, ?_⟩
      rw [P.model_depth hy, hqa]
    filter_upwards [hflip.continuousAt.preimage_mem_nhds
      (show P.model '' (U ∩ V) ∈ 𝓝 (C.right (a, ⟨0, by simp⟩)) by rwa [C.right_zero])]
      with p hp hneg hin
    obtain ⟨w, ⟨hwU, hwV⟩, he⟩ := hp
    obtain ⟨a', ha'⟩ := hcoord w hwV
    have hwr : w ∈ P.region := (hUiff w hwU).1 (he.symm ▸ hin)
    have e := congrArg Subtype.val
      (Prod.ext_iff.1 (C.isOpenEmbedding_right.injective (ha'.symm.trans he))).2
    rw [Canon.halfClamp_of_abs_le (by linarith [hwV.1])] at e
    linarith [hwr.2]
  obtain ⟨ε, hε, hεA⟩ := Metric.eventually_nhds_iff.1 (hA.eventually_forall_of_forall_eventually
    (P := fun (t : Ioo (-1 : ℝ) 1) (a : ↥(T ∩ O)) =>
      (t : ℝ) < 0 → C.right (a, t) ∉ h '' P.region) fun a _ => loc a)
  refine ⟨ε, hε, fun a ha t ht ht0 => hεA ?_ a ha ht0⟩
  rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_neg ht0]
  linarith

/-- The torus is adherent to each side band that reaches height zero. -/
private theorem subset_closure_band {M : Type*} [TopologicalSpace M] {S T A O : Set M}
    (C : Canon.Crossing S T O) (hAT : A ⊆ T) (hAO : A ⊆ O) {J : Set ℝ}
    (hJ0 : (0 : ℝ) ∈ closure (J ∩ Ioo (-1) 1)) :
    A ⊆ closure (C.right '' {q | (q.1 : M) ∈ A ∧ (q.2 : ℝ) ∈ J}) := by
  intro x hx
  let a : (Subtype.val ⁻¹' A : Set ↥(T ∩ O)) := ⟨⟨x, hAT hx, hAO hx⟩, hx⟩
  have hcl : (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) ∈ closure (Subtype.val ⁻¹' J) := by
    rwa [closure_subtype, Subtype.image_preimage_coe, inter_comm]
  have hsub : (fun t => C.right (a.1, t)) '' (Subtype.val ⁻¹' J) ⊆
      C.right '' {q | (q.1 : M) ∈ A ∧ (q.2 : ℝ) ∈ J} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(a.1, t), ⟨a.2, ht⟩, rfl⟩
  have := closure_mono hsub (image_closure_subset_closure_image
    (C.isOpenEmbedding_right.continuous.comp (Continuous.prodMk_right a.1)) ⟨_, hcl, rfl⟩)
  simpa only [Function.comp_apply, C.right_zero] using this

/-- **A collar of the torus beside a filled region**, with positive side off the region. -/
private theorem exists_collar_avoiding {M : Type*} [TopologicalSpace M] {S T A R O W : Set M}
    (C : Canon.Crossing S T O) (hR : IsClosed R) (hAR : Disjoint A R) (hT : A ∪ R = T)
    (hAO : A ⊆ O) {ε : ℝ} (hε : 0 < ε)
    (hside : ∀ a ∈ (Subtype.val ⁻¹' A : Set ↥(T ∩ O)), ∀ t : Ioo (-1 : ℝ) 1,
      -ε < (t : ℝ) → (t : ℝ) < 0 → C.right (a, t) ∉ W)
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    {ι : N → M} (hιo : IsOpenEmbedding ι) {f : Y → N} (hf : IsEmbedding f)
    (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w))
    (hfA : ι '' range f = A) :
    ∃ c : Y × ℝ → N, IsOpenEmbedding c ∧ ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c ∧
      (∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c p) ∧ (∀ y, c (y, 0) = f y) ∧
      (∀ p, ι (c p) ∈ Rᶜ) ∧ Disjoint (ι '' range fun y => c (y, 1 / 2)) W ∧
      Disjoint (ι '' range fun y => c (y, 1 / 2)) A := by
  let A₀ : Set ↥(T ∩ O) := Subtype.val ⁻¹' A
  have hA₀o : IsOpen A₀ := by
    have : A₀ = (Subtype.val ⁻¹' R)ᶜ := ext fun a =>
      ⟨fun ha hb => disjoint_left.1 hAR ha hb, fun ha => (hT.symm.subset a.2.1).resolve_right ha⟩
    exact this ▸ (hR.preimage continuous_subtype_val).isOpen_compl
  have hfA' : ι ⁻¹' A = range f := by rw [← hfA, hιo.injective.preimage_image]
  let band : Set ℝ → Set M := fun J => C.right '' {q | q.1 ∈ A₀ ∧ (q.2 : ℝ) ∈ J}
  have hband : ∀ J, IsOpen J → IsOpen (band J) := fun J hJ =>
    C.isOpenEmbedding_right.isOpenMap _ ((hA₀o.preimage continuous_fst).inter
      (hJ.preimage (continuous_subtype_val.comp continuous_snd)))
  have hbandR : ∀ J, Disjoint (band J) R := fun J => disjoint_left.2 <| by
    rintro _ ⟨q, ⟨hq, -⟩, rfl⟩ hqR
    have hmem : C.right q ∈ T ∩ O := ⟨hT.subset (.inr hqR), C.range_right (mem_range_self q)⟩
    have e : q = (⟨_, hmem⟩, ⟨0, by simp⟩) :=
      C.isOpenEmbedding_right.injective (C.right_zero ⟨_, hmem⟩).symm
    rw [e] at hq
    exact disjoint_left.1 hAR (show C.right q ∈ A from hq) hqR
  have hAband : ∀ J, (0 : ℝ) ∈ J → A ⊆ band J := fun J hJ x hx =>
    ⟨(⟨x, hT.subset (.inl hx), hAO hx⟩, ⟨0, by simp⟩), ⟨hx, hJ⟩, C.right_zero _⟩
  have hbandA : band {0} ⊆ A := by
    rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
    obtain rfl : t = ⟨0, by simp⟩ := Subtype.ext ht
    rw [C.right_zero]
    exact ha
  have hbinj : ∀ {J J'}, Disjoint J J' → Disjoint (band J) (band J') := fun {J J'} hJJ =>
    disjoint_left.2 <| by
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨q', ⟨-, hq'⟩, e⟩
      obtain rfl := C.isOpenEmbedding_right.injective e
      exact disjoint_left.1 hJJ hq hq'
  have hιcl : ∀ B : Set M, ι ⁻¹' closure B = closure (ι ⁻¹' B) := fun B =>
    hιo.isOpenMap.preimage_closure_eq_closure_preimage hιo.continuous B
  -- a smooth collar whose positive side is away from the region
  have hlim : ∀ J : Set ℝ, (0 : ℝ) ∈ closure (J ∩ Ioo (-1) 1) →
      range f ⊆ closure (ι ⁻¹' band J) := fun J hJ0 => by
    rw [← hfA', ← hιcl]
    exact preimage_mono (subset_closure_band C (subset_union_left.trans hT.subset) hAO hJ0)
  have hsplit : band (Ioo (-ε) ε) \ (band (Ioo (-ε) 0) ∪ A) = band (Ioo 0 ε) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, ⟨hq, hq'⟩, rfl⟩, hno⟩
      rcases lt_trichotomy (q.2 : ℝ) 0 with h0 | h0 | h0
      · exact absurd (.inl ⟨q, ⟨hq, hq'.1, h0⟩, rfl⟩) hno
      · exact absurd (.inr (hbandA ⟨q, ⟨hq, h0⟩, rfl⟩)) hno
      · exact ⟨q, ⟨hq, h0, hq'.2⟩, rfl⟩
    · refine fun x hx => ⟨image_mono (fun q hq => show q.1 ∈ A₀ ∧ _ from
        ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩) hx, ?_⟩
      rintro (h1 | h1)
      · exact disjoint_left.1 (hbinj (disjoint_left.2 fun t h1 h2 => h1.1.not_gt h2.2)) hx h1
      · exact disjoint_left.1 (hbinj (disjoint_singleton_right.2 fun h : (0 : ℝ) ∈ Ioo 0 ε =>
          lt_irrefl _ h.1)) hx (hAband {0} rfl h1)
  have hsplit' : ι ⁻¹' band (Ioo (-ε) ε) \ (ι ⁻¹' band (Ioo (-ε) 0) ∪ range f) =
      ι ⁻¹' band (Ioo 0 ε) := by rw [← hfA', ← preimage_union, ← preimage_sdiff, hsplit]
  obtain ⟨c, hc, hcs, hcd, hc0, hcband, hcP⟩ := TorusIsotopy.exists_smoothCollar
    (O := ι ⁻¹' band (Ioo (-ε) ε)) (P := ι ⁻¹' band (Ioo (-ε) 0)) hf hfs hfd
    ((hband _ isOpen_Ioo).preimage hιo.continuous)
    (hfA' ▸ preimage_mono (hAband _ ⟨by linarith, hε⟩))
    ((hband _ isOpen_Ioo).preimage hιo.continuous)
    (hsplit' ▸ (hband _ isOpen_Ioo).preimage hιo.continuous)
    (hfA' ▸ Disjoint.preimage _ ((hbinj (J' := {0})
      (disjoint_singleton_right.2 fun h : (0 : ℝ) ∈ Ioo (-ε) 0 => lt_irrefl _ h.2)).mono_right
        (hAband {0} rfl)))
    (hlim _ (by
      rw [Ioo_inter_Ioo, max_comm, min_eq_left zero_le_one, closure_Ioo (by
        rcases max_choice (-1 : ℝ) (-ε) with e | e <;> rw [e] <;> linarith)]
      exact ⟨by rcases max_choice (-1 : ℝ) (-ε) with e | e <;> rw [e] <;> linarith, le_rfl⟩))
    (hsplit' ▸ hlim _ (by
      rw [Ioo_inter_Ioo, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0),
        closure_Ioo (lt_min hε one_pos).ne]
      exact ⟨le_rfl, (lt_min hε one_pos).le⟩))
  have hAeband : ι '' range (fun y => c (y, 1 / 2)) ⊆ band (Ioo (-ε) 0) := by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact (hcP _).2 one_half_pos
  refine ⟨c, hc, hcs, hcd, hc0, fun p => disjoint_left.1 (hbandR _) (hcband (mem_range_self p)),
    disjoint_left.2 fun x hx => ?_, ?_⟩
  · obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hAeband hx
    exact hside q.1 hq q.2 hq'.1 hq'.2
  · exact ((hbinj (disjoint_singleton_right.2 fun h : (0 : ℝ) ∈ Ioo (-ε) 0 => lt_irrefl _ h.2)
      ).mono hAeband (hAband {0} rfl))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A push supported in the interior, made regular along a surface: it keeps what the push keeps
and meets the fixed set only in the points that stay. -/
private theorem exists_regular_push {S T A R Ae Z K : Set M} {N : Type*} [TopologicalSpace N]
    [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {ι : N → M} (hιo : IsOpenEmbedding ι) {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : Y → N} (hf : Continuous f) (hfA : ι '' range f = A) (hS : IsCompact S)
    (hR : IsClosed R) (hAe : IsClosed Ae) (hAR : Disjoint A R) (hAeA : Disjoint Ae A)
    (hAT : A ⊆ T) (hK : IsCompact K) (hKi : K ⊆ range ι) (hKsub : Disjoint K (Ae ∪ R ∪ Z))
    (hZc : IsCompact Z) (hZi : Z ⊆ range ι) {ψ : M ≃ₜ M} (hψK : ∀ x ∉ K, ψ x = x)
    (hψmeet : S ∩ ψ '' T = Z) :
    ∃ (g : N ≃ₜ N) (L : Set N), ι ⁻¹' Z ⊆ interior L ∧ (∀ n ∈ L, g n = n) ∧
      (∀ n, ι n ∈ R ∪ Ae → g n = n) ∧
      (∀ w, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f w)) ∧
      ∀ w, ι (g (f w)) ∈ S → ι (g (f w)) ∈ Z := by
  classical
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hfA' : ι ⁻¹' A = range f := by rw [← hfA, hιo.injective.preimage_image]
  have hψι : ∀ x, x ∈ range ι ↔ ψ x ∈ range ι := fun x => by
    by_cases hx : x ∈ K
    · exact iff_of_true (hKi hx) <| hKi <| by_contra fun h1 => h1 <| by
        rwa [← ψ.injective (hψK _ h1)] at hx
    · rw [hψK x hx]
  let e : N ≃ₜ range ι := hιo.toIsEmbedding.toHomeomorph
  let fN : N ≃ₜ N := e.trans ((ψ.subtype hψι).trans e.symm)
  have hfN : ∀ n, ι (fN n) = ψ (ι n) := fun n =>
    congrArg Subtype.val (e.apply_symm_apply (ψ.subtype hψι (e n)))
  have hfK : ∀ n, ι n ∉ K → fN n = n := fun n hn => hιo.injective (by rw [hfN, hψK _ hn])
  have hZK : ∀ n, ι n ∈ Z → ι n ∉ K := fun n hn hK => disjoint_left.1 hKsub hK (.inr hn)
  -- made regular near the torus, fixed near the remaining points
  obtain ⟨L, hL, hZL, hLK⟩ := exists_compact_between
    (hιo.isInducing.isCompact_preimage' hZc hZi)
    (hK.isClosed.isOpen_compl.preimage hιo.continuous) hZK
  have hLreg : L ⊆ Canon.Smoothing.regularSet fN := fun n hn =>
    IsLocalDiffeomorphAt.congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph n) (by
        filter_upwards [(hK.isClosed.isOpen_compl.preimage hιo.continuous).mem_nhds (hLK hn)]
          with m hm using hfK m hm)
  let U : Set N := ((fN ⁻¹' (ι ⁻¹' S))ᶜ ∪ interior L) ∩ ι ⁻¹' (R ∪ Ae)ᶜ
  have hU : IsOpen U := ((((hS.isClosed.preimage hιo.continuous).preimage
    fN.continuous).isOpen_compl).union isOpen_interior).inter
      ((hR.union hAe).isOpen_compl.preimage hιo.continuous)
  have hAU : range f ⊆ U := by
    rintro n hn
    have hnA : ι n ∈ A := by rwa [← hfA'] at hn
    refine ⟨?_, ?_⟩
    · by_cases hS' : ι (fN n) ∈ S
      · rw [hfN] at hS'
        have hz : ψ (ι n) ∈ Z := hψmeet.subset ⟨hS', _, hAT hnA, rfl⟩
        have hzK : ψ (ι n) ∉ K := fun h => disjoint_left.1 hKsub h (.inr hz)
        have e : ψ (ψ (ι n)) = ψ (ι n) := hψK _ hzK
        rw [ψ.injective e] at hz
        exact .inr (hZL hz)
      · exact .inl hS'
    · rintro (h1 | h1)
      · exact disjoint_left.1 hAR hnA h1
      · exact disjoint_left.1 hAeA h1 hnA
  obtain ⟨φ, ⟨Fφ, -, -, hFφ1, hFφK⟩, -, hreg⟩ :=
    Canon.Smoothing.exists_isIsotopicToIdRel_regular fN (isCompact_range hf)
      hL.isClosed hLreg hU hAU
  have hφfix : ∀ n ∈ Uᶜ ∪ L, φ n = n := fun n hn =>
    congrArg Prod.snd ((hFφ1 n).symm.trans (hFφK 1 n hn))
  let g : N ≃ₜ N := φ.trans fN
  have hgfix : ∀ n, ι n ∈ R ∪ Ae → g n = n := fun n hn => by
    show fN (φ n) = n
    rw [hφfix n (.inl fun hnU => hnU.2 hn), hfK n fun hnK => disjoint_left.1 hKsub hnK ?_]
    rcases hn with h1 | h1
    exacts [.inl (.inr h1), .inl (.inl h1)]
  have hgL : ∀ n ∈ L, g n = n := fun n hn => by
    show fN (φ n) = n
    rw [hφfix n (.inr hn), hfK n (hLK hn)]
  have hgd : ∀ w, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f w) := fun w =>
    hreg (.inl (mem_range_self w))
  refine ⟨g, L, hZL, hgL, hgfix, hgd, fun w hxS => ?_⟩
  have hfix : φ (φ (f w)) = φ (f w) := hφfix _ (by
    by_cases hL' : φ (f w) ∈ interior L
    · exact .inr (interior_subset hL')
    · exact .inl fun hU' => hU'.1.elim (fun h1 => h1 hxS) hL')
  have hx : ι (fN (φ (f w))) ∈ S := hxS
  rw [φ.injective hfix, hfN] at hx
  show ι (fN (φ (f w))) ∈ Z
  rw [φ.injective hfix, hfN]
  exact hψmeet.subset ⟨hx, _, hAT (hfA.subset ⟨_, ⟨w, rfl⟩, rfl⟩), rfl⟩

/-- A torus slides to a level of its collar and from there to its image under a map that keeps
that level and the rest of its family and is regular along the torus. -/
private theorem isMovedTo_of_regular {A R : Set M} (hR : IsClosed R) {N : Type*}
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [Nonempty Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    {ι : N → M} (hι : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ ι) (hιo : IsOpenEmbedding ι)
    (hιr : range ι = (𝓡∂ 3).interior M) {f : Y → N} (hf : IsEmbedding f)
    (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w))
    (hfA : ι '' range f = A) {c : Y × ℝ → N} (hc : IsOpenEmbedding c)
    (hcs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c)
    (hcd : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c p)
    (hc0 : ∀ y, c (y, 0) = f y) (hιband : ∀ p, ι (c p) ∈ Rᶜ) (g : N ≃ₜ N)
    (hgfix : ∀ n, ι n ∈ R ∪ ι '' range (fun y => c (y, 1 / 2)) → g n = n)
    (hgd : ∀ w, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f w)) :
    IsMovedTo Rᶜ A (ι '' range (g ∘ f)) := by
  let half : Y → N := fun y => c (y, 1 / 2)
  let Ae : Set M := ι '' range half
  have hcdb : ∀ p, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c p) := fun p =>
    ((hcd p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hfirst : IsMovedTo Rᶜ A Ae := by
    have h1 := isMovedTo_of_levels hι hιo hιr hc hcd hιband 0 (1 / 2)
    rwa [show (fun y => c (y, (0 : ℝ))) = f from funext hc0, hfA] at h1
  let Φ : Y × I → N := fun p => g (c (p.1, (1 - (p.2 : ℝ)) / 2))
  have hΦ : IsEmbedding Φ := g.isEmbedding.comp (hc.isEmbedding.comp
    (Continuous.isClosedEmbedding (f := fun p : Y × I => (p.1, (1 - (p.2 : ℝ)) / 2)) (by fun_prop)
      fun p q e => Prod.ext (Prod.ext_iff.1 e).1
        (Subtype.ext (by linarith [(Prod.ext_iff.1 e).2]))).isEmbedding)
  have hhalf : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) half w) := fun w => by
    have hincl : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun y : Y => (y, (1 / 2 : ℝ))) w :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have e := mfderiv_comp w ((hcd _).contMDiffAt.mdifferentiableAt (by simp)) hincl
    intro u v huv
    have e' := DFunLike.congr_fun e
    have := (hcdb _).injective ((e' u).symm.trans (huv.trans (e' v)))
    rw [mfderiv_prod_left] at this
    exact (Prod.ext_iff.1 this).1
  have himm : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) (g ∘ f) w) := fun w => by
    rw [mfderiv_comp w ((hgd w).contMDiffAt.mdifferentiableAt (by simp))
      ((hfs w).mdifferentiableAt (by simp))]
    exact ((hgd w).mfderivToContinuousLinearEquiv (by simp)).injective.comp (hfd w)
  obtain ⟨θ, hθ, hθd, hθU, hθ0, hθ1⟩ := TorusIsotopy.exists_smoothProduct_of_parallel hΦ
    (f₀ := half) (hc.isEmbedding.comp (isEmbedding_prodMkLeft _))
    (hcs.comp (contMDiff_id.prodMk contMDiff_const)) hhalf
    (congrArg range (funext fun y => by
      show c (y, 1 / 2) = g (c (y, (1 - ((0 : I) : ℝ)) / 2))
      rw [Set.Icc.coe_zero, sub_zero, hgfix _ (.inr ⟨_, mem_range_self y, rfl⟩)]))
    (f₁ := g ∘ f) (g.isEmbedding.comp hf)
    (fun w => (hgd w).contMDiffAt.comp w (hfs w)) himm
    (congrArg range (funext fun y => by
      show g (f y) = g (c (y, (1 - ((1 : I) : ℝ)) / 2))
      rw [Set.Icc.coe_one, sub_self, zero_div, hc0]))
    (hR.isOpen_compl.preimage hιo.continuous) (range_subset_iff.2 fun p => fun hpR => by
      have e : g (Φ p) = Φ p := hgfix _ (.inl hpR)
      exact hιband _ ((g.injective e : Φ p = _) ▸ hpR))
  have hsecond := isMovedTo_of_levels hι hιo hιr hθ hθd (fun p => hθU (mem_range_self p)) 0 1
  rw [hθ0, hθ1] at hsecond
  exact hfirst.trans hsecond

/-- **MOVE, one torus**: a filled pinch whose paired part lies on a torus is removed by a smooth
move of the torus that leaves the rest of its family alone and changes nothing near the common
points that stay. -/
theorem exists_isMovedTo_of_filling_torus {S T A R O : Set M} (hS : IsCompact S)
    (hA : IsIncompressibleTorus (𝓡∂ 3) A) (hR : IsClosed R) (hAR : Disjoint A R)
    (hT : A ∪ R = T) (hSO : S ⊆ O) (hAO : A ⊆ O) (hOo : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 3).interior M) (hO : Canon.HasSpaceChartsOn O)
    (hY : Canon.HasPlaneCharts ↥(S ∩ O)) {C : Canon.Crossing S T O} (P : C.Pinch)
    {h : ↥(S ∩ O) × ℝ → M} (hh : P.IsFilling h) (hpair : ∀ y ∈ P.part, (P.pair y : M) ∈ A)
    (hmeet : ∀ q ∈ P.region, h q ∈ T → q.2 = P.depth q.1) :
    ∃ A', IsMovedTo Rᶜ A A' ∧ S ∩ (A' ∪ R) = (S ∩ T) \ h '' P.region ∧
      ∀ x ∈ S ∩ (A' ∪ R), ∀ᶠ y in 𝓝 x, (y ∈ A' ∪ R ↔ y ∈ T) := by
  classical
  set W := h '' P.region
  have hWR : Disjoint W R := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨y, z⟩, hq, rfl⟩ hR'
    obtain rfl : z = P.depth y := hmeet _ hq (hT.subset (.inr hR'))
    rw [hh.apply_depth y (P.mem_part_of_mem_region hq)] at hR'
    exact disjoint_left.1 hAR (hpair y (P.mem_part_of_mem_region hq)) hR'
  -- the band of the torus
  have hAc : IsCompact A := TorusFamily.isCompact hA
  let A₀ : Set ↥(T ∩ O) := Subtype.val ⁻¹' A
  have hA₀ : IsCompact A₀ := by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_right.2
      (subset_inter (subset_union_left.trans hT.subset) hAO)]
  obtain ⟨ε, hε, hside⟩ := exists_band_side hh hY hOo hO hmeet hA₀
  -- the interior as a manifold without boundary, and the torus in it
  obtain ⟨N, _, _, _, _, ι, hι, hιo, hιr⟩ := Canon.exists_interiorManifold (𝓡∂ 3) M
  obtain ⟨Y, _, _, _, _, _, _, κ, hκ, hκo, hκs⟩ := exists_planeTorus
  obtain ⟨f, hf, hfs, hfd, hfA⟩ := exists_lift_torus hι hιo hιr hκ hκo hκs hA (hAO.trans hOi)
  have hfA' : ι ⁻¹' A = range f := by rw [← hfA, hιo.injective.preimage_image]
  obtain ⟨c, hc, hcs, hcd, hc0, hιband, hAeW, hAeA⟩ :=
    exists_collar_avoiding C hR hAR hT hAO hε hside hιo hf hfs hfd hfA
  let half : Y → N := fun y => c (y, 1 / 2)
  let Ae : Set M := ι '' range half
  have hAe : IsClosed Ae :=
    ((isCompact_range (hc.continuous.comp (Continuous.prodMk_left _))).image
      hιo.continuous).isClosed
  -- the remaining common points
  set Z := (S ∩ T) \ W
  have hcap : S ∩ T ∩ O = S ∩ T := inter_eq_left.2 fun x hx => hSO hx.1
  have hTc : IsClosed T := hT.subst (motive := IsClosed) (hAc.isClosed.union hR)
  have hZc : IsCompact Z := by
    obtain ⟨-, ψ₀, -, -, -, h₀, -⟩ := hh.exists_push hY hOo hO isOpen_univ (subset_univ _)
    rw [hcap, inter_eq_left.2 fun x hx => hSO hx.1] at h₀
    show IsCompact ((S ∩ T) \ h '' P.region)
    rw [← h₀]
    exact hS.inter_right (ψ₀.isClosedMap _ hTc)
  -- the topological push, read in the interior
  obtain ⟨K, ψ, hK, hKsub, ⟨Fl, -, -, hFl1, hFlK⟩, hψmeet, -⟩ :=
    hh.exists_push hY hOo hO (N := (Ae ∪ R ∪ Z)ᶜ) ((hAe.union hR).union hZc.isClosed).isOpen_compl
      fun x hx => by
        rintro ((h1 | h1) | h1)
        exacts [disjoint_left.1 hAeW h1 hx, disjoint_left.1 hWR hx h1, h1.2 hx]
  rw [hcap, inter_eq_left.2 fun x hx => hSO hx.1] at hψmeet
  have hψK : ∀ x ∉ K, ψ x = x := fun x hx =>
    congrArg Prod.snd ((hFl1 x).symm.trans (hFlK 1 x hx))
  have hKi : K ⊆ range ι := hιr ▸ (fun x hx => hOi (hKsub hx).2)
  have hZi : Z ⊆ range ι := hιr ▸ fun x hx => hOi (hSO hx.1.1)
  obtain ⟨g, L, hZL, hgL, hgfix, hgd, hgS⟩ := exists_regular_push hιo hf.continuous hfA hS hR hAe
    hAR hAeA (subset_union_left.trans hT.subset) hK hKi
    (disjoint_left.2 fun x hx => (hKsub hx).1) hZc hZi hψK hψmeet
  refine ⟨ι '' range (g ∘ f),
    isMovedTo_of_regular hR hι hιo hιr hf hfs hfd hfA hc hcs hcd hc0 hιband g hgfix hgd, ?_⟩
  have hmeet' : S ∩ (ι '' range (g ∘ f) ∪ R) = Z := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hxS, ⟨_, ⟨w, rfl⟩, rfl⟩ | hxR⟩
      · exact hgS w hxS
      · exact ⟨⟨hxS, hT.subset (.inr hxR)⟩, fun hW => disjoint_left.1 hWR hW hxR⟩
    · intro x hx
      refine ⟨hx.1.1, ?_⟩
      rcases hT.symm.subset hx.1.2 with hxA | hxR
      · obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hfA.symm.subset hxA
        exact .inl ⟨_, ⟨w, rfl⟩, congrArg ι (hgL _ (interior_subset (hZL hx)))⟩
      · exact .inr hxR
  refine ⟨hmeet', fun x hx => ?_⟩
  rw [hmeet'] at hx
  obtain ⟨n, rfl⟩ := hZi hx
  filter_upwards [(hιo.isOpenMap _ isOpen_interior).mem_nhds
    (mem_image_of_mem ι (hZL hx : n ∈ interior L))]
  rintro _ ⟨m, hm, rfl⟩
  rw [← hT, mem_union, mem_union]
  refine or_congr_left ?_
  rw [← hfA, hιo.injective.mem_set_image, hιo.injective.mem_set_image]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, g.injective (hw.trans (hgL m (interior_subset hm)).symm)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, hgL _ (interior_subset hm)⟩

/-- **MOVE**: a filled pinch with connected paired part that meets the tori of a decomposition in
that part alone is removed by moving the tori smoothly, changing nothing near the common points
that stay. -/
theorem exists_isMovedTo_of_filling {S : Set M} {𝒮 : Set (Set M)}
    (hfam : IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hpos : IsTransverse S (⋃₀ 𝒮))
    {C : Canon.Crossing S (⋃₀ 𝒮) (Canon.manifoldInterior 3 M)} (P : C.Pinch)
    {f : ↥(S ∩ Canon.manifoldInterior 3 M) × ℝ → M} (hf : P.IsFilling f)
    (hconn : IsPreconnected ((fun y => (P.pair y : M)) '' P.part))
    (hmeet : ∀ q ∈ P.region, f q ∈ ⋃₀ 𝒮 → q.2 = P.depth q.1) :
    ∃ B', IsMovedTo univ (⋃₀ 𝒮) B' ∧ S ∩ B' = (S ∩ ⋃₀ 𝒮) \ f '' P.region ∧
      ∀ x ∈ S ∩ B', ∀ᶠ y in 𝓝 x, (y ∈ B' ↔ y ∈ ⋃₀ 𝒮) := by
  rcases P.part.eq_empty_or_nonempty with hp | ⟨y₀, hy₀⟩
  · have hreg : P.region = ∅ := eq_empty_of_forall_notMem fun q hq =>
      (hp.subset (P.mem_part_of_mem_region hq)).elim
    refine ⟨_, ⟨∅, fun _ => Diffeomorph.refl _ M ∞, isCompact_empty, empty_subset _,
      empty_subset _, fun _ _ _ => rfl, contMDiff_snd, rfl, image_id _⟩,
      by rw [hreg, image_empty, sdiff_empty], fun _ _ => .of_forall fun _ => Iff.rfl⟩
  obtain ⟨A, hA, hy₀A⟩ := (P.pair y₀).2.1
  have hAt := TorusFamily.isIncompressibleTorus_of_mem hfam hA
  have hR : IsClosed (⋃₀ (𝒮 \ {A})) := (((TorusFamily.finite hfam).sdiff).isCompact_sUnion
    fun B hB => TorusFamily.isCompact
      (TorusFamily.isIncompressibleTorus_of_mem hfam hB.1)).isClosed
  have hAR : Disjoint A (⋃₀ (𝒮 \ {A})) := disjoint_sUnion_right.2 fun B hB =>
    TorusFamily.pairwiseDisjoint hfam hA hB.1 fun e => hB.2 e.symm
  have hAB : A ∪ ⋃₀ (𝒮 \ {A}) = ⋃₀ 𝒮 := by
    rw [← sUnion_insert, insert_sdiff_self_of_mem hA]
  have hint : Canon.manifoldInterior 3 M ⊆ (𝓡∂ 3).interior M := fun x hx => by
    refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
    exact (Canon.manifoldBoundary_eq_boundary.symm.subset hb) hx
  have hAc := (TorusFamily.isCompact hAt).isClosed
  have hpair : ∀ y ∈ P.part, (P.pair y : M) ∈ A := fun y hy =>
    (isPreconnected_closed_iff.1 hconn A _ hAc hR
      (fun x hx => by obtain ⟨z, -, rfl⟩ := hx; exact hAB.symm.subset (P.pair z).2.1)
      |> fun hsplit => by_contra fun hyA => by
        obtain ⟨x, -, hxA, hxR⟩ := hsplit ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀A⟩
          ⟨_, ⟨y, hy, rfl⟩, (hAB.symm.subset (P.pair y).2.1).resolve_left hyA⟩
        exact disjoint_left.1 hAR hxA hxR)
  obtain ⟨A', hmov, hcap, hnear⟩ := exists_isMovedTo_of_filling_torus hpos.isCompact_left hAt hR
    hAR hAB (fun x hx => mem_manifoldInterior (hpos.subset_left hx))
    (fun x hx => mem_manifoldInterior (TorusFamily.subset_interior_of_mem hfam hA hx))
    Canon.isOpen_manifoldInterior hint (fun x hx => hx) hpos.hasPlaneCharts P hf hpair hmeet
  refine ⟨_, ?_, hcap, hnear⟩
  obtain ⟨K, ψ, hK, hKR, hKi, hfix, hψ, h0, h1⟩ := hmov
  refine ⟨K, ψ, hK, subset_univ _, hKi, hfix, hψ, h0, ?_⟩
  rw [← hAB, image_union, h1]
  exact congrArg _ ((image_congr fun x hx => hfix 1 fun hxK => hKR hxK hx).trans (image_id _))

end NormalSurfaces.TorusUniqueness

end
