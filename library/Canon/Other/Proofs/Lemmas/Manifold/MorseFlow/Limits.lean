import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Orbits of gradient-like fields

The height increases strictly along the non-constant orbits of a gradient-like field and every
orbit on a closed manifold converges to critical points in both directions. Reversing the flow
exchanges a function with its negative.

## Main results

* `IsGradientLike.neg`: the opposite field is gradient-like for the negative of the function;
* `IsFlowOf.reverse`: its flow is the reversed flow;
* `IsGradientLike.strictMono_height`: the height increases along non-constant orbits;
* `exists_tendsto_atTop_of_strictMono`: orbits of a flow with a strict Lyapunov function and
  finitely many rest points converge;
* `IsGradientLike.exists_tendsto_atTop`, `IsGradientLike.exists_tendsto_atBot`: the limits.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {x p : M}

namespace IsFlowOf

/-- The flow is continuous jointly in time and point. -/
theorem continuous (hφ : IsFlowOf φ X) : Continuous fun q : ℝ × M => φ q.1 q.2 :=
  hφ.contMDiff.continuous

/-- The derivative of a function along an orbit is its differential on the field. -/
theorem hasDerivAt_comp (hφ : IsFlowOf φ X) (hf : MDifferentiable (𝓡 n) 𝓘(ℝ, ℝ) f) (x : M)
    (t : ℝ) : HasDerivAt (fun s => f (φ s x))
      (differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ t x) (X (φ t x))) t := by
  have h := (hf (φ t x)).hasMFDerivAt.comp t (hφ.isIntegralCurve x t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h1 : HasFDerivAt (fun s => f (φ s x))
      ((differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ t x)))) t := h
  simpa using h1.hasDerivAt

/-- The zeros of the field are fixed by the flow. -/
theorem eq_self_of_field_eq_zero (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) [T2Space M] (hx : X x = 0) (t : ℝ) :
    φ t x = x := by
  have hc : IsMIntegralCurve (I := 𝓡 n) (fun _ : ℝ => x) fun y => X y := by
    intro s
    refine (hasMFDerivAt_const x s).congr_mfderiv ?_
    change (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) = (1 : ℝ →L[ℝ] ℝ).smulRight (X x)
    ext; simp [hx]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hX.of_le (by simp)) (hφ.isIntegralCurve x) hc (hφ.map_zero x)) t

/-- The reversed flow is the flow of the opposite field. -/
theorem reverse (hφ : IsFlowOf φ X) : IsFlowOf (fun t => φ (-t)) fun x => -X x where
  contMDiff := hφ.contMDiff.comp
    ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  map_zero x := by simp [hφ.map_zero]
  map_add s t x := by rw [neg_add, hφ.map_add]
  isIntegralCurve x := by
    have h := (hφ.isIntegralCurve x).comp_mul (-1)
    have e : (fun t => φ (-t) x) = ((fun t => φ t x) ∘ fun t => t * (-1)) := by
      ext t; simp
    rw [e]
    have hv : (fun y => -X y) = (-1 : ℝ) • fun y => X y :=
      funext fun y => (neg_one_smul ℝ (X y)).symm
    have e' := congrArg (fun V : M → EuclideanSpace ℝ (Fin n) =>
      IsMIntegralCurve (I := 𝓡 n) ((fun t => φ t x) ∘ fun t => t * (-1)) fun y => V y) hv
    exact e'.mpr h

end IsFlowOf

/-- Being critical is insensitive to the sign of the function. -/
theorem isCriticalPoint_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {g : N → ℝ} {y : N} :
    IsCriticalPoint I (fun z => -g z) y ↔ IsCriticalPoint I g y := by
  suffices H : ∀ h : N → ℝ, IsCriticalPoint I h y → IsCriticalPoint I (fun z => -h z) y by
    exact ⟨fun h => by simpa using H _ h, H g⟩
  rintro h ⟨hd, hz⟩
  refine ⟨hd.neg, ?_⟩
  rw [show (fun z => -h z) = -h from rfl, mfderiv_neg, hz]
  simp
  rfl

/-- Non-degeneracy of a critical point is insensitive to the sign of the function. -/
theorem IsNondegenerateCriticalPoint.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {g : N → ℝ} {y : N} (h : IsNondegenerateCriticalPoint I g y) :
    IsNondegenerateCriticalPoint I (fun z => -g z) y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, h₂.neg, isCriticalPoint_neg_iff.2 h₃, fun u hu => h₄ u fun v => ?_⟩
  have e : chartHessian I (fun z => -g z) y = -chartHessian I g y := by
    have e1 : fderiv ℝ ((fun z => -g z) ∘ (extChartAt I y).symm) =
        -fderiv ℝ (g ∘ (extChartAt I y).symm) := funext fun z => fderiv_neg
    rw [chartHessian, chartHessian, e1, fderiv_neg]
  simpa [e] using hu v

/-- Reversal of the order of the coordinates, as a linear automorphism. -/
def revCoords (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toContinuousLinearEquiv

/-- Coordinate `l` after reversal is coordinate `rev l` before. -/
theorem revCoords_apply (y : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    revCoords n y l = y l.rev := by
  simp [revCoords, Fin.revPerm]

/-- The signs of index `n - i` are those of index `i` in reverse order, negated. -/
theorem morseSign_sub (i : ℕ) (l : Fin n) : morseSign (n - i) l = -morseSign i l.rev := by
  unfold morseSign
  rw [Fin.val_rev]
  have := l.isLt
  split_ifs <;> first | omega | norm_num

/-- A chart followed by the reversal of coordinates is a chart. -/
theorem transHomeomorph_revCoords_mem_maximalAtlas
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hat : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    χ.transHomeomorph (revCoords n).toHomeomorph ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
  (χ.transHomeomorph (revCoords n).toHomeomorph).mem_maximalAtlas_of_contMDiffOn
    ((revCoords n).contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hat))
    ((contMDiffOn_symm_of_mem_maximalAtlas hat).comp
      (revCoords n).symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a chart followed by the reversal of coordinates. -/
theorem differential_transHomeomorph_revCoords
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hat : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {x : M} (hx : x ∈ χ.source) :
    differential (𝓡 n) (𝓡 n) (χ.transHomeomorph (revCoords n).toHomeomorph) x =
      (revCoords n : EuclideanSpace ℝ (Fin n) →L[ℝ] _).comp
        (differential (𝓡 n) (𝓡 n) χ x) := by
  have hx' : MDifferentiableAt (𝓡 n) (𝓡 n) χ x :=
    (contMDiffAt_of_mem_maximalAtlas hat hx).mdifferentiableAt (by simp)
  change mfderiv (𝓡 n) (𝓡 n) (revCoords n ∘ χ) x = _
  rw [mfderiv_comp x (revCoords n).differentiableAt.mdifferentiableAt hx', mfderiv_eq_fderiv,
    (revCoords n).fderiv]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- In a chart in which a field is linear, followed by the reversal of coordinates, the opposite
field is linear with the complementary number of negative rates. -/
theorem differential_revCoords_neg {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {i : ℕ} (hat : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hX : ∀ x ∈ χ.source, ∀ l, differential (𝓡 n) (𝓡 n) χ x (X x) l = morseSign i l * χ x l)
    {x : M} (hx : x ∈ χ.source) (l : Fin n) :
    differential (𝓡 n) (𝓡 n) (χ.transHomeomorph (revCoords n).toHomeomorph) x (-X x) l =
      morseSign (n - i) l * χ.transHomeomorph (revCoords n).toHomeomorph x l := by
  rw [differential_transHomeomorph_revCoords hat hx]
  simp [revCoords_apply, morseSign_sub, hX x hx, map_neg]

/-- A linear zero of a field is one of the opposite field, with complementary index. -/
theorem IsLinearZero.neg {i : ℕ} (h : IsLinearZero X p i) :
    IsLinearZero (fun x => -X x) p (n - i) := by
  obtain ⟨-, χ, hat, hp, h0, hX⟩ := h
  exact ⟨Nat.sub_le _ _, χ.transHomeomorph (revCoords n).toHomeomorph,
    transHomeomorph_revCoords_mem_maximalAtlas hat, hp, by simp [h0],
    fun x hx => differential_revCoords_neg hat hX hx⟩

namespace IsGradientLike

/-- The opposite field is gradient-like for the negative of the function. -/
theorem neg (h : IsGradientLike f X) : IsGradientLike (fun x => -f x) fun x => -X x := by
  refine ⟨?_, fun x hx => ?_, fun p hp => ?_⟩
  · exact h.1.neg_section
  · rw [isCriticalPoint_neg_iff] at hx
    have := h.2.1 x hx
    have hd : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun z => -f z) x =
        -differential (𝓡 n) 𝓘(ℝ, ℝ) f x := mfderiv_neg
    rw [hd, neg_apply, map_neg, neg_neg]
    exact this
  · obtain ⟨i, χ, ⟨hat, hp', h0, hv⟩, hX⟩ := h.2.2 p (isCriticalPoint_neg_iff.1 hp)
    refine ⟨n - i, χ.transHomeomorph (revCoords n).toHomeomorph,
      ⟨transHomeomorph_revCoords_mem_maximalAtlas hat, hp', by simp [h0], fun x hx => ?_⟩,
      fun x hx => differential_revCoords_neg hat hX hx⟩
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, comp_apply]
    rw [hv x hx, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [revCoords_apply, morseSign_sub]

variable [T2Space M]

omit [T2Space M] in
/-- The field vanishes at the critical points. -/
theorem field_eq_zero (h : IsGradientLike f X) (hp : IsCriticalPoint (𝓡 n) f p) : X p = 0 := by
  obtain ⟨i, χ, ⟨hat, hp', h0, -⟩, hX⟩ := h.2.2 p hp
  have hb : Bijective (differential (𝓡 n) (𝓡 n) χ p) :=
    OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨(contMDiffOn_of_mem_maximalAtlas hat).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hat).mdifferentiableOn (by simp)⟩ hp'
  refine hb.1 ?_
  ext l
  rw [hX p hp' l, h0]
  simp

/-- Critical points are fixed by the flow. -/
theorem flow_eq_self (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hp : IsCriticalPoint (𝓡 n) f p) (t : ℝ) : φ t p = p :=
  hφ.eq_self_of_field_eq_zero h.1 (h.field_eq_zero hp) t

/-- A non-critical point stays non-critical. -/
theorem not_isCriticalPoint_flow (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hx : ¬IsCriticalPoint (𝓡 n) f x) (t : ℝ) : ¬IsCriticalPoint (𝓡 n) f (φ t x) := fun hc => by
  have := h.flow_eq_self hφ hc (-t)
  rw [hφ.neg_apply] at this
  exact hx (this ▸ hc)

/-- The height increases strictly along a non-constant orbit. -/
theorem strictMono_height (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hx : ¬IsCriticalPoint (𝓡 n) f x) :
    StrictMono fun t => f (φ t x) :=
  strictMono_of_hasDerivAt_pos (hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x)
    fun t => h.2.1 _ (h.not_isCriticalPoint_flow hφ hx t)

/-- The height never decreases along an orbit. -/
theorem monotone_height (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) : Monotone fun t => f (φ t x) := by
  by_cases hx : IsCriticalPoint (𝓡 n) f x
  · intro s t _
    simp [h.flow_eq_self hφ hx]
  · exact (h.strictMono_height hφ hf hx).monotone

end IsGradientLike

section Abstract

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- In a compact space, the orbits of a flow with finitely many rest points and a function
increasing strictly along all other orbits converge to rest points. -/
theorem exists_tendsto_atTop_of_strictMono {ψ : ℝ → Y → Y} {g : Y → ℝ} {C : Set Y}
    (hψ : Continuous fun q : ℝ × Y => ψ q.1 q.2) (hadd : ∀ s t y, ψ (s + t) y = ψ s (ψ t y))
    (hg : Continuous g) (hC : C.Finite) (hfix : ∀ p ∈ C, ∀ t, ψ t p = p)
    (hmono : ∀ y ∉ C, StrictMono fun t => g (ψ t y)) (y : Y) :
    ∃ p ∈ C, Tendsto (fun t => ψ t y) atTop (𝓝 p) := by
  by_cases hy : y ∈ C
  · exact ⟨y, hy, by simp [hfix y hy]⟩
  have hc : Continuous fun t => ψ t y := hψ.comp (continuous_id.prodMk continuous_const)
  have hm : Monotone fun t => g (ψ t y) := (hmono y hy).monotone
  have hbdd : BddAbove (range fun t => g (ψ t y)) :=
    (isCompact_range hg).bddAbove.mono (range_comp_subset_range (fun t => ψ t y) g)
  have hL := tendsto_atTop_ciSup hm hbdd
  set L := ⨆ t, g (ψ t y)
  have cluster : ∀ z, MapClusterPt z atTop (fun t => ψ t y) → z ∈ C := by
    intro z hz
    by_contra hzC
    have hval : ∀ s, g (ψ s z) = L := by
      intro s
      have hcs : Continuous fun w => g (ψ s w) :=
        hg.comp (hψ.comp (continuous_const.prodMk continuous_id))
      have h1 : MapClusterPt (g (ψ s z)) atTop (fun t => g (ψ (s + t) y)) := by
        simp only [hadd]
        exact hz.continuousAt_comp (f := fun w => g (ψ s w)) hcs.continuousAt
      exact eq_of_nhds_neBot
        (ClusterPt.mono h1 (hL.comp (tendsto_atTop_add_const_left _ s tendsto_id)))
    exact absurd ((hval 0).trans (hval 1).symm) (hmono z hzC zero_lt_one).ne
  obtain ⟨V, hV, hdisj⟩ := hC.t2_separation
  have hU : IsOpen (⋃ p ∈ C, V p) := isOpen_biUnion fun p _ => (hV p).2
  have hev : ∀ᶠ t in atTop, ψ t y ∈ ⋃ p ∈ C, V p := by
    by_contra hne
    have : (map (fun t => ψ t y) atTop ⊓ 𝓟 (⋃ p ∈ C, V p)ᶜ).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨t, ht, htU⟩ := ((not_eventually.1 hne).and_eventually
        (mem_map.1 hU)).exists
      exact ⟨_, htU, ht⟩
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace
      (map (fun t => ψ t y) atTop ⊓ 𝓟 (⋃ p ∈ C, V p)ᶜ)
    refine hU.isClosed_compl.closure_subset (mem_closure_iff_clusterPt.2
      (hz.mono inf_le_right)) (mem_biUnion (cluster z (hz.mono inf_le_left)) (hV z).1)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨p, hp, hpT⟩ := mem_iUnion₂.1 (hT T le_rfl)
  have hin : ∀ t, T ≤ t → ψ t y ∈ V p := by
    intro t ht
    have hconn := isPreconnected_Ici.image _ hc.continuousOn (s := Ici T)
    have hsub : (fun t => ψ t y) '' Ici T ⊆ V p ∪ ⋃ q ∈ C \ {p}, V q := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨q, hq, huq⟩ := mem_iUnion₂.1 (hT u hu)
      by_cases hqp : q = p
      · exact Or.inl (hqp ▸ huq)
      · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ huq)
    have hd : Disjoint (V p) (⋃ q ∈ C \ {p}, V q) := by
      simp only [disjoint_iUnion_right]
      exact fun q hq => hdisj hp hq.1 (fun e => hq.2 e.symm)
    exact hconn.subset_left_of_subset_union (hV p).2
      (isOpen_biUnion fun q _ => (hV q).2) hd hsub ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl), hpT⟩
      (mem_image_of_mem _ (mem_Ici.2 ht))
  refine ⟨p, hp, ?_⟩
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_
  have hzC := cluster z hz
  by_contra hzp
  obtain ⟨t, ht, ht'⟩ := ((mapClusterPt_iff_frequently.1 hz (V z) ((hV z).2.mem_nhds (hV z).1))
    |>.and_eventually (eventually_ge_atTop T)).exists
  exact (hdisj hzC hp hzp).notMem_of_mem_left ht (hin t ht')

end Abstract

namespace IsGradientLike

variable [T2Space M] [CompactSpace M]

/-- Every orbit of a gradient-like field converges forwards to a critical point. -/
theorem exists_tendsto_atTop (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hf : IsMorseFunction (𝓡 n) f) (x : M) :
    ∃ p, IsCriticalPoint (𝓡 n) f p ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) :=
  exists_tendsto_atTop_of_strictMono hφ.continuous hφ.map_add hf.1.continuous
    hf.finite_setOf_isCriticalPoint (fun _ hp => h.flow_eq_self hφ hp)
    (fun _ hy => h.strictMono_height hφ hf.1 hy) x

/-- Every orbit of a gradient-like field converges backwards to a critical point. -/
theorem exists_tendsto_atBot (h : IsGradientLike f X) (hφ : IsFlowOf φ X)
    (hf : IsMorseFunction (𝓡 n) f) (x : M) :
    ∃ p, IsCriticalPoint (𝓡 n) f p ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_strictMono hφ.reverse.continuous
    hφ.reverse.map_add hf.1.continuous.neg hf.finite_setOf_isCriticalPoint
    (fun _ hp t => h.flow_eq_self hφ hp (-t)) (fun y hy =>
      h.neg.strictMono_height hφ.reverse hf.1.neg
        (fun hc => hy (isCriticalPoint_neg_iff.1 hc))) x
  refine ⟨p, hp, ?_⟩
  simpa [comp_def] using hlim.comp tendsto_neg_atBot_atTop

end IsGradientLike

end Canon
