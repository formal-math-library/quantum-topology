import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Blending nearby members of a fibrewise submanifold

A retraction `r` onto a fibrewise submanifold keeping a linear form `τ` gives, for two nearby
parameters `a`, `b`, the maps `e ↦ e + c • (r_b (r_a e) - r_a e)`. For `a = b` they are the
identity, so they are diffeomorphisms near compact parts for nearby parameters. Taking for `c` a
function of `τ e`, which they keep, gives diffeomorphisms carrying the member over `a` to a set
which is that member where the function is `0` and the member over `b` where it is `1`.

## Main definitions

* `Canon.Bordism.blendMap`: these diffeomorphisms, for parameters depending on a further one.

## Main results

* `Canon.Bordism.exists_blendHomeomorph`: the diffeomorphisms with the weight as a variable.
* `Canon.Bordism.IsFibrewiseSubmanifold.image_inter_source`: images of submanifolds.
* `Canon.Bordism.exists_pos_forall_dist_lt`: uniformity near the diagonal of the parameters.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P P' : Type*}

/-- A fibrewise diffeomorphism between open sets maps the part of a fibrewise submanifold in its
source to a fibrewise submanifold. -/
theorem IsFibrewiseSubmanifold.image_inter_source [FiniteDimensional ℝ E]
    [TopologicalSpace P] {d : ℕ} {S : Set (E × P)} (hS : IsFibrewiseSubmanifold d S)
    (Θ : OpenPartialHomeomorph (E × P) (E × P)) (hsnd : ∀ q ∈ Θ.source, (Θ q).2 = q.2)
    (hs : IsSmoothAlongFibres (fun q ↦ (Θ q).1) Θ.source)
    (hs' : IsSmoothAlongFibres (fun q ↦ (Θ.symm q).1) Θ.target) :
    IsFibrewiseSubmanifold d (Θ '' (S ∩ Θ.source)) :=
  IsFibrewiseSubmanifold.image_openPartialHomeomorph
    (IsFibrewiseSubmanifold.of_local fun p hp ↦
      ⟨S, Θ.source, hS, hp.1, Θ.open_source, hp.2, fun _ hq ↦ and_iff_left hq⟩)
    Θ inter_subset_right hsnd hs hs'

/-- A fibrewise submanifold contained in another of the same dimension is open in it. -/
theorem IsFibrewiseSubmanifold.eventually_mem_of_subset [FiniteDimensional ℝ E]
    [TopologicalSpace P] {d : ℕ} {S S' : Set (E × P)} (hS : IsFibrewiseSubmanifold d S)
    (hS' : IsFibrewiseSubmanifold d S') (hsub : S' ⊆ S) {p : E × P} (hp : p ∈ S') :
    ∀ᶠ q in 𝓝 p, q ∈ S → q ∈ S' := by
  set T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1)
  have hle : Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S'} p.1) ≤ T :=
    Submodule.span_mono (tangentConeAt_mono fun e (he : (e, p.2) ∈ S') ↦ hsub he)
  have hT : T = Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S'} p.1) :=
    (Submodule.eq_of_le_of_finrank_eq hle ((hS'.finrank_span_tangentConeAt hp).trans
      (hS.finrank_span_tangentConeAt (hsub hp)).symm)).symm
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : E →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ x : T, π x = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ := hS.exists_graph (hsub hp) rfl π hπ
  obtain ⟨O', W', σ', hO', hW', hpW', hσ', hval', huniq'⟩ := hS'.exists_graph hp hT π hπ
  obtain ⟨hpO', hpσ'⟩ := huniq' p hpW' hp
  have hcont : ContinuousAt (fun q : E × P ↦ (π q.1, q.2)) p := by fun_prop
  have hev : ∀ᶠ x in 𝓝 (π p.1, p.2), x ∈ O' ∧ (σ' x, x.2) ∈ W := by
    refine (hO'.eventually_mem hpO').and
      (((hσ'.continuousOn.continuousAt (hO'.mem_nhds hpO')).prodMk
        continuous_snd.continuousAt).eventually (hW.mem_nhds ?_))
    show (σ' (π p.1, p.2), p.2) ∈ W
    rw [hpσ']
    exact hpW
  filter_upwards [hW.eventually_mem hpW, hcont.eventually hev] with q hqW hq hqS
  obtain ⟨hqO', hqW'⟩ := hq
  have h₁ := (huniq _ hqW' (hsub (hval' _ hqO').1)).2
  rw [(hval' _ hqO').2, (huniq q hqW hqS).2] at h₁
  have h₂ := (hval' _ hqO').1
  exact (Prod.ext h₁ rfl : q = (σ' (π q.1, q.2), q.2)) ▸ h₂

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A property holding near the points of a compact set, all weights in the unit interval and equal
parameters holds for nearby parameters, uniformly. -/
theorem exists_pos_forall_dist_lt [TopologicalSpace E] [MetricSpace P] [CompactSpace P]
    {K : Set (E × P)} (hK : IsCompact K) {Pr : (E × P) × ℝ × P → Prop}
    (h : ∀ p ∈ K, ∀ c ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (p, c, p.2), Pr q) :
    ∃ δ > 0, ∀ p ∈ K, ∀ c ∈ Icc (0 : ℝ) 1, ∀ b, dist p.2 b < δ → Pr (p, c, b) := by
  set bad := (K ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set P))) \ interior {q | Pr q}
  have hbad : IsCompact bad :=
    (hK.prod (isCompact_Icc.prod isCompact_univ)).diff isOpen_interior
  rcases bad.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun p hp c hc b _ ↦ interior_subset (s := {q | Pr q}) ?_⟩
    by_contra hq
    exact (he ▸ notMem_empty (p, c, b) : (p, c, b) ∉ bad) ⟨⟨hp, hc, trivial⟩, hq⟩
  have hd : Continuous fun q : (E × P) × ℝ × P ↦ dist q.1.2 q.2.2 :=
    (continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd)
  obtain ⟨q, ⟨⟨hqK, hqc, -⟩, hq⟩, hmin⟩ := hbad.exists_isMinOn hne hd.continuousOn
  refine ⟨dist q.1.2 q.2.2, dist_pos.2 fun heq ↦ hq ?_, fun p hp c hc b hb ↦
    interior_subset (s := {q | Pr q}) ?_⟩
  · rw [mem_interior_iff_mem_nhds, show q = (q.1, q.2.1, q.1.2) from
      Prod.ext rfl (Prod.ext rfl heq.symm)]
    exact h q.1 hqK q.2.1 hqc
  · by_contra hp'
    exact absurd hb (not_lt.2 (hmin (show (p, c, b) ∈ bad from ⟨⟨hp, hc, trivial⟩, hp'⟩)))

section Blend

variable [FiniteDimensional ℝ E] [MetricSpace P] {S : Set (E × P)} {τ : E →L[ℝ] ℝ}
  {U : Set (E × P)} {r : E × P → E}

/-- The point `e + c • (r_b (r_a e) - r_a e)`, with its weight. -/
def blendPoint (r : E × P → E) (x : (E × ℝ) × (P × P)) : E × ℝ :=
  (x.1.1 + x.1.2 • (r (r (x.1.1, x.2.1), x.2.2) - r (x.1.1, x.2.1)), x.1.2)

/-- For parameters near the diagonal the blends are diffeomorphisms near a compact part. -/
theorem exists_blendHomeomorph (hr : IsRetractionPreserving S τ U r) {K : Set (E × P)}
    (hK : IsCompact K) (hKS : K ⊆ S) (hKU : K ⊆ U) :
    ∃ G : OpenPartialHomeomorph ((E × ℝ) × (P × P)) ((E × ℝ) × (P × P)),
      (∀ p ∈ K, ∀ c ∈ Icc (0 : ℝ) 1, ((p.1, c), (p.2, p.2)) ∈ G.source) ∧
      (∀ x ∈ G.source, (x.1.1, x.2.1) ∈ U ∧ (r (x.1.1, x.2.1), x.2.2) ∈ U) ∧
      (∀ x, G x = (blendPoint r x, x.2)) ∧
      IsSmoothAlongFibres (blendPoint r) G.source ∧
      IsSmoothAlongFibres (fun y ↦ (G.symm y).1) G.target := by
  obtain ⟨hU, hrs, hrS, hrid⟩ := hr
  let U₁ : Set ((E × ℝ) × (P × P)) := {x | (x.1.1, x.2.1) ∈ U}
  let Ω : Set ((E × ℝ) × (P × P)) := {x | x ∈ U₁ ∧ (r (x.1.1, x.2.1), x.2.2) ∈ U}
  have hU₁ : IsOpen U₁ := hU.preimage (by fun_prop)
  have hra : IsSmoothAlongFibres (fun x : (E × ℝ) × (P × P) ↦ r (x.1.1, x.2.1)) U₁ :=
    (hrs.comp_right hU (ContinuousLinearMap.fst ℝ E ℝ)).pullback continuous_fst
  have hΩ : IsOpen Ω :=
    ((hra.continuousOn.prodMk (continuous_snd.comp continuous_snd).continuousOn)
      ).isOpen_inter_preimage hU₁ hU
  have hrb : IsSmoothAlongFibres
      (fun x : (E × ℝ) × (P × P) ↦ r (r (x.1.1, x.2.1), x.2.2)) Ω :=
    (hrs.pullback (g := (Prod.snd : P × P → P)) continuous_snd).comp
      (hra.mono fun x hx ↦ hx.1) hΩ (hU.preimage (by fun_prop)) fun x hx ↦ hx.2
  have hH : IsSmoothAlongFibres (blendPoint r) Ω := by
    have hg : ContDiff ℝ ∞ fun y : (E × ℝ) × E × E ↦
        (y.1.1 + y.1.2 • (y.2.2 - y.2.1), y.1.2) := by fun_prop
    exact IsSmoothAlongFibres.comp_contDiff
      (f := fun x ↦ (x.1, r (x.1.1, x.2.1), r (r (x.1.1, x.2.1), x.2.2))) hg
      ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk
        ((hra.mono fun x hx ↦ hx.1).prodMk hrb)) hΩ
  have hdiag : ∀ x ∈ Ω, x.2.1 = x.2.2 → blendPoint r x = x.1 := fun x hx heq ↦ by
    have h : r (r (x.1.1, x.2.1), x.2.1) = r (x.1.1, x.2.1) :=
      hrid (r (x.1.1, x.2.1), x.2.1) (by have := hx.2; rwa [← heq] at this) (hrS _ hx.1).1
    simp [blendPoint, ← heq, h]
  set D : Set ((E × ℝ) × (P × P)) :=
    (fun q : (E × P) × ℝ ↦ ((q.1.1, q.2), (q.1.2, q.1.2))) '' K ×ˢ Icc (0 : ℝ) 1
  have hD : IsCompact D := (hK.prod isCompact_Icc).image (by fun_prop)
  have hDΩ : ∀ x ∈ D, x ∈ Ω ∧ x.2.1 = x.2.2 := by
    rintro _ ⟨⟨p, c⟩, ⟨hp, -⟩, rfl⟩
    refine ⟨⟨hKU hp, ?_⟩, rfl⟩
    rw [hrid _ (hKU hp) (hKS hp)]
    exact hKU hp
  have hfd : ∀ x ∈ Ω, x.2.1 = x.2.2 →
      fibreDeriv (blendPoint r) x = ContinuousLinearMap.id ℝ (E × ℝ) := fun x hx heq ↦
    ((hasFDerivAt_id x.1).congr_of_eventuallyEq
      (eventually_of_mem ((hΩ.preimage (Continuous.prodMk_left x.2)).mem_nhds hx)
        fun e he ↦ hdiag (e, x.2) he heq)).fderiv
  set good : Set ((E × ℝ) × (P × P)) :=
    Ω ∩ fibreDeriv (blendPoint r) ⁻¹'
      range ((↑) : ((E × ℝ) ≃L[ℝ] (E × ℝ)) → (E × ℝ) →L[ℝ] E × ℝ)
  have hgood : IsOpen good :=
    (hH.fibreDeriv hΩ).continuousOn.isOpen_inter_preimage hΩ ContinuousLinearEquiv.isOpen
  have hDgood : D ⊆ good := fun x hx ↦
    ⟨(hDΩ x hx).1, ContinuousLinearEquiv.refl ℝ _, ((hfd x (hDΩ x hx).1 (hDΩ x hx).2).symm :)⟩
  set F := fun x : (E × ℝ) × (P × P) ↦ (blendPoint r x, x.2)
  have hFid : ∀ x ∈ D, F x = x := fun x hx ↦
    Prod.ext (hdiag x (hDΩ x hx).1 (hDΩ x hx).2) rfl
  have hFc : ContinuousOn F Ω := hH.continuousOn.prodMk continuous_snd.continuousOn
  obtain ⟨V, hV, hDV, hinj⟩ := InjOn.exists_isOpen_superset
    (fun x hx y hy hxy ↦ by rwa [hFid x hx, hFid y hy] at hxy : InjOn F D) hD
    (fun x hx ↦ hFc.continuousAt (hΩ.mem_nhds (hDΩ x hx).1)) fun x hx ↦ by
      obtain ⟨A, hA⟩ := (hDgood hx).2
      obtain ⟨G₀, hxG, -, hG₀, -⟩ := hH.exists_openPartialHomeomorph hΩ (hDΩ x hx).1 A hA
      exact ⟨G₀.source, G₀.open_source.mem_nhds hxG, fun y hy z hz hyz ↦
        G₀.injOn hy hz ((hG₀ y hy).trans (hyz.trans (hG₀ z hz).symm))⟩
  rcases isEmpty_or_nonempty ((E × ℝ) × (P × P)) with he | he
  · exact ⟨OpenPartialHomeomorph.refl _, fun p _ c _ ↦ isEmptyElim (α := (E × ℝ) × (P × P))
      ((p.1, c), (p.2, p.2)), fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
      ⟨fun x ↦ isEmptyElim x, fun _ x ↦ isEmptyElim x⟩,
      ⟨fun x ↦ isEmptyElim x, fun _ x ↦ isEmptyElim x⟩⟩
  obtain ⟨G, hGs, hG, hG'⟩ := (hH.mono (fun x hx ↦ hx.1.1 : good ∩ V ⊆ Ω))
    |>.exists_openPartialHomeomorph_of_injOn (hgood.inter hV) (fun x hx ↦ hx.1.2)
      (hinj.mono inter_subset_right)
  refine ⟨G, fun p hp c hc ↦ ?_, fun x hx ↦ ?_, hG, ?_, hG'⟩
  · rw [hGs]
    have : ((p.1, c), (p.2, p.2)) ∈ D := ⟨(p, c), ⟨hp, hc⟩, rfl⟩
    exact ⟨hDgood this, hDV this⟩
  · rw [hGs] at hx
    exact hx.1.1
  · rw [hGs]
    exact hH.mono fun x hx ↦ hx.1.1

variable {G : OpenPartialHomeomorph ((E × ℝ) × (P × P)) ((E × ℝ) × (P × P))}

/-- The blend with weight `χ (τ e)` between the parameters `α s`, `β s`. -/
noncomputable def blendMap [TopologicalSpace P']
    (hG : ∀ x, G x = (blendPoint r x, x.2))
    (hτ : ∀ x ∈ G.source, τ (blendPoint r x).1 = τ x.1.1)
    (α β : C(P', P)) (χ : C(ℝ, ℝ)) : OpenPartialHomeomorph (E × P') (E × P') where
  toFun q := ((G ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1, q.2)
  invFun q := ((G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1, q.2)
  source := {q | ((q.1, χ (τ q.1)), (α q.2, β q.2)) ∈ G.source}
  target := {q | ((q.1, χ (τ q.1)), (α q.2, β q.2)) ∈ G.target}
  map_source' q hq := by
    have h := G.map_source hq
    have h2 := hτ _ hq
    rw [hG] at h
    show (((G ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1,
      χ (τ (G ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1)), (α q.2, β q.2)) ∈ G.target
    rw [hG, h2]
    exact h
  map_target' q hq := by
    have h := G.map_target hq
    have h1 := (hG _).symm.trans (G.right_inv hq)
    simp only [blendPoint, Prod.mk.injEq] at h1
    obtain ⟨⟨h11, h12⟩, h13⟩ := h1
    have h2 := hτ _ h
    simp only [blendPoint] at h2
    rw [h11] at h2
    show (((G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1,
      χ (τ (G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1)), (α q.2, β q.2)) ∈ G.source
    rw [← h2, show ((((G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1, χ (τ q.1)),
      (α q.2, β q.2)) : (E × ℝ) × (P × P)) = G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2)) from
      Prod.ext (Prod.ext rfl h12.symm) h13.symm]
    exact h
  left_inv' q hq := by
    refine Prod.ext ?_ rfl
    show (G.symm (((G ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1,
      χ (τ (G ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1)), (α q.2, β q.2))).1.1 = q.1
    have h2 := hτ _ hq
    have h3 := G.left_inv hq
    rw [hG] at h3
    rw [hG, h2]
    exact congrArg (fun x ↦ x.1.1) h3
  right_inv' q hq := by
    refine Prod.ext ?_ rfl
    have h1 := (hG _).symm.trans (G.right_inv hq)
    simp only [blendPoint, Prod.mk.injEq] at h1
    obtain ⟨⟨h11, h12⟩, h13⟩ := h1
    have h2 := hτ _ (G.map_target hq)
    simp only [blendPoint] at h2
    rw [h11] at h2
    show (G (((G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1,
      χ (τ (G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1)), (α q.2, β q.2))).1.1 = q.1
    rw [← h2, show ((((G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1, χ (τ q.1)),
      (α q.2, β q.2)) : (E × ℝ) × (P × P)) = G.symm ((q.1, χ (τ q.1)), (α q.2, β q.2)) from
      Prod.ext (Prod.ext rfl h12.symm) h13.symm, G.right_inv hq]
  open_source := G.open_source.preimage (by fun_prop)
  open_target := G.open_target.preimage (by fun_prop)
  continuousOn_toFun :=
    ((continuous_fst.comp continuous_fst).comp_continuousOn (G.continuousOn.comp
      (by fun_prop : Continuous fun q : E × P' ↦ ((q.1, χ (τ q.1)), (α q.2, β q.2))).continuousOn
      fun _ h ↦ h)).prodMk continuous_snd.continuousOn
  continuousOn_invFun :=
    ((continuous_fst.comp continuous_fst).comp_continuousOn (G.continuousOn_symm.comp
      (by fun_prop : Continuous fun q : E × P' ↦ ((q.1, χ (τ q.1)), (α q.2, β q.2))).continuousOn
      fun _ h ↦ h)).prodMk continuous_snd.continuousOn

variable [TopologicalSpace P'] {hG : ∀ x, G x = (blendPoint r x, x.2)}
  {hτ : ∀ x ∈ G.source, τ (blendPoint r x).1 = τ x.1.1} {α β : C(P', P)} {χ : C(ℝ, ℝ)}

omit [FiniteDimensional ℝ E] in
theorem blendMap_apply (q : E × P') :
    blendMap hG hτ α β χ q =
      (q.1 + χ (τ q.1) • (r (r (q.1, α q.2), β q.2) - r (q.1, α q.2)), q.2) := by
  show ((G ((q.1, χ (τ q.1)), (α q.2, β q.2))).1.1, q.2) = _
  rw [hG]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The blends and their inverses are smooth along fibres for a smooth weight. -/
theorem isSmoothAlongFibres_blendMap (hχ : ContDiff ℝ ∞ χ)
    (hs : IsSmoothAlongFibres (blendPoint r) G.source)
    (hs' : IsSmoothAlongFibres (fun y ↦ (G.symm y).1) G.target) :
    IsSmoothAlongFibres (fun q ↦ (blendMap hG hτ α β χ q).1) (blendMap hG hτ α β χ).source ∧
      IsSmoothAlongFibres (fun q ↦ ((blendMap hG hτ α β χ).symm q).1)
        (blendMap hG hτ α β χ).target := by
  have hαβ : Continuous fun s : P' ↦ (α s, β s) := α.continuous.prodMk β.continuous
  have hc : ContDiff ℝ ∞ fun e : E ↦ (e, χ (τ e)) := contDiff_id.prodMk (hχ.comp τ.contDiff)
  have key : ∀ {f : (E × ℝ) × (P × P) → E × ℝ} {V : Set ((E × ℝ) × (P × P))}, IsOpen V →
      IsSmoothAlongFibres f V →
      IsSmoothAlongFibres (fun q : E × P' ↦ (f ((q.1, χ (τ q.1)), (α q.2, β q.2))).1)
        {q | ((q.1, χ (τ q.1)), (α q.2, β q.2)) ∈ V} := by
    intro f V hV hf
    have hW : IsOpen {q : E × P' | ((q.1, χ (τ q.1)), (α q.2, β q.2)) ∈ V} :=
      hV.preimage (by fun_prop)
    exact ((hf.pullback hαβ).comp (IsSmoothAlongFibres.of_contDiff hc) hW
      (hV.preimage (continuous_fst.prodMk (hαβ.comp continuous_snd))) fun q hq ↦ hq).comp_left
        (ContinuousLinearMap.fst ℝ E ℝ)
  refine ⟨(key G.open_source hs).congr (blendMap hG hτ α β χ).open_source fun q _ ↦ ?_,
    key G.open_target hs'⟩
  rw [blendMap_apply]
  rfl

end Blend

end Canon.Bordism
