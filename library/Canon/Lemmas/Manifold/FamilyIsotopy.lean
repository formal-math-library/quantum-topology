/-
Isotopies that follow a family of embeddings that are not compact.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ProperFlow
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# Isotopies along families of embeddings that are not compact

The maps `K s t` of a vector space, periodic in one direction, are closed embeddings up to the
period.  Here `s` is the time and `t` a parameter.  If the time changes a proper function of the
manifold at bounded speed, then diffeomorphisms of the manifold carry the embeddings at time zero to
those at time one, smoothly in the parameter.

## Main results

* `Manifold.exists_familyField`: the velocity of the family extends to a field on the manifold.
* `Manifold.exists_isotopy_of_family`: the diffeomorphisms.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A map with an injective derivative has a smooth left inverse near the point. -/
theorem exists_contDiffOn_leftInverse_near {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {g : A → B} {U : Set A} (hU : IsOpen U) {a : A} (ha : a ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hinj : Injective (fderiv ℝ g a)) : ∃ (h : B → A) (V : Set B), IsOpen V ∧ g a ∈ V ∧
      ContDiffOn ℝ ∞ h V ∧ ∀ᶠ x in 𝓝 a, h (g x) = x := by
  obtain ⟨q, -, L, Θ, V, hV, haV, -, hΘ, -, hL⟩ := exists_straightening (by simp) hU ha hg hinj
  refine ⟨fun y => (L.symm (Θ y)).1, Θ.source, Θ.open_source, (hL a haV).1,
    (L.symm.contDiff.comp_contDiffOn hΘ).fst, eventually_of_mem (hV.mem_nhds haV) fun x hx => ?_⟩
  simp only [(hL x hx).2, ContinuousLinearEquiv.symm_apply_apply]

section Proper

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] {P : Type*}
  [NormedAddCommGroup P] {K : ℝ → ℝ → P → X} {c : P}

/-- The points near a member of a proper periodic family lie over parameters near its own. -/
theorem eventually_forall_mem_of_proper (hK : Continuous fun q : ℝ × ℝ × P => K q.1 q.2.1 q.2.2)
    (hc : ∀ s t x (k : ℤ), K s t (x + k • c) = K s t x)
    (hprop : ∀ (Q : Set X) (r : ℝ), IsCompact Q → ∃ D : Set P, IsCompact D ∧ ∀ s t x, |s| ≤ r →
      |t| ≤ r → K s t x ∈ Q → ∃ k : ℤ, x + k • c ∈ D)
    {O : Set P} (hO : IsOpen O) (hO' : ∀ x (k : ℤ), x + k • c ∈ O → x ∈ O) {p : ℝ × ℝ × X}
    (hp : ∀ x, K p.1 p.2.1 x = p.2.2 → x ∈ O) :
    ∀ᶠ p' in 𝓝 p, ∀ x, K p'.1 p'.2.1 x = p'.2.2 → x ∈ O := by
  obtain ⟨Q, hQ, hpQ⟩ := exists_compact_mem_nhds p.2.2
  obtain ⟨D, hD, h⟩ := hprop Q (|p.1| + |p.2.1| + 1) hQ
  have h0 := abs_nonneg p.1
  have h0' := abs_nonneg p.2.1
  set r := |p.1| + |p.2.1| + 1 with hr
  have h1 : IsCompact ((fun q : ℝ × ℝ × P => (q.1, q.2.1, K q.1 q.2.1 q.2.2)) ''
      (Icc (-r) r ×ˢ Icc (-r) r ×ˢ (D \ O))) :=
    (isCompact_Icc.prod (isCompact_Icc.prod (hD.diff hO))).image (by fun_prop)
  have h2 : p ∉ (fun q : ℝ × ℝ × P => (q.1, q.2.1, K q.1 q.2.1 q.2.2)) ''
      (Icc (-r) r ×ˢ Icc (-r) r ×ˢ (D \ O)) := by
    rintro ⟨q, hq, rfl⟩
    exact hq.2.2.2 (hp _ rfl)
  have h3 : ∀ᶠ p' : ℝ × ℝ × X in 𝓝 p, |p'.1| < r :=
    (continuous_fst.abs.tendsto p).eventually_lt_const (by linarith)
  have h4 : ∀ᶠ p' : ℝ × ℝ × X in 𝓝 p, |p'.2.1| < r :=
    (continuous_snd.fst.abs.tendsto p).eventually_lt_const (by linarith)
  filter_upwards [h3, h4, (continuous_snd.snd.tendsto p).eventually_mem hpQ,
    h1.isClosed.isOpen_compl.mem_nhds h2] with p' h3 h4 h5 h6 x hx
  obtain ⟨k, hk⟩ := h p'.1 p'.2.1 x h3.le h4.le (by rwa [hx])
  refine hO' x k (by_contra fun h7 => h6 ⟨(p'.1, p'.2.1, x + k • c),
    ⟨abs_le.1 h3.le, abs_le.1 h4.le, hk, h7⟩, ?_⟩)
  simp only [hc, hx]

end Proper

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {K : ℝ → ℝ → P → X}

/-- The velocity of a family of embeddings extends to a smooth field near each of its points. -/
theorem exists_local_familyVelocity
    (hK : ContMDiff 𝓘(ℝ, ℝ × ℝ × P) I ∞ fun q : ℝ × ℝ × P => K q.1 q.2.1 q.2.2) {q : ℝ × ℝ × P}
    (hq : Injective (mfderiv 𝓘(ℝ, P) I (K q.1 q.2.1) q.2.2)) :
    ∃ w : ℝ × ℝ × X → E, ∃ U ∈ 𝓝 (q.1, q.2.1, K q.1 q.2.1 q.2.2), ∃ V ∈ 𝓝 q.2.2,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I.tangent ∞
        (fun p => (⟨p.2.2, w p⟩ : TangentBundle I X)) U ∧
      (∀ p ∈ U, ∀ x ∈ V, K p.1 p.2.1 x = p.2.2 →
        w p = mfderiv 𝓘(ℝ, ℝ) I (fun s => K s p.2.1 x) p.1 (1 : ℝ)) ∧
      ∀ p ∈ U, (∀ s x, K s p.2.1 x = K p.1 p.2.1 x) → w p = 0 := by
  set φ := extChartAt I (K q.1 q.2.1 q.2.2) with hφ
  let κ (z : ℝ × ℝ × P) : E := φ (K z.1 z.2.1 z.2.2)
  let U₀ : Set (ℝ × ℝ × P) := (fun z => K z.1 z.2.1 z.2.2) ⁻¹' φ.source
  have hU₀ : IsOpen U₀ := (isOpen_extChartAt_source _).preimage hK.continuous
  have hqU : q ∈ U₀ := mem_extChartAt_source _
  have hκ : ContDiffOn ℝ ∞ κ U₀ := by
    have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
      rw [hφ, extChartAt_source]
      exact contMDiffOn_extChartAt
    exact (h1.comp hK.contMDiffOn fun _ h => h).contDiffOn
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × P => (z.1, z.2.1, κ z)) U₀ :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.fst.contDiffOn.prodMk hκ)
  have hκq := (hκ.differentiableOn (by simp) q hqU).differentiableAt (hU₀.mem_nhds hqU)
  have hinj : Injective (fderiv ℝ (fun z : ℝ × ℝ × P => (z.1, z.2.1, κ z)) q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h0 : HasFDerivAt (fun z : ℝ × ℝ × P => (z.1, z.2.1, κ z)) _ q :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk hκq.hasFDerivAt)
    rw [h0.fderiv] at hv
    obtain ⟨v₁, v₂, v₃⟩ := v
    obtain rfl : v₁ = 0 := congrArg Prod.fst hv
    obtain rfl : v₂ = 0 := congrArg (fun z => z.2.1) hv
    have h3 : fderiv ℝ κ q (0, 0, v₃) = 0 := congrArg (fun z => z.2.2) hv
    have h4 := HasFDerivAt.comp (g := κ) (f := fun x : P => (q.1, q.2.1, x)) q.2.2 hκq.hasFDerivAt
      ((hasFDerivAt_const q.1 _).prodMk ((hasFDerivAt_const q.2.1 _).prodMk (hasFDerivAt_id _)))
    have h5 : MDifferentiableAt 𝓘(ℝ, P) I (K q.1 q.2.1) q.2.2 :=
      (hK.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id)).contMDiff).mdifferentiable (by simp) q.2.2
    have h6 := mfderiv_comp q.2.2 (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H _)) h5
    have h7 := (DFunLike.congr_fun h6 v₃).symm.trans
      ((DFunLike.congr_fun (h4.hasMFDerivAt.mfderiv) v₃).trans h3)
    rw [hq ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).injective
      (h7.trans (map_zero _).symm) |>.trans (map_zero _).symm)]
    rfl
  obtain ⟨h, V, hV, hqV, hh, hhq⟩ := exists_contDiffOn_leftInverse_near hU₀ hqU hg hinj
  -- the velocity in the chart
  let h' (z : ℝ × ℝ × E) : ℝ × ℝ × P := (z.1, z.2.1, (h z).2.2)
  have hh' : ContDiffOn ℝ ∞ h' V :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.fst.contDiffOn.prodMk hh.snd.snd)
  let G (z : ℝ × ℝ × P) : E := fderiv ℝ κ z (1, 0, 0)
  have hG : ContDiffOn ℝ ∞ G U₀ := (hκ.fderiv_of_isOpen hU₀ (by simp)).clm_apply contDiffOn_const
  have hV' : IsOpen (V ∩ h' ⁻¹' U₀) := hh'.continuousOn.isOpen_inter_preimage hV hU₀
  let w (p : ℝ × ℝ × X) : E :=
    mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target (φ p.2.2) (G (h' (p.1, p.2.1, φ p.2.2)))
  let c (p : ℝ × ℝ × X) : ℝ × ℝ × E := (p.1, p.2.1, φ p.2.2)
  have hφ' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × ℝ × X => φ p.2.2) {p | p.2.2 ∈ φ.source} := by
    rw [hφ, extChartAt_source]
    exact contMDiffOn_extChartAt.comp contMDiff_snd.snd.contMDiffOn fun _ h => h
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ × ℝ × E) ∞ c
      {p | p.2.2 ∈ φ.source} :=
    contMDiff_fst.contMDiffOn.prodMk_space (contMDiff_snd.fst.contMDiffOn.prodMk_space hφ')
  have hGκ : ∀ z ∈ U₀, HasDerivAt (fun s => κ (s, z.2.1, z.2.2)) (G z) z.1 := fun z hz => by
    have h1 := (hκ.differentiableOn (by simp) z hz).differentiableAt (hU₀.mem_nhds hz)
    exact HasFDerivAt.comp_hasDerivAt (l := κ) (f := fun s => (s, z.2.1, z.2.2)) z.1 h1.hasFDerivAt
      ((hasDerivAt_id _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)))
  have hφs := contMDiffOn_extChartAt_symm (n := ∞) (I := I) (K q.1 q.2.1 q.2.2)
  have ho : IsOpen φ.target := isOpen_extChartAt_target _
  obtain ⟨N₁, hN₁, N', hN', hN⟩ := mem_nhds_prod_iff.1 hhq
  obtain ⟨N₂, hN₂, N₃, hN₃, hN'⟩ := mem_nhds_prod_iff.1 hN'
  refine ⟨w, {p | p.2.2 ∈ φ.source ∧ c p ∈ V ∩ h' ⁻¹' U₀ ∧ p.1 ∈ N₁ ∧ p.2.1 ∈ N₂}, ?_, N₃, hN₃,
    ?_, fun p hp x hx hpx => ?_, fun p hp h0 => ?_⟩
  · have h0 := hhq.self_of_nhds
    have h1 : ∀ᶠ p : ℝ × ℝ × X in 𝓝 (q.1, q.2.1, K q.1 q.2.1 q.2.2), p.2.2 ∈ φ.source :=
      (continuous_snd.snd.tendsto _).eventually_mem
        ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
    have h2 : c (q.1, q.2.1, K q.1 q.2.1 q.2.2) ∈ V ∩ h' ⁻¹' U₀ := by
      refine ⟨hqV, ?_⟩
      have h3 : h' (q.1, q.2.1, κ q) = q := by
        simp only [h', h0]
      exact mem_preimage.2 (h3.symm ▸ hqU)
    have h4 : ∀ᶠ p : ℝ × ℝ × X in 𝓝 (q.1, q.2.1, K q.1 q.2.1 q.2.2), p.1 ∈ N₁ :=
      (continuous_fst.tendsto _).eventually_mem hN₁
    have h5 : ∀ᶠ p : ℝ × ℝ × X in 𝓝 (q.1, q.2.1, K q.1 q.2.1 q.2.2), p.2.1 ∈ N₂ :=
      (continuous_snd.fst.tendsto _).eventually_mem hN₂
    exact h1.and (((hc.continuousOn.continuousAt h1).tendsto.eventually_mem
      (hV'.mem_nhds h2)).and (h4.and h5))
  · have h1 := hφs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, E).tangent ∞
        (fun p : ℝ × ℝ × X => (⟨φ p.2.2, G (h' (c p))⟩ : TangentBundle 𝓘(ℝ, E) E))
        {p | p.2.2 ∈ φ.source ∧ c p ∈ V ∩ h' ⁻¹' U₀ ∧ p.1 ∈ N₁ ∧ p.2.1 ∈ N₂} := by
      refine contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨hφ'.mono fun _ h => h.1, ?_⟩
      exact ((hG.comp (hh'.mono inter_subset_left) fun _ h => h.2).contMDiffOn.comp
        (hc.mono fun _ h => h.1) fun _ h => h.2.1)
    exact (h1.comp h2 fun p hp => φ.map_source hp.1).congr fun p hp =>
      congrArg (fun z => (⟨z, w p⟩ : TangentBundle I X)) (φ.left_inv hp.1).symm
  · have hz : (p.1, p.2.1, x) ∈ U₀ := mem_preimage.2 (hpx.symm ▸ hp.1)
    have h1 : h' (c p) = (p.1, p.2.1, x) := by
      have h2 : c p = (p.1, p.2.1, κ (p.1, p.2.1, x)) := by simp only [c, κ, hpx]
      have h3 : h (p.1, p.2.1, κ (p.1, p.2.1, x)) = (p.1, p.2.1, x) :=
        hN (show (p.1, p.2.1, x) ∈ N₁ ×ˢ N' from ⟨hp.2.2.1, hN' ⟨hp.2.2.2, hx⟩⟩)
      simp only [h2, h', h3]
    have h2 : φ p.2.2 = κ (p.1, p.2.1, x) := congrArg φ hpx.symm
    have h3 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (κ (p.1, p.2.1, x)) :=
      (hφs.contMDiffAt (ho.mem_nhds (φ.map_source hz))).mdifferentiableAt (by simp)
    have h4 := h3.hasMFDerivAt.comp p.1 (hGκ _ hz).hasFDerivAt.hasMFDerivAt
    have h5 : (fun s => K s p.2.1 x) =ᶠ[𝓝 p.1] φ.symm ∘ fun s => κ (s, p.2.1, x) := by
      have h6 : Continuous fun s : ℝ => (s, p.2.1, x) := by fun_prop
      filter_upwards [(hU₀.preimage h6).mem_nhds hz] with s hs
      exact (φ.left_inv hs).symm
    have h6 := (h4.congr_of_eventuallyEq h5).mfderiv
    rw [h6]
    change mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target (φ p.2.2) (G (h' (c p))) =
      mfderiv 𝓘(ℝ, E) I φ.symm (κ (p.1, p.2.1, x)) ((1 : ℝ) • G (p.1, p.2.1, x))
    rw [one_smul, h1, mfderivWithin_of_isOpen ho (φ.map_source hp.1), h2]
  · have h1 := (hGκ _ hp.2.1.2).unique ((hasDerivAt_const p.1 (κ (h' (c p)))).congr_of_eventuallyEq
      (Eventually.of_forall fun s => congrArg φ (h0 s _)))
    change mfderivWithin 𝓘(ℝ, E) I φ.symm φ.target (φ p.2.2) (G (h' (c p))) = 0
    rw [h1]
    exact map_zero _

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A field with the components one and zero along the times. -/
theorem contMDiffOn_timeField_of_snd {w : ℝ × ℝ × X → E} {U : Set (ℝ × ℝ × X)}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I.tangent ∞
      (fun p => (⟨p.2.2, w p⟩ : TangentBundle I X)) U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)).tangent ∞
      (fun p => (⟨p, ((1 : ℝ), (0 : ℝ), w p)⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (ℝ × ℝ × X))) U := by
  have h1 : ∀ a : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      fun s : ℝ => (⟨s, a⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := fun a => contMDiffOn_univ.1
    (contMDiffOn_tangentBundle_modelSpace_mk_iff.2 ⟨contMDiffOn_id, contMDiffOn_const⟩)
  have h2 := contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := X)
  have h3 := contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (I' := 𝓘(ℝ, ℝ).prod I) (M' := ℝ × X)
  exact h3.comp_contMDiffOn (((h1 1).comp contMDiff_fst).contMDiffOn.prodMk
    (h2.comp_contMDiffOn (((h1 0).comp contMDiff_snd.fst).contMDiffOn.prodMk hw)))

/-- The velocity of a proper family of embeddings, periodic in the point, extends to a smooth field
with the same bound, up to one. -/
theorem exists_familyField [T2Space X] [SigmaCompactSpace X]
    (hK : ContMDiff 𝓘(ℝ, ℝ × ℝ × P) I ∞ fun q : ℝ × ℝ × P => K q.1 q.2.1 q.2.2)
    (hi : ∀ s t x, Injective (mfderiv 𝓘(ℝ, P) I (K s t) x)) {c : P}
    (hc : ∀ s t x (k : ℤ), K s t (x + k • c) = K s t x)
    (hinj : ∀ s t x y, K s t x = K s t y → ∃ k : ℤ, x + k • c = y)
    (hprop : ∀ (Q : Set X) (r : ℝ), IsCompact Q → ∃ D : Set P, IsCompact D ∧ ∀ s t x, |s| ≤ r →
      |t| ≤ r → K s t x ∈ Q → ∃ k : ℤ, x + k • c ∈ D)
    {ρ : X → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ s t x, |deriv (fun s => ρ (K s t x)) s| ≤ C) :
    ∃ W : (p : ℝ × ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) p,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)).tangent ∞
        (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (ℝ × ℝ × X))) ∧
      (∀ p, (W p : ℝ × ℝ × E).1 = 1 ∧ (W p : ℝ × ℝ × E).2.1 = 0 ∧
        |mvfderiv I ρ p.2.2 (W p : ℝ × ℝ × E).2.2| ≤ C + 1) ∧
      (∀ p, (∀ s x, K s p.2.1 x = K p.1 p.2.1 x) → (W p : ℝ × ℝ × E).2.2 = 0) ∧
      ∀ s t x, (W (s, t, K s t x) : ℝ × ℝ × E).2.2 =
        mfderiv 𝓘(ℝ, ℝ) I (fun s => K s t x) s (1 : ℝ) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  let A (p : ℝ × ℝ × X) : Set (ℝ × ℝ × E) := {v | v.1 = 1 ∧ v.2.1 = 0 ∧
    |mvfderiv I ρ p.2.2 v.2.2| ≤ C + 1 ∧
    ((∀ s x, K s p.2.1 x = K p.1 p.2.1 x) → v.2.2 = 0) ∧
    ∀ x, K p.1 p.2.1 x = p.2.2 → v.2.2 = mfderiv 𝓘(ℝ, ℝ) I (fun s => K s p.2.1 x) p.1 (1 : ℝ)}
  have hA : ∀ p, Convex ℝ (A p) := fun p v hv v' hv' a b ha hb hab => by
    refine ⟨?_, ?_, ?_, fun h => ?_, fun x hx => ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, hv.1, hv'.1, smul_eq_mul, mul_one, hab]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, hv.2.1, hv'.2.1,
        smul_zero, add_zero]
    · have h1 : mvfderiv I ρ p.2.2 (a • v + b • v').2.2 =
          a * mvfderiv I ρ p.2.2 v.2.2 + b * mvfderiv I ρ p.2.2 v'.2.2 :=
        (map_add (mvfderiv I ρ p.2.2) (a • v.2.2) (b • v'.2.2)).trans (congrArg₂ _
          (map_smul (mvfderiv I ρ p.2.2) a v.2.2) (map_smul (mvfderiv I ρ p.2.2) b v'.2.2))
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hv.2.2.1, hv'.2.2.1, mul_le_mul_of_nonneg_left hv.2.2.1 ha,
        mul_le_mul_of_nonneg_left hv'.2.2.1 hb]
    · simp only [Prod.snd_add, Prod.smul_snd, hv.2.2.2.1 h, hv'.2.2.2.1 h, smul_zero, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd]
      rw [hv.2.2.2.2 x hx, hv'.2.2.2.2 x hx]
      exact Convex.combo_self hab _
  have hloc : ∀ p : ℝ × ℝ × X, ∃ U ∈ 𝓝 p, ∃ W : (p : ℝ × ℝ × X) →
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) p,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)).tangent ∞
        (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (ℝ × ℝ × X))) U ∧
      ∀ p ∈ U, W p ∈ A p := fun p => by
    by_cases hp : ∃ x, K p.1 p.2.1 x = p.2.2
    · obtain ⟨x₀, hx₀⟩ := hp
      obtain ⟨s₀, t₀, y₀⟩ := p
      obtain rfl : K s₀ t₀ x₀ = y₀ := hx₀
      obtain ⟨w, U, hU, V, hV, hw, hwK, hw0⟩ :=
        exists_local_familyVelocity hK (q := (s₀, t₀, x₀)) (hi s₀ t₀ x₀)
      have h1 := eventually_forall_mem_of_proper hK.continuous hc hprop
        (O := ⋃ k : ℤ, (fun x => x + k • c) ⁻¹' interior V) (isOpen_iUnion fun k =>
          isOpen_interior.preimage (continuous_id.add continuous_const)) (fun x k hx => by
            obtain ⟨j, hj⟩ := mem_iUnion.1 hx
            refine mem_iUnion.2 ⟨k + j, ?_⟩
            rwa [mem_preimage, add_smul, ← add_assoc]) (p := (s₀, t₀, K s₀ t₀ x₀)) fun x hx => by
            obtain ⟨k, hk⟩ := hinj s₀ t₀ x x₀ hx
            exact mem_iUnion.2 ⟨k, mem_preimage.2 (hk ▸ mem_interior_iff_mem_nhds.2 hV)⟩
      have h2 : ∀ᶠ p in 𝓝 (s₀, t₀, K s₀ t₀ x₀), |mvfderiv I ρ p.2.2 (w p)| ≤ C + 1 := by
        have h3 := ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)).comp
          (hρ.contMDiff_tangentMap (m := ∞) (by simp))).continuous.comp_continuousOn hw.continuousOn
        have h4 : |mvfderiv I ρ (K s₀ t₀ x₀) (w (s₀, t₀, K s₀ t₀ x₀))| < C + 1 := by
          have h5 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => K s t₀ x₀) s₀ :=
            (hK.comp (contDiff_id.prodMk (contDiff_const.prodMk
              contDiff_const)).contMDiff).mdifferentiable (by simp) s₀
          have h6 : HasFDerivAt (fun s => ρ (K s t₀ x₀)) ((mvfderiv I ρ (K s₀ t₀ x₀)).comp
              (mfderiv 𝓘(ℝ, ℝ) I (fun s => K s t₀ x₀) s₀) : ℝ →L[ℝ] ℝ) s₀ :=
            hasMFDerivAt_iff_hasFDerivAt.1 ((hρ.mdifferentiable (by simp)
              (K s₀ t₀ x₀)).hasMFDerivAt.comp s₀ h5.hasMFDerivAt)
          have h7 := hv s₀ t₀ x₀
          rw [h6.hasDerivAt.deriv] at h7
          rw [hwK _ (mem_of_mem_nhds hU) x₀ (mem_of_mem_nhds hV) rfl]
          exact h7.trans_lt (lt_add_one C)
        exact ((h3.continuousAt hU).abs.eventually_lt_const h4).mono fun p hp => hp.le
      refine ⟨_, inter_mem hU (h1.and h2), fun p => ((1 : ℝ), (0 : ℝ), w p),
        (contMDiffOn_timeField_of_snd hw).mono inter_subset_left, fun p hp => ⟨rfl, rfl, hp.2.2,
          hw0 p hp.1, fun x hx => ?_⟩⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hp.2.1 x hx)
      have h3 := hwK p hp.1 (x + k • c) (interior_subset hk) ((hc _ _ _ _).trans hx)
      have h4 : (fun s => K s p.2.1 (x + k • c)) = fun s => K s p.2.1 x :=
        funext fun s => hc s _ x k
      exact h4 ▸ h3
    · have h1 := eventually_forall_mem_of_proper hK.continuous hc hprop isOpen_empty
        (fun x k hx => hx) (p := p) fun x hx => hp ⟨x, hx⟩
      refine ⟨_, h1, fun p => ((1 : ℝ), (0 : ℝ), (0 : E)), ?_, fun p hp => ⟨rfl, rfl, ?_,
        fun _ => rfl, fun x hx => (hp x hx).elim⟩⟩
      · exact contMDiff_timeField.contMDiffOn
      · exact (congrArg abs (map_zero (mvfderiv I ρ p.2.2))).trans_le (by simpa using by linarith)
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (F_fiber := ℝ × ℝ × E)
    (fun p : ℝ × ℝ × X => TangentSpace (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) p) A hA fun p => hloc p
  exact ⟨W, W.contMDiff, fun p => ⟨(hW p).1, (hW p).2.1, (hW p).2.2.1⟩, fun p => (hW p).2.2.2.1,
    fun s t x => (hW _).2.2.2.2 x rfl⟩

/-- **The isotopy of a family of embeddings.** -/
theorem exists_isotopy_of_family [T2Space X] [SigmaCompactSpace X]
    (hK : ContMDiff 𝓘(ℝ, ℝ × ℝ × P) I ∞ fun q : ℝ × ℝ × P => K q.1 q.2.1 q.2.2)
    (hi : ∀ s t x, Injective (mfderiv 𝓘(ℝ, P) I (K s t) x)) {c : P}
    (hc : ∀ s t x (k : ℤ), K s t (x + k • c) = K s t x)
    (hinj : ∀ s t x y, K s t x = K s t y → ∃ k : ℤ, x + k • c = y)
    (hprop : ∀ (Q : Set X) (r : ℝ), IsCompact Q → ∃ D : Set P, IsCompact D ∧ ∀ s t x, |s| ≤ r →
      |t| ≤ r → K s t x ∈ Q → ∃ k : ℤ, x + k • c ∈ D)
    {ρ : X → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρc : ∀ r, IsCompact (ρ ⁻¹' Iic r)) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ s t x, |deriv (fun s => ρ (K s t x)) s| ≤ C) :
    ∃ ψ : ℝ → X ≃ₘ^∞⟮I, I⟯ X, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × X => ψ p.1 p.2) ∧
      IsProperMap (fun p : ℝ × X => (p.1, ψ p.1 p.2)) ∧
      (∀ t, (∀ s x, K s t x = K 0 t x) → ∀ y, ψ t y = y) ∧ ∀ t x, ψ t (K 0 t x) = K 1 t x := by
  obtain ⟨W, hW, hW1, hW0, hWK⟩ := exists_familyField hK hi hc hinj hprop hρ hC hv
  let ρ' (p : ℝ × X) : ℝ := p.1 ^ 2 + ρ p.2
  have hρ' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ ρ' :=
    (contMDiff_fst.pow 2).add (hρ.comp contMDiff_snd)
  have hρ'c : ∀ r, IsCompact (ρ' ⁻¹' Iic r) := fun r => by
    refine (isCompact_Icc.prod (hρc r)).of_isClosed_subset (s := Icc (-(|r| + 1)) (|r| + 1) ×ˢ _)
      (isClosed_Iic.preimage hρ'.continuous) fun p hp => ?_
    have h1 : p.1 ^ 2 + ρ p.2 ≤ r := hp
    have h2 := hρ0 p.2
    exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [abs_nonneg r, le_abs_self r])
      (by positivity)), mem_preimage.2 (mem_Iic.2 (by nlinarith [sq_nonneg p.1]))⟩
  have hd : ∀ p : ℝ × ℝ × X, |mvfderiv (𝓘(ℝ, ℝ).prod I) ρ' p.2 (W p : ℝ × ℝ × E).2| ≤ C + 1 := by
    intro p
    have h1 := ((hasDerivAt_pow 2 p.2.1).hasFDerivAt.hasMFDerivAt.comp p.2
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p.2)).add
      ((hρ.mdifferentiable (by simp) p.2.2).hasMFDerivAt.comp p.2
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) p.2))
    have h2 : mvfderiv (𝓘(ℝ, ℝ).prod I) ρ' p.2 (W p : ℝ × ℝ × E).2 =
        (W p : ℝ × ℝ × E).2.1 • (((2 : ℕ) : ℝ) * p.2.1 ^ (2 - 1)) +
          mvfderiv I ρ p.2.2 (W p : ℝ × ℝ × E).2.2 :=
      DFunLike.congr_fun h1.mfderiv (W p : ℝ × ℝ × E).2
    rw [h2, (hW1 p).2.1, zero_smul, zero_add]
    exact (hW1 p).2.2
  obtain ⟨ψ, hψ0, hψ, hψW, -, hψf⟩ :=
    exists_isotopy_of_proper_timeField hW (fun p => (hW1 p).1) hρ' hρ'c hd
  have h1 : ∀ s p, (ψ s p).1 = p.1 := fun s p => by
    have h2 : ∀ s, HasDerivAt (fun s => (ψ s p).1) 0 s := fun s => by
      have h3 : HasFDerivAt (fun s => (ψ s p).1) ((ContinuousLinearMap.fst ℝ ℝ E).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × E)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (W (s, ψ s p) : ℝ × ℝ × E)))) s :=
        hasMFDerivAt_iff_hasFDerivAt.1 ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (ψ s p)).comp s
          ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod I) (s, ψ s p)).comp s (hψW p s)))
      refine h3.hasDerivAt.congr_deriv ?_
      change ((1 : ℝ) • (W (s, ψ s p) : ℝ × ℝ × E)).2.1 = 0
      rw [one_smul, (hW1 _).2.1]
    have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
      (fun s => (h2 s).deriv) s 0
    rw [h3, hψ0]
    rfl
  have h2 : ∀ s t x, ψ s (t, K 0 t x) = (t, K s t x) := fun s t x => by
    have h3 : IsMIntegralCurve (fun s => (s, t, K s t x)) W := fun s => by
      have h4 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => K s t x) s :=
        (hK.comp (contDiff_id.prodMk (contDiff_const.prodMk
          contDiff_const)).contMDiff).mdifferentiable (by simp) s
      refine ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ))
        (I' := 𝓘(ℝ, ℝ)) t s).prodMk h4.hasMFDerivAt)).congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_)
      change ((1 : ℝ), (0 : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun s => K s t x) s (1 : ℝ)) =
        (1 : ℝ) • (W (s, t, K s t x) : ℝ × ℝ × E)
      rw [one_smul]
      exact Prod.ext (hW1 _).1.symm (Prod.ext (hW1 _).2.1.symm (hWK s t x).symm)
    have h4 := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hW.of_le (by simp))
      (hψW (t, K 0 t x)) h3 (by rw [hψ0]; rfl)
    exact congrArg Prod.snd (congrFun h4 s)
  have h3 : ∀ s p, ((ψ s).symm p).1 = p.1 := fun s p => by
    rw [← h1 s ((ψ s).symm p), (ψ s).apply_symm_apply]
  have h4 : ∀ s t y, (t, (ψ s (t, y)).2) = ψ s (t, y) := fun s t y =>
    Prod.ext (h1 s (t, y)).symm rfl
  have h5 : ∀ s t y, (t, ((ψ s).symm (t, y)).2) = (ψ s).symm (t, y) := fun s t y =>
    Prod.ext (h3 s (t, y)).symm rfl
  let θ (t : ℝ) : X ≃ₘ^∞⟮I, I⟯ X :=
    { toFun := fun y => (ψ 1 (t, y)).2
      invFun := fun y => ((ψ 1).symm (t, y)).2
      left_inv := fun y => by simp only [h4, (ψ 1).symm_apply_apply]
      right_inv := fun y => by simp only [h5, (ψ 1).apply_symm_apply]
      contMDiff_toFun := contMDiff_snd.comp
        ((ψ 1).contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun := contMDiff_snd.comp
        ((ψ 1).symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }
  refine ⟨θ, contMDiff_snd.comp (ψ 1).contMDiff, ?_, fun t ht y => ?_, fun t x => ?_⟩
  · have h6 : (fun p : ℝ × X => (p.1, θ p.1 p.2)) = (ψ 1).toHomeomorph :=
      funext fun p => h4 1 p.1 p.2
    rw [h6]
    exact (ψ 1).toHomeomorph.isProperMap
  · refine congrArg Prod.snd (hψf (t, y) (fun s => Prod.ext (hW1 _).2.1 (hW0 _ fun s' x => ?_)) 1)
    exact (ht s' x).trans (ht s x).symm
  · exact congrArg Prod.snd (h2 1 t x)

end Manifold
