/-
The limit over the body of one cluster of branch values.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PointMove
import Canon.Lemmas.StableMappingClass.Moduli.Compact.SheetLimit
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The limit over the body of a cluster

Along an ultrafilter, Riemann surfaces `E D` carry maps `F D` to the plane which over every compact
part of the plane minus finitely many points `p i` are eventually coverings with `d` sheets, and
points `c i D` tend to the `p i`.  In the limit they give one compact Riemann surface `X` with a
function `φ`, and maps `h D` of its parts away from finitely many centres into `E D`, almost
conformal, which read `F D` in the coordinates round the centres as the exact parameters of the
ends of the plane minus the points `c i D`.

## Main definitions

* `StableMappingClass.Moduli.bodySet`: the plane without neighbourhoods of the ends.

## Main results

* `StableMappingClass.Moduli.exists_body`: the limit with the maps.
-/

open Set Function Metric Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The plane without the discs of radius `ρ t` round the points `c i` and without what lies at
distance `R / t` or more from zero. -/
def bodySet {ι : Type*} (c : ι → ℂ) (ρ R t : ℝ) : Set ℂ :=
  {w | ‖w‖ < R / t ∧ ∀ i, ρ * t < ‖w - c i‖}

/-- The body is open. -/
theorem isOpen_bodySet {ι : Type*} [Finite ι] (c : ι → ℂ) (ρ R t : ℝ) :
    IsOpen (bodySet c ρ R t) := by
  have : bodySet c ρ R t = ball 0 (R / t) ∩ ⋂ i, {w | ρ * t < ‖w - c i‖} := by
    ext w
    simp [bodySet]
  rw [this]
  exact isOpen_ball.inter (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

variable {X M : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace M]
  [ChartedSpace ℂ M]

/-- A holomorphic local diffeomorphism has dilatation zero. -/
theorem hasDilatationLE_of_isLocalDiffeomorphAt {f : X → M} {x : X}
    (hf : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x) : HasDilatationLE f {x} 0 := by
  refine hasDilatationLE_of_leftInverse (g := hf.localInverse) le_rfl ?_ ?_ ?_
  · rintro _ rfl
    exact hf.contMDiffAt.mdifferentiableAt (by simp)
  · rintro _ rfl
    exact hf.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  · rintro _ rfl
    exact hf.localInverse_eventuallyEq_left

variable [RiemannSurface X] [RiemannSurface M]

/-- A holomorphic map is once differentiable as a map of real surfaces. -/
theorem contMDiffAt_real_of_contMDiffAt {f : X → M} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf)
  exact ((contMDiffOn_real_of_mdifferentiableOn hUo fun y hy =>
    ((hU y hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt).of_le
      (by exact_mod_cast le_top)).contMDiffAt (hUo.mem_nhds hxU)

/-- If `F ∘ h` is `τ ∘ φ` near `x`, with `F` and `φ` holomorphic local diffeomorphisms and `τ` a
map of the plane of dilatation at most `ε`, then `h` is `C¹` at `x` of dilatation at most `ε`. -/
theorem contMDiffAt_and_hasDilatationLE_of_comp_eq {h : X → M} {φ : X → ℂ} {F : M → ℂ}
    {τ : ℂ → ℂ} {x : X} {ε : ℝ} (hφ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω F (h x)) (hτ : ContDiff ℝ 1 τ)
    (hdil : HasDilatationLE τ univ ε) (hh : ContinuousAt h x)
    (he : ∀ᶠ y in 𝓝 x, F (h y) = τ (φ y)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x ∧ HasDilatationLE h {x} ε := by
  set G := hF.localInverse
  have heq : h =ᶠ[𝓝 x] G ∘ τ ∘ φ := by
    filter_upwards [hh.eventually hF.localInverse_eventuallyEq_left, he] with y hy hy'
    rw [comp_apply, comp_apply, ← hy']
    exact hy.symm
  have hx : τ (φ x) = F (h x) := he.self_of_nhds.symm
  have hG : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω G (τ (φ x)) :=
    hx ▸ ⟨G, hF.localInverse_mem_source, fun _ _ => rfl⟩
  have c1 := contMDiffAt_real_of_contMDiffAt hφ.contMDiffAt
  have c2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 τ (φ x) := hτ.contMDiff.contMDiffAt
  have c3 := contMDiffAt_real_of_contMDiffAt hG.contMDiffAt
  have c21 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (τ ∘ φ) x := c2.comp x c1
  have c : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (G ∘ τ ∘ φ) x := ContMDiffAt.comp x c3 c21
  refine ⟨c.congr_of_eventuallyEq heq, fun y hy L hL => ?_⟩
  obtain rfl : y = x := hy
  have h1 : HasDilatationLE (τ ∘ φ) {y} ε := by
    have := HasDilatationLE.comp (K := {y}) (ε := 0) (δ := ε) (hdil.mono (subset_univ _) le_rfl)
      (hasDilatationLE_of_isLocalDiffeomorphAt hφ)
      (fun z hz => by rw [hz]; exact c1.mdifferentiableAt one_ne_zero)
      (fun z hz => by rw [hz]; exact c2.mdifferentiableAt one_ne_zero) (by simp)
    simpa using this
  have h2 := HasDilatationLE.comp (k := G) (δ := 0)
    (by rw [image_singleton]; exact hasDilatationLE_of_isLocalDiffeomorphAt hG) h1
    (fun z hz => by rw [hz]; exact c21.mdifferentiableAt one_ne_zero)
    (fun z hz => by rw [hz]; exact c3.mdifferentiableAt one_ne_zero) (by simp)
  rw [heq.mfderiv_eq] at hL
  simpa using h2 y rfl L hL

/-- The compact closure of a body and the maps moving the points: a translation near each point
maps the body round `p` onto that round `c`. -/
theorem image_bodySet_of_translation {ι : Type*} {p c : ι → ℂ} {ρ R t : ℝ} (τ : ℂ ≃ₜ ℂ)
    (hρ : 0 ≤ ρ) (hR : 0 < R) (ht : t ∈ Ioo (0 : ℝ) 1) (hin : ∀ i, ‖p i‖ + 2 * ρ ≤ R)
    (htr : ∀ i, ∀ w ∈ closedBall (p i) ρ, τ w = w + (c i - p i))
    (hid : ∀ w, (∀ i, 2 * ρ ≤ ‖w - p i‖) → τ w = w) :
    τ '' bodySet p ρ R t = bodySet c ρ R t := by
  have hfar : ∀ w, R / t ≤ ‖w‖ → τ w = w := fun w hw => hid w fun i => by
    have : R ≤ ‖w‖ := le_trans (by rw [le_div_iff₀ ht.1]; nlinarith [ht.2]) hw
    linarith [hin i, norm_sub_norm_le w (p i)]
  have hout : ∀ w, R / t ≤ ‖τ w‖ ↔ R / t ≤ ‖w‖ := fun w => by
    refine ⟨fun h => ?_, fun h => by rwa [hfar w h]⟩
    rwa [← τ.injective (hfar _ h)]
  have hin' : ∀ i w, ‖τ w - c i‖ ≤ ρ * t ↔ ‖w - p i‖ ≤ ρ * t := fun i w => by
    have hρt : ρ * t ≤ ρ := mul_le_of_le_one_right hρ ht.2.le
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : τ w - (c i - p i) ∈ closedBall (p i) ρ := by
        rw [mem_closedBall, dist_eq_norm, show τ w - (c i - p i) - p i = τ w - c i by ring]
        exact h.trans hρt
      have := τ.injective (show τ (τ w - (c i - p i)) = τ w by rw [htr i _ h']; ring)
      rw [← this, show τ w - (c i - p i) - p i = τ w - c i by ring]
      exact h
    · rw [htr i w (mem_closedBall.2 (by rw [dist_eq_norm]; exact h.trans hρt)),
        show w + (c i - p i) - c i = w - p i by ring]
      exact h
  have key : ∀ w, τ w ∈ bodySet c ρ R t ↔ w ∈ bodySet p ρ R t := fun w => by
    simp only [bodySet, mem_ofPred_eq, ← not_le, hout, hin']
  ext z
  obtain ⟨w, rfl⟩ := τ.surjective z
  rw [τ.injective.mem_set_image, key]

/-- A covering with `d` sheets of the plane near a compact set stays one when the plane is moved
a little. -/
theorem eventually_isCoveringMapOn_invFun_comp {α : Type*} {l : Filter α} {E : α → Type*}
    [∀ D, TopologicalSpace (E D)] (F : ∀ D, E D → ℂ) {V : Set ℂ} (hV : IsOpen V) {d : ℕ}
    (hF : ∀ K ⊆ V, IsCompact K → ∀ᶠ D in l, IsCoveringMapOn (F D) K ∧
      ∀ z ∈ K, (F D ⁻¹' {z}).encard = d)
    (T : α → ℂ → ℂ)
    (hT : ∀ δ > (0 : ℝ), ∀ᶠ D in l, ∃ τ : ℂ ≃ₜ ℂ, ⇑τ = T D ∧ ∀ w, ‖τ w - w‖ ≤ δ)
    {K : Set ℂ} (hKV : K ⊆ V) (hK : IsCompact K) :
    ∀ᶠ D in l, IsCoveringMapOn (fun x => invFun (T D) (F D x)) K ∧
      ∀ z ∈ K, ((fun x => invFun (T D) (F D x)) ⁻¹' {z}).encard = d := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  filter_upwards [hT δ hδ, hF _ hδV hK.cthickening] with D ⟨τ, hτT, hτ⟩ ⟨hcov, hd⟩
  have hinv : ∀ x, invFun (T D) (F D x) = τ.symm (F D x) := fun x => by
    rw [← hτT]
    exact congrFun (invFun_eq_of_injective_of_rightInverse τ.injective τ.apply_symm_apply) _
  have hsub : τ '' K ⊆ cthickening δ K := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_cthickening_of_dist_le _ w δ K hw (by rw [dist_eq_norm]; exact hτ w)
  refine ⟨?_, fun z hz => ?_⟩
  · have := (hcov.mono hsub).homeomorph_comp τ.symm
    rw [Homeomorph.symm_symm, τ.injective.preimage_image] at this
    rwa [funext hinv]
  · rw [funext hinv, ← hd (τ z) (hsub (mem_image_of_mem τ hz))]
    congr 1
    ext x
    simp [τ.symm_apply_eq]

/-- **The limit over the body of a cluster.**  There are a compact Riemann surface `X` with a
function `φ` and finitely many coordinate discs, in which `φ` is `p i + ρ uᵏ` or `R / uᵏ`, and
maps `h D` from `X` to `E D`, such that for all `t` and `ε`, eventually, off the closed discs
`|uᵏ| ≤ t` the map `h D` is an almost conformal embedding onto the preimage of the body round the
points `c i D` and reads `F D` in each coordinate as the same parameter at these points. -/
theorem exists_body {α : Type*} (l : Ultrafilter α) {E : α → Type*}
    [∀ D, TopologicalSpace (E D)] [∀ D, ChartedSpace ℂ (E D)] [∀ D, RiemannSurface (E D)]
    [∀ D, Nonempty (E D)] (F : ∀ D, E D → ℂ) {ι : Type*} [Finite ι] [DecidableEq ι] (p : ι → ℂ)
    (c : ι → α → ℂ) (hc : ∀ i, Tendsto (c i) l (𝓝 (p i))) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : Pairwise (Disjoint on fun i => closedBall (p i) (2 * ρ))) {R : ℝ} (hR : 0 < R)
    (hin : ∀ i, ‖p i‖ + 2 * ρ ≤ R) {d : ℕ} (hd0 : 0 < d)
    (hF : ∀ K ⊆ (range p)ᶜ, IsCompact K → ∀ᶠ D in l, IsCoveringMapOn (F D) K ∧
      (∀ z ∈ K, (F D ⁻¹' {z}).encard = d) ∧
      ∀ x, F D x ∈ K → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (F D) x) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (φ : X → ℂ) (m : ℕ) (o : Fin m → Option ι) (k : Fin m → ℕ)
      (z : Fin m → OpenPartialHomeomorph X ℂ) (h : ∀ D, X → E D),
      (∀ a, 0 < k a) ∧
      (∀ a, z a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ (z a).target = ball 0 1) ∧
      Pairwise (Disjoint on fun a => (z a).source) ∧
      (∀ x, x ∉ range (fun a => (z a).symm 0) →
        IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x ∧ φ x ∉ range p) ∧
      (∀ a, ∀ u ∈ ring 0 1, φ ((z a).symm u) = endValue p (fun _ => ρ) R (o a) (u ^ k a)) ∧
      (∀ e, ∑ a with o a = e, k a = d) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ᶠ D in l,
        ∀ U, U = (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h D) U ∧ InjOn (h D) U ∧ HasDilatationLE (h D) U ε ∧
        (∀ W ⊆ U, IsOpen W → IsOpen (h D '' W)) ∧
        h D '' U = F D ⁻¹' bodySet (fun i => c i D) ρ R t ∧
        ∀ a u, ‖u‖ < 1 → t < ‖u‖ ^ k a → F D (h D ((z a).symm u)) =
          endValue (fun i => c i D) (fun _ => ρ) R (o a) (u ^ k a) := by
  classical
  have := Fintype.ofFinite ι
  have hV : IsOpen (range p)ᶜ := (finite_range p).isClosed.isOpen_compl
  obtain ⟨T, hT⟩ := exists_pointMove p hρ hp
  have hmove : ∀ ε > (0 : ℝ), ∀ᶠ D in l, ∃ τ : ℂ ≃ₜ ℂ, ⇑τ = T (fun i => c i D) ∧
      ContDiff ℝ ∞ τ ∧ HasDilatationLE τ univ ε ∧
      (∀ i, ∀ w ∈ closedBall (p i) ρ, τ w = w + (c i D - p i)) ∧
      (∀ w, (∀ i, 2 * ρ ≤ ‖w - p i‖) → τ w = w) ∧ ∀ w, ‖τ w - w‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hT ε hε
    filter_upwards [eventually_all.2 fun i => (hc i).eventually (closedBall_mem_nhds (p i) hδ)]
      with D hD
    exact hδ' _ fun i => by simpa [dist_eq_norm] using hD i
  -- the limit covering
  obtain ⟨Y, tY, q, e, hT2, hloc, hcov, hrange, hd, hlim⟩ :=
    exists_sheetLimit l hV d (fun D x => invFun (T fun i => c i D) (F D x))
      fun K hK hKc => eventually_isCoveringMapOn_invFun_comp F hV
        (fun K' h1 h2 => (hF K' h1 h2).mono fun D h => ⟨h.1, h.2.1⟩) _
        (fun δ hδ => (hmove δ hδ).mono fun D ⟨τ, h1, _, _, _, _, h6⟩ => ⟨τ, h1, h6⟩) hK hKc
  let _ := hloc.pullbackChartedSpace (H := ℂ)
  have := hloc.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : RiemannSurface Y := { toIsManifold := ‹_›, toT2Space := hT2 }
  have hqd := hloc.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω
  obtain ⟨z₀, hz₀⟩ : ((range p)ᶜ).Nonempty :=
    nonempty_compl.2 fun h => absurd (h ▸ finite_range p) infinite_univ
  have : Nonempty Y := ⟨((encard_ne_zero (s := q ⁻¹' {z₀})).1
    (by rw [hd z₀ hz₀]; exact_mod_cast hd0.ne')).some⟩
  obtain ⟨X, tX, cX, rX, hX, j, m, o, k, z, hj, hjd, hk, hz, hzd, hz0, hzcov, hzq, hzend, hsum⟩ :=
    exists_compactCover hqd p hrange hcov hd (ρ := fun _ => ρ) (fun _ => hρ)
      (fun i i' hii' => (hp hii').mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)))
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))) hR
      fun i => by linarith [hin i]
  let φ : X → ℂ := extend j q fun _ => 0
  let h : ∀ D, X → E D := fun D => extend j (e D) fun _ => Classical.arbitrary _
  have hφj : ∀ y, φ (j y) = q y := fun y => hj.injective.extend_apply _ _ y
  have hhj : ∀ D y, h D (j y) = e D y := fun D y => hj.injective.extend_apply _ _ y
  have hnot : ∀ x, x ∉ range (fun a => (z a).symm 0) → x ∈ range j := fun x hx =>
    (eq_univ_iff_forall.1 hzcov x).resolve_right hx
  have hφd : ∀ y, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ (j y) := fun y => by
    have h1 : (hjd y).localInverse (j y) = y :=
      (hjd y).localInverse_left_inv (hjd y).localInverse_mem_target
    have hinv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (hjd y).localInverse (j y) :=
      ⟨(hjd y).localInverse, (hjd y).localInverse_mem_source, fun _ _ => rfl⟩
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ hinv (h1.symm ▸ hqd y)) ?_
    filter_upwards [(hjd y).localInverse_eventuallyEq_right] with x hx
    have hx' : j ((hjd y).localInverse x) = x := hx
    conv_rhs => rw [← hx', hφj]
    rfl
  refine ⟨X, tX, cX, rX, hX, φ, m, o, k, z, h, hk, hz, hzd, fun x hx => ?_, fun a u hu => ?_,
    hsum, fun t ht ε hε => ?_⟩
  · obtain ⟨y, rfl⟩ := hnot x hx
    exact ⟨hφd y, hφj y ▸ hrange (mem_range_self y)⟩
  · obtain ⟨y, hy, hqy⟩ := hzq a u hu
    rw [← hy, hφj, hqy]
  -- the body
  set U := (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ with hUdef
  set B := bodySet p ρ R t
  have hsep : ∀ e, ∀ w ∈ endValue p (fun _ => ρ) R e '' {w | w ≠ 0 ∧ ‖w‖ ≤ t}, w ∉ B := by
    rintro (_ | i) _ ⟨w, ⟨hw0, hw⟩, rfl⟩ ⟨h1, h2⟩
    · simp only [endValue, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at h1
      rw [div_lt_div_iff_of_pos_left hR (norm_pos_iff.2 hw0) ht.1] at h1
      linarith
    · have := h2 i
      simp only [endValue, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ] at this
      nlinarith [mul_le_mul_of_nonneg_left hw hρ.le]
  have hUB : U = j '' (q ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      rw [hUdef, mem_compl_iff, mem_iUnion, not_exists] at hx
      have hxc : x ∉ range (fun a => (z a).symm 0) := by
        rintro ⟨a, rfl⟩
        exact hx a ⟨0, ⟨by simp, by simp [(hk a).ne', ht.1.le]⟩, rfl⟩
      obtain ⟨y, rfl⟩ := hnot x hxc
      refine ⟨y, ?_, rfl⟩
      by_contra hy
      obtain ⟨e, hye⟩ : ∃ e, q y ∈ endSet p (fun _ => ρ) R e := by
        by_cases h1 : ‖q y‖ < R / t
        · obtain ⟨i, hi⟩ : ∃ i, ¬ρ * t < ‖q y - p i‖ := not_forall.1 fun h2 => hy ⟨h1, h2⟩
          refine ⟨some i, mem_ball.2 ?_, fun h => hrange (mem_range_self y) ⟨i, h.symm⟩⟩
          rw [dist_eq_norm]
          nlinarith [not_lt.1 hi, ht.2]
        · refine ⟨none, lt_of_lt_of_le ?_ (not_lt.1 h1)⟩
          rw [lt_div_iff₀ ht.1]
          nlinarith [ht.2]
      obtain ⟨a, rfl, ha⟩ := hzend e y hye
      set u := z a (j y)
      have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 ((hz a).2 ▸ (z a).map_source ha)
      have huz : (z a).symm u = j y := (z a).left_inv ha
      have hu0 : u ≠ 0 := fun h0 => hz0 a (by rw [← h0, huz]; exact mem_range_self y)
      obtain ⟨y', hy', hqy⟩ := hzq a u ⟨norm_pos_iff.2 hu0, hu1⟩
      obtain rfl : y' = y := hj.injective (hy'.trans huz)
      refine hx a ⟨u, ⟨hu1, not_lt.1 fun hlt => hy ?_⟩, huz⟩
      rw [mem_preimage, hqy]
      cases hoa : o a with
      | none =>
        refine ⟨?_, fun i => ?_⟩
        · simp only [endValue, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
            norm_pow]
          exact div_lt_div_of_pos_left hR ht.1 hlt
        · rw [hoa] at hye hqy
          have : R < ‖q y'‖ := hye
          rw [hqy] at this
          nlinarith [hin i, norm_sub_norm_le (endValue p (fun _ => ρ) R none (u ^ k a)) (p i),
            mul_le_of_le_one_right hρ.le ht.2.le]
      | some i =>
        have hlt1 : ‖u ^ k a‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg u) hu1 (hk a).ne'
        refine ⟨?_, fun i' => ?_⟩
        · simp only [endValue]
          refine lt_of_le_of_lt (norm_add_le _ _) ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, lt_div_iff₀ ht.1]
          have h3 : ‖p i‖ + ρ * ‖u ^ k a‖ < R := by
            nlinarith [hin i, mul_lt_mul_of_pos_left hlt1 hρ]
          nlinarith [norm_nonneg (p i), mul_nonneg hρ.le (norm_nonneg (u ^ k a)), ht.2]
        · simp only [endValue]
          rcases eq_or_ne i' i with rfl | hii
          · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hρ, norm_pow]
            exact mul_lt_mul_of_pos_left hlt hρ
          · have h2 : (p i + ρ * u ^ k a) ∉ closedBall (p i') (2 * ρ) := fun h' =>
              disjoint_left.1 (hp hii.symm) (by
                rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
                nlinarith [mul_lt_mul_of_pos_left hlt1 hρ]) h'
            rw [mem_closedBall, dist_eq_norm, not_le] at h2
            nlinarith [ht.2]
    · rintro ⟨y, hy, rfl⟩
      rw [hUdef, mem_compl_iff, mem_iUnion, not_exists]
      rintro a ⟨u, ⟨hu1, hut⟩, hu⟩
      have hu0 : u ≠ 0 := fun h0 => hz0 a (by rw [← h0, hu]; exact mem_range_self y)
      obtain ⟨y', hy', hqy⟩ := hzq a u ⟨norm_pos_iff.2 hu0, hu1⟩
      obtain rfl : y' = y := hj.injective (hy'.trans hu)
      exact hsep (o a) _ ⟨u ^ k a, ⟨pow_ne_zero _ hu0, by rwa [norm_pow]⟩, hqy.symm⟩ hy
  have hUo : IsOpen (q ⁻¹' B) := (isOpen_bodySet _ _ _ _).preimage hloc.continuous
  set K := closedBall (0 : ℂ) (R / t) \ ⋃ i, ball (p i) (ρ * t)
  have hBK : B ⊆ K := fun w hw => ⟨mem_closedBall_zero_iff.2 hw.1.le, fun h' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    rw [mem_ball, dist_eq_norm] at hi
    linarith [hw.2 i]⟩
  have hKV : K ⊆ (range p)ᶜ := by
    rintro w hw ⟨i, rfl⟩
    exact hw.2 (mem_iUnion.2 ⟨i, mem_ball_self (mul_pos hρ ht.1)⟩)
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  obtain ⟨W, hWo, hKW, hWV, hW⟩ := hlim K hKV hKc
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_cthickening_subset_open hV hKV
  filter_upwards [hW, hmove (min ε δ) (lt_min hε hδ), hF _ hδV hKc.cthickening]
    with D ⟨hec, hei, hesurj, hecomm, heopen⟩ ⟨τ, hτT, hτc, hτdil, hτtr, hτid, hτnear⟩
      ⟨_, _, hFreg⟩ U' hU'
  subst hU'
  have hinv : ∀ x, invFun (T fun i => c i D) (F D x) = τ.symm (F D x) := fun x => by
    rw [← hτT]
    exact congrFun (invFun_eq_of_injective_of_rightInverse τ.injective τ.apply_symm_apply) _
  have hFe : ∀ y ∈ q ⁻¹' W, F D (e D y) = τ (q y) := fun y hy => by
    rw [← hecomm y hy, hinv, τ.apply_symm_apply]
  have hBW : q ⁻¹' B ⊆ q ⁻¹' W := preimage_mono (hBK.trans hKW)
  have himg : h D '' U = e D '' (q ⁻¹' B) := by
    rw [hUB, image_image]
    exact image_congr fun y _ => hhj D y
  have hcore : ∀ y ∈ q ⁻¹' B, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h D) (j y) ∧
      HasDilatationLE (h D) {j y} ε := by
    intro y hy
    have hec' : ContinuousAt (e D) y :=
      hec.continuousAt ((hWo.preimage hloc.continuous).mem_nhds (hBW hy))
    have hhc : ContinuousAt (h D) (j y) := by
      rw [← hj.continuousAt_iff]
      exact hec'.congr (Eventually.of_forall fun y' => (hhj D y').symm)
    have hev : ∀ᶠ x in 𝓝 (j y), F D (h D x) = τ (φ x) := by
      rw [← hj.map_nhds_eq, eventually_map]
      filter_upwards [(hWo.preimage hloc.continuous).mem_nhds (hBW hy)] with y' hy'
      rw [hhj, hφj, hFe y' hy']
    have hreg : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (F D) (h D (j y)) := by
      rw [hhj]
      refine hFreg _ ?_
      rw [hFe y (hBW hy)]
      exact mem_cthickening_of_dist_le _ (q y) δ K (hBK hy)
        (by rw [dist_eq_norm]; exact (hτnear _).trans (min_le_right _ _))
    refine (contMDiffAt_and_hasDilatationLE_of_comp_eq (hφd y) hreg
      (hτc.of_le (by exact_mod_cast le_top)) hτdil hhc hev).imp_right fun h' => ?_
    exact h'.mono subset_rfl (min_le_left _ _)
  refine ⟨?_, ?_, ?_, fun W' hW' hW'o => ?_, ?_, fun a u hu1 hut => ?_⟩
  · rw [hUB]
    rintro _ ⟨y, hy, rfl⟩
    exact (hcore y hy).1.contMDiffWithinAt
  · rw [hUB]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hyy
    rw [hhj, hhj] at hyy
    rw [hei (hBW hy) (hBW hy') hyy]
  · rw [hUB]
    rintro _ ⟨y, hy, rfl⟩ L hL
    exact (hcore y hy).2 _ rfl L hL
  · rw [show h D '' W' = e D '' (j ⁻¹' W') by
      rw [show W' = j '' (j ⁻¹' W') from (image_preimage_eq_of_subset ((hW'.trans hUB.subset).trans
        (image_subset_range _ _))).symm, image_image, preimage_image_eq _ hj.injective]
      exact image_congr fun y _ => hhj D y]
    refine heopen _ (fun y hy => hBW ?_) (hW'o.preimage hj.continuous)
    obtain ⟨y', hy', he⟩ := hUB.subset (hW' hy)
    rwa [← hj.injective he]
  · rw [himg, ← image_bodySet_of_translation τ hρ.le hR ht hin hτtr hτid]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨q y, hy, (hFe y (hBW hy)).symm⟩
    · rintro ⟨w, hw, hwx⟩
      have hxW : x ∈ (fun x => invFun (T fun i => c i D) (F D x)) ⁻¹' W := by
        rw [mem_preimage, hinv, ← hwx, τ.symm_apply_apply]
        exact hKW (hBK hw)
      rw [← hesurj] at hxW
      obtain ⟨y, hy, rfl⟩ := hxW
      refine ⟨y, ?_, rfl⟩
      rw [hFe y hy] at hwx
      rwa [mem_preimage, ← τ.injective hwx]
  · have hu0 : u ≠ 0 := fun h0 => by
      simp [h0, zero_pow (hk a).ne', ht.1.not_gt] at hut
    obtain ⟨y, hy, hqy⟩ := hzq a u ⟨norm_pos_iff.2 hu0, hu1⟩
    have hyU : j y ∈ U := by
      rw [hUdef, mem_compl_iff, mem_iUnion, not_exists]
      rintro b ⟨v, ⟨hv1, hvt⟩, hv⟩
      have hzb : ∀ c w, ‖w‖ < 1 → w ∈ (z c).target := fun c w hw =>
        (hz c).2.symm ▸ mem_ball_zero_iff.2 hw
      have hya : j y ∈ (z a).source := hy ▸ (z a).map_target (hzb a u hu1)
      have hyb : j y ∈ (z b).source := hv ▸ (z b).map_target (hzb b v hv1)
      obtain rfl : b = a := by_contra fun hba => disjoint_left.1 (hzd hba) hyb hya
      rw [hy] at hv
      rw [(z b).symm.injOn (hzb b v hv1) (hzb b u hu1) hv] at hvt
      linarith
    obtain ⟨y', hy', he⟩ := hUB.subset hyU
    obtain rfl := hj.injective he
    rw [← hy, hhj, hFe y' (hBW hy'), hqy]
    cases o a with
    | none =>
      refine hτid _ fun i => ?_
      have h1 : R < ‖endValue p (fun _ => ρ) R none (u ^ k a)‖ := by
        simp only [endValue, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_pow]
        rw [lt_div_iff₀ (pow_pos (norm_pos_iff.2 hu0) _)]
        exact mul_lt_of_lt_one_right hR (pow_lt_one₀ (norm_nonneg u) hu1 (hk a).ne')
      linarith [hin i, norm_sub_norm_le (endValue p (fun _ => ρ) R none (u ^ k a)) (p i)]
    | some i =>
      rw [hτtr i]
      · simp only [endValue]
        ring
      · simp only [endValue, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_pow]
        exact mul_le_of_le_one_right hρ.le (pow_le_one₀ (norm_nonneg u) hu1.le)

end StableMappingClass.Moduli
