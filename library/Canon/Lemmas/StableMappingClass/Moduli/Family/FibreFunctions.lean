/-
Functions with simple poles on a fibre as solutions of the gluing system of an atlas.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Family.DiscAtlas
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreSlice
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Geometry.Manifold.Complex

/-!
# Fibre functions and their numerators

On a fibre near the centre of a disc atlas, a function with at most simple poles at the sections
is the same as a solution of the gluing system: on each disc it is the solution divided by the
factor of the disc.  A function is zero when the values of its numerators at the centres vanish,
provided every component of the fibre contains a centre which is not a pole.

## Main definitions

* `StableMappingClass.Moduli.DiscAtlas.IsFibre`, `DiscAtlas.IsNumer`
* `StableMappingClass.Moduli.DiscAtlas.IsFibre.centres`

## Main results

* `StableMappingClass.Moduli.DiscAtlas.IsNumer.solves`
* `StableMappingClass.Moduli.DiscAtlas.IsFibre.exists_mem_polarFunctions`
* `StableMappingClass.Moduli.DiscAtlas.IsFibre.eq_zero_of_centres`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.DiscAtlas

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  {E : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace V E]
  {σ : Type*} {π : E → P} {s : σ → P → E} {b₀ : P} {ι : Type*} {A : DiscAtlas V π s b₀ ι}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {i : X → E} {b : P} {q : σ → X} {G : X → ℂ} {H H' : ι → ℂ → ℂ} {ρ : ℝ}
  {κ : Type*} {node : κ → X × X}

/-- The surface `X` is mapped by `i` onto the fibre over `b`, the points `q` to the sections. -/
structure IsFibre (A : DiscAtlas V π s b₀ ι) (i : X → E) (b : P) (q : σ → X) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) i
  injective : Function.Injective i
  immersive : ∀ x, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) i x)
  range_eq : range i = π ⁻¹' {b}
  apply_pole : ∀ j, i (q j) = s j b
  mem_ball : b ∈ ball b₀ A.radius

/-- `H` is on every disc the function `G` times the factor of the disc. -/
def IsNumer (A : DiscAtlas V π s b₀ ι) (i : X → E) (q : σ → X) (ρ : ℝ) (G : X → ℂ)
    (H : ι → ℂ → ℂ) : Prop :=
  (∀ α, DifferentiableOn ℂ (H α) (ball 0 ρ)) ∧
    ∀ α x, i x ∈ (A.chart α).source → (A.chart α (i x)).1 ∈ ball (0 : ℂ) ρ → x ∉ range q →
      H α (A.chart α (i x)).1 = A.factor α (A.chart α (i x)).1 * G x

omit [T2Space E] [TopologicalSpace X] [ChartedSpace ℂ X] in
theorem IsNumer.mono {ρ' : ℝ} (h : A.IsNumer i q ρ G H) (hρ : ρ' ≤ ρ) : A.IsNumer i q ρ' G H :=
  ⟨fun α => (h.1 α).mono (ball_subset_ball hρ),
    fun α x hx hz hne => h.2 α x hx (ball_subset_ball hρ hz) hne⟩

namespace IsFibre

variable (hF : A.IsFibre i b q)
include hF

omit [T2Space E] in
theorem proj (x : X) : π (i x) = b :=
  hF.range_eq.subset (mem_range_self x)

omit [T2Space E] in
theorem snd_chart {α : ι} {x : X} (hx : i x ∈ (A.chart α).source) :
    A.chart α (i x) = ((A.chart α (i x)).1, b - b₀) :=
  Prod.ext rfl (by rw [A.snd_eq α _ hx, hF.proj])

omit [T2Space E] in
theorem sub_mem_ball : b - b₀ ∈ ball (0 : P) A.radius := by
  simpa [dist_eq_norm] using hF.mem_ball

omit [T2Space E] in
/-- A point of the fibre in a disc is a pole only at the centre. -/
theorem eq_zero_of_eq_pole {α : ι} {j : σ} (hx : i (q j) ∈ (A.chart α).source) :
    A.pole α = some j ∧ (A.chart α (i (q j))).1 = 0 := by
  rw [hF.apply_pole] at hx ⊢
  have hp : A.pole α = some j := by_contra fun h => A.avoid α j h b hF.mem_ball hx
  exact ⟨hp, by rw [(A.centre_mem α j hp b hF.mem_ball).2]⟩

omit [T2Space E] in
/-- The point of the fibre with given coordinate in a disc. -/
theorem exists_point (α : ι) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ x, i x = (A.chart α).symm (z, b - b₀) ∧ i x ∈ (A.chart α).source ∧
      A.chart α (i x) = (z, b - b₀) := by
  have ht := A.target_subset α (mk_mem_prod hz hF.sub_mem_ball)
  obtain ⟨hπ, -⟩ := A.proj_symm (α := α) hz hF.sub_mem_ball
  obtain ⟨x, hx⟩ := hF.range_eq.superset
    (show (A.chart α).symm (z, b - b₀) ∈ π ⁻¹' {b} by simpa using hπ)
  exact ⟨x, hx, hx ▸ (A.chart α).map_target ht, by rw [hx, (A.chart α).right_inv ht]⟩

omit [T2Space E] in
theorem pole_injective : Function.Injective q := by
  intro j k h
  obtain ⟨α, hα⟩ := A.exists_pole j
  have hmem : i (q k) ∈ (A.chart α).source := by
    rw [← h, hF.apply_pole]
    exact (A.centre_mem α j hα b hF.mem_ball).1
  exact Option.some.inj (hα.symm.trans (hF.eq_zero_of_eq_pole hmem).1)

omit [T2Space E] in
/-- Numerators of one function agree on their discs. -/
theorem numer_unique (h : A.IsNumer i q ρ G H) (h' : A.IsNumer i q ρ G H') (hρ : ρ ≤ 1)
    (α : ι) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) : H α z = H' α z := by
  have key : ∀ w ∈ ball (0 : ℂ) ρ, w ≠ 0 → H α w = H' α w := by
    intro w hw hw0
    obtain ⟨x, -, hxs, hxe⟩ := hF.exists_point α (ball_subset_ball hρ hw)
    have hxw : (A.chart α (i x)).1 = w := by rw [hxe]
    have hne : x ∉ range q := fun ⟨j, hj⟩ => by
      have h0 := (hF.eq_zero_of_eq_pole (hj.symm ▸ hxs : i (q j) ∈ _)).2
      rw [hj, hxw] at h0
      exact hw0 h0
    have h1 := h.2 α x hxs (hxw.symm ▸ hw) hne
    have h2 := h'.2 α x hxs (hxw.symm ▸ hw) hne
    rw [hxw] at h1 h2
    rw [h1, h2]
  rcases eq_or_ne z 0 with rfl | hz0
  · have hc : ∀ {K : ι → ℂ → ℂ}, A.IsNumer i q ρ G K →
        Tendsto (K α) (𝓝[≠] 0) (𝓝 (K α 0)) := fun hK =>
      ((hK.1 α).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hc h) ((hc h').congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
      with w hw hwb
    exact (key w hwb hw).symm
  · exact key z hz hz0

variable [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] [Nonempty X]

/-- The disc coordinate on the fibre. -/
theorem exists_coordinate (α : ι) : ∃ ψ : OpenPartialHomeomorph X ℂ,
    ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ ψ.source = i ⁻¹' (A.chart α).source ∧
      (∀ x, ψ x = (A.chart α (i x)).1) ∧ ball (0 : ℂ) 1 ⊆ ψ.target ∧
      ∀ z ∈ ball (0 : ℂ) 1, i (ψ.symm z) = (A.chart α).symm (z, b - b₀) := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_sliceChart (A.mdifferentiableOn α)
    (A.mdifferentiableOn_symm α) (A.snd_eq α) hF.mdifferentiable hF.injective hF.immersive
    hF.range_eq
  have hsub : ball (0 : ℂ) 1 ⊆ ψ.target := fun z hz => by
    rw [h4]
    exact A.target_subset α (mk_mem_prod hz hF.sub_mem_ball)
  exact ⟨ψ, h1, h2, h3, hsub, fun z hz => h5 z (hsub hz)⟩

/-- A function with simple poles has numerators. -/
theorem exists_isNumer (hG : G ∈ polarFunctions node q) :
    ∃ H, A.IsNumer i q 1 G H := by
  have hone : ∀ α, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
      ∀ x, i x ∈ (A.chart α).source → (A.chart α (i x)).1 ∈ ball (0 : ℂ) 1 → x ∉ range q →
        h (A.chart α (i x)).1 = A.factor α (A.chart α (i x)).1 * G x := by
    intro α
    obtain ⟨ψ, hψ, hsrc, hcoe, htgt, hsymm⟩ := hF.exists_coordinate α
    have hself : ∀ x, i x ∈ (A.chart α).source → ψ.symm (ψ x) = x := fun x hx =>
      ψ.left_inv (hsrc.symm ▸ hx)
    have hpole : ∀ w ∈ ball (0 : ℂ) 1, ∀ j, ψ.symm w = q j → A.pole α = some j ∧ w = 0 := by
      intro w hw j hj
      have hs : i (q j) ∈ (A.chart α).source := by
        rw [← hj, hsymm w hw]
        exact (A.chart α).map_target (A.target_subset α (mk_mem_prod hw hF.sub_mem_ball))
      obtain ⟨h1, h2⟩ := hF.eq_zero_of_eq_pole hs
      rw [← hcoe, ← hj, ψ.right_inv (htgt hw)] at h2
      exact ⟨h1, h2⟩
    rcases hp : A.pole α with _ | j
    · refine ⟨G ∘ ψ.symm, polarFunctions.differentiableOn_comp_symm hG hψ htgt
        (fun w hw ⟨j, hj⟩ => nomatch hp.symm.trans (hpole w hw j hj.symm).1), fun x hx _ _ => ?_⟩
      rw [← hcoe, Function.comp_apply, hself x hx]
      simp [factor, hp]
    · obtain ⟨hs, hc⟩ := A.centre_mem α j hp b hF.mem_ball
      have hqs : q j ∈ ψ.source := by rw [hsrc, mem_preimage, hF.apply_pole]; exact hs
      have hq0 : ψ (q j) = 0 := by rw [hcoe, hF.apply_pole, hc]
      obtain ⟨h, hh, heq⟩ := polarFunctions.exists_eq_div hG hψ hqs (U := ball 0 1) isOpen_ball
        (by rw [hq0]; exact mem_ball_self one_pos) htgt
        (fun w hw hne ⟨k, hk⟩ => hne (by rw [hq0]; exact (hpole w hw k hk.symm).2))
      refine ⟨h, hh, fun x hx hz hne => ?_⟩
      rw [← hcoe] at hz ⊢
      have hne0 : ψ x ≠ ψ (q j) := fun h0 => hne ⟨j, (ψ.injOn (hsrc.symm ▸ hx) hqs h0).symm⟩
      have h1 := heq _ hz hne0
      rw [hself x hx, hq0, sub_zero] at h1
      rw [h1]
      rw [hq0] at hne0
      simp [factor, hp, mul_div_cancel₀ _ hne0]
  choose h hh heq using hone
  exact ⟨h, hh, heq⟩

omit [T2Space E] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] [Nonempty X] in
/-- Numerators solve the gluing system. -/
theorem solves (h : A.IsNumer i q ρ G H) (hρ : ρ ≤ 1) : A.system.Solves ρ (b - b₀) H := by
  refine ⟨h.1, fun k z hk hz hm => ?_⟩
  obtain ⟨x, hxi, hxs, hxe⟩ := hF.exists_point k.1 (ball_subset_ball hρ hz)
  have hk2 : i x ∈ (A.chart k.2).source := hxi ▸ hk.2
  have hmap : A.system.map k (z, b - b₀) = (A.chart k.2 (i x)).1 := by rw [hxi]; rfl
  by_cases hkk : k.1 = k.2
  · have hzz : A.system.map k (z, b - b₀) = z := by rw [hmap, ← hkk, hxe]
    change H k.1 z = A.system.coef k (z, b - b₀) * H k.2 (A.system.map k (z, b - b₀)) + 0
    rw [hzz, show A.system.coef k (z, b - b₀) = 1 from if_pos hkk, hkk, one_mul, add_zero]
  have hne : x ∉ range q := fun ⟨j, hj⟩ => hkk (A.pole_injective _ _ j
    (hF.eq_zero_of_eq_pole (hj.symm ▸ hxs : i (q j) ∈ _)).1
    (hF.eq_zero_of_eq_pole (hj.symm ▸ hk2 : i (q j) ∈ _)).1)
  have hf : A.factor k.2 (A.chart k.2 (i x)).1 ≠ 0 := by
    refine A.factor_ne_zero hk2 (by rw [hF.proj]; exact hF.mem_ball) fun j hj => hne ⟨j, ?_⟩
    rw [hF.proj, ← hF.apply_pole] at hj
    exact (hF.injective hj).symm
  have h1 := h.2 k.1 x hxs (by rw [hxe]; exact hz) hne
  have h2 := h.2 k.2 x hk2 (hmap ▸ hm) hne
  rw [hxe] at h1
  change H k.1 z = A.system.coef k (z, b - b₀) * H k.2 (A.system.map k (z, b - b₀)) + 0
  rw [add_zero, h1, hmap, h2, show A.system.coef k (z, b - b₀) =
    A.factor k.1 z / A.factor k.2 (A.system.map k (z, b - b₀)) from if_neg hkk, hmap]
  field_simp

/-- The values at the centres of the numerators of the functions with simple poles. -/
def centres : polarFunctions node q →ₗ[ℂ] (ι → ℂ) where
  toFun G α := (hF.exists_isNumer G.2).choose α 0
  map_add' F G := funext fun α => by
    refine hF.numer_unique (hF.exists_isNumer (F + G).2).choose_spec
      (H' := fun β z => (hF.exists_isNumer F.2).choose β z + (hF.exists_isNumer G.2).choose β z)
      ⟨fun β => ((hF.exists_isNumer F.2).choose_spec.1 β).add
        ((hF.exists_isNumer G.2).choose_spec.1 β), fun β x hx hz hne => ?_⟩ le_rfl α
      (mem_ball_self one_pos)
    dsimp only
    rw [(hF.exists_isNumer F.2).choose_spec.2 β x hx hz hne,
      (hF.exists_isNumer G.2).choose_spec.2 β x hx hz hne, ← mul_add]
    rfl
  map_smul' c G := funext fun α => by
    refine hF.numer_unique (hF.exists_isNumer (c • G).2).choose_spec
      (H' := fun β z => c * (hF.exists_isNumer G.2).choose β z)
      ⟨fun β => ((hF.exists_isNumer G.2).choose_spec.1 β).const_mul c,
        fun β x hx hz hne => ?_⟩ le_rfl α (mem_ball_self one_pos)
    dsimp only
    rw [(hF.exists_isNumer G.2).choose_spec.2 β x hx hz hne, mul_left_comm]
    rfl

theorem centres_eq (hρ : 0 < ρ) (hρ' : ρ ≤ 1) {G : polarFunctions node q} {H : ι → ℂ → ℂ}
    (h : A.IsNumer i q ρ G H) (α : ι) : hF.centres G α = H α 0 :=
  hF.numer_unique ((hF.exists_isNumer G.2).choose_spec.mono hρ') h hρ' α (mem_ball_self hρ)

variable [IsEmpty κ] [Finite σ] [T2Space X]

/-- A solution gives a function with simple poles with these numerators. -/
theorem exists_mem_polarFunctions (hρ : 1 / 2 ≤ ρ) (hρ' : ρ ≤ 1)
    (hH : A.system.Solves ρ (b - b₀) H) :
    ∃ G : polarFunctions node q, A.IsNumer i q ρ G H := by
  classical
  choose β hβ hβ' using fun x => A.cover (i x) (by rw [hF.proj]; exact hF.mem_ball)
  let G : X → ℂ := fun x =>
    if x ∈ range q then 0 else H (β x) (A.chart (β x) (i x)).1 /
      A.factor (β x) (A.chart (β x) (i x)).1
  have hG : A.IsNumer i q ρ G H := by
    refine ⟨hH.1, fun α x hx hz hne => ?_⟩
    simp only [G, if_neg hne]
    have hf : ∀ γ, i x ∈ (A.chart γ).source → A.factor γ (A.chart γ (i x)).1 ≠ 0 := fun γ hγ => by
      refine A.factor_ne_zero hγ (by rw [hF.proj]; exact hF.mem_ball) fun j hj => hne ⟨j, ?_⟩
      rw [hF.proj, ← hF.apply_pole] at hj
      exact (hF.injective hj).symm
    by_cases hα : α = β x
    · subst hα
      field_simp [hf _ (hβ x)]
    set z := (A.chart α (i x)).1
    have he : (A.chart α).symm (z, b - b₀) = i x := by
      rw [← hF.snd_chart hx, (A.chart α).left_inv hx]
    have hmap : A.system.map (α, β x) (z, b - b₀) = (A.chart (β x) (i x)).1 := by rw [← he]; rfl
    have h := hH.2 (α, β x) z ⟨⟨ball_subset_ball hρ' hz, hF.sub_mem_ball⟩,
      show (A.chart α).symm (z, b - b₀) ∈ _ from he.symm ▸ hβ x⟩ hz
      (hmap.symm ▸ ball_subset_ball hρ (hβ' x))
    rw [add_zero, show A.system.coef (α, β x) (z, b - b₀) =
      A.factor α z / A.factor (β x) (A.system.map (α, β x) (z, b - b₀)) from if_neg hα, hmap] at h
    rw [show H α z = _ from h]
    change A.factor α z / _ * H (β x) _ = _
    ring
  have hGq : ∀ j, G (q j) = 0 := fun j => if_pos (mem_range_self j)
  have hne_nhds : ∀ x, x ∉ range q → ∀ᶠ y in 𝓝 x, y ∉ range q := fun x hx =>
    (finite_range q).isClosed.isOpen_compl.mem_nhds hx
  refine ⟨⟨G, fun x hx => ?_, hGq, fun j => ?_, fun k => isEmptyElim k⟩, hG⟩
  · obtain ⟨ψ, hψ, hsrc, hcoe, -, -⟩ := hF.exists_coordinate (β x)
    have hxs : x ∈ ψ.source := hsrc.symm ▸ hβ x
    set z := ψ x
    have hz : z ∈ ball (0 : ℂ) ρ := by
      rw [show z = _ from hcoe x]; exact ball_subset_ball hρ (hβ' x)
    have hf : A.factor (β x) z ≠ 0 := by
      rw [show z = _ from hcoe x]
      refine A.factor_ne_zero (hβ x) (by rw [hF.proj]; exact hF.mem_ball) fun j hj => hx ⟨j, ?_⟩
      rw [hF.proj, ← hF.apply_pole] at hj
      exact (hF.injective hj).symm
    have hd : DifferentiableAt ℂ (fun w => H (β x) w / A.factor (β x) w) z :=
      ((hH.1 _ z hz).differentiableAt (isOpen_ball.mem_nhds hz)).div
        ((A.differentiable_factor _) z) hf
    have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((fun w => H (β x) w / A.factor (β x) w) ∘ ψ) x :=
      (mdifferentiableAt_iff_differentiableAt.2 hd).comp x
        ((contMDiffAt_of_mem_maximalAtlas hψ hxs).mdifferentiableAt (by simp))
    refine (hm.congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [hne_nhds x hx, ψ.open_source.mem_nhds hxs,
      (ψ.continuousAt hxs).preimage_mem_nhds (isOpen_ball.mem_nhds hz),
      (ψ.continuousAt hxs).preimage_mem_nhds
        (((A.differentiable_factor _).continuous.isOpen_preimage _ isOpen_ne).mem_nhds hf)]
      with y hy hys hyz hyf
    have h1 := hG.2 (β x) y (hsrc.subset hys) (hcoe y ▸ hyz) hy
    rw [← hcoe] at h1
    change G y = H (β x) (ψ y) / A.factor (β x) (ψ y)
    rw [h1, mul_div_cancel_left₀ _ hyf]
  · obtain ⟨α, hα⟩ := A.exists_pole j
    obtain ⟨ψ, hψ, hsrc, hcoe, -, -⟩ := hF.exists_coordinate α
    obtain ⟨hs, hc⟩ := A.centre_mem α j hα b hF.mem_ball
    have hqs : q j ∈ ψ.source := by rw [hsrc, mem_preimage, hF.apply_pole]; exact hs
    have hq0 : ψ (q j) = 0 := by rw [hcoe, hF.apply_pole, hc]
    set χ := chartAt ℂ (q j)
    have hρ0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self (by linarith)
    have hχ : DifferentiableAt ℂ (χ ∘ ψ.symm) 0 := by
      rw [← hq0]
      refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (ψ (q j)) ?_
        ((contMDiffAt_symm_of_mem_maximalAtlas hψ (ψ.map_source hqs)).mdifferentiableAt (by simp)))
      rw [ψ.left_inv hqs]
      exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) _)
        (mem_chart_source ℂ _)).mdifferentiableAt (by simp)
    have hψt : Tendsto ψ (𝓝 (q j)) (𝓝 0) := hq0 ▸ (ψ.continuousAt hqs).tendsto
    have h1 := (hχ.isBigO_sub.comp_tendsto hψt).mono nhdsWithin_le_nhds (l := 𝓝[≠] q j)
    have h2 : (fun x => ψ x * G x) =O[𝓝[≠] q j] fun _ => (1 : ℂ) := by
      refine ((((hH.1 α).continuousOn.continuousAt (isOpen_ball.mem_nhds hρ0)).tendsto.comp
        hψt).mono_left nhdsWithin_le_nhds).isBigO_one ℂ |>.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hqs),
        mem_nhdsWithin_of_mem_nhds (hψt (isOpen_ball.mem_nhds hρ0))] with y hy hys hyz
      have hyq : y ∉ range q := fun ⟨k, hk⟩ => hy (by
        have h := (hF.eq_zero_of_eq_pole (hk.symm ▸ (hsrc.subset hys) : i (q k) ∈ _)).1
        rw [hα] at h
        rw [← hk, Option.some.inj h]
        rfl)
      have h := hG.2 α y (hsrc.subset hys) (hcoe y ▸ hyz) hyq
      rw [← hcoe] at h
      simpa [factor, hα] using h
    refine ((h1.mul (Asymptotics.isBigO_refl G _)).congr' ?_ EventuallyEq.rfl).trans
      (h2.congr_left fun x => by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hqs)] with y hys
    simp only [Function.comp_apply, ψ.left_inv hys]
    rw [← hq0, ψ.left_inv hqs]

omit [IsEmpty κ] in
/-- A function whose numerators vanish at all centres vanishes, when every component of the fibre
has a centre which is not a pole. -/
theorem eq_zero_of_centres (hmeet : ∀ x : X, ∃ α, A.pole α = none ∧
      ∃ y ∈ connectedComponent x, i y ∈ (A.chart α).source ∧ (A.chart α (i y)).1 = 0)
    {G : polarFunctions node q} (hG : hF.centres G = 0) : G = 0 := by
  classical
  obtain ⟨H, hH⟩ := hF.exists_isNumer G.2
  have h0 : ∀ α, H α 0 = 0 := fun α => by rw [← hF.centres_eq one_pos le_rfl hH, hG]; rfl
  choose αp hαp using A.exists_pole
  let G' : X → ℂ := fun x => if h : x ∈ range q then deriv (H (αp h.choose)) 0 else (G : X → ℂ) x
  have hG' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G' := by
    intro x
    by_cases hx : x ∈ range q
    · obtain ⟨j, rfl⟩ := hx
      obtain ⟨ψ, hψ, hsrc, hcoe, -, -⟩ := hF.exists_coordinate (αp j)
      obtain ⟨hs, hc⟩ := A.centre_mem _ j (hαp j) b hF.mem_ball
      have hqs : q j ∈ ψ.source := by rw [hsrc, mem_preimage, hF.apply_pole]; exact hs
      have hq0 : ψ (q j) = 0 := by rw [hcoe, hF.apply_pole, hc]
      have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (dslope (H (αp j)) 0 ∘ ψ) (q j) :=
        (mdifferentiableAt_iff_differentiableAt.2 (((Complex.differentiableOn_dslope
          (ball_mem_nhds 0 one_pos)).2 (hH.1 _)).differentiableAt
            (by rw [hq0]; exact ball_mem_nhds 0 one_pos))).comp (q j)
          ((contMDiffAt_of_mem_maximalAtlas hψ hqs).mdifferentiableAt (by simp))
      refine hm.congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hqs,
        (ψ.continuousAt hqs).preimage_mem_nhds (by rw [hq0]; exact ball_mem_nhds 0 one_pos)]
        with y hys hyz
      change G' y = dslope (H (αp j)) 0 (ψ y)
      by_cases hy : y ∈ range q
      · obtain ⟨k, rfl⟩ := hy
        have h := hF.eq_zero_of_eq_pole (α := αp j) (j := k) (hsrc.subset hys)
        have hkj : k = j := Option.some.inj ((h.1.symm.trans (hαp j)))
        subst hkj
        have hch : (mem_range_self (f := q) k).choose = k :=
          hF.pole_injective (mem_range_self (f := q) k).choose_spec
        simp only [G', dif_pos (mem_range_self k), hch, hq0, dslope_same]
      · have hψy : ψ y ≠ 0 := fun h => hy ⟨j, (ψ.injOn hys hqs (h.trans hq0.symm)).symm⟩
        have h := hH.2 (αp j) y (hsrc.subset hys) (hcoe y ▸ hyz) hy
        rw [← hcoe] at h
        simp only [G', dif_neg hy]
        rw [dslope_of_ne _ hψy, slope_def_field, h0, sub_zero, sub_zero, h]
        simp [factor, hαp, hψy]
    · obtain ⟨α, hα, hα'⟩ := A.cover (i x) (by rw [hF.proj]; exact hF.mem_ball)
      refine ((G.2.1 x hx).mdifferentiableAt ?_).congr_of_eventuallyEq ?_
      · exact (Set.Finite.isClosed (Set.finite_range q)).isOpen_compl.mem_nhds hx
      · filter_upwards [(Set.Finite.isClosed (Set.finite_range q)).isOpen_compl.mem_nhds hx]
          with y hy
        exact dif_neg hy
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ range q
  · obtain ⟨j, rfl⟩ := hx
    exact G.2.2.1 j
  obtain ⟨α, hα, y, hy, hys, hy0⟩ := hmeet x
  have hyq : y ∉ range q := fun ⟨j, hj⟩ => by
    have h := (hF.eq_zero_of_eq_pole (hj.symm ▸ hys : i (q j) ∈ _)).1
    rw [hα] at h
    simp at h
  have hxy : G' x = G' y :=
    hG'.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent hy
  have hGy := hH.2 α y hys (by rw [hy0]; exact mem_ball_self one_pos) hyq
  rw [hy0, h0] at hGy
  simp only [factor, hα, Option.isSome_none, Bool.false_eq_true, if_false, one_mul] at hGy
  simp only [G', dif_neg hx, dif_neg hyq] at hxy
  rw [hxy, ← hGy]
  rfl

end IsFibre

end StableMappingClass.Moduli.DiscAtlas
