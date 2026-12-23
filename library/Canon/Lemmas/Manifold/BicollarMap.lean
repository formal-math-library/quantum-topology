/-
Moving the points of a two-sided collar along the collar direction.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Reparametrising a two-sided collar

A two-sided collar in a manifold `W` is an injective local diffeomorphism `B : S × ℝ → W` with
`S` compact; its image is a tubular neighbourhood of the hypersurface `B (S × {0})`.  A function
`ψ` of the real line which is the identity outside a bounded interval moves the points of the
collar along the collar direction, `B (x, t) ↦ B (x, ψ t)`, and leaves the rest of `W` fixed.

## Main definitions

* `Manifold.bicollarMap B ψ : W → W`: the map described above.

## Main results

* `Manifold.bicollarMap_apply`: `bicollarMap B ψ (B (x, t)) = B (x, ψ t)`.
* `Manifold.injective_bicollarMap`: injectivity, for injective `ψ`.
* `Manifold.contMDiff_bicollarMap_family`: for a smooth family `ψ u` of functions which are the
  identity outside `[-a, a]`, the map `(u, w) ↦ bicollarMap B (ψ u) w` is smooth.
* `Manifold.injective_mfderiv_bicollarMap`: the differential is injective at every point when
  the derivative of `ψ` does not vanish.
-/

open scoped ContDiff Topology Manifold
open Set Filter Function

noncomputable section

namespace Manifold

section Algebra

variable {S : Type*} {W : Type*} {B : S × ℝ → W} {ψ φ : ℝ → ℝ}

open Classical in
/-- The self-map of `W` which moves the points of the two-sided collar `B` along the collar
direction: `B (x, t)` goes to `B (x, ψ t)`, and the points outside the collar stay fixed. -/
def bicollarMap (B : S × ℝ → W) (ψ : ℝ → ℝ) (w : W) : W :=
  if h : ∃ q, B q = w then B (h.choose.1, ψ h.choose.2) else w

/-- On the collar, the map moves `B (x, t)` to `B (x, ψ t)`. -/
theorem bicollarMap_apply (hinj : Injective B) (ψ : ℝ → ℝ) (q : S × ℝ) :
    bicollarMap B ψ (B q) = B (q.1, ψ q.2) := by
  have h : ∃ q', B q' = B q := ⟨q, rfl⟩
  have hq : h.choose = q := hinj h.choose_spec
  unfold bicollarMap
  rw [dif_pos h, hq]

/-- Outside the collar, the map is the identity. -/
theorem bicollarMap_of_notMem_range {w : W} (hw : w ∉ range B) (ψ : ℝ → ℝ) :
    bicollarMap B ψ w = w := by
  unfold bicollarMap
  rw [dif_neg]
  rintro ⟨q, rfl⟩
  exact hw ⟨q, rfl⟩

/-- The map fixes the collar points whose height is fixed by the function. -/
theorem bicollarMap_apply_of_eq (hinj : Injective B) {q : S × ℝ} (h : ψ q.2 = q.2) :
    bicollarMap B ψ (B q) = B q := by
  rw [bicollarMap_apply hinj, h]

/-- If `ψ` fixes the points of absolute value at least `a`, the map fixes every point outside
the part `B (S × [-a, a])` of the collar. -/
theorem bicollarMap_of_notMem_image (hinj : Injective B) {a : ℝ}
    (ha : ∀ t, a ≤ |t| → ψ t = t) {w : W} (hw : w ∉ B '' (univ ×ˢ Icc (-a) a)) :
    bicollarMap B ψ w = w := by
  by_cases h : w ∈ range B
  · obtain ⟨q, rfl⟩ := h
    apply bicollarMap_apply_of_eq hinj
    apply ha
    by_contra hq
    rw [not_le, abs_lt] at hq
    exact hw ⟨q, ⟨mem_univ _, hq.1.le, hq.2.le⟩, rfl⟩
  · exact bicollarMap_of_notMem_range h ψ

/-- The map for the identity function is the identity. -/
theorem bicollarMap_id (hinj : Injective B) : bicollarMap B id = id := by
  funext w
  by_cases hw : w ∈ range B
  · obtain ⟨q, rfl⟩ := hw
    rw [bicollarMap_apply hinj]
    rfl
  · rw [bicollarMap_of_notMem_range hw]
    rfl

/-- The map for an injective function is injective. -/
theorem injective_bicollarMap (hinj : Injective B) (hψ : Injective ψ) :
    Injective (bicollarMap B ψ) := by
  intro w w' h
  by_cases hw : w ∈ range B <;> by_cases hw' : w' ∈ range B
  · obtain ⟨q, rfl⟩ := hw
    obtain ⟨q', rfl⟩ := hw'
    rw [bicollarMap_apply hinj, bicollarMap_apply hinj] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h)
    rw [Prod.ext h1 (hψ h2)]
  · obtain ⟨q, rfl⟩ := hw
    rw [bicollarMap_apply hinj, bicollarMap_of_notMem_range hw'] at h
    exact absurd ⟨_, h⟩ hw'
  · obtain ⟨q', rfl⟩ := hw'
    rw [bicollarMap_apply hinj, bicollarMap_of_notMem_range hw] at h
    exact absurd ⟨_, h.symm⟩ hw
  · rwa [bicollarMap_of_notMem_range hw, bicollarMap_of_notMem_range hw'] at h

/-- The map commutes with the collar: `bicollarMap B ψ ∘ B = B ∘ (id × ψ)`. -/
theorem bicollarMap_comp (hinj : Injective B) (ψ : ℝ → ℝ) :
    bicollarMap B ψ ∘ B = B ∘ Prod.map id ψ :=
  funext fun q => bicollarMap_apply hinj ψ q

/-- The map `(x, t) ↦ B (x, κ t)` is injective when `κ` is. -/
theorem injective_bicollar_comp (hinj : Injective B) {κ : ℝ → ℝ} (hκ : Injective κ) :
    Injective (fun q : S × ℝ => B (q.1, κ q.2)) := by
  intro q q' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h)
  exact Prod.ext h1 (hκ h2)

/-- Two reparametrised copies of the collar whose heights are separated by `θ` are disjoint. -/
theorem bicollar_comp_ne (hinj : Injective B) {κ κ' : ℝ → ℝ} {θ : ℝ} (hκ : ∀ t, κ t < θ)
    (hκ' : ∀ t, θ ≤ κ' t) (q q' : S × ℝ) : B (q.1, κ q.2) ≠ B (q'.1, κ' q'.2) := by
  intro h
  have h2 := (Prod.mk.inj (hinj h)).2
  have := hκ q.2
  have := hκ' q'.2
  linarith

/-- A reparametrised copy of the collar at heights above `θ` is disjoint from the image under
`bicollarMap B ψ` of a set `A`, when `ψ` sends the heights of the collar points of `A` to
heights at most `θ`. -/
theorem bicollar_comp_ne_bicollarMap_of_lt (hinj : Injective B) {κ ψ : ℝ → ℝ} {θ : ℝ}
    {A : Set W} (hκ : ∀ t, θ < κ t) (hψ : ∀ p t, B (p, t) ∈ A → ψ t ≤ θ) (q : S × ℝ) {w : W}
    (hw : w ∈ A) : B (q.1, κ q.2) ≠ bicollarMap B ψ w := by
  intro h
  by_cases hr : w ∈ range B
  · obtain ⟨⟨p, t⟩, rfl⟩ := hr
    rw [bicollarMap_apply hinj] at h
    have h2 := (Prod.mk.inj (hinj h)).2
    have h3 := hκ q.2
    have h4 := hψ p t hw
    simp only at h2
    linarith
  · rw [bicollarMap_of_notMem_range hr] at h
    exact hr ⟨_, h⟩

/-- A reparametrised copy of the collar at heights below `θ` is disjoint from the image under
`bicollarMap B ψ` of a set `A`, when `ψ` sends the heights of the collar points of `A` to
heights at least `θ`. -/
theorem bicollar_comp_ne_bicollarMap_of_gt (hinj : Injective B) {κ ψ : ℝ → ℝ} {θ : ℝ}
    {A : Set W} (hκ : ∀ t, κ t < θ) (hψ : ∀ p t, B (p, t) ∈ A → θ ≤ ψ t) (q : S × ℝ) {w : W}
    (hw : w ∈ A) : B (q.1, κ q.2) ≠ bicollarMap B ψ w := by
  intro h
  by_cases hr : w ∈ range B
  · obtain ⟨⟨p, t⟩, rfl⟩ := hr
    rw [bicollarMap_apply hinj] at h
    have h2 := (Prod.mk.inj (hinj h)).2
    have h3 := hκ q.2
    have h4 := hψ p t hw
    simp only at h2
    linarith
  · rw [bicollarMap_of_notMem_range hr] at h
    exact hr ⟨_, h⟩

/-- The images of two disjoint sets `A`, `A'` under `bicollarMap B ψ` and `bicollarMap B ψ'` are
disjoint, when `ψ` sends the heights of the collar points of `A` below `θ` and `ψ'` sends those
of `A'` to heights at least `θ`. -/
theorem bicollarMap_ne_bicollarMap (hinj : Injective B) {ψ ψ' : ℝ → ℝ} {θ : ℝ} {A A' : Set W}
    (hdisj : Disjoint A A') (hψ : ∀ p t, B (p, t) ∈ A → ψ t < θ)
    (hψ' : ∀ p t, B (p, t) ∈ A' → θ ≤ ψ' t) {w w' : W} (hw : w ∈ A) (hw' : w' ∈ A') :
    bicollarMap B ψ w ≠ bicollarMap B ψ' w' := by
  intro h
  by_cases hr : w ∈ range B <;> by_cases hr' : w' ∈ range B
  · obtain ⟨⟨p, t⟩, rfl⟩ := hr
    obtain ⟨⟨p', t'⟩, rfl⟩ := hr'
    rw [bicollarMap_apply hinj, bicollarMap_apply hinj] at h
    have h2 := (Prod.mk.inj (hinj h)).2
    have h3 := hψ p t hw
    have h4 := hψ' p' t' hw'
    simp only at h2
    linarith
  · obtain ⟨q, rfl⟩ := hr
    rw [bicollarMap_apply hinj, bicollarMap_of_notMem_range hr'] at h
    exact hr' ⟨_, h⟩
  · obtain ⟨q', rfl⟩ := hr'
    rw [bicollarMap_apply hinj, bicollarMap_of_notMem_range hr] at h
    exact hr ⟨_, h.symm⟩
  · rw [bicollarMap_of_notMem_range hr, bicollarMap_of_notMem_range hr'] at h
    exact Set.disjoint_left.1 hdisj hw (h ▸ hw')

end Algebra

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {B : S × ℝ → W}

/-- The part `B (S × [-a, a])` of a two-sided collar over a compact manifold is closed. -/
theorem isClosed_image_bicollar [T2Space W] [CompactSpace S] (hB : Continuous B) (a : ℝ) :
    IsClosed (B '' (univ ×ˢ Icc (-a) a)) :=
  ((isCompact_univ.prod isCompact_Icc).image hB).isClosed

/-- For a smooth family `ψ u` of functions which are the identity outside `[-a, a]`, the map
`(u, w) ↦ bicollarMap B (ψ u) w` is smooth. -/
theorem contMDiff_bicollarMap_family [T2Space W] [CompactSpace S]
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B) (hinj : Injective B) {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 p.2)) {a : ℝ}
    (ha : ∀ u t, a ≤ |t| → ψ u t = t) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × W => bicollarMap B (ψ p.1) p.2) := by
  rintro ⟨u₀, w⟩
  by_cases hw : w ∈ range B
  · obtain ⟨q, rfl⟩ := hw
    have hq := hB q
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (J.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × W => hq.localInverse p.2) (u₀, B q) :=
      ContMDiffAt.comp (u₀, B q) hq.localInverse_contMDiffAt contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J ∞
        (fun p : ℝ × W => (hq.localInverse p.2).1) (u₀, B q) := h1.fst
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × W => ψ p.1 (hq.localInverse p.2).2) (u₀, B q) := by
      have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun p : ℝ × W => (p.1, (hq.localInverse p.2).2)) (u₀, B q) :=
        contMDiffAt_fst.prodMk_space h1.snd
      exact ContMDiffAt.comp (u₀, B q) hψ.contMDiff.contMDiffAt h5
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × W => B ((hq.localInverse p.2).1, ψ p.1 (hq.localInverse p.2).2))
        (u₀, B q) :=
      ContMDiffAt.comp (u₀, B q) hB.contMDiff.contMDiffAt (h2.prodMk h3)
    refine h4.congr_of_eventuallyEq ?_
    have hnhds : Prod.snd ⁻¹' hq.localInverse.source ∈ 𝓝 (u₀, B q) :=
      continuous_snd.continuousAt.preimage_mem_nhds
        (hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source)
    filter_upwards [hnhds] with p hp
    have h6 : B (hq.localInverse p.2) = p.2 := hq.localInverse_right_inv hp
    conv_lhs => rw [← h6]
    rw [bicollarMap_apply hinj]
  · have hcl : IsClosed (B '' (univ ×ˢ Icc (-a) a)) :=
      isClosed_image_bicollar hB.contMDiff.continuous a
    have hw' : w ∉ B '' (univ ×ˢ Icc (-a) a) := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have hnhds : Prod.snd ⁻¹' (B '' (univ ×ˢ Icc (-a) a))ᶜ ∈ 𝓝 (u₀, w) :=
      continuous_snd.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hw')
    filter_upwards [hnhds] with p hp
    exact bicollarMap_of_notMem_image hinj (ha p.1) hp

/-- For a smooth function `ψ` which is the identity outside `[-a, a]`, the map
`bicollarMap B ψ` is smooth. -/
theorem contMDiff_bicollarMap [T2Space W] [CompactSpace S]
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B) (hinj : Injective B) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {a : ℝ} (ha : ∀ t, a ≤ |t| → ψ t = t) :
    ContMDiff I I ∞ (bicollarMap B ψ) := by
  have h := contMDiff_bicollarMap_family (ψ := fun _ => ψ) hB hinj (hψ.comp contDiff_snd)
    (fun _ => ha)
  have h2 : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun w : W => ((0 : ℝ), w)) :=
    contMDiff_const.prodMk contMDiff_id
  exact h.comp h2

/-- The differential of `(x, t) ↦ (x, ψ t)` is injective where the derivative of `ψ` does not
vanish. -/
theorem injective_mfderiv_prodMap_id {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {q : S × ℝ}
    (hq : deriv ψ q.2 ≠ 0) :
    Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) ψ) q) := by
  have h1 : MDifferentiableAt J J (id : S → S) q.1 := mdifferentiableAt_id
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ q.2 := (hψ q.2).mdifferentiableAt
  rw [mfderiv_prodMap h1 h2]
  intro v v' h
  have h3 : mfderiv J J (id : S → S) q.1 v.1 = mfderiv J J (id : S → S) q.1 v'.1 :=
    congrArg Prod.fst h
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ q.2 v.2 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ q.2 v'.2 :=
    congrArg Prod.snd h
  rw [mfderiv_id] at h3
  rw [mfderiv_eq_fderiv] at h4
  have h5 : ∀ x : ℝ, fderiv ℝ ψ q.2 x = x * deriv ψ q.2 := fun x => by
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
  have h6 : v.2 = v'.2 := by
    have h7 : fderiv ℝ ψ q.2 v.2 = fderiv ℝ ψ q.2 v'.2 := h4
    rw [h5, h5] at h7
    exact mul_right_cancel₀ hq h7
  exact Prod.ext h3 h6

/-- The differential of `bicollarMap B ψ` is injective at every point, when `ψ` is smooth with
nowhere vanishing derivative and is the identity outside `[-a, a]`. -/
theorem injective_mfderiv_bicollarMap [T2Space W] [CompactSpace S]
    (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B) (hinj : Injective B) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, deriv ψ t ≠ 0) {a : ℝ} (ha : ∀ t, a ≤ |t| → ψ t = t)
    (w : W) : Injective (mfderiv I I (bicollarMap B ψ) w) := by
  have hsm : ContMDiff I I ∞ (bicollarMap B ψ) := contMDiff_bicollarMap hB hinj hψ ha
  by_cases hw : w ∈ range B
  · obtain ⟨q, rfl⟩ := hw
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hBq : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) I B q := (hB q).mdifferentiableAt hn
    have hΨ : MDifferentiableAt I I (bicollarMap B ψ) (B q) :=
      (hsm (B q)).mdifferentiableAt hn
    have hP : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) ψ) q :=
      (mdifferentiableAt_id).prodMap' ((hψ.differentiable (by simp) q.2).mdifferentiableAt)
    have hB' : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) ψ q) :=
      (hB _).mdifferentiableAt hn
    have e1 : mfderiv (J.prod 𝓘(ℝ, ℝ)) I (bicollarMap B ψ ∘ B) q =
        (mfderiv I I (bicollarMap B ψ) (B q)).comp (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B q) :=
      mfderiv_comp q hΨ hBq
    have e2 : mfderiv (J.prod 𝓘(ℝ, ℝ)) I (B ∘ Prod.map (id : S → S) ψ) q =
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) ψ q)).comp
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) ψ) q) :=
      mfderiv_comp q hB' hP
    rw [bicollarMap_comp hinj ψ, e2] at e1
    have hbij : Bijective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B q) :=
      ((hB q).mfderivToContinuousLinearEquiv hn).bijective
    have hbij' : Bijective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) ψ q)) :=
      ((hB _).mfderivToContinuousLinearEquiv hn).bijective
    have hinjP := injective_mfderiv_prodMap_id (J := J) (S := S)
      (hψ.differentiable (by simp)) (q := q) (hd q.2)
    intro v v' hv
    obtain ⟨x, rfl⟩ := hbij.2 v
    obtain ⟨x', rfl⟩ := hbij.2 v'
    have h7 : mfderiv (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) ψ q)
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) ψ) q x) =
        mfderiv I I (bicollarMap B ψ) (B q) (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B q x) :=
      DFunLike.congr_fun e1 x
    have h8 : mfderiv (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) ψ q)
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) ψ) q x') =
        mfderiv I I (bicollarMap B ψ) (B q) (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B q x') :=
      DFunLike.congr_fun e1 x'
    rw [← h7, ← h8] at hv
    rw [hinjP (hbij'.1 hv)]
  · have hcl : IsClosed (B '' (univ ×ˢ Icc (-a) a)) :=
      isClosed_image_bicollar hB.contMDiff.continuous a
    have hw' : w ∉ B '' (univ ×ˢ Icc (-a) a) := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    have hev : bicollarMap B ψ =ᶠ[𝓝 w] id := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hw'] with w'' hw''
      exact bicollarMap_of_notMem_image hinj ha hw''
    rw [hev.mfderiv_eq, mfderiv_id]
    exact fun v v' h => h

/-- The differential of `(x, t) ↦ B (x, κ t)` is injective at every point, when `κ` is
differentiable with nowhere vanishing derivative. -/
theorem injective_mfderiv_bicollar_comp (hB : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ B)
    {κ : ℝ → ℝ} (hκ : Differentiable ℝ κ) (hd : ∀ t, deriv κ t ≠ 0) (q : S × ℝ) :
    Injective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I (fun q : S × ℝ => B (q.1, κ q.2)) q) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hP : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) κ) q :=
    (mdifferentiableAt_id).prodMap' ((hκ q.2).mdifferentiableAt)
  have hB' : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) κ q) :=
    (hB _).mdifferentiableAt hn
  have e2 : mfderiv (J.prod 𝓘(ℝ, ℝ)) I (B ∘ Prod.map (id : S → S) κ) q =
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) κ q)).comp
        (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) κ) q) :=
    mfderiv_comp q hB' hP
  have hfun : (fun q : S × ℝ => B (q.1, κ q.2)) = B ∘ Prod.map (id : S → S) κ := rfl
  rw [hfun, e2]
  have hbij' : Bijective (mfderiv (J.prod 𝓘(ℝ, ℝ)) I B (Prod.map (id : S → S) κ q)) :=
    ((hB _).mfderivToContinuousLinearEquiv hn).bijective
  exact hbij'.1.comp (injective_mfderiv_prodMap_id (J := J) (S := S) hκ (q := q) (hd q.2))

/-- For a smooth family `κ u` of functions, the map `(u, (x, t)) ↦ B (x, κ u t)` is smooth. -/
theorem contMDiff_bicollar_family (hB : ContMDiff (J.prod 𝓘(ℝ, ℝ)) I ∞ B) {κ : ℝ → ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => κ p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (J.prod 𝓘(ℝ, ℝ))) I ∞
      (fun p : ℝ × (S × ℝ) => B (p.2.1, κ p.1 p.2.2)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × (S × ℝ) => (p.1, p.2.2)) :=
    contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (S × ℝ) => κ p.1 p.2.2) := hκ.contMDiff.comp h1
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod 𝓘(ℝ, ℝ))) J ∞
      (fun p : ℝ × (S × ℝ) => p.2.1) := contMDiff_fst.comp contMDiff_snd
  exact hB.comp (h3.prodMk h2)

end Smooth

end Manifold
