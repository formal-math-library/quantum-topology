/-
Moving the points of a collar along the collar direction.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Twisting a manifold along a collar

A collar in a manifold `W` is an injective local diffeomorphism `c : [0, ∞) × N → W`.  A real
function `φ` which is the identity far out moves the points of the collar along the collar
direction, `c (t, x) ↦ c (φ t, x)`, and leaves the rest of `W` fixed.  This is the device by
which collars are stretched, squeezed and shifted.

## Main definitions

* `Manifold.collarTwist c φ : W → W`: the map described above.

## Main results

* `Manifold.collarTwist_apply`: `collarTwist c φ (c (p, x)) = c (halfLineMap φ p, x)`.
* `Manifold.contMDiff_collarTwist`: the twist is smooth when `φ` is smooth, nonnegative on
  `[0, ∞)` and the identity on `[R, ∞)`.
* `Manifold.collarTwist_collarTwist`: twists compose as the functions do.
* `Manifold.collarTwistDiffeomorph`: two mutually inverse functions give a diffeomorphism of `W`;
  `Manifold.collarTwistOfDiffeomorph`: the same from an increasing diffeomorphism of the line.
* `Manifold.injective_collarTwist`, `Manifold.range_collarTwist`: injectivity and range.
* `Manifold.isLocalDiffeomorphAt_collarTwist_of_notMem`,
  `Manifold.isLocalDiffeomorphAt_collarTwist_apply`: the twist is a local diffeomorphism at the
  points away from the moved part of the collar, and at collar points where the map
  `(p, x) ↦ (halfLineMap φ p, x)` is one.
-/

open scoped ContDiff Topology Manifold
open Set Filter

noncomputable section

namespace Manifold

/-- The set of points of the half line with coordinate at most `R` is compact. -/
theorem isCompact_halfLineCoord_le (R : ℝ) :
    IsCompact {p : EuclideanHalfSpace 1 | halfLineCoord p ≤ R} := by
  have h : {p : EuclideanHalfSpace 1 | halfLineCoord p ≤ R} = halfLineMk '' Icc 0 R := by
    ext p
    constructor
    · intro hp
      exact ⟨halfLineCoord p, ⟨halfLineCoord_nonneg p, hp⟩, halfLineMk_coord p⟩
    · rintro ⟨t, ht, rfl⟩
      change halfLineCoord (halfLineMk t) ≤ R
      rw [halfLineCoord_mk]
      exact max_le ht.2 (ht.1.trans ht.2)
  rw [h]
  exact isCompact_Icc.image continuous_halfLineMk

section Algebra

variable {N : Type*} {W : Type*} {c : EuclideanHalfSpace 1 × N → W} {φ ψ : ℝ → ℝ}

open Classical in
/-- The self-map of `W` which moves the points of the collar `c` along the collar direction:
`c (p, x)` goes to `c (halfLineMap φ p, x)`, and the points outside the collar stay fixed. -/
def collarTwist (c : EuclideanHalfSpace 1 × N → W) (φ : ℝ → ℝ) (w : W) : W :=
  if h : ∃ q, c q = w then c (halfLineMap φ h.choose.1, h.choose.2) else w

/-- On the collar, the twist moves `c (p, x)` to `c (halfLineMap φ p, x)`. -/
theorem collarTwist_apply (hinj : Function.Injective c) (φ : ℝ → ℝ)
    (q : EuclideanHalfSpace 1 × N) :
    collarTwist c φ (c q) = c (halfLineMap φ q.1, q.2) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  have hq : h.choose = q := hinj h.choose_spec
  unfold collarTwist
  rw [dif_pos h, hq]

/-- Outside the collar, the twist is the identity. -/
theorem collarTwist_of_notMem_range {w : W} (hw : w ∉ range c) (φ : ℝ → ℝ) :
    collarTwist c φ w = w := by
  unfold collarTwist
  rw [dif_neg]
  rintro ⟨q, rfl⟩
  exact hw ⟨q, rfl⟩

/-- The twist fixes the collar points whose coordinate is fixed by the function. -/
theorem collarTwist_apply_of_eq (hinj : Function.Injective c) {q : EuclideanHalfSpace 1 × N}
    (h : φ (halfLineCoord q.1) = halfLineCoord q.1) : collarTwist c φ (c q) = c q := by
  rw [collarTwist_apply hinj, halfLineMap_eq_self h]

/-- If `φ` fixes `[R, ∞)`, the twist fixes every point outside the part `c ({t ≤ R} × N)` of
the collar. -/
theorem collarTwist_of_notMem_image (hinj : Function.Injective c) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) {w : W} (hw : w ∉ c '' {q | halfLineCoord q.1 ≤ R}) :
    collarTwist c φ w = w := by
  by_cases h : w ∈ range c
  · obtain ⟨q, rfl⟩ := h
    apply collarTwist_apply_of_eq hinj
    apply hR
    by_contra hq
    exact hw ⟨q, (not_le.1 hq).le, rfl⟩
  · exact collarTwist_of_notMem_range h φ

/-- The twist only depends on the values of the function on `[0, ∞)`. -/
theorem collarTwist_congr (hinj : Function.Injective c) (h : ∀ t, 0 ≤ t → φ t = ψ t) :
    collarTwist c φ = collarTwist c ψ := by
  funext w
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply hinj, collarTwist_apply hinj,
      halfLineMap_congr (h _ (halfLineCoord_nonneg q.1))]
  · rw [collarTwist_of_notMem_range hw, collarTwist_of_notMem_range hw]

/-- The twist by the identity function is the identity. -/
theorem collarTwist_id (hinj : Function.Injective c) : collarTwist c id = id := by
  funext w
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply hinj, halfLineMap_id]
    rfl
  · rw [collarTwist_of_notMem_range hw]
    rfl

/-- Twists compose as the functions do, for functions which are nonnegative on `[0, ∞)`. -/
theorem collarTwist_collarTwist (hinj : Function.Injective c) (h0 : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (w : W) : collarTwist c φ (collarTwist c ψ w) = collarTwist c (φ ∘ ψ) w := by
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply hinj, collarTwist_apply hinj, collarTwist_apply hinj,
      halfLineMap_halfLineMap (h0 _ (halfLineCoord_nonneg q.1))]
  · rw [collarTwist_of_notMem_range hw, collarTwist_of_notMem_range hw,
      collarTwist_of_notMem_range hw]

/-- The twist by a function which is injective and nonnegative on `[0, ∞)` is injective. -/
theorem injective_collarTwist (hinj : Function.Injective c) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hφ : InjOn φ (Ici 0)) : Function.Injective (collarTwist c φ) := by
  intro w w' h
  by_cases hw : w ∈ range c <;> by_cases hw' : w' ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    obtain ⟨q', rfl⟩ := hw'
    rw [collarTwist_apply hinj, collarTwist_apply hinj] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj h)
    have h3 : φ (halfLineCoord q.1) = φ (halfLineCoord q'.1) := by
      rw [← halfLineCoord_map (h0 _ (halfLineCoord_nonneg q.1)),
        ← halfLineCoord_map (h0 _ (halfLineCoord_nonneg q'.1)), h1]
    have h4 : q.1 = q'.1 :=
      halfLine_ext (hφ (halfLineCoord_nonneg q.1) (halfLineCoord_nonneg q'.1) h3)
    rw [Prod.ext h4 h2]
  · obtain ⟨q, rfl⟩ := hw
    rw [collarTwist_apply hinj, collarTwist_of_notMem_range hw'] at h
    exact absurd ⟨_, h⟩ hw'
  · obtain ⟨q', rfl⟩ := hw'
    rw [collarTwist_apply hinj, collarTwist_of_notMem_range hw] at h
    exact absurd ⟨_, h.symm⟩ hw
  · rwa [collarTwist_of_notMem_range hw, collarTwist_of_notMem_range hw'] at h

/-- The range of the twist by a function which maps `[0, ∞)` onto `[φ 0, ∞)`: everything except
the part `c ({t < φ 0} × N)` of the collar. -/
theorem range_collarTwist (hinj : Function.Injective c) (h0 : 0 ≤ φ 0)
    (hge : ∀ t, 0 ≤ t → φ 0 ≤ φ t) (hsurj : ∀ s, φ 0 ≤ s → ∃ t, 0 ≤ t ∧ φ t = s) :
    range (collarTwist c φ) = (c '' {q | halfLineCoord q.1 < φ 0})ᶜ := by
  ext w
  constructor
  · rintro ⟨w', rfl⟩ ⟨q, hq, h⟩
    by_cases hw' : w' ∈ range c
    · obtain ⟨q', rfl⟩ := hw'
      rw [collarTwist_apply hinj] at h
      have h1 : q.1 = halfLineMap φ q'.1 := congrArg Prod.fst (hinj h)
      have h2 : φ 0 ≤ φ (halfLineCoord q'.1) := hge _ (halfLineCoord_nonneg q'.1)
      have hq' : halfLineCoord q.1 < φ 0 := hq
      rw [h1, halfLineCoord_map (h0.trans h2)] at hq'
      exact absurd hq' (not_lt.2 h2)
    · rw [collarTwist_of_notMem_range hw'] at h
      exact hw' ⟨q, h⟩
  · intro hw
    by_cases hw' : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw'
      have hq : φ 0 ≤ halfLineCoord q.1 := by
        by_contra hq
        exact hw ⟨q, not_le.1 hq, rfl⟩
      obtain ⟨t, ht, hts⟩ := hsurj _ hq
      refine ⟨c (halfLineMk t, q.2), ?_⟩
      rw [collarTwist_apply hinj]
      congr 1
      refine Prod.ext (halfLine_ext ?_) rfl
      have h3 : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht
      rw [halfLineCoord_map (by rw [h3, hts]; exact halfLineCoord_nonneg q.1), h3, hts]
    · exact ⟨w, collarTwist_of_notMem_range hw' φ⟩

end Algebra

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W} {φ ψ : ℝ → ℝ}

/-- The part `c ({t ≤ R} × N)` of a collar over a compact manifold is closed. -/
theorem isClosed_image_halfLineCoord_le [T2Space W] [CompactSpace N] (hc : Continuous c)
    (R : ℝ) : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) := by
  have h : {q : EuclideanHalfSpace 1 × N | halfLineCoord q.1 ≤ R} =
      {p : EuclideanHalfSpace 1 | halfLineCoord p ≤ R} ×ˢ (univ : Set N) := by
    ext q
    simp
  rw [h]
  exact (((isCompact_halfLineCoord_le R).prod isCompact_univ).image hc).isClosed

/-- The twist of a collar over a compact manifold by a smooth function which is nonnegative on
`[0, ∞)` and the identity on `[R, ∞)` is smooth. -/
theorem contMDiff_collarTwist [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) {R : ℝ} (hR : ∀ t, R ≤ t → φ t = t) :
    ContMDiff I I ∞ (collarTwist c φ) := by
  intro w
  by_cases hw : w ∈ range c
  · -- near a collar point the twist is `c ∘ (halfLineMap φ × id) ∘ c⁻¹`
    obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContMDiffAt I ((𝓡∂ 1).prod J) ∞ hq.localInverse (c q) :=
      hq.localInverse_contMDiffAt
    have h2 : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
        (Prod.map (halfLineMap φ) (id : N → N)) :=
      (contMDiff_halfLineMap hφ h0).prodMap contMDiff_id
    have h3 : ContMDiffAt I I ∞ (c ∘ Prod.map (halfLineMap φ) (id : N → N) ∘ hq.localInverse)
        (c q) :=
      hc.contMDiff.contMDiffAt.comp (c q) (h2.contMDiffAt.comp (c q) h1)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with w' hw'
    have h4 : c (hq.localInverse w') = w' := hq.localInverse_right_inv hw'
    conv_lhs => rw [← h4]
    rw [collarTwist_apply hinj]
    rfl
  · -- away from the collar the twist is the identity
    have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hw'] with w'' hw''
    exact collarTwist_of_notMem_image hinj hR hw''

/-- Two smooth functions which are mutually inverse on `[0, ∞)`, preserve `[0, ∞)` and are the
identity far out give a diffeomorphism of `W` supported in the collar. -/
def collarTwistDiffeomorph [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (h0φ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (h0ψ : ∀ t, 0 ≤ t → 0 ≤ ψ t) {R : ℝ} (hRφ : ∀ t, R ≤ t → φ t = t)
    (hRψ : ∀ t, R ≤ t → ψ t = t) (hφψ : ∀ t, 0 ≤ t → φ (ψ t) = t)
    (hψφ : ∀ t, 0 ≤ t → ψ (φ t) = t) : W ≃ₘ^∞⟮I, I⟯ W where
  toFun := collarTwist c φ
  invFun := collarTwist c ψ
  left_inv w := by
    rw [collarTwist_collarTwist hinj h0φ, collarTwist_congr hinj (φ := ψ ∘ φ) (ψ := id) hψφ,
      collarTwist_id hinj]
    rfl
  right_inv w := by
    rw [collarTwist_collarTwist hinj h0ψ, collarTwist_congr hinj (φ := φ ∘ ψ) (ψ := id) hφψ,
      collarTwist_id hinj]
    rfl
  contMDiff_toFun := contMDiff_collarTwist hc hinj hφ h0φ hRφ
  contMDiff_invFun := contMDiff_collarTwist hc hinj hψ h0ψ hRψ

/-- A strictly increasing diffeomorphism of the line which fixes `0` and is the identity on
`[R, ∞)` gives a diffeomorphism of `W` supported in the collar: the twist by it, with inverse the
twist by its inverse. -/
def collarTwistOfDiffeomorph [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (h0 : Φ 0 = 0) {R : ℝ}
    (hR : ∀ t, R ≤ t → Φ t = t) : W ≃ₘ^∞⟮I, I⟯ W :=
  collarTwistDiffeomorph hc hinj (φ := Φ) (ψ := Φ.symm) Φ.contMDiff.contDiff
    Φ.symm.contMDiff.contDiff (fun t ht => h0 ▸ hmono.monotone ht)
    (fun t ht => by
      by_contra h
      have h1 : Φ (Φ.symm t) < Φ 0 := hmono (not_le.1 h)
      rw [Φ.apply_symm_apply, h0] at h1
      exact absurd ht (not_le.2 h1))
    hR (fun t ht => by
      have h1 := hR t ht
      exact Φ.toEquiv.symm_apply_eq.2 h1.symm)
    (fun t _ => Φ.apply_symm_apply t) (fun t _ => Φ.symm_apply_apply t)

/-- The diffeomorphism `collarTwistOfDiffeomorph` is the twist by the given function. -/
theorem collarTwistOfDiffeomorph_apply [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (h0 : Φ 0 = 0) {R : ℝ}
    (hR : ∀ t, R ≤ t → Φ t = t) (w : W) :
    collarTwistOfDiffeomorph hc hinj Φ hmono h0 hR w = collarTwist c Φ w := rfl

/-- The twist by a function which fixes `[R, ∞)` is a local diffeomorphism at every point outside
the part `c ({t ≤ R} × N)` of the collar: near such a point it is the identity. -/
theorem isLocalDiffeomorphAt_collarTwist_of_notMem [T2Space W] [CompactSpace N]
    (hc : Continuous c) (hinj : Function.Injective c) {R : ℝ} (hR : ∀ t, R ≤ t → φ t = t)
    {w : W} (hw : w ∉ c '' {q | halfLineCoord q.1 ≤ R}) :
    IsLocalDiffeomorphAt I I ∞ (collarTwist c φ) w := by
  have hid : IsLocalDiffeomorphAt I I ∞ (id : W → W) w :=
    (Diffeomorph.refl I W ∞).isLocalDiffeomorph w
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq hid ?_
  filter_upwards [(isClosed_image_halfLineCoord_le hc R).isOpen_compl.mem_nhds hw] with w' hw'
  exact (collarTwist_of_notMem_image hinj hR hw').symm

/-- The twist is a local diffeomorphism at a collar point `c q` whenever the map
`(p, x) ↦ (halfLineMap φ p, x)` of `[0, ∞) × N` is a local diffeomorphism at `q`. -/
theorem isLocalDiffeomorphAt_collarTwist_apply
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Function.Injective c)
    {q : EuclideanHalfSpace 1 × N}
    (hq : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (halfLineMap φ) (id : N → N)) q) :
    IsLocalDiffeomorphAt I I ∞ (collarTwist c φ) (c q) := by
  have h1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞
      (c ∘ Prod.map (halfLineMap φ) (id : N → N)) q :=
    IsLocalDiffeomorphAt.comp I W hq (hc _)
  refine isLocalDiffeomorphAt_of_eventually_comp_eq (hc q) h1 (Eventually.of_forall fun u => ?_)
  rw [collarTwist_apply hinj]
  rfl

end Smooth

end Manifold
