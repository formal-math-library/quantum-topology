/-
Moving the points of a collar by a self-map of the domain of the collar.
-/
import Canon.Lemmas.Manifold.CollarTwist

/-!
# Moving a manifold by a self-map of a collar

A collar in a manifold `W` is an injective local diffeomorphism `c : [0, ∞) × N → W`.  A self-map
`Θ` of `[0, ∞) × N` which is the identity far out moves the points of the collar,
`c q ↦ c (Θ q)`, and leaves the rest of `W` fixed.  For the maps `Θ (p, x) = (φ p, x)` this is
`Manifold.collarTwist`; here `Θ` may also move the point of `N`.

## Main definitions

* `Manifold.collarConj c Θ : W → W`: the map described above.
* `Manifold.collarConjDiffeomorph`: two mutually inverse smooth self-maps of `[0, ∞) × N`, both
  the identity far out, give a diffeomorphism of `W` supported in the collar.

## Main results

* `Manifold.collarConj_apply`: `collarConj c Θ (c q) = c (Θ q)`.
* `Manifold.contMDiff_collarConj`: the map is smooth when `Θ` is smooth and the identity on the
  part `{t ≥ R}` of the collar domain.
-/

open scoped ContDiff Topology Manifold
open Set Filter Function

noncomputable section

namespace Manifold

section Algebra

variable {P W : Type*} {c : P → W} {Θ Θ' : P → P}

open Classical in
/-- The self-map of `W` which moves the points of the image of `c` by the self-map `Θ` of the
domain of `c`: the point `c q` goes to `c (Θ q)`, and the points outside the image of `c` stay
fixed. -/
def collarConj (c : P → W) (Θ : P → P) (w : W) : W :=
  if h : ∃ q, c q = w then c (Θ h.choose) else w

/-- On the image of `c`, the map `collarConj c Θ` moves `c q` to `c (Θ q)`. -/
theorem collarConj_apply (hinj : Injective c) (Θ : P → P) (q : P) :
    collarConj c Θ (c q) = c (Θ q) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  have hq : h.choose = q := hinj h.choose_spec
  unfold collarConj
  rw [dif_pos h, hq]

/-- Outside the image of `c`, the map `collarConj c Θ` is the identity. -/
theorem collarConj_of_notMem_range {w : W} (hw : w ∉ range c) (Θ : P → P) :
    collarConj c Θ w = w := by
  unfold collarConj
  rw [dif_neg]
  rintro ⟨q, rfl⟩
  exact hw ⟨q, rfl⟩

/-- The map `collarConj c Θ` fixes the points `c q` with `Θ q = q`. -/
theorem collarConj_apply_of_eq (hinj : Injective c) {q : P} (h : Θ q = q) :
    collarConj c Θ (c q) = c q := by
  rw [collarConj_apply hinj, h]

/-- The maps `collarConj c Θ` compose as the maps `Θ` do. -/
theorem collarConj_collarConj (hinj : Injective c) (Θ Θ' : P → P) (w : W) :
    collarConj c Θ (collarConj c Θ' w) = collarConj c (Θ ∘ Θ') w := by
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    rw [collarConj_apply hinj, collarConj_apply hinj, collarConj_apply hinj]
    rfl
  · rw [collarConj_of_notMem_range hw, collarConj_of_notMem_range hw,
      collarConj_of_notMem_range hw]

/-- If `Θ` fixes every point, so does `collarConj c Θ`. -/
theorem collarConj_of_forall_eq (hinj : Injective c) (h : ∀ q, Θ q = q) (w : W) :
    collarConj c Θ w = w := by
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    exact collarConj_apply_of_eq hinj (h q)
  · exact collarConj_of_notMem_range hw Θ

end Algebra

section HalfLine

variable {N W : Type*} {c : EuclideanHalfSpace 1 × N → W}
  {Θ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}

/-- If `Θ` fixes the points with half-line coordinate at least `R`, then `collarConj c Θ` fixes
every point outside the part `c ({t ≤ R} × N)` of the collar. -/
theorem collarConj_of_notMem_image (hinj : Injective c) {R : ℝ}
    (hR : ∀ q, R ≤ halfLineCoord q.1 → Θ q = q) {w : W}
    (hw : w ∉ c '' {q | halfLineCoord q.1 ≤ R}) : collarConj c Θ w = w := by
  by_cases h : w ∈ range c
  · obtain ⟨q, rfl⟩ := h
    apply collarConj_apply_of_eq hinj
    apply hR
    by_contra hq
    exact hw ⟨q, (not_le.1 hq).le, rfl⟩
  · exact collarConj_of_notMem_range h Θ

end HalfLine

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W} {Θ Θ' : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}

/-- The map `collarConj c Θ` of a collar over a compact manifold is smooth when `Θ` is smooth and
fixes the points with half-line coordinate at least `R`. -/
theorem contMDiff_collarConj [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hΘ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ) {R : ℝ}
    (hR : ∀ q, R ≤ halfLineCoord q.1 → Θ q = q) : ContMDiff I I ∞ (collarConj c Θ) := by
  intro w
  by_cases hw : w ∈ range c
  · -- near a collar point the map is `c ∘ Θ ∘ c⁻¹`
    obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    have h1 : ContMDiffAt I ((𝓡∂ 1).prod J) ∞ hq.localInverse (c q) :=
      hq.localInverse_contMDiffAt
    have h3 : ContMDiffAt I I ∞ (c ∘ Θ ∘ hq.localInverse) (c q) :=
      hc.contMDiff.contMDiffAt.comp (c q) (hΘ.contMDiffAt.comp (c q) h1)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with w' hw'
    have h4 : c (hq.localInverse w') = w' := hq.localInverse_right_inv hw'
    conv_lhs => rw [← h4]
    rw [collarConj_apply hinj]
    rfl
  · -- away from the collar the map is the identity
    have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hw'] with w'' hw''
    exact collarConj_of_notMem_image hinj hR hw''

/-- Two smooth self-maps of the collar domain `[0, ∞) × N` which are mutually inverse and fix the
points with half-line coordinate at least `R` give a diffeomorphism of `W` supported in the
collar. -/
def collarConjDiffeomorph [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hΘ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ)
    (hΘ' : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ') {R : ℝ}
    (hR : ∀ q, R ≤ halfLineCoord q.1 → Θ q = q) (hR' : ∀ q, R ≤ halfLineCoord q.1 → Θ' q = q)
    (h₁ : ∀ q, Θ (Θ' q) = q) (h₂ : ∀ q, Θ' (Θ q) = q) : W ≃ₘ^∞⟮I, I⟯ W where
  toFun := collarConj c Θ
  invFun := collarConj c Θ'
  left_inv w := by
    rw [collarConj_collarConj hinj]
    exact collarConj_of_forall_eq hinj h₂ w
  right_inv w := by
    rw [collarConj_collarConj hinj]
    exact collarConj_of_forall_eq hinj h₁ w
  contMDiff_toFun := contMDiff_collarConj hc hinj hΘ hR
  contMDiff_invFun := contMDiff_collarConj hc hinj hΘ' hR'

/-- The diffeomorphism `collarConjDiffeomorph` is the map `collarConj c Θ`. -/
theorem collarConjDiffeomorph_apply [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hΘ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ)
    (hΘ' : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Θ') {R : ℝ}
    (hR : ∀ q, R ≤ halfLineCoord q.1 → Θ q = q) (hR' : ∀ q, R ≤ halfLineCoord q.1 → Θ' q = q)
    (h₁ : ∀ q, Θ (Θ' q) = q) (h₂ : ∀ q, Θ' (Θ q) = q) (w : W) :
    collarConjDiffeomorph hc hinj hΘ hΘ' hR hR' h₁ h₂ w = collarConj c Θ w := rfl

end Smooth

end Manifold
