/-
Extending an isotopy of the boundary of a compact manifold.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Extending an isotopy of the boundary

Let `Y` be a subset with a collar in a compact metrizable space `X`, and `f t` an isotopy of `Y`
from the identity.  It extends to an isotopy of `X`: at the height `u` of the collar, scaled to
end at `1`, run `f` up to the time `t (1 - u)` only.  If `f` fixes the points of `Y` in a closed set
`Z`, the extension can fix all points of `Z`: use the part of the collar below a height that is
positive off `Z` and so small that the points below it are not in `Z`.

## Main results

* `TopManifold.exists_isotopy_extending`: the extension.
-/

open Set Topology Function unitInterval

namespace TopManifold

variable {X : Type*} [TopologicalSpace X] {Y Z : Set X}

/-- A height on `Y` that is positive exactly off `Z`, below which the collar avoids `Z`. -/
theorem exists_collar_height [TopologicalSpace.MetrizableSpace X] {k : C(Y × I, X)} (hk0 : ∀ y, k (y, 0) = y)
    (hZ : IsClosed Z) :
    ∃ ε : C(Y, I), (∀ y, ε y = 0 ↔ (y : X) ∈ Z) ∧ (∀ y, ε y < 1) ∧
      ∀ y (s : I), s ≤ ε y → k (y, s) ∈ Z → (y : X) ∈ Z := by
  let := TopologicalSpace.metrizableSpaceMetric X
  let C : Set (Y × I) := {p | k p ∈ Z} ∪ {p | p.2 = 1}
  have hC : IsClosed C := (hZ.preimage k.continuous).union (isClosed_eq continuous_snd
    continuous_const)
  have hne : ∀ y : Y, (y, (1 : I)) ∈ C := fun y => .inr rfl
  let δ : Y → ℝ := fun y => Metric.infDist (y, (0 : I)) C / 2
  have hδ : Continuous δ := by fun_prop
  have hle : ∀ y (s : I), (y, s) ∈ C → 2 * δ y ≤ s := fun y s h => by
    refine (mul_div_cancel₀ _ two_ne_zero).le.trans ((Metric.infDist_le_dist_of_mem h).trans ?_)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_nonneg s.2.1]
  have h0 : ∀ y, 0 ≤ δ y := fun y => div_nonneg Metric.infDist_nonneg two_pos.le
  have h1 : ∀ y, δ y ≤ 1 / 2 := fun y => by
    have h := hle y 1 (hne y)
    norm_num at h ⊢
    linarith
  have hmem : ∀ y : Y, (y, (0 : I)) ∈ C ↔ (y : X) ∈ Z := fun y => by
    simp [C, hk0]
  have hz : ∀ y, δ y = 0 → (y : X) ∈ Z := fun y h => by
    rw [← hmem, hC.mem_iff_infDist_zero ⟨_, hne y⟩]
    simpa [δ] using h
  refine ⟨⟨fun y => ⟨δ y, h0 y, (h1 y).trans (by norm_num)⟩, hδ.subtype_mk _⟩, fun y => ?_,
    fun y => ?_, fun y s hs h => ?_⟩
  · refine ⟨fun h => hz y (congrArg Subtype.val h), fun h => Subtype.ext ?_⟩
    have h' : 2 * δ y ≤ 0 := hle y 0 ((hmem y).2 h)
    exact le_antisymm (by show δ y ≤ 0; linarith) (h0 y)
  · exact Subtype.coe_lt_coe.1 ((h1 y).trans_lt (by norm_num))
  · have h2 := hle y s (.inl h)
    have h3 : (s : ℝ) ≤ δ y := hs
    exact hz y (le_antisymm (by linarith) (h0 y))

/-- The points below a height `ε` on `Y`, with the height scaled to end at `1`. -/
def belowHeight (k : C(Y × I, X)) (ε : C(Y, I)) (p : Y × I) : X :=
  k (p.1, p.2 * ε p.1)

/-- The isotopy `f` run up to the time `t (1 - u)` at the scaled height `u`, and the identity above
the height `ε`. -/
noncomputable def slide (k : C(Y × I, X)) (ε : C(Y, I)) (f : I → Y → Y) (t : I) : X → X :=
  extend (belowHeight k ε) (fun p => belowHeight k ε (f (t * σ p.2) p.1, p.2)) id

variable {k : C(Y × I, X)} {ε : C(Y, I)}

/-- Two points below the height with the same image are equal, unless the height is zero. -/
theorem eq_or_of_belowHeight_eq (hk : Injective k) {p q : Y × I}
    (h : belowHeight k ε p = belowHeight k ε q) : p.1 = q.1 ∧ (p.2 = q.2 ∨ ε p.1 = 0) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hk h)
  refine ⟨h1, ?_⟩
  rw [← h1] at h2
  by_cases h0 : ε p.1 = 0
  · exact .inr h0
  · refine .inl (Subtype.ext ?_)
    have h3 : (ε p.1 : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
    exact mul_right_cancel₀ h3 (congrArg Subtype.val h2)

/-- The value of the slide below the height. -/
theorem slide_belowHeight (hk : Injective k) {f : I → Y → Y}
    (hf : ∀ t y, ε y = 0 → f t y = y) (t : I) (p : Y × I) :
    slide k ε f t (belowHeight k ε p) = belowHeight k ε (f (t * σ p.2) p.1, p.2) := by
  refine FactorsThrough.extend_apply (fun p q h => ?_) _ _
  obtain ⟨h1, h2⟩ := eq_or_of_belowHeight_eq hk h
  obtain ⟨y, u⟩ := p
  obtain ⟨y', u'⟩ := q
  obtain rfl : y = y' := h1
  rcases h2 with rfl | h2
  · rfl
  · simp only [hf _ _ h2]
    exact h

/-- Slides by inverse maps are inverse. -/
theorem slide_slide (hk : Injective k) {f g : I → Y → Y} (hf : ∀ t y, ε y = 0 → f t y = y)
    (hg : ∀ t y, ε y = 0 → g t y = y) (hgf : ∀ t y, f t (g t y) = y) (t : I) (x : X) :
    slide k ε f t (slide k ε g t x) = x := by
  by_cases hx : ∃ p, belowHeight k ε p = x
  · obtain ⟨p, rfl⟩ := hx
    rw [slide_belowHeight hk hg, slide_belowHeight hk hf, hgf]
  · have h (f : I → Y → Y) : slide k ε f t x = x := extend_apply' _ _ _ hx
    rw [h, h]

/-- The slide of an isotopy is continuous in time and point together. -/
theorem continuous_slide [CompactSpace X] [T2Space X] (hk : IsClosedEmbedding k)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (hε : ∀ y, ε y < 1) {f : I → Y → Y}
    (hfc : Continuous fun p : I × Y => f p.1 p.2) (hf0 : ∀ y, f 0 y = y)
    (hf : ∀ t y, ε y = 0 → f t y = y) : Continuous fun p : I × X => slide k ε f p.1 p.2 := by
  have hkc : CompactSpace (Y × I) := hk.compactSpace
  have hb : Continuous (belowHeight k ε) := by unfold belowHeight; fun_prop
  let A : Set X := range (belowHeight k ε)
  let B : Set X := (k '' {p | p.2 < ε p.1})ᶜ
  have hA : IsClosed A := (isCompact_range hb).isClosed
  have hB : IsClosed B := by
    obtain ⟨V, hV, hVW⟩ := hk.isInducing.isOpen_iff.1
      (show IsOpen {p : Y × I | p.2 < ε p.1} from isOpen_lt continuous_snd (by fun_prop))
    have h : k '' {p | p.2 < ε p.1} = V ∩ k '' {p | (p.2 : ℝ) < 1} := by
      rw [← hVW]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp, p, (hVW.subset hp : p.2 < _).trans (hε _), rfl⟩
      · rintro ⟨hx, p, -, rfl⟩
        exact ⟨p, hx, rfl⟩
    exact (h ▸ hV.inter hop).isClosed_compl
  have hAB : (univ : Set (I × X)) = univ ×ˢ A ∪ univ ×ˢ B := by
    refine (eq_univ_of_forall fun ⟨t, x⟩ => ?_).symm
    by_cases hx : x ∈ B
    · exact .inr ⟨trivial, hx⟩
    obtain ⟨⟨y, s⟩, hs, rfl⟩ := notMem_compl_iff.1 hx
    have hs' : (s : ℝ) < ε y := hs
    have h0 : (0 : ℝ) < ε y := s.2.1.trans_lt hs'
    refine .inl ⟨trivial, (y, ⟨s / ε y, div_nonneg s.2.1 h0.le, (div_le_one h0).2 hs'.le⟩), ?_⟩
    exact congrArg k (Prod.ext rfl (Subtype.ext (div_mul_cancel₀ _ h0.ne')))
  rw [← continuousOn_univ, hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hA) (isClosed_univ.prod hB)
  · have h : (univ : Set I) ×ˢ A = (fun p : I × (Y × I) => (p.1, belowHeight k ε p.2)) '' univ := by
      ext ⟨t, x⟩
      simp [A, eq_comm]
    rw [h]
    refine continuousOn_image_of_isCompact isCompact_univ (by fun_prop) ?_
    refine Continuous.continuousOn ?_
    refine Continuous.congr (f := fun p : I × (Y × I) =>
      belowHeight k ε (f (p.1 * σ p.2.2) p.2.1, p.2.2)) ?_ fun p =>
        (slide_belowHeight hk.injective hf p.1 p.2).symm
    exact hb.comp ((hfc.comp (by fun_prop : Continuous fun p : I × (Y × I) =>
      (p.1 * σ p.2.2, p.2.1))).prodMk (by fun_prop))
  · refine continuousOn_snd.congr fun ⟨t, x⟩ ⟨_, hx⟩ => ?_
    by_cases hxA : ∃ p, belowHeight k ε p = x
    · obtain ⟨⟨y, u⟩, rfl⟩ := hxA
      refine (slide_belowHeight hk.injective hf t _).trans ?_
      by_cases h0 : ε y = 0
      · exact congrArg (fun z => belowHeight k ε (z, u)) (hf _ _ h0)
      have hu : u = 1 := le_antisymm le_top (not_lt.1 fun h => hx ⟨(y, u * ε y), by
        have h1 : (0 : ℝ) < ε y := lt_of_le_of_ne (ε y).2.1 fun h => h0 (Subtype.ext h.symm)
        exact mul_lt_of_lt_one_left h1 h, rfl⟩)
      simp [hu, hf0]
    · exact extend_apply' _ _ _ hxA

/-- **Extension of isotopies of the boundary.**  Let `Y` have a collar in the compact metrizable
space `X`, and let `f t` be an isotopy of `Y` from the identity which fixes the points of `Y` in the
closed set `Z`.  It extends to an isotopy of `X` from the identity which fixes all points of `Z`. -/
theorem exists_isotopy_extending [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    {k : C(Y × I, X)} (hk : IsClosedEmbedding k) (hk0 : ∀ y, k (y, 0) = y)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (hZ : IsClosed Z) {f : I → Y ≃ₜ Y}
    (hfc : Continuous fun p : I × Y => f p.1 p.2) (hf0 : ∀ y, f 0 y = y)
    (hfZ : ∀ t (y : Y), (y : X) ∈ Z → f t y = y) :
    ∃ F : I → X ≃ₜ X, (Continuous fun p : I × X => F p.1 p.2) ∧ (∀ x, F 0 x = x) ∧
      (∀ t (y : Y), F t y = f t y) ∧ ∀ t, ∀ x ∈ Z, F t x = x := by
  obtain ⟨ε, hε0, hε1, hεZ⟩ := exists_collar_height hk0 hZ
  have hf : ∀ t y, ε y = 0 → f t y = y := fun t y h => hfZ t y ((hε0 y).1 h)
  have hg : ∀ t y, ε y = 0 → (f t).symm y = y := fun t y h =>
    (f t).symm_apply_eq.2 (hf t y h).symm
  have hc := continuous_slide hk hop hε1 hfc hf0 hf
  let F (t : I) : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2
    (f := ⟨slide k ε (fun t => f t) t, slide k ε (fun t => (f t).symm) t,
      slide_slide hk.injective hg hf (fun t y => (f t).symm_apply_apply y) t,
      slide_slide hk.injective hf hg (fun t y => (f t).apply_symm_apply y) t⟩)
    (hc.comp (by fun_prop : Continuous fun x => (t, x)))
  have hout {t : I} {x : X} (hx : ¬ ∃ p, belowHeight k ε p = x) : F t x = x := by
    show slide k ε (fun t => f t) t x = x
    exact extend_apply' _ _ _ hx
  have hin (t : I) (p : Y × I) :
      F t (belowHeight k ε p) = belowHeight k ε (f (t * σ p.2) p.1, p.2) :=
    slide_belowHeight hk.injective hf t p
  refine ⟨F, hc, fun x => ?_, fun t y => ?_, fun t x hx => ?_⟩
  · by_cases h : ∃ p, belowHeight k ε p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hin, zero_mul, hf0]
    · exact hout h
  · have h (y : Y) : belowHeight k ε (y, 0) = y := by simp [belowHeight, hk0]
    rw [← h y, hin]
    simp [h]
  · by_cases h : ∃ p, belowHeight k ε p = x
    · obtain ⟨⟨y, u⟩, rfl⟩ := h
      have hy : ε y = 0 := (hε0 y).2 (hεZ y (u * ε y) (mul_le_of_le_one_left (ε y).2.1 u.2.2) hx)
      rw [hin, hf _ _ hy]
    · exact hout h

end TopManifold
