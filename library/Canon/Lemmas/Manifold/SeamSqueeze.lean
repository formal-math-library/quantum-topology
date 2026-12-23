/-
The two-sided collar of the seam made by squeezing a manifold along a collar.
-/
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The seam of a squeeze

Let `c : [0, ∞) × N → W` be a collar in a manifold `W`, and let `Φ` be a function of the line
which is the shift `t ↦ t + a` near `0`, with `a > 0`.  The twist `Manifold.collarTwist c Φ`
squeezes `W` into itself and leaves the room `c ({t ≤ a} × N)`, which another manifold `C` fills
through a chart `g : C → [0, ∞) × N` followed by `c` (`Canon.Lemmas.Manifold.CollarSqueeze`).
The squeezed copy of `W` and the copy of `C` meet along the level `t = a` of the collar.  This
file shows that the two of them make a smooth two-sided collar of that seam: if `g` turns a
collar `k` of the seam in `C` upside down, `g (k (s, y)) = (a - s, y)` for small `s`, then the map
of `ℝ × N` which is the squeezed collar on one side and `c ∘ g ∘ k` on the other is a local
diffeomorphism at the points `(0, y)`.

The collar `c₀` which parametrises the seam in `W` need only agree with `c` near the boundary, so
that the squeeze may run along a collar which has been cut down.

## Main results

* `Manifold.isLocalDiffeomorphAt_squeezeBicollar_right`: the squeezed copy of `W` on the
  nonpositive side, the copy of `C` on the positive side.
* `Manifold.isLocalDiffeomorphAt_squeezeBicollar_left`: the copy of `C` on the nonpositive side,
  the squeezed copy of `W` on the positive side.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

/-- A collar which agrees near the boundary with the collar `c` has the same points at half-line
coordinate `0`. -/
theorem image_zero_eq_of_eq_near {N W : Type*} {c c₀ : EuclideanHalfSpace 1 × N → W}
    (hc₀ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → c₀ p = c p) :
    c₀ '' {p | p.1.1 0 = 0} = c '' {q | halfLineCoord q.1 = 0} := by
  obtain ⟨ε, hε, hc₀⟩ := hc₀
  have h : ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 = 0 → c₀ p = c p := fun p hp =>
    hc₀ p (by rw [hp]; exact hε)
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (h p hp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, h p hp⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {c c₀ : EuclideanHalfSpace 1 × N → W} {Φ : ℝ → ℝ} {a : ℝ}
  {C : Type} {g : C → EuclideanHalfSpace 1 × N} {k : EuclideanHalfSpace 1 × N → C}

/-- Let `Φ` be the shift `t ↦ t + a` on `(-∞, 1]`, `a > 0`, and let `g` turn the collar `k`
upside down: `g (k (s, y)) = (a - s, y)` for small `s`.  The map of `ℝ × N` which sends `(s, y)`
to the twist by `Φ` of the collar point `c₀ (-s, y)` when `s ≤ 0`, and to `c (g (k (s, y)))` when
`0 < s`, is a local diffeomorphism at the points `(0, y)`: near them it is
`(s, y) ↦ c (a - s, y)`.  Here `c₀` agrees with the collar `c` near the boundary. -/
theorem isLocalDiffeomorphAt_squeezeBicollar_right
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hc₀ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → c₀ p = c p)
    (ha : 0 < a) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + a)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : N), 0 ≤ s → s < ε →
      g (k (halfLineMk s, y)) = (halfLineMk (a - s), y)) (y : N) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × N => if p.1 ≤ 0 then collarTwist c Φ (c₀ (halfLineMk (-p.1), p.2))
        else c (g (k (halfLineMk p.1, p.2)))) (0, y) := by
  obtain ⟨ε₀, hε₀, hc₀⟩ := hc₀
  obtain ⟨ε₁, hε₁, hin⟩ := hin
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (c ∘ fun p : ℝ × N => (halfLineMk (a - p.1), p.2)) (0, y) :=
    IsLocalDiffeomorphAt.comp I W
      (isLocalDiffeomorphAt_prod_halfLineMk_sub (p := ((0 : ℝ), y)) ha) (hc _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  have hev : ∀ᶠ p : ℝ × N in 𝓝 ((0 : ℝ), y), -min 1 ε₀ < p.1 ∧ p.1 < ε₁ :=
    continuous_fst.continuousAt.eventually
      (Ioo_mem_nhds (neg_lt_zero.2 (lt_min one_pos hε₀)) hε₁)
  filter_upwards [hev] with p hp
  have hp1 : -p.1 < 1 := by linarith [min_le_left (1 : ℝ) ε₀]
  have hp0 : -p.1 < ε₀ := by linarith [min_le_right (1 : ℝ) ε₀]
  change c (halfLineMk (a - p.1), p.2) = _
  split_ifs with hle
  · have hcoord : (halfLineMk (-p.1)).1 0 < ε₀ := by
      change halfLineCoord (halfLineMk (-p.1)) < ε₀
      rw [halfLineCoord_mk_of_nonneg (by linarith)]
      exact hp0
    rw [hc₀ _ hcoord, collarTwist_apply hinj, halfLineMap_mk Φ (by linarith), hΦ0 _ hp1.le]
    congr 3
    ring
  · rw [hin p.1 p.2 (not_le.1 hle).le hp.2]

/-- Let `Φ` be the shift `t ↦ t + a` on `(-∞, 1]`, `a > 0`, and let `g` turn the collar `k`
upside down: `g (k (s, y)) = (a - s, y)` for small `s`.  The map of `ℝ × N` which sends `(s, y)`
to `c (g (k (-s, y)))` when `s ≤ 0`, and to the twist by `Φ` of the collar point `c₀ (s, y)` when
`0 < s`, is a local diffeomorphism at the points `(0, y)`: near them it is
`(s, y) ↦ c (a + s, y)`.  Here `c₀` agrees with the collar `c` near the boundary. -/
theorem isLocalDiffeomorphAt_squeezeBicollar_left
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hc₀ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → c₀ p = c p)
    (ha : 0 < a) (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + a)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : N), 0 ≤ s → s < ε →
      g (k (halfLineMk s, y)) = (halfLineMk (a - s), y)) (y : N) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × N => if p.1 ≤ 0 then c (g (k (halfLineMk (-p.1), p.2)))
        else collarTwist c Φ (c₀ (halfLineMk p.1, p.2))) (0, y) := by
  obtain ⟨ε₀, hε₀, hc₀⟩ := hc₀
  obtain ⟨ε₁, hε₁, hout⟩ := hout
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (c ∘ fun p : ℝ × N => (halfLineMk (a + p.1), p.2)) (0, y) :=
    IsLocalDiffeomorphAt.comp I W
      (isLocalDiffeomorphAt_prod_halfLineMk_add (p := ((0 : ℝ), y)) (by simpa using ha)) (hc _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  have hev : ∀ᶠ p : ℝ × N in 𝓝 ((0 : ℝ), y), -ε₁ < p.1 ∧ p.1 < min 1 ε₀ :=
    continuous_fst.continuousAt.eventually
      (Ioo_mem_nhds (neg_lt_zero.2 hε₁) (lt_min one_pos hε₀))
  filter_upwards [hev] with p hp
  have hp1 : p.1 < 1 := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hp0 : p.1 < ε₀ := lt_of_lt_of_le hp.2 (min_le_right _ _)
  change c (halfLineMk (a + p.1), p.2) = _
  split_ifs with hle
  · rw [hout (-p.1) p.2 (by linarith) (by linarith)]
    congr 3
    ring
  · have hpos : 0 ≤ p.1 := (not_le.1 hle).le
    have hcoord : (halfLineMk p.1).1 0 < ε₀ := by
      change halfLineCoord (halfLineMk p.1) < ε₀
      rw [halfLineCoord_mk_of_nonneg hpos]
      exact hp0
    rw [hc₀ _ hcoord, collarTwist_apply hinj, halfLineMap_mk Φ hpos, hΦ0 _ hp1.le]
    congr 3
    ring

section Seam

variable [T2Space W] [CompactSpace N] [TopologicalSpace C] [ChartedSpace H C]

/-- **The seam of a squeeze, first form.**  Let `c` be a collar in `W`, `Φ` a strictly
increasing diffeomorphism of the line which is the shift `t ↦ t + a` on `(-∞, 1]`, `a > 0`, and
the identity far out, and `g` a continuous injective map from `C` onto the part `{t ≤ a} × N` of
`[0, ∞) × N` which is a local diffeomorphism off the face `k ({0} × N)` of `C` and turns the
collar `k` of that face upside down.  Then the squeeze `collarTwist c Φ` of `W` and the map
`c ∘ g` from `C` present `W` as `W` and `C` glued along `N`: they are continuous and injective,
their images cover `W` and meet exactly along the face, off the face they are local
diffeomorphisms, and the two collars of the face make a two-sided collar.  The collar `c₀` which
parametrises the face in `W` need only agree with `c` near the boundary. -/
theorem squeeze_seam_right
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hc₀ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → c₀ p = c p)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (ha : 0 < a)
    (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + a) {R : ℝ} (hΦR : ∀ t, R ≤ t → Φ t = t)
    (hg : Continuous g) (hginj : Injective g) (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ k '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I ((𝓡∂ 1).prod J) ∞ g w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : N), 0 ≤ s → s < ε →
      g (k (halfLineMk s, y)) = (halfLineMk (a - s), y)) :
    (Continuous (collarTwist c Φ) ∧ Continuous (c ∘ g)) ∧
    (Injective (collarTwist c Φ) ∧ Injective (c ∘ g)) ∧
    (range (collarTwist c Φ) ∪ range (c ∘ g) = univ ∧
      ∀ w₁ w₂, collarTwist c Φ w₁ = (c ∘ g) w₂ ↔
        ∃ y : N, w₁ = c₀ (halfLineMk 0, y) ∧ w₂ = k (halfLineMk 0, y)) ∧
    (∀ w, w ∉ c₀ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ (collarTwist c Φ) w) ∧
    (∀ w, w ∉ k '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ (c ∘ g) w) ∧
    ∀ y : N, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × N => if p.1 ≤ 0 then collarTwist c Φ (c₀ (halfLineMk (-p.1), p.2))
        else (c ∘ g) (k (halfLineMk p.1, p.2))) (0, y) := by
  have hΦ : Φ 0 = a := by rw [hΦ0 0 zero_le_one]; ring
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ.symm ▸ ha.le
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  have himg := image_zero_eq_of_eq_near hc₀
  have h5 : ∀ y, g (k (halfLineMk 0, y)) = (halfLineMk a, y) := fun y => by
    obtain ⟨ε₁, hε₁, hin⟩ := hin
    rw [hin 0 y le_rfl hε₁, sub_zero]
  have h6 : ∀ y, c₀ (halfLineMk 0, y) = c (halfLineMk 0, y) := fun y => by
    obtain ⟨ε₀, hε₀, hc₀⟩ := hc₀
    refine hc₀ _ ?_
    change halfLineCoord (halfLineMk 0) < ε₀
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact hε₀
  refine ⟨⟨(contMDiff_collarTwist hc hinj Φ.contMDiff.contDiff hnn hΦR).continuous,
    hc.contMDiff.continuous.comp hg⟩,
    ⟨injective_collarTwist hinj hnn hmono.injective.injOn, hinj.comp hginj⟩,
    ⟨range_collarTwist_union_range_comp hinj Φ hmono ha hΦ hrange, fun w₁ w₂ => ?_⟩,
    fun w hw => ?_, fun w hw => ?_,
    isLocalDiffeomorphAt_squeezeBicollar_right hc hinj hc₀ ha hΦ0 hin⟩
  · rw [Function.comp_apply, collarTwist_eq_comp_iff hinj Φ hmono ha hΦ hrange]
    constructor
    · rintro ⟨y, h1, h2⟩
      exact ⟨y, h1.trans (h6 y).symm, hginj (h2.trans (h5 y).symm)⟩
    · rintro ⟨y, h1, rfl⟩
      exact ⟨y, h1.trans (h6 y), h5 y⟩
  · rw [himg] at hw
    exact isLocalDiffeomorphAt_collarTwist_of_notMem_zero hc hinj Φ hmono h0 hΦR hw
  · exact IsLocalDiffeomorphAt.comp I W (hloc w hw) (hc (g w))

/-- **The seam of a squeeze, second form.**  As `Manifold.squeeze_seam_right`, with the two
pieces in the other order: the map `c ∘ g` from `C` and the squeeze `collarTwist c Φ` of `W`
present `W` as `C` and `W` glued along `N`. -/
theorem squeeze_seam_left
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (hc₀ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε → c₀ p = c p)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (ha : 0 < a)
    (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + a) {R : ℝ} (hΦR : ∀ t, R ≤ t → Φ t = t)
    (hg : Continuous g) (hginj : Injective g) (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, w ∉ k '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I ((𝓡∂ 1).prod J) ∞ g w)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (y : N), 0 ≤ s → s < ε →
      g (k (halfLineMk s, y)) = (halfLineMk (a - s), y)) :
    (Continuous (c ∘ g) ∧ Continuous (collarTwist c Φ)) ∧
    (Injective (c ∘ g) ∧ Injective (collarTwist c Φ)) ∧
    (range (c ∘ g) ∪ range (collarTwist c Φ) = univ ∧
      ∀ w₁ w₂, (c ∘ g) w₁ = collarTwist c Φ w₂ ↔
        ∃ y : N, w₁ = k (halfLineMk 0, y) ∧ w₂ = c₀ (halfLineMk 0, y)) ∧
    (∀ w, w ∉ k '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ (c ∘ g) w) ∧
    (∀ w, w ∉ c₀ '' {p | p.1.1 0 = 0} → IsLocalDiffeomorphAt I I ∞ (collarTwist c Φ) w) ∧
    ∀ y : N, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞
      (fun p : ℝ × N => if p.1 ≤ 0 then (c ∘ g) (k (halfLineMk (-p.1), p.2))
        else collarTwist c Φ (c₀ (halfLineMk p.1, p.2))) (0, y) := by
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6, -⟩ :=
    squeeze_seam_right hc hinj hc₀ Φ hmono ha hΦ0 hΦR hg hginj hrange hloc hout
  refine ⟨⟨h1.2, h1.1⟩, ⟨h2.2, h2.1⟩, ⟨by rw [union_comm]; exact h3, fun w₁ w₂ => ?_⟩, h6, h5,
    isLocalDiffeomorphAt_squeezeBicollar_left hc hinj hc₀ ha hΦ0 hout⟩
  rw [eq_comm, h4 w₂ w₁]
  exact ⟨fun ⟨y, h, h'⟩ => ⟨y, h', h⟩, fun ⟨y, h, h'⟩ => ⟨y, h', h⟩⟩

end Seam

end Manifold
