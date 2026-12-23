/-
Squeezing a manifold into itself along a collar.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Squeezing a manifold along a collar

Let `c : [0, ∞) × N → W` be a collar in a manifold `W` and `Φ` a strictly increasing
diffeomorphism of the line which is the shift `t ↦ t + a` near `0` and the identity far out.  The
twist `Manifold.collarTwist c Φ` squeezes `W` into itself: it is injective, misses exactly the
part `c ({t < a} × N)` of the collar, and away from the boundary part `c ({0} × N)` it is a local
diffeomorphism which preserves every orientation.  The room `c ({t ≤ a} × N)` so made can be
filled by another manifold `C` through a chart `g : C → [0, ∞) × N` onto `{t ≤ a} × N`.  This is
the mechanism behind the unit laws for the gluing of bordisms.

## Main results

* `Manifold.exists_diffeomorph_shift_eq_id`: the diffeomorphism `Φ` exists.
* `Manifold.isLocalDiffeomorphAt_prodMap_halfLineMap`,
  `Manifold.isLocalDiffeomorphAt_prod_halfLineMk_sub`,
  `Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add`: local diffeomorphisms of products with the
  half line induced by real functions.
* `Manifold.isLocalDiffeomorphAt_collarTwist_of_notMem_zero`,
  `Manifold.Orientation.preservesAt_collarTwist_of_notMem_zero`: the squeeze is an
  orientation-preserving local diffeomorphism away from `c ({0} × N)`.
* `Manifold.range_collarTwist_of_strictMono`, `Manifold.range_collarTwist_union_range_comp`,
  `Manifold.collarTwist_eq_comp_iff`: the range of the squeeze, and how it meets a chart of the
  room.
* `Manifold.Orientation.preservesAt_of_collar_chart`: a chart of the room which undoes an
  orientation-preserving collar near the boundary preserves orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

/-- For `a > 0` there is a strictly increasing diffeomorphism of the line which is the shift
`t ↦ t + a` on `(-∞, 1]` and the identity on `[a + 2, ∞)`. -/
theorem exists_diffeomorph_shift_eq_id {a : ℝ} (ha : 0 < a) :
    ∃ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ ∧ (∀ t, t ≤ 1 → Φ t = t + a) ∧
      ∀ t, a + 2 ≤ t → Φ t = t := by
  obtain ⟨Φ, hmono, -, h0, h1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := a + 2) (α₀ := 1) (β₀ := a) (α₁ := 1) (β₁ := 0) (by linarith) one_pos one_pos
    (by linarith)
  refine ⟨Φ, hmono, fun t ht => ?_, fun t ht => ?_⟩
  · rw [h0 t ht]; ring
  · rw [h1 t ht]; ring

section Squeeze

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]
  {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  {c : EuclideanHalfSpace 1 × N → W}

/-- The map `(p, x) ↦ (halfLineMap Φ p, x)` of `[0, ∞) × N`, for a strictly increasing
diffeomorphism `Φ` of the line with `Φ 0 ≥ 0`, is a local diffeomorphism at the points whose
half-line coordinate is positive. -/
theorem isLocalDiffeomorphAt_prodMap_halfLineMap (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (hmono : StrictMono Φ) (h0 : 0 ≤ Φ 0) {q : EuclideanHalfSpace 1 × N}
    (hq : 0 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (Prod.map (halfLineMap Φ) (id : N → N)) q := by
  have hsymm : ∀ s, Φ 0 < s → 0 < Φ.symm s := by
    intro s hs
    by_contra hcon
    have h1 : Φ (Φ.symm s) ≤ Φ 0 := hmono.monotone (not_lt.1 hcon)
    rw [Φ.apply_symm_apply] at h1
    exact absurd hs (not_lt.2 h1)
  exact isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
    (U := Ioi 0) (V := Ioi (Φ 0)) isOpen_Ioi isOpen_Ioi (φ := Φ) (ψ := Φ.symm)
    Φ.contMDiff.contDiff.contDiffOn Φ.symm.contMDiff.contDiff.contDiffOn
    (fun t ht _ => ⟨hmono ht, h0.trans (hmono ht).le⟩)
    (fun s hs _ => ⟨hsymm s hs, (hsymm s hs).le⟩)
    (fun t _ _ => Φ.symm_apply_apply t) (fun s _ _ => Φ.apply_symm_apply s) (p := q) hq

/-- The map `(s, x) ↦ (a - s, x)` from `ℝ × N` to `[0, ∞) × N` is a local diffeomorphism at the
points with `s < a`. -/
theorem isLocalDiffeomorphAt_prod_halfLineMk_sub {a : ℝ} {p : ℝ × N} (hp : p.1 < a) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × N => (halfLineMk (a - p.1), p.2)) p := by
  exact isRealCoord_real.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
    (U := Iio a) (V := Ioi 0) isOpen_Iio isOpen_Ioi (φ := fun s => a - s) (ψ := fun t => a - t)
    (contDiff_const.sub contDiff_id).contDiffOn (contDiff_const.sub contDiff_id).contDiffOn
    (fun t ht _ => ⟨by change 0 < a - t; linarith [show t < a from ht],
      by change 0 ≤ a - t; linarith [show t < a from ht]⟩)
    (fun s hs _ => ⟨by change a - s < a; linarith [show (0:ℝ) < s from hs], mem_univ _⟩)
    (fun t _ _ => by ring) (fun s _ _ => by ring) (p := p) hp

/-- The map `(s, x) ↦ (a + s, x)` from `ℝ × N` to `[0, ∞) × N` is a local diffeomorphism at the
points with `-a < s`. -/
theorem isLocalDiffeomorphAt_prod_halfLineMk_add {a : ℝ} {p : ℝ × N} (hp : -a < p.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) ((𝓡∂ 1).prod J) ∞
      (fun p : ℝ × N => (halfLineMk (a + p.1), p.2)) p := by
  exact isRealCoord_real.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
    (U := Ioi (-a)) (V := Ioi 0) isOpen_Ioi isOpen_Ioi (φ := fun s => a + s) (ψ := fun t => t - a)
    (contDiff_const.add contDiff_id).contDiffOn (contDiff_id.sub contDiff_const).contDiffOn
    (fun t ht _ => ⟨by change 0 < a + t; linarith [show -a < t from ht],
      by change 0 ≤ a + t; linarith [show -a < t from ht]⟩)
    (fun s hs _ => ⟨by change -a < s - a; linarith [show (0:ℝ) < s from hs], mem_univ _⟩)
    (fun t _ _ => by ring) (fun s _ _ => by ring) (p := p) hp

/-- The twist of a collar by a strictly increasing diffeomorphism `Φ` of the line with `Φ 0 ≥ 0`
which is the identity on `[R, ∞)` is a local diffeomorphism at every point outside the boundary
part `c ({0} × N)` of the collar. -/
theorem isLocalDiffeomorphAt_collarTwist_of_notMem_zero [T2Space W] [CompactSpace N]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (h0 : 0 ≤ Φ 0) {R : ℝ}
    (hR : ∀ t, R ≤ t → Φ t = t) {w : W} (hw : w ∉ c '' {q | halfLineCoord q.1 = 0}) :
    IsLocalDiffeomorphAt I I ∞ (collarTwist c Φ) w := by
  by_cases hw' : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw'
    have hq : 0 < halfLineCoord q.1 :=
      lt_of_le_of_ne (halfLineCoord_nonneg q.1) fun h => hw ⟨q, h.symm, rfl⟩
    exact isLocalDiffeomorphAt_collarTwist_apply hc hinj
      (isLocalDiffeomorphAt_prodMap_halfLineMap Φ hmono h0 hq)
  · exact isLocalDiffeomorphAt_collarTwist_of_notMem hc.contMDiff.continuous hinj hR
      fun ⟨q, _, h⟩ => hw' ⟨q, h⟩

/-- The twist of a collar by a strictly increasing diffeomorphism `Φ` of the line with `Φ 0 ≥ 0`
which is the identity on `[R, ∞)` preserves every orientation at every point outside the boundary
part `c ({0} × N)` of the collar. -/
theorem Orientation.preservesAt_collarTwist_of_notMem_zero [IsManifold I 1 W]
    [FiniteDimensional ℝ E] [T2Space W] [CompactSpace N] (o : Orientation I W)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hinj : Injective c)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (h0 : 0 ≤ Φ 0) {R : ℝ}
    (hR : ∀ t, R ≤ t → Φ t = t) {w : W} (hw : w ∉ c '' {q | halfLineCoord q.1 = 0}) :
    o.PreservesAt o (collarTwist c Φ) w := by
  by_cases hw' : w ∈ range c
  · obtain ⟨⟨p, x⟩, rfl⟩ := hw'
    have hq : 0 < halfLineCoord p :=
      lt_of_le_of_ne (halfLineCoord_nonneg p) fun h => hw ⟨(p, x), h.symm, rfl⟩
    exact o.preservesAt_collarTwist_of_pos hc hinj hR
      (fun p' hp' => isLocalDiffeomorphAt_prodMap_halfLineMap Φ hmono h0 hp') hq
  · exact o.preservesAt_collarTwist_of_notMem hc.contMDiff.continuous hinj hR
      fun ⟨q, _, h⟩ => hw' ⟨q, h⟩

end Squeeze

section SqueezeRange

variable {N : Type} {W : Type} {c : EuclideanHalfSpace 1 × N → W}

/-- The twist of a collar by a strictly increasing diffeomorphism `Φ` of the line with `Φ 0 ≥ 0`
misses exactly the part `c ({t < Φ 0} × N)` of the collar. -/
theorem range_collarTwist_of_strictMono (hinj : Injective c) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (hmono : StrictMono Φ) (h0 : 0 ≤ Φ 0) :
    range (collarTwist c Φ) = (c '' {q | halfLineCoord q.1 < Φ 0})ᶜ := by
  refine range_collarTwist hinj h0 (fun t ht => hmono.monotone ht) fun s hs => ?_
  refine ⟨Φ.symm s, ?_, Φ.apply_symm_apply s⟩
  by_contra hcon
  have h1 : Φ (Φ.symm s) < Φ 0 := hmono (not_le.1 hcon)
  rw [Φ.apply_symm_apply] at h1
  exact absurd hs (not_le.2 h1)

/-- Let `Φ` be a strictly increasing diffeomorphism of the line with `Φ 0 = a > 0`, and let `g`
be a map onto the part `{t ≤ a} × N` of `[0, ∞) × N`.  The twist of the collar `c` by `Φ` and
the map `c ∘ g` together cover `W`. -/
theorem range_collarTwist_union_range_comp (hinj : Injective c)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) {a : ℝ} (ha : 0 < a) (hΦ : Φ 0 = a)
    {C : Type} {g : C → EuclideanHalfSpace 1 × N}
    (hrange : range g = {q | halfLineCoord q.1 ≤ a}) :
    range (collarTwist c Φ) ∪ range (c ∘ g) = univ := by
  rw [range_collarTwist_of_strictMono hinj Φ hmono (hΦ.symm ▸ ha.le), hΦ, range_comp, hrange]
  refine eq_univ_of_forall fun w => ?_
  by_cases hw : w ∈ c '' {q | halfLineCoord q.1 < a}
  · obtain ⟨q, hq, rfl⟩ := hw
    exact Or.inr ⟨q, show halfLineCoord q.1 ≤ a from le_of_lt hq, rfl⟩
  · exact Or.inl hw

/-- Let `Φ` be a strictly increasing diffeomorphism of the line with `Φ 0 = a > 0`, and let `g`
be a map onto the part `{t ≤ a} × N` of `[0, ∞) × N`.  The twist of the collar `c` by `Φ` and
the map `c ∘ g` take the same value exactly at a boundary point `c (0, y)` and a point which `g`
sends to `(a, y)`. -/
theorem collarTwist_eq_comp_iff (hinj : Injective c) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)
    (hmono : StrictMono Φ) {a : ℝ} (ha : 0 < a) (hΦ : Φ 0 = a) {C : Type}
    {g : C → EuclideanHalfSpace 1 × N} (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (w₁ : W) (w₂ : C) :
    collarTwist c Φ w₁ = c (g w₂) ↔
      ∃ y, w₁ = c (halfLineMk 0, y) ∧ g w₂ = (halfLineMk a, y) := by
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ.symm ▸ ha.le
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  have hseam : ∀ y, collarTwist c Φ (c (halfLineMk 0, y)) = c (halfLineMk a, y) := by
    intro y
    rw [collarTwist_apply hinj, halfLineMap_mk Φ le_rfl, hΦ]
  constructor
  · intro h
    have h1 : c (g w₂) ∈ range (collarTwist c Φ) := ⟨w₁, h⟩
    rw [range_collarTwist_of_strictMono hinj Φ hmono h0, hΦ] at h1
    have h2 : halfLineCoord (g w₂).1 ≤ a := by
      have h3 : g w₂ ∈ range g := ⟨w₂, rfl⟩
      rw [hrange] at h3
      exact h3
    have h3 : halfLineCoord (g w₂).1 = a :=
      le_antisymm h2 (not_lt.1 fun hlt => h1 ⟨g w₂, hlt, rfl⟩)
    have h4 : g w₂ = (halfLineMk a, (g w₂).2) :=
      Prod.ext (halfLine_ext (by rw [h3, halfLineCoord_mk_of_nonneg ha.le])) rfl
    refine ⟨(g w₂).2, ?_, h4⟩
    apply injective_collarTwist hinj hnn hmono.injective.injOn
    rw [h, hseam, ← h4]
  · rintro ⟨y, rfl, h⟩
    rw [hseam, h]

/-- Let `g` be an injective map onto the part `{t ≤ a} × N` of `[0, ∞) × N` and `k` a map with
`g (k (0, y)) = (a, y)` for all `y`.  A point outside `k ({0} × N)` is sent by `g` to a point
of half-line coordinate less than `a`. -/
theorem halfLineCoord_lt_of_notMem_image_zero {C : Type} {g : C → EuclideanHalfSpace 1 × N}
    {k : EuclideanHalfSpace 1 × N → C} {a : ℝ} (ha : 0 < a) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (h5 : ∀ y, g (k (halfLineMk 0, y)) = (halfLineMk a, y)) {w : C}
    (hw : w ∉ k '' {p | halfLineCoord p.1 = 0}) : halfLineCoord (g w).1 < a := by
  have h2 : halfLineCoord (g w).1 ≤ a := by
    have h3 : g w ∈ range g := ⟨w, rfl⟩
    rw [hrange] at h3
    exact h3
  refine lt_of_le_of_ne h2 fun h3 => hw ?_
  have h4 : g w = (halfLineMk a, (g w).2) :=
    Prod.ext (halfLine_ext (by rw [h3, halfLineCoord_mk_of_nonneg ha.le])) rfl
  exact ⟨(halfLineMk 0, (g w).2), halfLineCoord_mk_of_nonneg le_rfl,
    hginj ((h5 _).trans h4.symm)⟩

/-- Let `k` be a map with `g (k (0, y)) = (a, y)` for all `y`.  A point sent by `g` to a point
of half-line coordinate less than `a` lies outside `k ({0} × N)`. -/
theorem notMem_image_zero_of_halfLineCoord_lt {C : Type} {g : C → EuclideanHalfSpace 1 × N}
    {k : EuclideanHalfSpace 1 × N → C} {a : ℝ} (ha : 0 < a)
    (h5 : ∀ y, g (k (halfLineMk 0, y)) = (halfLineMk a, y)) {w : C}
    (hw : halfLineCoord (g w).1 < a) : w ∉ k '' {p | halfLineCoord p.1 = 0} := by
  rintro ⟨p, hp, rfl⟩
  have hp' : p = (halfLineMk 0, p.2) :=
    Prod.ext (halfLine_ext (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hp)) rfl
  rw [hp', h5, halfLineCoord_mk_of_nonneg ha.le] at hw
  exact lt_irrefl _ hw

end SqueezeRange

/-- The set of points of the half line with coordinate less than `a` is preconnected. -/
theorem isPreconnected_setOf_halfLineCoord_lt (a : ℝ) :
    IsPreconnected {p : EuclideanHalfSpace 1 | halfLineCoord p < a} := by
  have h : {p : EuclideanHalfSpace 1 | halfLineCoord p < a} = halfLineMk '' (Iio a ∩ Ici 0) := by
    ext p
    constructor
    · intro hp
      exact ⟨halfLineCoord p, ⟨hp, halfLineCoord_nonneg p⟩, halfLineMk_coord p⟩
    · rintro ⟨t, ⟨ht, ht0⟩, rfl⟩
      change halfLineCoord (halfLineMk t) < a
      rw [halfLineCoord_mk_of_nonneg ht0]
      exact ht
  rw [h]
  exact ((convex_Iio a).inter (convex_Ici 0)).isPreconnected.image _
    continuous_halfLineMk.continuousOn

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {C : Type} [TopologicalSpace C] [ChartedSpace H C] [IsManifold I 1 C]

/-- Let `C` be a compact manifold with an orientation-preserving collar `k : [0, ∞) × N → C`, and
let `g` be a continuous injective map from `C` onto the part `{t ≤ a} × N` of `[0, ∞) × N` which
undoes the collar near the boundary and is a local diffeomorphism where its half-line coordinate
is less than `a`.  Then `g` preserves orientation at all such points: it does so near the
boundary, where it undoes `k`, and every point is joined to the boundary by the curve on which
the second coordinate of `g` is constant. -/
theorem Orientation.preservesAt_of_collar_chart [CompactSpace C] [T2Space N]
    {oC : Orientation I C} {oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)}
    {k : EuclideanHalfSpace 1 × N → C} {g : C → EuclideanHalfSpace 1 × N} {a : ℝ} (ha : 0 < a)
    (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ k) (hko : oP.Preserves oC k)
    (hg : Continuous g) (hginj : Injective g)
    (hrange : range g = {q | halfLineCoord q.1 ≤ a})
    (hloc : ∀ w, halfLineCoord (g w).1 < a → IsLocalDiffeomorphAt I ((𝓡∂ 1).prod J) ∞ g w)
    (hgk : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → g (k p) = p)
    {w : C} (hw : halfLineCoord (g w).1 < a) : oC.PreservesAt oP g w := by
  obtain ⟨ε, hε, hgk⟩ := hgk
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have hemb : Topology.IsClosedEmbedding g := hg.isClosedEmbedding hginj
  have hU : IsPreconnected {w' | halfLineCoord (g w').1 < a ∧ (g w').2 = (g w).2} := by
    rw [← hemb.isInducing.isPreconnected_image]
    have himg : g '' {w' | halfLineCoord (g w').1 < a ∧ (g w').2 = (g w).2} =
        (fun p : EuclideanHalfSpace 1 => (p, (g w).2)) '' {p | halfLineCoord p < a} := by
      ext q
      constructor
      · rintro ⟨w', ⟨h1, h2⟩, rfl⟩
        exact ⟨(g w').1, h1, Prod.ext rfl h2.symm⟩
      · rintro ⟨p, hp, rfl⟩
        have hmem : (p, (g w).2) ∈ range g := by
          rw [hrange]
          exact le_of_lt (show halfLineCoord p < a from hp)
        obtain ⟨w', hw'⟩ := hmem
        exact ⟨w', ⟨by rw [hw']; exact hp, by rw [hw']⟩, hw'⟩
    rw [himg]
    exact (isPreconnected_setOf_halfLineCoord_lt a).image _
      (Continuous.prodMk_left (g w).2).continuousOn
  have hδpos : 0 < min ε a / 2 := by positivity
  have hδε : min ε a / 2 < ε := lt_of_lt_of_le (half_lt_self (lt_min hε ha)) (min_le_left _ _)
  have hδa : min ε a / 2 < a := lt_of_lt_of_le (half_lt_self (lt_min hε ha)) (min_le_right _ _)
  have hp₀ : halfLineCoord (halfLineMk (min ε a / 2)) = min ε a / 2 :=
    halfLineCoord_mk_of_nonneg hδpos.le
  have hgp₀ : g (k (halfLineMk (min ε a / 2), (g w).2)) = (halfLineMk (min ε a / 2), (g w).2) :=
    hgk _ (by rw [hp₀]; exact hδε)
  have hw₀ : halfLineCoord (g (k (halfLineMk (min ε a / 2), (g w).2))).1 < a ∧
      (g (k (halfLineMk (min ε a / 2), (g w).2))).2 = (g w).2 := by
    rw [hgp₀]
    exact ⟨by rw [hp₀]; exact hδa, rfl⟩
  have hloc₀ := hloc _ hw₀.1
  have h₀ : oC.PreservesAt oP g (k (halfLineMk (min ε a / 2), (g w).2)) := by
    refine Orientation.PreservesAt.of_comp_right (hko _) ?_ (hloc₀.mdifferentiableAt (by simp))
      ((hk _).mdifferentiableAt (by simp))
    refine (oP.preservesAt_id _).congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < ε} :=
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds (show halfLineCoord (halfLineMk (min ε a / 2)) < ε by
      rw [hp₀]; exact hδε)] with p hp
    exact (hgk p hp).symm
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
    (fun w' hw' => hloc w' hw'.1) hw₀ ⟨hw, rfl⟩

end Chart

end Manifold
