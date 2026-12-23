/-
Sums of triples along balls that meet the graphs in cones over a row of ends.
-/
import Canon.Lemmas.Published5.SphereSum.Balls
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Ball.Action

/-!
# Sums along cones

The official sums of triples, `Published5.IsSphereSum` and `Published5.IsSelfSum`, are taken along
balls that hold nothing or one straight arc, and those of the proofs along balls that hold one coupon
with its legs.  Both are sums along cones: each ball meets its graph in a cone over a row of ends
`U = ((U₁, ε₁), …, (Uₙ, εₙ))` on its boundary sphere.

## Main definitions

* `Links5.SphereSum.IsConeSum U T₁ w₁ T₂ w₂ T w`: the triple `(M, T, w)` is a sum of `(M₁, T₁, w₁)`
  and `(M₂, T₂, w₂)` along two balls with cones over the row `U`.
* `Links5.SphereSum.IsConeSelfSum U T₁ w₁ T w`: the triple `(M, T, w)` is a sum of `(M₁, T₁, w₁)`
  with itself along two such balls.

## Main results

* `Links5.SphereSum.isConeSum_of_isSphereSum`, `Links5.SphereSum.isConeSelfSum_of_isSelfSum`: **the
  official sums are sums along cones**.
-/

universe u

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB AlgebraicTopology
open Published5.IsSphereSum
open scoped Manifold ContDiff

noncomputable section

namespace Links5.SphereSum

/-- Straight ribbons of space along rays from the origin, at the distances `t ∈ A` from it: one for
each end `U k = (X, ε)` of a row.  The `k`-th ribbon lies on the ray through the place `p k` of the
unit sphere and has the colour `X`.  It runs away from the origin when the sign `ε` is `+` and
towards it when `ε` is `-`, and it is framed by the vector `v k` all along. -/
def rays {C : Type*} {n : ℕ} (U : Fin n → C × Bool)
    (p : Fin n ↪ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (A : Set ℝ) :
    Set (Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :=
  {z | ∃ k, ∃ t ∈ A, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨t • (p k).1, (if (U k).2 then a else -a) • (p k).1, b • v k + c • (p k).1, (U k).1⟩}

section Cone

variable {C : Type*} [Category C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In the ball `i`, the figure `F` is a cone over the row of ends `U`, which lie at the places
`p k` of the unit sphere and are framed by the vectors `v k`.  For some radius `r > 1`, and in the
coordinates of the ball:

* the points of `F` at a distance less than `r` from the origin form a star-shaped set about the
  origin, and there are none when the row is empty;
* the ribbons of `F` at such a distance, but for the origin, are parts of the straight ribbons of
  the row (`Links5.SphereSum.rays`);
* from the distance `1` on, `F` consists of these straight ribbons and has no coupons. -/
def IsCone {n : ℕ} (i : EuclideanSpace ℝ (Fin 3) → M)
    (F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C))
    (U : Fin n → C × Bool) (p : Fin n ↪ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : Fin n → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ r > 1,
    StarConvex ℝ 0 {x ∈ ball 0 r | i x ∈ points F} ∧ (n = 0 → i 0 ∉ points F) ∧
    {z ∈ F.1 | z.1 ∈ i '' (ball 0 r \ {0})} ⊆ move I (𝓡 3) i (rays U p v (Ioo 0 r)) ∧
    move I (𝓡 3) i (rays U p v (Ico 1 r)) ⊆ F.1 ∧
    ∀ w ∈ F.2, Disjoint (range w.1) (i '' (ball 0 r \ ball 0 1))

/-- A ball that does not meet the figure is a cone over the empty row. -/
theorem isCone_of_isArc_none {i : EuclideanSpace ℝ (Fin 3) → M}
    {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C)}
    {p v : EuclideanSpace ℝ (Fin 3)} (h : IsArc i F none p v) (U : Fin 0 → C × Bool)
    (q : Fin 0 ↪ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v' : Fin 0 → EuclideanSpace ℝ (Fin 3)) : IsCone i F U q v' := by
  have h0 : ∀ x, i x ∉ points F := fun x hx =>
    disjoint_left.1 (isArc_none_iff.1 h) (mem_range_self x) hx
  refine ⟨2, one_lt_two, fun y hy => absurd hy.2 (h0 y), fun _ => h0 0, ?_, ?_, fun w hw =>
    (h.2 w hw).mono_right (image_subset_range _ _)⟩
  · rintro z ⟨hz, x, -, hxz⟩
    exact absurd (Or.inl ⟨z, hz, hxz.symm⟩) (h0 x)
  · rintro _ ⟨z, ⟨k, -⟩, -⟩
    exact k.elim0

/-- A point of the unit sphere and the opposite point. -/
def opposite (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Fin 2 ↪ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨![p, -p], by
    have h : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
    intro j k hjk
    fin_cases j <;> fin_cases k
    exacts [rfl, absurd hjk h, absurd hjk.symm h, rfl]⟩

omit [Category C] in
/-- The straight ribbons over two opposite points of the unit sphere, of one colour and with opposite
signs, are the line through the two points without the origin. -/
theorem mem_rays_opposite_iff {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {b : Bool} {X : C}
    {v : EuclideanSpace ℝ (Fin 3)} {A : Set ℝ} (hA : A ⊆ Ioi 0)
    {z : Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} :
    z ∈ rays ![(X, b), (X, !b)] (opposite p) (fun _ => v) A ↔
      z ∈ line (some X) (if b then p.1 else -p.1) v ∧ ‖z.1‖ ∈ A := by
  set P : EuclideanSpace ℝ (Fin 3) := if b then p.1 else -p.1 with hP
  set U : Fin 2 → C × Bool := ![(X, b), (X, !b)] with hU
  have hP1 : ‖P‖ = 1 := by
    rw [hP]
    split_ifs
    · exact norm_eq_of_mem_sphere p
    · rw [norm_neg, norm_eq_of_mem_sphere p]
  have hX : ∀ k, (U k).1 = X := fun k => by fin_cases k <;> rfl
  -- the place of an end is `P` or `-P`, according to the sign
  have hq : ∀ k, (opposite p k).1 = (if (U k).2 then (1 : ℝ) else -1) • P := fun k => by
    fin_cases k <;> cases b <;> simp [hU, hP] <;> rfl
  have key : ∀ (k : Fin 2) (t a c d : ℝ),
      (⟨t • (opposite p k).1, (if (U k).2 then a else -a) • (opposite p k).1,
        c • v + d • (opposite p k).1, (U k).1⟩ : Σ x : EuclideanSpace ℝ (Fin 3),
          TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨(if (U k).2 then t else -t) • P, a • P, c • v + (if (U k).2 then d else -d) • P, X⟩ := by
    intro k t a c d
    have h : ∀ y : ℝ, y • (opposite p k).1 = (if (U k).2 then y else -y) • P := fun y => by
      rw [hq, smul_smul]
      split_ifs <;> simp
    refine sigma_tangent_ext (h t) (Prod.ext ((h _).trans ?_) (Prod.ext ?_ (hX k)))
    · split_ifs <;> simp
    · exact congrArg (c • v + ·) (h d)
  constructor
  · rintro ⟨k, t, ht, a, ha, c, hc, d, rfl⟩
    rw [key]
    refine ⟨⟨X, rfl, _, a, ha, c, hc, _, rfl⟩, ?_⟩
    show ‖(if (U k).2 then t else -t) • P‖ ∈ A
    have h0 : |if (U k).2 then t else -t| = t := by
      split_ifs
      exacts [abs_of_pos (hA ht), (abs_neg t).trans (abs_of_pos (hA ht))]
    rwa [norm_smul, hP1, mul_one, Real.norm_eq_abs, h0]
  · rintro ⟨⟨Y, hY, t, a, ha, c, hc, d, rfl⟩, hz⟩
    obtain rfl : X = Y := Option.mem_some_iff.1 hY
    have ht : |t| ∈ A := by
      rw [← Real.norm_eq_abs, ← mul_one ‖t‖, ← hP1, ← norm_smul]
      exact hz
    have hk : ∀ s : Bool, ∃ k, (U k).2 = s := fun s => by
      by_cases h : s = b
      · exact ⟨0, h.symm⟩
      · exact ⟨1, (Bool.eq_not.2 h).symm⟩
    rcases le_or_gt 0 t with h | h
    · obtain ⟨k, hk⟩ := hk true
      refine ⟨k, t, abs_of_nonneg h ▸ ht, a, ha, c, hc, d, ?_⟩
      rw [key, hk]
      rfl
    · obtain ⟨k, hk⟩ := hk false
      refine ⟨k, -t, abs_of_neg h ▸ ht, a, ha, c, hc, -d, ?_⟩
      rw [key, hk]
      exact sigma_tangent_ext (congrArg (· • P) (neg_neg t).symm) (Prod.ext rfl
        (Prod.ext (congrArg (fun y : ℝ => c • v + y • P) (neg_neg d).symm) rfl))

/-- A straight arc is a cone over two opposite ends. -/
theorem isCone_of_isArc {i : EuclideanSpace ℝ (Fin 3) → M} (hi : Function.Injective i)
    {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C)}
    {X : C} {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {b : Bool} {v : EuclideanSpace ℝ (Fin 3)}
    (h : IsArc i F (some X) (if b then p.1 else -p.1) v) :
    IsCone i F ![(X, b), (X, !b)] (opposite p) fun _ => v := by
  set P : EuclideanSpace ℝ (Fin 3) := if b then p.1 else -p.1 with hP
  have hpts : ∀ x, i x ∈ points F ↔ ∃ t : ℝ, x = t • P := by
    intro x
    constructor
    · rintro (⟨z, hz, hzx⟩ | hx)
      · obtain ⟨_, ⟨Y, -, t, a, -, c, -, d, rfl⟩, rfl⟩ := h.1.subset ⟨hz, x, hzx.symm⟩
        exact ⟨t, (hi hzx).symm⟩
      · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
        exact absurd (mem_range_self x) (disjoint_left.1 (h.2 w hw) hx)
    · rintro ⟨t, rfl⟩
      obtain ⟨z, hz, hzt, -⟩ := h.exists_mem t
      exact Or.inl ⟨z, hz, hzt⟩
  refine ⟨2, one_lt_two, ?_, by simp, ?_, ?_, fun w hw =>
    (h.2 w hw).mono_right (image_subset_range _ _)⟩
  · rintro y ⟨hy, hy'⟩ a c ha hc hac
    obtain ⟨t, rfl⟩ := (hpts _).1 hy'
    exact ⟨convex_ball 0 2 (mem_ball_self two_pos) hy ha hc hac, (hpts _).2 ⟨c * t, by
      rw [smul_zero, zero_add, smul_smul]⟩⟩
  · rintro z ⟨hz, x, ⟨hx, hx0⟩, hxz⟩
    obtain ⟨z, hz', rfl⟩ := h.1.subset ⟨hz, x, hxz⟩
    obtain rfl : x = z.1 := hi hxz
    exact ⟨z, (mem_rays_opposite_iff Ioo_subset_Ioi_self).2
      ⟨hz', norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (h.1.superset ⟨z, ((mem_rays_opposite_iff fun t ht => one_pos.trans_le ht.1).1 hz).1,
      rfl⟩).1

end Cone

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The triple `(M, T, w)` is a sum of the triples `(M₁, T₁, w₁)` and `(M₂, T₂, w₂)` along a sphere
which meets `T` in the row of ends `U`: a ball of `M₁` and a ball of `M₂`, in which the graphs are
cones over the row `U` and over the same row with the opposite signs, are cut out, and the two
boundary spheres are glued. -/
def IsConeSum {n : ℕ} (U : Fin n → C × Bool)
    (T₁ : InManifold C o₁) (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1)
    (T₂ : InManifold C o₂) (w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1)
    (T : InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) : Prop :=
  ∃ (i₁ : EuclideanSpace ℝ (Fin 3) → M₁) (i₂ : EuclideanSpace ℝ (Fin 3) → M₂)
    (j₁ : M₁ → M) (j₂ : M₂ → M) (p : Fin n ↪ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : Fin n → EuclideanSpace ℝ (Fin 3)),
    IsGluing o₁ o₂ o i₁ i₂ j₁ j₂ ∧
    IsCone i₁ T₁.figure U p v ∧ IsCone i₂ T₂.figure (fun k => ((U k).1, !(U k).2)) p v ∧
    T.figure = outside I T₁.figure (i₁ '' ball 0 1) j₁ ⊔ outside I T₂.figure (i₂ '' ball 0 1) j₂ ∧
    AgreeOutside (i₁ '' ball 0 1) j₁ w₁ w ∧ AgreeOutside (i₂ '' ball 0 1) j₂ w₂ w

/-- The triple `(M, T, w)` is a sum of the triple `(M₁, T₁, w₁)` with itself along a sphere which
meets `T` in the row of ends `U`: two disjoint balls of `M₁`, in which the graph is a cone over the
row `U` and over the same row with the opposite signs, are cut out, and the two boundary spheres are
glued. -/
def IsConeSelfSum {n : ℕ} (U : Fin n → C × Bool)
    (T₁ : InManifold C o₁) (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1)
    (T : InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) : Prop :=
  ∃ (i₁ i₂ : EuclideanSpace ℝ (Fin 3) → M₁) (j : M₁ → M)
    (p : Fin n ↪ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : Fin n → EuclideanSpace ℝ (Fin 3)),
    Published5.IsSelfSum.IsGluing o₁ o i₁ i₂ j ∧
    IsCone i₁ T₁.figure U p v ∧ IsCone i₂ T₁.figure (fun k => ((U k).1, !(U k).2)) p v ∧
    T.figure = outside I T₁.figure (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) j ∧
    AgreeOutside (i₁ '' ball 0 1 ∪ i₂ '' ball 0 1) j w₁ w

/-- The row of ends of an official ball: no ends, or the two ends of an arc. -/
def row : Option C → Σ n, Fin n → C × Bool
  | none => ⟨0, ![]⟩
  | some X => ⟨2, ![(X, true), (X, false)]⟩

/-- Two balls with arcs in opposite directions, or without arcs, are cones over the row of the arc
and over the same row with the opposite signs. -/
theorem exists_isCone_of_isArc {i₁ : EuclideanSpace ℝ (Fin 3) → M₁}
    {i₂ : EuclideanSpace ℝ (Fin 3) → M₂} (h₁ : Function.Injective i₁) (h₂ : Function.Injective i₂)
    {T₁ : InManifold C o₁} {T₂ : InManifold C o₂} {X : Option C} {p v : EuclideanSpace ℝ (Fin 3)}
    (c₁ : IsArc i₁ T₁.figure X p v) (c₂ : IsArc i₂ T₂.figure X (-p) v) :
    ∃ (q : Fin (row X).1 ↪ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (u : Fin (row X).1 → EuclideanSpace ℝ (Fin 3)), IsCone i₁ T₁.figure (row X).2 q u ∧
        IsCone i₂ T₂.figure (fun k => (((row X).2 k).1, !((row X).2 k).2)) q u := by
  rcases X with - | X
  · exact ⟨⟨Fin.elim0, fun k => k.elim0⟩, ![], isCone_of_isArc_none c₁ _ _ _,
      isCone_of_isArc_none c₂ _ _ _⟩
  have hp : p ≠ 0 := c₁.linearIndependent.ne_zero 0
  have hn : 0 < ‖p‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp)
  let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hp)⟩
  have e₁ : line (some X) q.1 v = line (some X) p v := line_smul _ hn p v
  have e₂ : line (some X) (-q.1) v = line (some X) (-p) v := by
    rw [← line_smul _ hn (-p), smul_neg]
  refine ⟨opposite q, fun _ => v, isCone_of_isArc (b := true) h₁ ?_, ?_⟩
  · rwa [if_pos rfl, IsArc, e₁]
  · have h := isCone_of_isArc (p := q) (b := false) h₂ (F := T₂.figure) (X := X) (v := v) (by
      rwa [if_neg Bool.false_ne_true, IsArc, e₂])
    have e : (fun k : Fin 2 => ((![(X, true), (X, false)] k).1, !(![(X, true), (X, false)] k).2)) =
        ![(X, false), (X, !false)] := by
      funext k
      fin_cases k <;> rfl
    exact e ▸ h

/-- **Official sums are sums along cones.** -/
theorem isConeSum_of_isSphereSum {X : Option C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T₂ : InManifold C o₂} {w₂ : singularCohomologyB ℤ ↥(T₂.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : Published5.IsSphereSum X T₁ w₁ T₂ w₂ T w) : IsConeSum (row X).2 T₁ w₁ T₂ w₂ T w := by
  obtain ⟨i₁, i₂, j₁, j₂, p, v, hg, c₁, c₂, h⟩ := h
  obtain ⟨q, u, c₁, c₂⟩ := exists_isCone_of_isArc hg.1.2.1 hg.2.1.2.1 c₁ c₂
  exact ⟨i₁, i₂, j₁, j₂, q, u, hg, c₁, c₂, h⟩

/-- **Official sums of a triple with itself are sums along cones.** -/
theorem isConeSelfSum_of_isSelfSum {X : Option C}
    {T₁ : InManifold C o₁} {w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ G 1}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    (h : Published5.IsSelfSum X T₁ w₁ T w) : IsConeSelfSum (row X).2 T₁ w₁ T w := by
  obtain ⟨i₁, i₂, j, p, v, hg, c₁, c₂, h⟩ := h
  obtain ⟨q, u, c₁, c₂⟩ := exists_isCone_of_isArc hg.1.2.1 hg.2.1.2.1 c₁ c₂
  exact ⟨i₁, i₂, j, q, u, hg, c₁, c₂, h⟩

end Links5.SphereSum
