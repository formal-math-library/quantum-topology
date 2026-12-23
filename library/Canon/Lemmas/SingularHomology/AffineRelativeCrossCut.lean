import Canon.Lemmas.SingularHomology.AffineRelativeHomotopy

/-!
# Cutting a triangle by two crossing strips

Let `Φ : Q → X` be a continuous map on a convex set and `B ⊆ A` subsets of `X` with
`Φ(Q) ⊆ A`.  A triangle `p q s` of `Q` whose three edges `Φ` maps into `B` is crossed by two
convex strips `K₁` and `K₂` that `Φ` maps into `B`: the first one cuts off the corner at `p`
along a segment from a point `l₁` of the edge `p q` to a point `d₁` of the edge `p s`, the
second one cuts off the corner at `s` along a segment from a point `d₂` of the edge `p s` to a
point `t₂` of the edge `q s`, and the part that lies in neither strip at the corner `q` is a
quadrilateral `l₂ q t₁ m`, with `l₂` on the edge `p q`, `t₁` on the edge `q s` and `m` a
point of both strips; the two strips also share a point `e` of the edge `p s`.  Then the class
of the triangle in `H_2(A, B; R)` is the sum of the classes of the two small triangles and of
the quadrilateral (`relativeHomology.ofTriangle_crossCut`).

```
  q ------- t₁ -- t₂ ------ s        the edge `q s`
  |          |    |       /
  |          | K₂ |     d₂
  |          |    |   /
  l₂ ------- m    | /
  |     K₁        e
  l₁ ------- d₁ /
  |        /
  p                                  the edges `p q` (left) and `p s` (diagonal)
```

For the triangle `{x + η ≤ y}` of the plane and the strips `{|y - mid| ≤ η}`,
`{|x - mid| ≤ η}` this is the decomposition of the triangle by two horizontal and two vertical
lines into two triangles, a rectangle and pieces that lie in the strips
(`relativeHomology.ofTriangle_planeCut`, in which the vertices of the triangle and of the
pieces are listed counterclockwise).

The proof is one application of the criterion
`mem_relAffineBoundaries_of_bdry_mem_thinCycles`: the boundary of the triangle minus the
boundaries of the three pieces is the sum of five cycles, carried by the three edges of the
triangle and by the two strips.
-/

open Finsupp

universe u v w

namespace AlgebraicTopology

open TupleComplex

variable {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} {X : Type u} [TopologicalSpace X]

section CrossCut

variable (hQ : Convex ℝ Q) {Φ : C(Q, X)} {B : Set X} {p q s l₁ l₂ t₁ t₂ d₁ d₂ m e : Q}
  {K₁ K₂ : Set E}

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- A pair of points of a set `K` is a chain of tuples of points of `K`. -/
theorem single_pair_mem_supported {K : Set E} {a b : Q} (ha : (a : E) ∈ K) (hb : (b : E) ∈ K) :
    (single ![a, b] 1 : Chain Q 2) ∈
      Finsupp.supported ℤ ℤ {u : Fin 2 → Q | ∀ i, (u i : E) ∈ K} := by
  refine Finsupp.single_mem_supported ℤ 1 fun i => ?_
  fin_cases i
  · exact ha
  · exact hb

/-- The chain identity behind `relativeHomology.ofTriangle_crossCut`: the triangle `p q s`
minus the triangle `p l₁ d₁`, the quadrilateral `l₂ q t₁ m` and the triangle `d₂ t₂ s` is a
boundary modulo `B`. -/
theorem crossCut_mem (hl₁ : (l₁ : E) ∈ segment ℝ (p : E) (q : E))
    (hl₂ : (l₂ : E) ∈ segment ℝ (p : E) (q : E)) (ht₁ : (t₁ : E) ∈ segment ℝ (q : E) (s : E))
    (ht₂ : (t₂ : E) ∈ segment ℝ (q : E) (s : E)) (hd₁ : (d₁ : E) ∈ segment ℝ (p : E) (s : E))
    (hd₂ : (d₂ : E) ∈ segment ℝ (p : E) (s : E)) (he : (e : E) ∈ segment ℝ (p : E) (s : E))
    (hpq : SegmentMapsTo Φ B p q) (hqs : SegmentMapsTo Φ B q s) (hps : SegmentMapsTo Φ B p s)
    (hK₁ : Convex ℝ K₁) (hK₁B : ∀ x : Q, (x : E) ∈ K₁ → Φ x ∈ B) (hK₂ : Convex ℝ K₂)
    (hK₂B : ∀ x : Q, (x : E) ∈ K₂ → Φ x ∈ B) (h₁l₁ : (l₁ : E) ∈ K₁) (h₁l₂ : (l₂ : E) ∈ K₁)
    (h₁d₁ : (d₁ : E) ∈ K₁) (h₁m : (m : E) ∈ K₁) (h₁e : (e : E) ∈ K₁) (h₂m : (m : E) ∈ K₂)
    (h₂t₁ : (t₁ : E) ∈ K₂) (h₂d₂ : (d₂ : E) ∈ K₂) (h₂t₂ : (t₂ : E) ∈ K₂) (h₂e : (e : E) ∈ K₂) :
    tri p q s - (tri p l₁ d₁ + quad l₂ q t₁ m + tri d₂ t₂ s) ∈ relAffineBoundaries hQ Φ B 1 := by
  refine mem_relAffineBoundaries_of_bdry_mem_thinCycles hQ ?_
  have hdec : bdry Q 2 (tri p q s - (tri p l₁ d₁ + quad l₂ q t₁ m + tri d₂ t₂ s)) =
      (single ![p, q] 1 - single ![p, l₁] 1 - single ![l₁, l₂] 1 - single ![l₂, q] 1) +
      (single ![q, s] 1 - single ![q, t₁] 1 - single ![t₁, t₂] 1 - single ![t₂, s] 1) +
      (single ![p, d₁] 1 + single ![d₁, e] 1 + single ![e, d₂] 1 + single ![d₂, s] 1 -
        single ![p, s] 1) +
      (single ![l₁, l₂] 1 + single ![l₂, m] 1 + single ![m, e] 1 - single ![d₁, e] 1 -
        single ![l₁, d₁] 1) +
      (single ![t₁, t₂] 1 - single ![t₁, m] 1 - single ![d₂, t₂] 1 - single ![e, d₂] 1 -
        single ![m, e] 1) := by
    rw [map_sub, map_add, map_add, bdry_quad, bdry_tri, bdry_tri, bdry_tri]
    abel
  rw [hdec]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    ?_ ?_) ?_) ?_) ?_
  · refine hpq.mem_thinCycles ?_ ?_
    · simp only [map_sub, bdry_pair]
      abel
    · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (single_pair_mem_supported (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))
        (single_pair_mem_supported (left_mem_segment ℝ _ _) hl₁))
        (single_pair_mem_supported hl₁ hl₂))
        (single_pair_mem_supported hl₂ (right_mem_segment ℝ _ _))
  · refine hqs.mem_thinCycles ?_ ?_
    · simp only [map_sub, bdry_pair]
      abel
    · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (single_pair_mem_supported (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))
        (single_pair_mem_supported (left_mem_segment ℝ _ _) ht₁))
        (single_pair_mem_supported ht₁ ht₂))
        (single_pair_mem_supported ht₂ (right_mem_segment ℝ _ _))
  · refine hps.mem_thinCycles ?_ ?_
    · simp only [map_sub, map_add, bdry_pair]
      abel
    · exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (single_pair_mem_supported (left_mem_segment ℝ _ _) hd₁)
        (single_pair_mem_supported hd₁ he)) (single_pair_mem_supported he hd₂))
        (single_pair_mem_supported hd₂ (right_mem_segment ℝ _ _)))
        (single_pair_mem_supported (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))
  · refine mem_thinCycles_of_convex hK₁ hK₁B ?_ ?_
    · simp only [map_sub, map_add, bdry_pair]
      abel
    · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (single_pair_mem_supported h₁l₁ h₁l₂) (single_pair_mem_supported h₁l₂ h₁m))
        (single_pair_mem_supported h₁m h₁e)) (single_pair_mem_supported h₁d₁ h₁e))
        (single_pair_mem_supported h₁l₁ h₁d₁)
  · refine mem_thinCycles_of_convex hK₂ hK₂B ?_ ?_
    · simp only [map_sub, bdry_pair]
      abel
    · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (single_pair_mem_supported h₂t₁ h₂t₂) (single_pair_mem_supported h₂t₁ h₂m))
        (single_pair_mem_supported h₂d₂ h₂t₂)) (single_pair_mem_supported h₂e h₂d₂))
        (single_pair_mem_supported h₂m h₂e)

variable (R : Type v) [CommRing R] {A : Set X} (h : B ⊆ A)

/-- **Cutting a triangle by two crossing strips.**  Let `Φ` map into `B` the three edges of
the triangle `p q s` and two convex sets `K₁`, `K₂`.  Let `l₁`, `l₂` lie on the edge `p q`,
`t₁`, `t₂` on the edge `q s` and `d₁`, `e`, `d₂` on the edge `p s`, with `l₁`, `l₂`, `d₁` in
`K₁`, with `t₁`, `t₂`, `d₂` in `K₂`, with `e` in both, and let `m` be a point of both `K₁` and
`K₂`.  Then the class of the triangle `p q s` in `H_2(A, B; R)` is the sum of the classes of
the triangle `p l₁ d₁`, of the quadrilateral `l₂ q t₁ m` and of the triangle `d₂ t₂ s`. -/
theorem relativeHomology.ofTriangle_crossCut (hΦ : ∀ x, Φ x ∈ A)
    (hl₁ : (l₁ : E) ∈ segment ℝ (p : E) (q : E)) (hl₂ : (l₂ : E) ∈ segment ℝ (p : E) (q : E))
    (ht₁ : (t₁ : E) ∈ segment ℝ (q : E) (s : E)) (ht₂ : (t₂ : E) ∈ segment ℝ (q : E) (s : E))
    (hd₁ : (d₁ : E) ∈ segment ℝ (p : E) (s : E)) (hd₂ : (d₂ : E) ∈ segment ℝ (p : E) (s : E))
    (he : (e : E) ∈ segment ℝ (p : E) (s : E))
    (hpq : SegmentMapsTo Φ B p q) (hqs : SegmentMapsTo Φ B q s) (hps : SegmentMapsTo Φ B p s)
    (hK₁ : Convex ℝ K₁) (hK₁B : ∀ x : Q, (x : E) ∈ K₁ → Φ x ∈ B) (hK₂ : Convex ℝ K₂)
    (hK₂B : ∀ x : Q, (x : E) ∈ K₂ → Φ x ∈ B) (h₁l₁ : (l₁ : E) ∈ K₁) (h₁l₂ : (l₂ : E) ∈ K₁)
    (h₁d₁ : (d₁ : E) ∈ K₁) (h₁m : (m : E) ∈ K₁) (h₁e : (e : E) ∈ K₁) (h₂m : (m : E) ∈ K₂)
    (h₂t₁ : (t₁ : E) ∈ K₂) (h₂d₂ : (d₂ : E) ∈ K₂) (h₂t₂ : (t₂ : E) ∈ K₂) (h₂e : (e : E) ∈ K₂) :
    relativeHomology.ofTriangle R hQ A B h Φ p q s =
      relativeHomology.ofTriangle R hQ A B h Φ p l₁ d₁ +
        relativeHomology.ofSquare R hQ A B h Φ l₂ q t₁ m +
          relativeHomology.ofTriangle R hQ A B h Φ d₂ t₂ s := by
  have b1 : bdry Q 2 (tri p l₁ d₁) ∈ thinChains hQ Φ B 1 :=
    bdry_tri_mem_thinChains hQ (hpq.left hl₁) (SegmentMapsTo.of_convex hK₁ h₁l₁ h₁d₁ hK₁B)
      (hps.left hd₁)
  have b2 : bdry Q 2 (quad l₂ q t₁ m) ∈ thinChains hQ Φ B 1 :=
    bdry_quad_mem_thinChains hQ (hpq.right hl₂) (hqs.left ht₁)
      (SegmentMapsTo.of_convex hK₂ h₂t₁ h₂m hK₂B) (SegmentMapsTo.of_convex hK₁ h₁l₂ h₁m hK₁B)
  have b3 : bdry Q 2 (tri d₂ t₂ s) ∈ thinChains hQ Φ B 1 :=
    bdry_tri_mem_thinChains hQ (SegmentMapsTo.of_convex hK₂ h₂d₂ h₂t₂ hK₂B) (hqs.right ht₂)
      (hps.right hd₂)
  have b12 : bdry Q 2 (tri p l₁ d₁ + quad l₂ q t₁ m) ∈ thinChains hQ Φ B 1 := by
    rw [map_add]
    exact Submodule.add_mem _ b1 b2
  rw [relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ,
    relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ,
    relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ,
    relativeHomology.ofAffineChain_eq_add_of_sub_mem R hQ h
      (crossCut_mem hQ hl₁ hl₂ ht₁ ht₂ hd₁ hd₂ he hpq hqs hps hK₁ hK₁B hK₂ hK₂B h₁l₁ h₁l₂ h₁d₁
        h₁m h₁e h₂m h₂t₁ h₂d₂ h₂t₂ h₂e) b12 b3,
    relativeHomology.ofAffineChain_add R hQ h b1 b2]

end CrossCut

section Plane

/-- A point of a vertical segment of the plane. -/
theorem mk_mem_segment_right (c : ℝ) {u v w : ℝ} (huw : u ≤ w) (hwv : w ≤ v) :
    ((c, w) : ℝ × ℝ) ∈ segment ℝ ((c, u) : ℝ × ℝ) (c, v) := by
  rw [← Prod.image_mk_segment_right]
  exact ⟨w, by rw [segment_eq_Icc (huw.trans hwv)]; exact ⟨huw, hwv⟩, rfl⟩

/-- A point of a horizontal segment of the plane. -/
theorem mk_mem_segment_left (c : ℝ) {u v w : ℝ} (huw : u ≤ w) (hwv : w ≤ v) :
    ((w, c) : ℝ × ℝ) ∈ segment ℝ ((u, c) : ℝ × ℝ) (v, c) := by
  rw [← Prod.image_mk_segment_left]
  exact ⟨w, by rw [segment_eq_Icc (huw.trans hwv)]; exact ⟨huw, hwv⟩, rfl⟩

/-- A point of a segment of slope one of the plane. -/
theorem mk_mem_segment_diag (c : ℝ) {u v w : ℝ} (huw : u ≤ w) (hwv : w ≤ v) :
    ((w, w + c) : ℝ × ℝ) ∈ segment ℝ ((u, u + c) : ℝ × ℝ) (v, v + c) := by
  have key := image_segment ℝ
    ((AffineMap.id ℝ ℝ).prod (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ c)) u v
  have hw : w ∈ segment ℝ u v := by
    rw [segment_eq_Icc (huw.trans hwv)]
    exact ⟨huw, hwv⟩
  have h2 := Set.mem_image_of_mem
    ((AffineMap.id ℝ ℝ).prod (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ c)) hw
  rw [key] at h2
  simpa using h2

variable {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q) (R : Type v) [CommRing R] {A B : Set X} (h : B ⊆ A)
  {Ψ : C(Q, X)}

/-- **Cutting the triangle of pairs `x < y` of an interval at an inner point.**  Let `Ψ` be
defined on a convex set `Q` of the plane that contains the pairs `(x, y)` with
`lo < x < y < hi`, and let `η > 0` with `lo + 3 η ≤ mid` and `mid + 3 η ≤ hi`.  Suppose that
`Ψ` maps into `B` the pairs with `x ≤ lo + η`, those with `hi - η ≤ y`, those with
`y - x ≤ η`, and those with `x` or `y` within `η` of `mid`.  Then the class of the triangle
`lo + η ≤ x`, `x + η ≤ y`, `y ≤ hi - η` is the sum of the classes of the triangle of the same
shape for the interval from `lo` to `mid`, of the rectangle `lo + η ≤ x ≤ mid - η`,
`mid + η ≤ y ≤ hi - η`, and of the triangle of the same shape for the interval from `mid` to
`hi`.  The vertices are listed counterclockwise: those of a triangle in the order lower left,
upper right, upper left, those of the rectangle in the order lower left, lower right, upper
right, upper left. -/
theorem relativeHomology.ofTriangle_planeCut (hΨ : ∀ z, Ψ z ∈ A) {lo mid hi η : ℝ} (hη : 0 < η)
    (h₁ : lo + 3 * η ≤ mid) (h₂ : mid + 3 * η ≤ hi)
    (hQ' : ∀ x y : ℝ, lo < x → x < y → y < hi → (x, y) ∈ Q)
    (hleft : ∀ z : Q, (z : ℝ × ℝ).1 ≤ lo + η → Ψ z ∈ B)
    (htop : ∀ z : Q, hi - η ≤ (z : ℝ × ℝ).2 → Ψ z ∈ B)
    (hdiag : ∀ z : Q, (z : ℝ × ℝ).2 - (z : ℝ × ℝ).1 ≤ η → Ψ z ∈ B)
    (hx : ∀ z : Q, |(z : ℝ × ℝ).1 - mid| ≤ η → Ψ z ∈ B)
    (hy : ∀ z : Q, |(z : ℝ × ℝ).2 - mid| ≤ η → Ψ z ∈ B) :
    relativeHomology.ofTriangle R hQ A B h Ψ
        ⟨(lo + η, lo + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
        ⟨(hi - 2 * η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
        ⟨(lo + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ =
      relativeHomology.ofTriangle R hQ A B h Ψ
          ⟨(lo + η, lo + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid - 2 * η, mid - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(lo + η, mid - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ +
        relativeHomology.ofSquare R hQ A B h Ψ
          ⟨(lo + η, mid + η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid - η, mid + η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid - η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(lo + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ +
        relativeHomology.ofTriangle R hQ A B h Ψ
          ⟨(mid + η, mid + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(hi - 2 * η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ := by
  have hKl : Convex ℝ ((LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Iic (lo + η)) :=
    (convex_Iic _).linear_preimage _
  have hKt : Convex ℝ ((LinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Ici (hi - η)) :=
    (convex_Ici _).linear_preimage _
  have hpq : SegmentMapsTo Ψ B
      (⟨(lo + η, lo + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ : Q)
      ⟨(lo + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ :=
    SegmentMapsTo.of_convex hKl (le_refl (lo + η)) (le_refl (lo + η)) hleft
  have hqs : SegmentMapsTo Ψ B
      (⟨(lo + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ : Q)
      ⟨(hi - 2 * η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ :=
    SegmentMapsTo.of_convex hKt (le_refl (hi - η)) (le_refl (hi - η)) htop
  have hps : SegmentMapsTo Ψ B
      (⟨(lo + η, lo + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ : Q)
      ⟨(hi - 2 * η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ :=
    SegmentMapsTo.of_convex
      (S := (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Iic η)
      ((convex_Iic _).linear_preimage _)
      (show lo + 2 * η - (lo + η) ≤ η by linarith) (show hi - η - (hi - 2 * η) ≤ η by linarith)
      hdiag
  have hK₁ : Convex ℝ ((LinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Icc (mid - η) (mid + η)) :=
    (convex_Icc _ _).linear_preimage _
  have hK₂ : Convex ℝ ((LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Icc (mid - η) (mid + η)) :=
    (convex_Icc _ _).linear_preimage _
  have hK₁B : ∀ z : Q, (z : ℝ × ℝ) ∈ (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Set.Icc (mid - η) (mid + η) →
      Ψ z ∈ B := fun z hz => by
    have h1 : mid - η ≤ (z : ℝ × ℝ).2 := hz.1
    have h2 : (z : ℝ × ℝ).2 ≤ mid + η := hz.2
    exact hy z (abs_le.2 ⟨by linarith, by linarith⟩)
  have hK₂B : ∀ z : Q, (z : ℝ × ℝ) ∈ (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Icc (mid - η) (mid + η) →
      Ψ z ∈ B := fun z hz => by
    have h1 : mid - η ≤ (z : ℝ × ℝ).1 := hz.1
    have h2 : (z : ℝ × ℝ).1 ≤ mid + η := hz.2
    exact hx z (abs_le.2 ⟨by linarith, by linarith⟩)
  have d1 : ((mid - 2 * η, mid - η) : ℝ × ℝ) = (mid - 2 * η, mid - 2 * η + η) := by
    rw [Prod.mk.injEq]
    exact ⟨rfl, by ring⟩
  have d2 : ((mid + η, mid + 2 * η) : ℝ × ℝ) = (mid + η, mid + η + η) := by
    rw [Prod.mk.injEq]
    exact ⟨rfl, by ring⟩
  have d3 : ((lo + η, lo + 2 * η) : ℝ × ℝ) = (lo + η, lo + η + η) := by
    rw [Prod.mk.injEq]
    exact ⟨rfl, by ring⟩
  have d4 : ((hi - 2 * η, hi - η) : ℝ × ℝ) = (hi - 2 * η, hi - 2 * η + η) := by
    rw [Prod.mk.injEq]
    exact ⟨rfl, by ring⟩
  have m1 : mid - η ∈ Set.Icc (mid - η) (mid + η) := ⟨le_rfl, by linarith⟩
  have m2 : mid + η ∈ Set.Icc (mid - η) (mid + η) := ⟨by linarith, le_rfl⟩
  have m3 : mid ∈ Set.Icc (mid - η) (mid + η) := ⟨by linarith, by linarith⟩
  -- the cut with the vertices listed clockwise
  have key : relativeHomology.ofTriangle R hQ A B h Ψ
        ⟨(lo + η, lo + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
        ⟨(lo + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
        ⟨(hi - 2 * η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ =
      relativeHomology.ofTriangle R hQ A B h Ψ
          ⟨(lo + η, lo + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(lo + η, mid - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid - 2 * η, mid - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ +
        relativeHomology.ofSquare R hQ A B h Ψ
          ⟨(lo + η, mid + η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(lo + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid - η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid - η, mid + η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ +
        relativeHomology.ofTriangle R hQ A B h Ψ
          ⟨(mid + η, mid + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(mid + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩
          ⟨(hi - 2 * η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩ := by
    refine relativeHomology.ofTriangle_crossCut hQ R h hΨ
      (e := ⟨(mid - η, mid), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (mk_mem_segment_right _ (by linarith) (by linarith))
      (mk_mem_segment_right _ (by linarith) (by linarith))
      (mk_mem_segment_left _ (by linarith) (by linarith))
      (mk_mem_segment_left _ (by linarith) (by linarith)) ?_ ?_ ?_ hpq hqs hps hK₁ hK₁B hK₂ hK₂B
      m1 m2 m1 m2 m3 m1 m1 m2 m2 m1
    · show ((mid - 2 * η, mid - η) : ℝ × ℝ) ∈ segment ℝ ((lo + η, lo + 2 * η) : ℝ × ℝ)
        (hi - 2 * η, hi - η)
      rw [d1, d3, d4]
      exact mk_mem_segment_diag η (by linarith) (by linarith)
    · show ((mid + η, mid + 2 * η) : ℝ × ℝ) ∈ segment ℝ ((lo + η, lo + 2 * η) : ℝ × ℝ)
        (hi - 2 * η, hi - η)
      rw [d2, d3, d4]
      exact mk_mem_segment_diag η (by linarith) (by linarith)
    · show ((mid - η, mid) : ℝ × ℝ) ∈ segment ℝ ((lo + η, lo + 2 * η) : ℝ × ℝ)
        (hi - 2 * η, hi - η)
      have d5 : ((mid - η, mid) : ℝ × ℝ) = (mid - η, mid - η + η) := by
        rw [Prod.mk.injEq]
        exact ⟨rfl, by ring⟩
      rw [d5, d3, d4]
      exact mk_mem_segment_diag η (by linarith) (by linarith)
  -- the four pieces with the other sense of rotation
  rw [relativeHomology.ofTriangle_swap12 R hQ h hΨ hpq hqs, key,
    relativeHomology.ofTriangle_swap12 R hQ h hΨ
      (a := ⟨(lo + η, lo + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (b := ⟨(lo + η, mid - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (c := ⟨(mid - 2 * η, mid - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (SegmentMapsTo.of_convex hKl (le_refl (lo + η)) (le_refl (lo + η)) hleft)
      (SegmentMapsTo.of_convex hK₁ m1 m1 hK₁B),
    relativeHomology.ofTriangle_swap12 R hQ h hΨ
      (a := ⟨(mid + η, mid + 2 * η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (b := ⟨(mid + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (c := ⟨(hi - 2 * η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (SegmentMapsTo.of_convex hK₂ m2 m2 hK₂B)
      (SegmentMapsTo.of_convex hKt (le_refl (hi - η)) (le_refl (hi - η)) htop),
    relativeHomology.ofSquare_reflect R hQ h
      (a := ⟨(lo + η, mid + η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (b := ⟨(lo + η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (c := ⟨(mid - η, hi - η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (d := ⟨(mid - η, mid + η), hQ' _ _ (by linarith) (by linarith) (by linarith)⟩)
      (SegmentMapsTo.of_convex hKl (le_refl (lo + η)) (le_refl (lo + η)) hleft)
      (SegmentMapsTo.of_convex hKt (le_refl (hi - η)) (le_refl (hi - η)) htop)
      (SegmentMapsTo.of_convex hK₂ m1 m1 hK₂B) (SegmentMapsTo.of_convex hK₁ m2 m2 hK₁B),
    neg_add, neg_add]

end Plane

end AlgebraicTopology
