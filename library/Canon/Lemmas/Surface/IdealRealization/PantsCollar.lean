/-
The deformation of the collar of a vertex of a triangulated closed surface onto the vertex and
its loop edges.
-/
import Canon.Lemmas.Surface.PuncturedFacewise
import Canon.Lemmas.Surface.IdealRealization.PantsWalls

/-!
# The deformation of a collar onto its wall

Let `T` be a triangulation of a surface `S` by closed triangles whose corners carry labels
`vert`, equal on glued corners, and let `μ` be the mass at a label `c`: on every triangle, the
sum of the barycentric coordinates at the corners labelled `c`
(`Surface.ClosedRealization.exists_mass_signedDist`).  The set `μ = 1` is the vertex `c` with
its loop edges, and `1 / 2 < μ` is a collar of it.  This file deforms the collar onto the set
`μ = 1`, inside every closed triangle, by pushing the barycentric coordinates at the other
corners to zero: a homotopy of the whole surface which is the identity at the time `0` and on
the set `μ = 1`, and which moves the mass of the points of the collar linearly to `1`.

## Main results

* `Surface.PuncturedIdealTriangulation.exists_collarDeformation`: the deformation.
* `Surface.PuncturedIdealTriangulation.exists_pantsCollarDeformation`: the collar of a pants
  curve of a triangulation by a pants pattern deforms inside itself onto the curve.
-/

open Set Topology unitInterval

noncomputable section

namespace Surface

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E Γ : Type*}

/-- **The deformation of a collar.**  Let the corners of the triangles of the triangulation `T`
of the surface `S` carry labels `vert`, equal on glued corners, and let `μ` be the mass at the
label `c`.  There is a homotopy `D` of `S`, continuous on `[0, 1] × S`, which starts with the
identity, fixes the points of mass `1`, maps every closed triangle into itself, and moves the
mass of a point of mass at least `1 / 2` linearly to `1`: at the time `1` the collar
`1 / 2 ≤ μ` has arrived in the set `μ = 1`. -/
theorem exists_collarDeformation [DecidableEq Γ] (T : PuncturedIdealTriangulation S V F E)
    (vert : F → Fin 3 → Γ) (hv : ∀ a b, CornerGlued T.side a b → vert a.1 a.2 = vert b.1 b.2)
    (c : Γ) {μ : S → ℝ}
    (hμ : ∀ f x, μ (T.faceMap f x) = ∑ k, if vert f k = c then (x : Fin 3 → ℝ) k else 0) :
    ∃ D : I × S → S, Continuous D ∧ (∀ z, D (0, z) = z) ∧ (∀ t z, μ z = 1 → D (t, z) = z) ∧
      (∀ t f x, ∃ x', D (t, T.faceMap f x) = T.faceMap f x') ∧
      ∀ (t : I) z, 1 / 2 ≤ μ z → μ (D (t, z)) = (1 - t) * μ z + t := by
  -- the mass, the cut-off and the point to which a point is pushed
  let m : F → (Fin 3 → ℝ) → ℝ := fun f x => ∑ k, if vert f k = c then x k else 0
  let θ : F → (Fin 3 → ℝ) → ℝ := fun f x => max 0 (min 1 (4 * m f x - 1))
  let d : ℝ → F → (Fin 3 → ℝ) → Fin 3 → ℝ := fun t f x k =>
    (1 - t * θ f x) * x k + t * θ f x * ((if vert f k = c then x k else 0) / max (m f x) (1 / 4))
  have hθ0 : ∀ f x, 0 ≤ θ f x := fun f x => le_max_left _ _
  have hθ1 : ∀ f x, θ f x ≤ 1 := fun f x => max_le zero_le_one (min_le_left _ _)
  have hsum : ∀ f x, ∑ k, (if vert f k = c then x k else 0) / max (m f x) (1 / 4) =
      m f x / max (m f x) (1 / 4) := fun f x => by
    rw [← Finset.sum_div]
  have hd : ∀ (t : I) f x, x ∈ stdSimplex ℝ (Fin 3) → d t f x ∈ stdSimplex ℝ (Fin 3) := by
    intro t f x hx
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hτ0 : 0 ≤ (t : ℝ) * θ f x := mul_nonneg ht0 (hθ0 f x)
    have hτ1 : (t : ℝ) * θ f x ≤ 1 := mul_le_one₀ ht1 (hθ0 f x) (hθ1 f x)
    have hM : 0 < max (m f x) (1 / 4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine ⟨fun k => ?_, ?_⟩
    · refine add_nonneg (mul_nonneg (by linarith) (hx.1 k)) (mul_nonneg hτ0 (div_nonneg ?_ hM.le))
      split_ifs
      · exact hx.1 k
      · exact le_rfl
    · change ∑ k, ((1 - t * θ f x) * x k + t * θ f x *
        ((if vert f k = c then x k else 0) / max (m f x) (1 / 4))) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hsum, mul_one]
      by_cases h : 1 / 4 ≤ m f x
      · rw [max_eq_left h, div_self (by linarith)]
        ring
      · have hθ : θ f x = 0 := by
          have : min 1 (4 * m f x - 1) ≤ 0 := (min_le_right _ _).trans (by linarith)
          exact max_eq_left this
        rw [hθ]
        ring
  let φ : I → F → stdSimplex ℝ (Fin 3) → S := fun t f x =>
    T.faceMap f ⟨d t f x, hd t f x x.2⟩
  -- continuity on every triangle
  have hcx : ∀ k : Fin 3, Continuous fun q : I × stdSimplex ℝ (Fin 3) =>
      (q.2 : Fin 3 → ℝ) k := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
  have hct : Continuous fun q : I × stdSimplex ℝ (Fin 3) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hite : ∀ (f : F) (k : Fin 3), Continuous fun q : I × stdSimplex ℝ (Fin 3) =>
      if vert f k = c then (q.2 : Fin 3 → ℝ) k else 0 := fun f k => by
    by_cases h : vert f k = c
    · simp only [h, if_true]
      exact hcx k
    · simp only [h, if_false]
      exact continuous_const
  have hcm : ∀ f : F, Continuous fun q : I × stdSimplex ℝ (Fin 3) =>
      m f (q.2 : Fin 3 → ℝ) := fun f => continuous_finsetSum _ fun k _ => hite f k
  have hcθ : ∀ f : F, Continuous fun q : I × stdSimplex ℝ (Fin 3) =>
      θ f (q.2 : Fin 3 → ℝ) := fun f =>
    continuous_const.max (continuous_const.min ((continuous_const.mul (hcm f)).sub
      continuous_const))
  have hc : ∀ f, Continuous fun q : I × stdSimplex ℝ (Fin 3) => φ q.1 f q.2 := fun f => by
    refine (T.continuous_faceMap f).comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
    exact ((continuous_const.sub (hct.mul (hcθ f))).mul (hcx k)).add
      ((hct.mul (hcθ f)).mul ((hite f k).div ((hcm f).max continuous_const) fun q =>
        (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'))
  -- glued points stay glued
  have hφ : ∀ (t : I) (p q : (_ : F) × stdSimplex ℝ (Fin 3)), ClosedSideGlued T.side p q →
      φ t p.1 p.2 = φ t q.1 q.2 := by
    intro t p q h
    have hmeq : m p.1 p.2 = m q.1 q.2 := by
      have h1 := hμ p.1 p.2
      have h2 := hμ q.1 q.2
      rw [show T.faceMap p.1 p.2 = T.faceMap q.1 q.2 from
        congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued h)] at h1
      exact h1.symm.trans h2
    have hθeq : θ p.1 p.2 = θ q.1 q.2 := by
      change max 0 (min 1 (4 * m p.1 p.2 - 1)) = max 0 (min 1 (4 * m q.1 q.2 - 1))
      rw [hmeq]
    obtain ⟨k, l, hne, hside, hp, hq, h1, h2⟩ := h
    have hv1 : vert p.1 k = vert q.1 (l + 1) :=
      hv (p.1, k) (q.1, l + 1) ((cornerGlued_iff T.side _ _).2 ⟨l, rfl, hne, hside⟩)
    have hv2 : vert q.1 l = vert p.1 (k + 1) :=
      hv (q.1, l) (p.1, k + 1) ((cornerGlued_iff T.side _ _).2 ⟨k, rfl, hne.symm, hside.symm⟩)
    refine congrArg T.toHomeomorph (ClosedRealization.mk_eq_mk_of_glued
      ⟨k, l, hne, hside, ?_, ?_, ?_, ?_⟩)
    · change (1 - t * θ p.1 p.2) * (p.2 : Fin 3 → ℝ) (k + 2) + t * θ p.1 p.2 *
        ((if vert p.1 (k + 2) = c then (p.2 : Fin 3 → ℝ) (k + 2) else 0) /
          max (m p.1 p.2) (1 / 4)) = 0
      rw [hp]
      simp
    · change (1 - t * θ q.1 q.2) * (q.2 : Fin 3 → ℝ) (l + 2) + t * θ q.1 q.2 *
        ((if vert q.1 (l + 2) = c then (q.2 : Fin 3 → ℝ) (l + 2) else 0) /
          max (m q.1 q.2) (1 / 4)) = 0
      rw [hq]
      simp
    · change (1 - t * θ q.1 q.2) * (q.2 : Fin 3 → ℝ) l + t * θ q.1 q.2 *
        ((if vert q.1 l = c then (q.2 : Fin 3 → ℝ) l else 0) / max (m q.1 q.2) (1 / 4)) =
        (1 - t * θ p.1 p.2) * (p.2 : Fin 3 → ℝ) (k + 1) + t * θ p.1 p.2 *
        ((if vert p.1 (k + 1) = c then (p.2 : Fin 3 → ℝ) (k + 1) else 0) /
          max (m p.1 p.2) (1 / 4))
      rw [hθeq, hmeq, h1, hv2]
    · change (1 - t * θ q.1 q.2) * (q.2 : Fin 3 → ℝ) (l + 1) + t * θ q.1 q.2 *
        ((if vert q.1 (l + 1) = c then (q.2 : Fin 3 → ℝ) (l + 1) else 0) /
          max (m q.1 q.2) (1 / 4)) =
        (1 - t * θ p.1 p.2) * (p.2 : Fin 3 → ℝ) k + t * θ p.1 p.2 *
        ((if vert p.1 k = c then (p.2 : Fin 3 → ℝ) k else 0) / max (m p.1 p.2) (1 / 4))
      rw [hθeq, hmeq, h2, hv1]
  obtain ⟨D, hDc, hD⟩ := T.exists_continuous_prod_of_faces φ hc hφ
  refine ⟨D, hDc, fun z => ?_, fun t z hz => ?_, fun t f x => ⟨_, hD t f x⟩, fun t z hz => ?_⟩
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    rw [hD]
    refine congrArg (T.faceMap f) (Subtype.ext (funext fun k => ?_))
    change (1 - ((0 : I) : ℝ) * θ f x) * (x : Fin 3 → ℝ) k + ((0 : I) : ℝ) * θ f x *
      ((if vert f k = c then (x : Fin 3 → ℝ) k else 0) / max (m f x) (1 / 4)) =
      (x : Fin 3 → ℝ) k
    simp
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    have hm1 : m f x = 1 := (hμ f x).symm.trans hz
    have hx1 : ∑ k, (x : Fin 3 → ℝ) k = 1 := x.2.2
    have hzero : ∀ k, vert f k ≠ c → (x : Fin 3 → ℝ) k = 0 := by
      have h : ∑ k, ((x : Fin 3 → ℝ) k -
          if vert f k = c then (x : Fin 3 → ℝ) k else 0) = 0 := by
        rw [Finset.sum_sub_distrib, hx1]
        exact sub_eq_zero.2 hm1.symm
      have h' := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
        split_ifs
        · rw [sub_self]
        · rw [sub_zero]; exact x.2.1 k).1 h
      intro k hk
      have := h' k (Finset.mem_univ k)
      rwa [if_neg hk, sub_zero] at this
    rw [hD]
    refine congrArg (T.faceMap f) (Subtype.ext (funext fun k => ?_))
    change (1 - t * θ f x) * (x : Fin 3 → ℝ) k + t * θ f x *
      ((if vert f k = c then (x : Fin 3 → ℝ) k else 0) / max (m f x) (1 / 4)) =
      (x : Fin 3 → ℝ) k
    rw [hm1, max_eq_left (by norm_num), div_one]
    by_cases hk : vert f k = c
    · rw [if_pos hk]
      ring
    · rw [if_neg hk, hzero k hk]
      ring
  · obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq z
    have hm : 1 / 2 ≤ m f x := by
      rw [hμ] at hz
      exact hz
    have hθ : θ f x = 1 := by
      change max 0 (min 1 (4 * m f x - 1)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hM : max (m f x) (1 / 4) = m f x := max_eq_left (by linarith)
    rw [hD, hμ, hμ]
    change ∑ k, (if vert f k = c then (1 - t * θ f x) * (x : Fin 3 → ℝ) k + t * θ f x *
      ((if vert f k = c then (x : Fin 3 → ℝ) k else 0) / max (m f x) (1 / 4)) else 0) =
      (1 - t) * m f x + t
    rw [hθ, hM]
    have hterm : ∀ k, (if vert f k = c then (1 - t * 1) * (x : Fin 3 → ℝ) k + t * 1 *
        ((if vert f k = c then (x : Fin 3 → ℝ) k else 0) / m f x) else 0) =
        (1 - t + t / m f x) * if vert f k = c then (x : Fin 3 → ℝ) k else 0 := fun k => by
      split_ifs
      · ring
      · ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum]
    change (1 - t + t / m f x) * m f x = _
    field_simp

/-- **The collar of a pants curve deforms onto the curve.**  Let `T` be a triangulation of the
surface `S` by the pattern `Q` of pairs of pants and `μ c` the mass at the vertex on the pants
curve `c`.  The collar `1 / 2 < μ c` of the curve deforms inside itself, from the identity to a
map into the curve `μ c = 1`. -/
theorem exists_pantsCollarDeformation [DecidableEq Γ] {P : Type*}
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (hT : T.side = Q.side) {μ : Γ → S → ℝ}
    (hμ : ∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0)
    (c : Γ) :
    ∃ D : I × {z | 1 / 2 < μ c z} → {z | 1 / 2 < μ c z}, Continuous D ∧ (∀ w, D (0, w) = w) ∧
      ∀ w, μ c (D (1, w)) = 1 := by
  have hv : ∀ a b, CornerGlued T.side a b → Q.vert a.1 a.2 = Q.vert b.1 b.2 := by
    rw [hT]
    exact fun a b h => PantsPattern.vert_eq_of_cornerGlued h
  obtain ⟨D, hDc, hD0, -, -, hDμ⟩ := T.exists_collarDeformation Q.vert hv c (hμ c)
  have hmem : ∀ q : I × {z | 1 / 2 < μ c z}, 1 / 2 < μ c (D (q.1, q.2)) := fun q => by
    have h1 : 1 / 2 < μ c q.2 := q.2.2
    have ht0 : 0 ≤ (q.1 : ℝ) := q.1.2.1
    have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    rw [hDμ q.1 q.2 h1.le]
    rcases ht0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h1.le)]
  refine ⟨fun q => ⟨D (q.1, q.2), hmem q⟩, Continuous.subtype_mk (hDc.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _,
    fun w => Subtype.ext (hD0 w), fun w => ?_⟩
  change μ c (D (1, w)) = 1
  rw [hDμ 1 w w.2.le]
  simp

end PuncturedIdealTriangulation

end Surface
