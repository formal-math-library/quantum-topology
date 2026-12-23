/-
Lifting the faces of a diagonal exchange through a map.
-/
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# Lifts of the faces of a diagonal exchange

Let `p : X → S` be a map onto a space with an ideal triangulation `T`, and let two different
faces `f₁`, `f₂` of `T` have a common side, the side `k₁` of `f₁` and the side `k₂` of `f₂`.
Let `L₁`, `L₂` be continuous lifts through `p` of the characteristic maps of the two faces which
agree along the common side.  Each face of the straight diagonal exchange
`T.diagonalExchange` in this square is the union of a half of `f₁` and a half of `f₂`, so the two
lifts give continuous lifts of the two new faces, and the lifts of the new faces tend to the
same limits as `L₁` and `L₂` at the four corners of the square.

The map `p` is arbitrary: no covering property is used, the agreement of the two lifts along
the old diagonal being a hypothesis.

## Main statements

* `Surface.DiagonalExchange.tendsto_comap_coord`: a map of the ideal triangle into itself which
  does not decrease the distance to a vertex too much tends to that vertex.
* `Surface.IdealTriangulation.exists_lift_diagonalExchange_fst`,
  `Surface.IdealTriangulation.exists_lift_diagonalExchange_snd`: the lifts of the two new faces.
* `Surface.IdealTriangulation.diagonalExchange_faceMap_of_ne`: the other faces keep their
  characteristic maps, hence their lifts.
-/

open Topology Filter

namespace Surface

namespace DiagonalExchange

/-- A map `φ` of the ideal triangle into itself tends to the vertex `j` when its argument tends
to the vertex `i`, as soon as the coordinate at `j` of `φ x` is at least `2 x i - 1`. -/
theorem tendsto_comap_coord {φ : idealTriangle → idealTriangle} {i j : Fin 3}
    (h : ∀ x : idealTriangle, 2 * (x : Fin 3 → ℝ) i - 1 ≤ (φ x : Fin 3 → ℝ) j) :
    Tendsto φ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) i) (𝓝 1))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 1)) := by
  rw [tendsto_comap_iff]
  have h0 : Tendsto (fun z : idealTriangle => (z : Fin 3 → ℝ) i)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) i) (𝓝 1)) (𝓝 1) := tendsto_comap
  have h1 : Tendsto (fun z : idealTriangle => 2 * (z : Fin 3 → ℝ) i - 1)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) i) (𝓝 1)) (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 1) (𝓝 (2 * 1 - 1)) :=
      ((continuous_const.mul continuous_id).sub continuous_const).tendsto 1
    have h3 : (2 * 1 - 1 : ℝ) = 1 := by norm_num
    rw [h3] at h2
    exact h2.comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds h
    fun x => (idealTriangle_lt_one (φ x).2 j).le

/-- Near the vertex `k` of the ideal triangle the coordinate at `k` is the largest one. -/
theorem eventually_coord_lt (k : Fin 3) :
    ∀ᶠ x : idealTriangle in comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 1),
      (x : Fin 3 → ℝ) (k + 1) < (x : Fin 3 → ℝ) k ∧
        (x : Fin 3 → ℝ) (k + 2) < (x : Fin 3 → ℝ) k := by
  have h0 : Tendsto (fun z : idealTriangle => (z : Fin 3 → ℝ) k)
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 1)) (𝓝 1) := tendsto_comap
  filter_upwards [h0.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx
  have hs := idealTriangle_sum x.2 k
  have b0 := idealTriangle_nonneg x.2 (k + 1)
  have c0 := idealTriangle_nonneg x.2 (k + 2)
  constructor <;> linarith

/-- The first half sends the neighbourhoods of the vertex `k + 1` to those of the vertex
`l + 2`. -/
theorem tendsto_pieceA_add_one (k l : Fin 3) :
    Tendsto (pieceA k l) (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 1)) (𝓝 1))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (l + 2)) (𝓝 1)) := by
  refine tendsto_comap_coord fun x => ?_
  have hs := idealTriangle_sum x.2 k
  have c0 := idealTriangle_nonneg x.2 (k + 2)
  have hm : min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) ≤ (x : Fin 3 → ℝ) k :=
    min_le_left _ _
  change _ ≤ tri l _ _ _ (l + 2)
  rw [tri_add_two]
  linarith

/-- The first half sends the neighbourhoods of the vertex `k + 2` to those of the vertex `l`. -/
theorem tendsto_pieceA_add_two (k l : Fin 3) :
    Tendsto (pieceA k l) (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 2)) (𝓝 1))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) l) (𝓝 1)) := by
  refine tendsto_comap_coord fun x => ?_
  have hs := idealTriangle_sum x.2 k
  have a0 := idealTriangle_nonneg x.2 k
  have c1 := idealTriangle_lt_one x.2 (k + 2)
  have hm : 0 ≤ min ((x : Fin 3 → ℝ) k) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) :=
    le_min a0 (by linarith)
  change _ ≤ tri l _ _ _ l
  rw [tri_self]
  linarith

/-- The second half sends the neighbourhoods of the vertex `k` to those of the vertex
`l + 2`. -/
theorem tendsto_pieceB_self (k l : Fin 3) :
    Tendsto (pieceB k l) (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 1))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (l + 2)) (𝓝 1)) := by
  refine tendsto_comap_coord fun x => ?_
  have hs := idealTriangle_sum x.2 k
  have c0 := idealTriangle_nonneg x.2 (k + 2)
  have hm : min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) ≤
      (x : Fin 3 → ℝ) (k + 1) := min_le_left _ _
  change _ ≤ tri l _ _ _ (l + 2)
  rw [tri_add_two]
  linarith

/-- The second half sends the neighbourhoods of the vertex `k + 2` to those of the vertex
`l + 1`. -/
theorem tendsto_pieceB_add_two (k l : Fin 3) :
    Tendsto (pieceB k l) (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 2)) (𝓝 1))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (l + 1)) (𝓝 1)) := by
  refine tendsto_comap_coord fun x => ?_
  have hs := idealTriangle_sum x.2 k
  have b0 := idealTriangle_nonneg x.2 (k + 1)
  have c1 := idealTriangle_lt_one x.2 (k + 2)
  have hm : 0 ≤ min ((x : Fin 3 → ℝ) (k + 1)) ((1 - (x : Fin 3 → ℝ) (k + 2)) / 2) :=
    le_min b0 (by linarith)
  change _ ≤ tri l _ _ _ (l + 1)
  rw [tri_add_one]
  linarith

end DiagonalExchange

namespace IdealTriangulation

open DiagonalExchange

variable {F E : Type*} [DecidableEq F] {S : Type*} [TopologicalSpace S]
  (T : IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
  {X : Type*} [TopologicalSpace X] (p : X → S)

/-- **The lift of the first new face of a diagonal exchange.**  Let `L₁`, `L₂` be continuous
lifts through `p` of the characteristic maps of two different faces `f₁`, `f₂` with a common
side, the side `k₁` of `f₁` and the side `k₂` of `f₂`, which agree along that side.  Let `L₁`
tend to `lb`, `la` at the vertices `k₁`, `k₁ + 2` of the triangle, and `L₂` to `lb`, `lc` at
the vertices `k₂ + 1`, `k₂ + 2`.  Then the characteristic map of the face `f₁` of the straight
diagonal exchange has a continuous lift which tends to `lc`, `la`, `lb` at the vertices `k₁`,
`k₁ + 1`, `k₁ + 2`. -/
theorem exists_lift_diagonalExchange_fst (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {L₁ L₂ : idealTriangle → X} (hL₁ : Continuous L₁) (hL₂ : Continuous L₂)
    (hp₁ : ∀ z, p (L₁ z) = T.faceMap f₁ z) (hp₂ : ∀ z, p (L₂ z) = T.faceMap f₂ z)
    (hglue : ∀ x y : idealTriangle, (x : Fin 3 → ℝ) (k₁ + 2) = 0 → (y : Fin 3 → ℝ) (k₂ + 2) = 0 →
      (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1) →
      (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁ → L₁ x = L₂ y)
    {la lb lc : Filter X}
    (h1b : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₁) (𝓝 1)) lb)
    (h1a : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 2)) (𝓝 1)) la)
    (h2b : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 1)) (𝓝 1)) lb)
    (h2c : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 2)) (𝓝 1)) lc) :
    ∃ L : idealTriangle → X, Continuous L ∧
      (∀ z, p (L z) = (T.diagonalExchange hf hd).faceMap f₁ z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₁) (𝓝 1)) lc ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 1)) (𝓝 1)) la ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 2)) (𝓝 1)) lb := by
  refine ⟨fun x => if (x : Fin 3 → ℝ) k₁ ≤ (x : Fin 3 → ℝ) (k₁ + 1) then L₁ (pieceA k₁ k₁ x)
    else L₂ (pieceB k₁ k₂ x), ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hL₁.comp (continuous_pieceA _ _)) (hL₂.comp (continuous_pieceB _ _))
      (continuous_coord _) (continuous_coord _) fun x hx => ?_
    obtain ⟨a1, a2, a3⟩ := pieceA_coords k₁ k₁ (le_of_eq hx)
    obtain ⟨b1, b2, b3⟩ := pieceB_coords k₁ k₂ (le_of_eq hx.symm)
    exact hglue _ _ (by rw [a3, hx, sub_self]) (by rw [b3, hx, sub_self])
      (by rw [b1, a2, hx]) (by rw [b2, a1, hx])
  · intro z
    rw [diagonalExchange_faceMap, face_fst]
    beta_reduce
    by_cases h : (z : Fin 3 → ℝ) k₁ ≤ (z : Fin 3 → ℝ) (k₁ + 1)
    · rw [if_pos h, if_pos h]
      exact hp₁ _
    · rw [if_neg h, if_neg h]
      exact hp₂ _
  · refine (h2c.comp (tendsto_pieceB_self k₁ k₂)).congr' ?_
    filter_upwards [eventually_coord_lt k₁] with x hx
    rw [if_neg (not_le.mpr hx.1)]
    rfl
  · refine (h1a.comp (tendsto_pieceA_add_one k₁ k₁)).congr' ?_
    have h := eventually_coord_lt (k₁ + 1)
    filter_upwards [h] with x hx
    have e : k₁ + 1 + 2 = k₁ := by
      rw [add_assoc]
      exact add_zero k₁
    rw [e] at hx
    rw [if_pos hx.2.le]
    rfl
  · exact Tendsto.if' (h1b.comp (tendsto_pieceA_add_two k₁ k₁))
      (h2b.comp (tendsto_pieceB_add_two k₁ k₂))

/-- **The lift of the second new face of a diagonal exchange.**  Let `L₁`, `L₂` be continuous
lifts through `p` of the characteristic maps of two different faces `f₁`, `f₂` with a common
side, the side `k₁` of `f₁` and the side `k₂` of `f₂`, which agree along that side.  Let `L₁`
tend to `ld`, `la` at the vertices `k₁ + 1`, `k₁ + 2` of the triangle, and `L₂` to `ld`, `lc` at
the vertices `k₂`, `k₂ + 2`.  Then the characteristic map of the face `f₂` of the straight
diagonal exchange has a continuous lift which tends to `la`, `lc`, `ld` at the vertices `k₂`,
`k₂ + 1`, `k₂ + 2`. -/
theorem exists_lift_diagonalExchange_snd (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {L₁ L₂ : idealTriangle → X} (hL₁ : Continuous L₁) (hL₂ : Continuous L₂)
    (hp₁ : ∀ z, p (L₁ z) = T.faceMap f₁ z) (hp₂ : ∀ z, p (L₂ z) = T.faceMap f₂ z)
    (hglue : ∀ x y : idealTriangle, (x : Fin 3 → ℝ) (k₁ + 2) = 0 → (y : Fin 3 → ℝ) (k₂ + 2) = 0 →
      (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1) →
      (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁ → L₁ x = L₂ y)
    {la lc ld : Filter X}
    (h1d : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 1)) (𝓝 1)) ld)
    (h1a : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 2)) (𝓝 1)) la)
    (h2d : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₂) (𝓝 1)) ld)
    (h2c : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 2)) (𝓝 1)) lc) :
    ∃ L : idealTriangle → X, Continuous L ∧
      (∀ z, p (L z) = (T.diagonalExchange hf hd).faceMap f₂ z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₂) (𝓝 1)) la ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 1)) (𝓝 1)) lc ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 2)) (𝓝 1)) ld := by
  refine ⟨fun x => if (x : Fin 3 → ℝ) (k₂ + 1) ≤ (x : Fin 3 → ℝ) k₂ then L₁ (pieceB k₂ k₁ x)
    else L₂ (pieceA k₂ k₂ x), ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le (hL₁.comp (continuous_pieceB _ _)) (hL₂.comp (continuous_pieceA _ _))
      (continuous_coord _) (continuous_coord _) fun x hx => ?_
    obtain ⟨a1, a2, a3⟩ := pieceA_coords k₂ k₂ (le_of_eq hx.symm)
    obtain ⟨b1, b2, b3⟩ := pieceB_coords k₂ k₁ (le_of_eq hx)
    exact hglue _ _ (by rw [b3, hx, sub_self]) (by rw [a3, hx, sub_self])
      (by rw [a1, b2, hx]) (by rw [a2, b1, hx])
  · intro z
    rw [diagonalExchange_faceMap, face_snd hf]
    beta_reduce
    by_cases h : (z : Fin 3 → ℝ) (k₂ + 1) ≤ (z : Fin 3 → ℝ) k₂
    · rw [if_pos h, if_pos h]
      exact hp₁ _
    · rw [if_neg h, if_neg h]
      exact hp₂ _
  · refine (h1a.comp (tendsto_pieceB_self k₂ k₁)).congr' ?_
    filter_upwards [eventually_coord_lt k₂] with x hx
    rw [if_pos hx.1.le]
    rfl
  · refine (h2c.comp (tendsto_pieceA_add_one k₂ k₂)).congr' ?_
    have h := eventually_coord_lt (k₂ + 1)
    filter_upwards [h] with x hx
    have e : k₂ + 1 + 2 = k₂ := by
      rw [add_assoc]
      exact add_zero k₂
    rw [e] at hx
    rw [if_neg (not_le.mpr hx.2)]
    rfl
  · exact Tendsto.if' (h1d.comp (tendsto_pieceB_add_two k₂ k₁))
      (h2d.comp (tendsto_pieceA_add_two k₂ k₂))

/-- The faces outside the square of a diagonal exchange keep their characteristic maps. -/
theorem diagonalExchange_faceMap_of_ne (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {f : F}
    (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (x : idealTriangle) :
    (T.diagonalExchange hf hd).faceMap f x = T.faceMap f x := by
  rw [diagonalExchange_faceMap, face_of_ne h₁ h₂]
  rfl

end IdealTriangulation

end Surface
