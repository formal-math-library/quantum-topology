/-
The Kuhn triangulation of a box.
-/
import Canon.Triangulation.Basic
import Canon.Lemmas.Combinatorics.LayerCake
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The Kuhn triangulation of a box

The Kuhn (Freudenthal) triangulation cuts the box `[0, N]ⁿ` into simplices whose vertices are
lattice points: a simplex is a chain of lattice points, for the coordinatewise order, inside one
unit cube.  This file defines it as an abstract simplicial complex on the lattice points, maps
its realisation affinely onto a box of mesh `δ`, and shows that this map is a bijection with
continuous inverse, with the estimates on barycentric coordinates needed to interpolate
functions.

## Main definitions

* `Kuhn.complex n N`: the Kuhn triangulation of `[0, N]ⁿ` as an abstract simplicial complex.
* `Kuhn.pos`, `Kuhn.toBox`: the position of a lattice point, and the affine map from the
  realisation to the box.

## Main results

* `Kuhn.injOn_toBox`, `Kuhn.image_toBox`, `Kuhn.exists_coords`: the map to the box is a
  bijection from the realisation onto the box, with continuous inverse.
* `Kuhn.sum_abs_sub_le`: on a simplex the barycentric coordinates are Lipschitz.
* `Kuhn.norm_toBox_sub_pos_le`: a simplex lies within the mesh of its vertices.
-/

namespace Kuhn

/-- The Kuhn (Freudenthal) triangulation of the box `[0, N]ⁿ`, as an abstract simplicial
complex on the lattice points: the simplices are the non-empty chains of lattice points, for the
coordinatewise order, that lie in one unit cube. -/
def complex (n N : ℕ) : AbstractSimplicialComplex (Fin n → Fin (N + 1)) where
  faces := {c | c.Nonempty ∧ (∀ v ∈ c, ∀ w ∈ c, v ≤ w ∨ w ≤ v) ∧
    ∀ v ∈ c, ∀ w ∈ c, ∀ i, (w i : ℕ) ≤ (v i : ℕ) + 1}
  isRelLowerSet_faces := fun c hc => ⟨hc.1, fun d hdc hd =>
    ⟨hd, fun v hv w hw => hc.2.1 v (hdc hv) w (hdc hw),
      fun v hv w hw => hc.2.2 v (hdc hv) w (hdc hw)⟩⟩
  singleton_mem := fun v => by
    refine ⟨Finset.singleton_nonempty v, ?_, ?_⟩
    · intro a ha b hb
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
      exact Or.inl le_rfl
    · intro a ha b hb i
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
      exact Nat.le_succ _

variable (n N : ℕ)

/-- The position of a lattice point in the box with corner `(a, …, a)` and mesh `δ`. -/
def pos (a δ : ℝ) (v : Fin n → Fin (N + 1)) : Fin n → ℝ := fun i => a + δ * ((v i : ℕ) : ℝ)

/-- The affine map of the realisation of the Kuhn complex to the box: a point with barycentric
coordinates `x` is sent to the combination of the positions of the lattice points. -/
def toBox (a δ : ℝ) (x : (Fin n → Fin (N + 1)) → ℝ) : Fin n → ℝ := ∑ v, x v • pos n N a δ v

variable {n N}

/-- The map to the box is continuous. -/
theorem continuous_toBox (a δ : ℝ) : Continuous (toBox n N a δ) := by
  unfold toBox
  exact continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

/-- The coordinates of the image of a point of the standard simplex under the map to the box:
the corner plus the mesh times the average of the coordinates of the lattice points. -/
theorem toBox_apply_of_mem_stdSimplex (a δ : ℝ) {x : (Fin n → Fin (N + 1)) → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin n → Fin (N + 1))) (i : Fin n) :
    toBox n N a δ x i = a + δ * ∑ v, x v * ((v i : ℕ) : ℝ) := by
  have h : ∀ v : Fin n → Fin (N + 1), (x v • pos n N a δ v) i =
      a * x v + δ * (x v * ((v i : ℕ) : ℝ)) := fun v => by
    simp only [pos, Pi.smul_apply, smul_eq_mul]
    ring
  unfold toBox
  rw [Finset.sum_apply, Finset.sum_congr rfl fun v _ => h v, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hx.2, mul_one]

/-- The map to the box sends the standard simplex into the box. -/
theorem toBox_mem_Icc (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {x : (Fin n → Fin (N + 1)) → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin n → Fin (N + 1))) :
    toBox n N a δ x ∈ Set.Icc (fun _ : Fin n => a) (fun _ => a + δ * (N : ℝ)) := by
  have h0 : ∀ i : Fin n, 0 ≤ ∑ v : Fin n → Fin (N + 1), x v * ((v i : ℕ) : ℝ) := fun i =>
    Finset.sum_nonneg fun v _ => mul_nonneg (hx.1 v) (Nat.cast_nonneg _)
  have h1 : ∀ i : Fin n, ∑ v : Fin n → Fin (N + 1), x v * ((v i : ℕ) : ℝ) ≤ N := fun i => by
    have hle : ∀ v : Fin n → Fin (N + 1), x v * ((v i : ℕ) : ℝ) ≤ x v * (N : ℝ) := fun v =>
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.lt_succ_iff.1 (v i).2)) (hx.1 v)
    calc ∑ v : Fin n → Fin (N + 1), x v * ((v i : ℕ) : ℝ)
        ≤ ∑ v : Fin n → Fin (N + 1), x v * (N : ℝ) := Finset.sum_le_sum fun v _ => hle v
      _ = N := by rw [← Finset.sum_mul, hx.2, one_mul]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [toBox_apply_of_mem_stdSimplex a δ hx]
    exact le_add_of_nonneg_right (mul_nonneg hδ (h0 i))
  · rw [toBox_apply_of_mem_stdSimplex a δ hx]
    change _ ≤ a + δ * (N : ℝ)
    linarith [mul_le_mul_of_nonneg_left (h1 i) hδ]

/-- Every point of the box is the image of a point of the realisation of the Kuhn complex: the
integral part of the rescaled point is a lattice point, and the layers of its fractional part
give the further vertices of a simplex and the barycentric coordinates. -/
theorem exists_mem_realization_toBox_eq (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (fun _ : Fin n => a) (fun _ => a + δ * (N : ℝ))) :
    ∃ y ∈ (complex n N).stdRealization, toBox n N a δ y = x := by
  classical
  -- the rescaled point, its integral part and its fractional part
  have hu0 : ∀ i, 0 ≤ (x i - a) / δ := fun i => div_nonneg (sub_nonneg.2 (hx.1 i)) hδ.le
  have huN : ∀ i, (x i - a) / δ ≤ N := fun i => by
    rw [div_le_iff₀ hδ]
    have h := hx.2 i
    simp only at h
    linarith
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, ∀ i, u i = (x i - a) / δ := ⟨_, fun _ => rfl⟩
  have hu0' : ∀ i, 0 ≤ u i := fun i => (hu i).symm ▸ hu0 i
  have huN' : ∀ i, u i ≤ N := fun i => (hu i).symm ▸ huN i
  obtain ⟨m, hm⟩ : ∃ m : Fin n → ℕ, ∀ i, m i = min ⌊u i⌋₊ (N - 1) := ⟨_, fun _ => rfl⟩
  have hmN : ∀ i, m i ≤ N := fun i => by
    rw [hm]
    exact (min_le_right _ _).trans (Nat.sub_le N 1)
  have hmu : ∀ i, (m i : ℝ) ≤ u i := fun i => by
    rw [hm]
    exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (hu0' i))
  have hum : ∀ i, u i ≤ (m i : ℝ) + 1 := fun i => by
    rcases min_choice ⌊u i⌋₊ (N - 1) with h | h
    · rw [hm, h]
      exact (Nat.lt_floor_add_one (u i)).le
    · rw [hm, h]
      have hN : (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) + 1 := by
        have h' : N ≤ N - 1 + 1 := by omega
        exact_mod_cast h'
      exact (huN' i).trans hN
  have hpos : ∀ i, (m i : ℝ) < u i → m i + 1 ≤ N := fun i hi => by
    by_contra hcon
    have hN0 : N = 0 := by
      have h' : m i ≤ N - 1 := by
        rw [hm]
        exact min_le_right _ _
      omega
    have h1 := huN' i
    rw [hN0, Nat.cast_zero] at h1
    have h2 : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
    linarith
  -- the layers of the fractional part
  obtain ⟨c', hc', hls⟩ := LayerCake.exists_isChainWeight (fun i => u i - m i)
    (fun i => sub_nonneg.2 (hmu i))
  have hr : ∀ i, LayerCake.layerSum c' i = u i - m i := fun i => congrFun hls i
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑ S, c' S := ⟨_, rfl⟩
  have hσ1 : σ ≤ 1 := by
    by_cases hne : ∃ S, c' S ≠ 0
    · obtain ⟨i, -, hi⟩ := hc'.exists_layerSum_eq_sum hne
      rw [hσ, ← hi, hr]
      linarith [hum i]
    · have h0 : ∀ S, c' S = 0 := fun S => by_contra fun h => hne ⟨S, h⟩
      rw [hσ, Finset.sum_eq_zero fun S _ => h0 S]
      exact zero_le_one
  -- the lattice points of the simplex
  obtain ⟨mV, hmV⟩ : ∃ mV : Fin n → Fin (N + 1), ∀ i, (mV i : ℕ) = m i :=
    ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hmN i)⟩, fun _ => rfl⟩
  obtain ⟨vS, hvS'⟩ : ∃ vS : Finset (Fin n) → Fin n → Fin (N + 1),
      ∀ S i, (vS S i : ℕ) = min (m i + if i ∈ S then 1 else 0) N :=
    ⟨fun S i => ⟨min (m i + if i ∈ S then 1 else 0) N, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun _ _ => rfl⟩
  have hvS : ∀ S, c' S ≠ 0 → ∀ i, (vS S i : ℕ) = m i + if i ∈ S then 1 else 0 := by
    intro S hS i
    rw [hvS']
    by_cases hi : i ∈ S
    · have hp : (m i : ℝ) < u i := by
        have h := hc'.layerSum_pos hS hi
        rw [hr] at h
        linarith
      rw [if_pos hi]
      exact min_eq_left (hpos i hp)
    · rw [if_neg hi]
      exact min_eq_left (hmN i)
  -- the barycentric coordinates
  obtain ⟨y, hy⟩ : ∃ y : (Fin n → Fin (N + 1)) → ℝ, ∀ v, y v =
      (if v = mV then 1 - σ else 0) + ∑ S, if v = vS S then c' S else 0 := ⟨_, fun _ => rfl⟩
  have hy0 : ∀ v, 0 ≤ y v := fun v => by
    rw [hy]
    refine add_nonneg ?_ (Finset.sum_nonneg fun S _ => ?_)
    · split_ifs
      · linarith
      · exact le_rfl
    · split_ifs
      · exact hc'.nonneg S
      · exact le_rfl
  have hsum : ∀ φ : (Fin n → Fin (N + 1)) → ℝ,
      ∑ v, y v * φ v = (1 - σ) * φ mV + ∑ S, c' S * φ (vS S) := by
    intro φ
    have h1 : ∀ v, y v * φ v = (if v = mV then (1 - σ) * φ v else 0) +
        ∑ S, if v = vS S then c' S * φ v else 0 := fun v => by
      rw [hy, add_mul, ite_mul, zero_mul, Finset.sum_mul]
      simp only [ite_mul, zero_mul]
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_comm, if_pos (Finset.mem_univ _)]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have hy1 : ∑ v, y v = 1 := by
    have h := hsum fun _ => 1
    simp only [mul_one] at h
    rw [h, ← hσ]
    ring
  -- the simplex
  have hcS : ∀ v ∈ insert mV ((Finset.univ.filter fun S => c' S ≠ 0).image vS),
      ∃ S : Finset (Fin n), (S = ∅ ∨ c' S ≠ 0) ∧
        ∀ i, (v i : ℕ) = m i + if i ∈ S then 1 else 0 := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | h
    · exact ⟨∅, Or.inl rfl, fun i => by simp [hmV]⟩
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 h
      exact ⟨S, Or.inr (Finset.mem_filter.1 hS).2, hvS S (Finset.mem_filter.1 hS).2⟩
  have hface : insert mV ((Finset.univ.filter fun S => c' S ≠ 0).image vS) ∈
      (complex n N).faces := by
    refine ⟨Finset.insert_nonempty _ _, fun v hv w hw => ?_, fun v hv w hw i => ?_⟩
    · obtain ⟨S, hS, hvc⟩ := hcS v hv
      obtain ⟨T, hT, hwc⟩ := hcS w hw
      have hST : S ⊆ T ∨ T ⊆ S := by
        rcases hS with rfl | hS
        · exact Or.inl (Finset.empty_subset _)
        · rcases hT with rfl | hT
          · exact Or.inr (Finset.empty_subset _)
          · exact hc'.chain S T hS hT
      rcases hST with h | h
      · refine Or.inl fun i => Fin.le_iff_val_le_val.2 ?_
        rw [hvc i, hwc i]
        by_cases hi : i ∈ S
        · rw [if_pos hi, if_pos (h hi)]
        · rw [if_neg hi]
          exact Nat.le_add_right _ _
      · refine Or.inr fun i => Fin.le_iff_val_le_val.2 ?_
        rw [hvc i, hwc i]
        by_cases hi : i ∈ T
        · rw [if_pos hi, if_pos (h hi)]
        · rw [if_neg hi]
          exact Nat.le_add_right _ _
    · obtain ⟨S, -, hvc⟩ := hcS v hv
      obtain ⟨T, -, hwc⟩ := hcS w hw
      rw [hvc i, hwc i]
      split_ifs <;> omega
  have hyc : y ∈ AbstractSimplicialComplex.closedFace
      (insert mV ((Finset.univ.filter fun S => c' S ≠ 0).image vS)) := by
    refine ⟨⟨hy0, hy1⟩, fun v hv => ?_⟩
    have h1 : v ≠ mV := fun h => hv (h ▸ Finset.mem_insert_self _ _)
    have h2 : ∀ S, (if v = vS S then c' S else 0) = 0 := fun S => by
      split_ifs with h
      · by_contra hS
        exact hv (Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, h.symm⟩))
      · rfl
    rw [hy, if_neg h1, Finset.sum_eq_zero fun S _ => h2 S, add_zero]
  -- its image
  refine ⟨y, Set.mem_iUnion₂.2 ⟨_, hface, hyc⟩, funext fun i => ?_⟩
  have h3 : ∀ S, c' S * ((vS S i : ℕ) : ℝ) =
      c' S * (m i : ℝ) + if i ∈ S then c' S else 0 := by
    intro S
    by_cases hS : c' S = 0
    · rw [hS]
      simp
    · rw [hvS S hS i]
      split_ifs
      · push_cast
        ring
      · push_cast
        ring
  have h4 : (∑ S, if i ∈ S then c' S else 0) = u i - m i := hr i
  rw [toBox_apply_of_mem_stdSimplex a δ ⟨hy0, hy1⟩, hsum fun v => ((v i : ℕ) : ℝ),
    Finset.sum_congr rfl fun S _ => h3 S, Finset.sum_add_distrib, ← Finset.sum_mul, h4, ← hσ,
    hmV, hu]
  field_simp
  ring

/-- A point of the realisation of the Kuhn complex is described by its least vertex `v₀` and a
chain weight `C` of total weight less than one: the average of the coordinates of the lattice
points is `v₀` plus the layer sum of `C`, and the barycentric coordinates are read off from `v₀`
and `C`. -/
theorem exists_chainWeight_of_mem_realization {y : (Fin n → Fin (N + 1)) → ℝ}
    (hy : y ∈ (complex n N).stdRealization) :
    ∃ (v₀ : Fin n → Fin (N + 1)) (C : Finset (Fin n) → ℝ), LayerCake.IsChainWeight C ∧
      ∑ S, C S < 1 ∧
      (∀ i, ∑ v, y v * ((v i : ℕ) : ℝ) = ((v₀ i : ℕ) : ℝ) + LayerCake.layerSum C i) ∧
      ∀ v, y v = if v = v₀ then 1 - ∑ S, C S
        else if ∀ i, (v₀ i : ℕ) ≤ (v i : ℕ) ∧ (v i : ℕ) ≤ (v₀ i : ℕ) + 1 then
          C (Finset.univ.filter fun i => v₀ i < v i) else 0 := by
  classical
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨-, hchain, hcube⟩ := hc
  have hy0 : ∀ v, 0 ≤ y v := hyc.1.1
  have hy1 : ∑ v, y v = 1 := hyc.1.2
  -- the vertices with non-zero coordinate and the least of them
  obtain ⟨supp, hmem⟩ : ∃ supp : Finset (Fin n → Fin (N + 1)), ∀ v, v ∈ supp ↔ y v ≠ 0 :=
    ⟨Finset.univ.filter fun v => y v ≠ 0, fun v => by simp⟩
  have hsub : ∀ v ∈ supp, v ∈ c := fun v hv =>
    AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyc ((hmem v).1 hv)
  have hzero : ∀ v, v ∉ supp → y v = 0 := fun v hv => by
    by_contra h
    exact hv ((hmem v).2 h)
  have hne : supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ v, y v = 0 := fun v => hzero v (by rw [h]; exact Finset.notMem_empty v)
    rw [Finset.sum_eq_zero fun v _ => h0 v] at hy1
    exact zero_ne_one hy1
  obtain ⟨v₀, hv₀, hmin⟩ := supp.exists_minimal hne
  have hle : ∀ v ∈ supp, ∀ i, (v₀ i : ℕ) ≤ (v i : ℕ) := fun v hv i => by
    have h : v₀ ≤ v := by
      rcases hchain v₀ (hsub v₀ hv₀) v (hsub v hv) with h | h
      · exact h
      · exact hmin hv h
    exact Fin.le_iff_val_le_val.1 (h i)
  have hge : ∀ v ∈ supp, ∀ i, (v i : ℕ) ≤ (v₀ i : ℕ) + 1 := fun v hv i =>
    hcube v₀ (hsub v₀ hv₀) v (hsub v hv) i
  have hcoord : ∀ v ∈ supp, ∀ i, (v i : ℕ) = (v₀ i : ℕ) + if v₀ i < v i then 1 else 0 :=
    fun v hv i => by
      have h1 := hle v hv i
      have h2 := hge v hv i
      by_cases h : v₀ i < v i
      · rw [if_pos h]
        have h3 : (v₀ i : ℕ) < (v i : ℕ) := Fin.lt_def.1 h
        omega
      · rw [if_neg h]
        have h3 : ¬ (v₀ i : ℕ) < (v i : ℕ) := fun h' => h (Fin.lt_def.2 h')
        omega
  -- the chain weight
  obtain ⟨Sof, hSof⟩ : ∃ Sof : (Fin n → Fin (N + 1)) → Finset (Fin n),
      ∀ v, Sof v = Finset.univ.filter fun i => v₀ i < v i := ⟨_, fun _ => rfl⟩
  have hiS : ∀ v i, i ∈ Sof v ↔ v₀ i < v i := fun v i => by simp [hSof]
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n) → ℝ,
      ∀ S, C S = ∑ v ∈ (supp.erase v₀).filter (fun v => Sof v = S), y v := ⟨_, fun _ => rfl⟩
  have hCne : ∀ S, C S ≠ 0 → ∃ v ∈ supp, v ≠ v₀ ∧ Sof v = S := fun S hS => by
    rw [hC] at hS
    obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    exact ⟨v, Finset.mem_of_mem_erase hv1, Finset.ne_of_mem_erase hv1, hv2⟩
  have hsumC : ∑ S, C S = ∑ v ∈ supp.erase v₀, y v := by
    rw [Finset.sum_congr rfl fun S _ => hC S]
    exact Finset.sum_fiberwise _ _ _
  have hsupp1 : ∑ v ∈ supp, y v = 1 := by
    rw [← hy1]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hzero v hv
  have hsplit : y v₀ + ∑ v ∈ supp.erase v₀, y v = 1 := by
    rw [Finset.add_sum_erase supp y hv₀, hsupp1]
  have hweight : LayerCake.IsChainWeight C := by
    refine ⟨fun S => ?_, fun S hS => ?_, fun S T hS hT => ?_⟩
    · rw [hC]
      exact Finset.sum_nonneg fun v _ => hy0 v
    · obtain ⟨v, hv, hvne, rfl⟩ := hCne S hS
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine hvne (funext fun i => Fin.ext ?_)
      have hni : ¬ v₀ i < v i := fun h => by
        have h' : i ∈ Sof v := (hiS v i).2 h
        rw [hemp] at h'
        exact absurd h' (Finset.notMem_empty i)
      rw [hcoord v hv i, if_neg hni, add_zero]
    · obtain ⟨v, hv, -, rfl⟩ := hCne S hS
      obtain ⟨w, hw, -, rfl⟩ := hCne T hT
      rcases hchain v (hsub v hv) w (hsub w hw) with h | h
      · exact Or.inl fun i hi => (hiS w i).2 (lt_of_lt_of_le ((hiS v i).1 hi) (h i))
      · exact Or.inr fun i hi => (hiS v i).2 (lt_of_lt_of_le ((hiS w i).1 hi) (h i))
  have hlayer : ∀ i, LayerCake.layerSum C i =
      ∑ v ∈ supp.erase v₀, if i ∈ Sof v then y v else 0 := fun i => by
    have h1 : ∀ S, (if i ∈ S then C S else 0) =
        ∑ v ∈ (supp.erase v₀).filter (fun v => Sof v = S), if i ∈ Sof v then y v else 0 :=
      fun S => by
        rw [hC]
        by_cases hi : i ∈ S
        · rw [if_pos hi]
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [(Finset.mem_filter.1 hv).2, if_pos hi]
        · rw [if_neg hi]
          refine (Finset.sum_eq_zero fun v hv => ?_).symm
          rw [(Finset.mem_filter.1 hv).2, if_neg hi]
    unfold LayerCake.layerSum
    rw [Finset.sum_congr rfl fun S _ => h1 S]
    exact Finset.sum_fiberwise _ _ _
  refine ⟨v₀, C, hweight, ?_, fun i => ?_, fun v => ?_⟩
  · have hpos : 0 < y v₀ := lt_of_le_of_ne (hy0 v₀) (Ne.symm ((hmem v₀).1 hv₀))
    rw [hsumC]
    linarith
  · have h1 : ∑ v, y v * ((v i : ℕ) : ℝ) = ∑ v ∈ supp, y v * ((v i : ℕ) : ℝ) :=
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
        rw [hzero v hv, zero_mul]).symm
    have h2 : ∀ v ∈ supp, y v * ((v i : ℕ) : ℝ) =
        y v * ((v₀ i : ℕ) : ℝ) + if i ∈ Sof v then y v else 0 := fun v hv => by
      rw [hcoord v hv i]
      by_cases h : v₀ i < v i
      · rw [if_pos h, if_pos ((hiS v i).2 h)]
        push_cast
        ring
      · rw [if_neg h, if_neg fun h' => h ((hiS v i).1 h')]
        push_cast
        ring
    have h3 : (∑ v ∈ supp, if i ∈ Sof v then y v else 0) =
        ∑ v ∈ supp.erase v₀, if i ∈ Sof v then y v else 0 := by
      have hni : i ∉ Sof v₀ := fun h => lt_irrefl _ ((hiS v₀ i).1 h)
      rw [← Finset.add_sum_erase supp _ hv₀, if_neg hni, zero_add]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_mul, hsupp1, one_mul,
      h3, hlayer]
  · by_cases hv : v = v₀
    · rw [if_pos hv, hv, hsumC]
      linarith
    · rw [if_neg hv]
      by_cases hcu : ∀ i, (v₀ i : ℕ) ≤ (v i : ℕ) ∧ (v i : ℕ) ≤ (v₀ i : ℕ) + 1
      · rw [if_pos hcu, ← hSof, hC]
        refine (Finset.sum_eq_single v (fun w hw hwv => ?_) fun hvn => ?_).symm
        · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
          have hws : w ∈ supp := Finset.mem_of_mem_erase hw1
          refine absurd (funext fun i => Fin.ext ?_) hwv
          rw [hcoord w hws i]
          have h1 := (hcu i).1
          have h2 := (hcu i).2
          by_cases h : v₀ i < v i
          · have h' : v₀ i < w i := (hiS w i).1 (hw2 ▸ (hiS v i).2 h)
            rw [if_pos h']
            have h3 : (v₀ i : ℕ) < (v i : ℕ) := Fin.lt_def.1 h
            omega
          · have h' : ¬ v₀ i < w i := fun hw' => h ((hiS v i).1 (hw2 ▸ (hiS w i).2 hw'))
            rw [if_neg h']
            have h3 : ¬ (v₀ i : ℕ) < (v i : ℕ) := fun h'' => h (Fin.lt_def.2 h'')
            omega
        · refine hzero v fun hvs => hvn ?_
          exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hv, hvs⟩, rfl⟩
      · rw [if_neg hcu]
        refine hzero v fun hvs => hcu fun i => ⟨hle v hvs i, hge v hvs i⟩

/-- The map to the box is injective on the realisation of the Kuhn complex. -/
theorem injOn_toBox (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Set.InjOn (toBox n N a δ) (complex n N).stdRealization := by
  intro y hy y' hy' hyy'
  obtain ⟨v₀, C, hC, hC1, hu, hform⟩ := exists_chainWeight_of_mem_realization hy
  obtain ⟨v₀', C', hC', hC1', hu', hform'⟩ := exists_chainWeight_of_mem_realization hy'
  have hs : y ∈ stdSimplex ℝ (Fin n → Fin (N + 1)) :=
    (complex n N).realization_subset_stdSimplex hy
  have hs' : y' ∈ stdSimplex ℝ (Fin n → Fin (N + 1)) :=
    (complex n N).realization_subset_stdSimplex hy'
  -- the two points have the same averages of the coordinates of the lattice points
  have heq : ∀ i, ((v₀ i : ℕ) : ℝ) + LayerCake.layerSum C i =
      ((v₀' i : ℕ) : ℝ) + LayerCake.layerSum C' i := fun i => by
    have h := congrFun hyy' i
    rw [toBox_apply_of_mem_stdSimplex a δ hs, toBox_apply_of_mem_stdSimplex a δ hs', hu, hu'] at h
    exact mul_left_cancel₀ hδ.ne' (add_left_cancel h)
  have hl0 : ∀ (D : Finset (Fin n) → ℝ), LayerCake.IsChainWeight D → ∀ i,
      0 ≤ LayerCake.layerSum D i := fun D hD i =>
    Finset.sum_nonneg fun S _ => by
      split_ifs
      · exact hD.nonneg S
      · exact le_rfl
  -- hence the same least vertex
  have hv : v₀ = v₀' := by
    refine funext fun i => Fin.ext ?_
    have h1 := heq i
    have h2 := hl0 C hC i
    have h3 := hl0 C' hC' i
    have h4 := (hC.layerSum_le_sum i).trans_lt hC1
    have h5 := (hC'.layerSum_le_sum i).trans_lt hC1'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h6 : ((v₀ i : ℕ) : ℝ) + 1 ≤ ((v₀' i : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h6 : ((v₀' i : ℕ) : ℝ) + 1 ≤ ((v₀ i : ℕ) : ℝ) := by exact_mod_cast h
      linarith
  subst hv
  -- hence the same chain weight, and the same barycentric coordinates
  have hCC : C = C' := hC.eq_of_layerSum_eq hC' (funext fun i => add_left_cancel (heq i))
  subst hCC
  exact funext fun v => (hform v).trans (hform' v).symm

/-- The image of the realisation of the Kuhn complex is the box. -/
theorem image_toBox (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    toBox n N a δ '' (complex n N).stdRealization =
      Set.Icc (fun _ => a) (fun _ => a + δ * (N : ℝ)) := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact toBox_mem_Icc a hδ.le ((complex n N).realization_subset_stdSimplex hy)
  · obtain ⟨y, hy, hyx⟩ := exists_mem_realization_toBox_eq a hδ hx
    exact ⟨y, hy, hyx⟩

/-- Barycentric coordinates on the box: a continuous inverse of the map to the box. -/
theorem exists_coords (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : (Fin n → ℝ) → (Fin n → Fin (N + 1)) → ℝ,
      ContinuousOn κ (Set.Icc (fun _ => a) (fun _ => a + δ * (N : ℝ))) ∧
      (∀ x ∈ Set.Icc (fun _ : Fin n => a) (fun _ => a + δ * (N : ℝ)),
        κ x ∈ (complex n N).stdRealization ∧ toBox n N a δ (κ x) = x) ∧
      ∀ y ∈ (complex n N).stdRealization, κ (toBox n N a δ y) = y := by
  classical
  -- the restriction of the map to the compact realisation is a closed embedding
  have hcont : Continuous fun y : (complex n N).stdRealization =>
      toBox n N a δ (y : (Fin n → Fin (N + 1)) → ℝ) :=
    (continuous_toBox a δ).comp continuous_subtype_val
  have hinj : Function.Injective fun y : (complex n N).stdRealization =>
      toBox n N a δ (y : (Fin n → Fin (N + 1)) → ℝ) := fun y y' h =>
    Subtype.ext (injOn_toBox a hδ y.2 y'.2 h)
  have hemb := (hcont.isClosedEmbedding hinj).isEmbedding
  have hrange : Set.range (fun y : (complex n N).stdRealization =>
      toBox n N a δ (y : (Fin n → Fin (N + 1)) → ℝ)) =
      Set.Icc (fun _ => a) (fun _ => a + δ * (N : ℝ)) := by
    rw [← image_toBox a hδ]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [← hrange]
  obtain ⟨κ, hκ⟩ : ∃ κ : (Fin n → ℝ) → (Fin n → Fin (N + 1)) → ℝ,
      ∀ (x : Fin n → ℝ) (hx : x ∈ Set.range fun y : (complex n N).stdRealization =>
        toBox n N a δ (y : (Fin n → Fin (N + 1)) → ℝ)),
        κ x = ((hemb.toHomeomorph.symm ⟨x, hx⟩ : (complex n N).stdRealization) :
          (Fin n → Fin (N + 1)) → ℝ) :=
    ⟨fun x => if hx : x ∈ Set.range fun y : (complex n N).stdRealization =>
        toBox n N a δ (y : (Fin n → Fin (N + 1)) → ℝ) then
          ((hemb.toHomeomorph.symm ⟨x, hx⟩ : (complex n N).stdRealization) :
            (Fin n → Fin (N + 1)) → ℝ) else 0, fun x hx => dif_pos hx⟩
  refine ⟨κ, ?_, fun x hx => ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : (Set.range fun y : (complex n N).stdRealization =>
        toBox n N a δ (y : (Fin n → Fin (N + 1)) → ℝ)).domRestrict κ =
        fun x => ((hemb.toHomeomorph.symm x : (complex n N).stdRealization) :
          (Fin n → Fin (N + 1)) → ℝ) := funext fun x => hκ x.1 x.2
    rw [h]
    exact continuous_subtype_val.comp hemb.toHomeomorph.symm.continuous
  · rw [hκ x hx]
    exact ⟨(hemb.toHomeomorph.symm ⟨x, hx⟩).2,
      congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨x, hx⟩)⟩
  · have hmem : toBox n N a δ y ∈ Set.range fun y : (complex n N).stdRealization =>
        toBox n N a δ (y : (Fin n → Fin (N + 1)) → ℝ) := ⟨⟨y, hy⟩, rfl⟩
    rw [hκ _ hmem]
    exact congrArg Subtype.val (hemb.toHomeomorph_symm_apply ⟨y, hy⟩)

/-- The value of the map to the box at a coordinate. -/
theorem toBox_apply (a δ : ℝ) (x : (Fin n → Fin (N + 1)) → ℝ) (i : Fin n) :
    toBox n N a δ x i = ∑ v, x v * (a + δ * ((v i : ℕ) : ℝ)) := by
  simp [toBox, pos, Finset.sum_apply]

/-- In a simplex of the Kuhn complex, a vertex whose coordinates have a sum at most that of
another vertex lies below it. -/
theorem le_of_sum_le {c : Finset (Fin n → Fin (N + 1))} (hc : c ∈ (complex n N).faces)
    {v w : Fin n → Fin (N + 1)} (hv : v ∈ c) (hw : w ∈ c)
    (h : ∑ i, (v i : ℕ) ≤ ∑ i, (w i : ℕ)) : v ≤ w := by
  rcases hc.2.1 v hv w hw with h1 | h1
  · exact h1
  · have h2 : ∀ i ∈ Finset.univ, (w i : ℕ) ≤ (v i : ℕ) := fun i _ => h1 i
    have h3 : ∑ i, (w i : ℕ) = ∑ i, (v i : ℕ) := le_antisymm (Finset.sum_le_sum h2) h
    have h4 := (Finset.sum_eq_sum_iff_of_le h2).1 h3
    intro i
    exact le_of_eq (Fin.ext (h4 i (Finset.mem_univ i)).symm)

/-- A simplex of the Kuhn complex has at most `n + 1` vertices. -/
theorem card_le {c : Finset (Fin n → Fin (N + 1))} (hc : c ∈ (complex n N).faces) :
    c.card ≤ n + 1 := by
  obtain ⟨v₀, hv₀, hmin⟩ :=
    Finset.exists_min_image c (fun v : Fin n → Fin (N + 1) => ∑ i, (v i : ℕ)) hc.1
  have hmaps : ∀ w ∈ c, (∑ i, (w i : ℕ)) ∈
      Finset.Icc (∑ i, (v₀ i : ℕ)) ((∑ i, (v₀ i : ℕ)) + n) := by
    intro w hw
    rw [Finset.mem_Icc]
    refine ⟨hmin w hw, ?_⟩
    calc ∑ i, (w i : ℕ) ≤ ∑ i, ((v₀ i : ℕ) + 1) :=
          Finset.sum_le_sum fun i _ => hc.2.2 v₀ hv₀ w hw i
      _ = (∑ i, (v₀ i : ℕ)) + n := by simp [Finset.sum_add_distrib]
  have hinj : Set.InjOn (fun v : Fin n → Fin (N + 1) => ∑ i, (v i : ℕ)) c := by
    intro v hv w hw hvw
    exact le_antisymm (le_of_sum_le hc hv hw (le_of_eq hvw))
      (le_of_sum_le hc hw hv (le_of_eq hvw.symm))
  calc c.card ≤ (Finset.Icc (∑ i, (v₀ i : ℕ)) ((∑ i, (v₀ i : ℕ)) + n)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = n + 1 := by
        rw [Nat.card_Icc]
        omega

/-- For a function `d` of total sum zero that vanishes off a simplex of the Kuhn complex, the
sum of `d` over the vertices with coordinate sum at least `t` is bounded, after multiplication
by the mesh, by the norm of the combination of the positions with coefficients `d`. -/
theorem mul_abs_sum_filter_le (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {c : Finset (Fin n → Fin (N + 1))} (hc : c ∈ (complex n N).faces)
    {d : (Fin n → Fin (N + 1)) → ℝ} (hd : ∀ w, w ∉ c → d w = 0) (hsum : ∑ w, d w = 0)
    (t : ℕ) :
    δ * |∑ w ∈ c.filter (fun w => t ≤ ∑ i, (w i : ℕ)), d w| ≤
      ‖∑ w, d w • pos n N a δ w‖ := by
  have hsumc : ∑ w ∈ c, d w = 0 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ c) fun w _ hw => hd w hw
  by_cases hU : (c.filter (fun w => t ≤ ∑ i, (w i : ℕ))).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hU, Finset.sum_empty, abs_zero, mul_zero]
    exact norm_nonneg _
  by_cases hL : (c.filter (fun w => ∑ i, (w i : ℕ) < t)).Nonempty
  swap
  · have hall : c.filter (fun w => t ≤ ∑ i, (w i : ℕ)) = c := by
      refine Finset.filter_true_of_mem fun w hw => ?_
      by_contra hlt
      exact hL ⟨w, Finset.mem_filter.2 ⟨hw, not_le.1 hlt⟩⟩
    rw [hall, hsumc, abs_zero, mul_zero]
    exact norm_nonneg _
  obtain ⟨q, hq, hqmin⟩ :=
    Finset.exists_min_image _ (fun v : Fin n → Fin (N + 1) => ∑ i, (v i : ℕ)) hU
  obtain ⟨p, hp, hpmax⟩ :=
    Finset.exists_max_image _ (fun v : Fin n → Fin (N + 1) => ∑ i, (v i : ℕ)) hL
  rw [Finset.mem_filter] at hq hp
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (lt_of_lt_of_le hp.2 hq.2)
  have hcoord : ∀ w ∈ c, ((w i : ℕ) : ℝ) =
      ((p i : ℕ) : ℝ) + if t ≤ ∑ j, (w j : ℕ) then 1 else 0 := by
    intro w hw
    by_cases hwt : t ≤ ∑ j, (w j : ℕ)
    · rw [if_pos hwt]
      have h1 : q ≤ w := le_of_sum_le hc hq.1 hw (hqmin w (Finset.mem_filter.2 ⟨hw, hwt⟩))
      have h2 : (q i : ℕ) ≤ (w i : ℕ) := h1 i
      have h3 : (w i : ℕ) ≤ (p i : ℕ) + 1 := hc.2.2 p hp.1 w hw i
      have h4 : (w i : ℕ) = (p i : ℕ) + 1 := by omega
      rw [h4]
      push_cast
      ring
    · rw [if_neg hwt, add_zero]
      have h1 : w ≤ p :=
        le_of_sum_le hc hw hp.1 (hpmax w (Finset.mem_filter.2 ⟨hw, not_le.1 hwt⟩))
      have h2 : (w i : ℕ) ≤ (p i : ℕ) := h1 i
      have h3 : (q i : ℕ) ≤ (w i : ℕ) + 1 := hc.2.2 w hw q hq.1 i
      have h4 : (w i : ℕ) = (p i : ℕ) := by omega
      rw [h4]
  have hval : (∑ w, d w • pos n N a δ w) i =
      δ * ∑ w ∈ c.filter (fun w => t ≤ ∑ j, (w j : ℕ)), d w := by
    rw [Finset.sum_apply]
    have h1 : ∑ w, (d w • pos n N a δ w) i = ∑ w ∈ c, (d w • pos n N a δ w) i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ c) fun w _ hw => ?_
      rw [hd w hw, zero_smul]
      rfl
    have h2 : ∀ w ∈ c, (d w • pos n N a δ w) i =
        (a + δ * ((p i : ℕ) : ℝ)) * d w + δ * (if t ≤ ∑ j, (w j : ℕ) then d w else 0) := by
      intro w hw
      rw [Pi.smul_apply, smul_eq_mul]
      change d w * (a + δ * ((w i : ℕ) : ℝ)) = _
      rw [hcoord w hw]
      split_ifs <;> ring
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, hsumc, mul_zero,
      zero_add, ← Finset.mul_sum, Finset.sum_filter]
  calc δ * |∑ w ∈ c.filter (fun w => t ≤ ∑ j, (w j : ℕ)), d w|
      = |(∑ w, d w • pos n N a δ w) i| := by rw [hval, abs_mul, abs_of_nonneg hδ]
    _ ≤ ‖∑ w, d w • pos n N a δ w‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm _ i

/-- On a simplex of the Kuhn complex the barycentric coordinates are Lipschitz functions of the
point, with a constant proportional to the inverse of the mesh. -/
theorem sum_abs_sub_le (a : ℝ) {δ : ℝ} (hδ : 0 < δ) {c : Finset (Fin n → Fin (N + 1))}
    (hc : c ∈ (complex n N).faces) {x y : (Fin n → Fin (N + 1)) → ℝ}
    (hx : x ∈ AbstractSimplicialComplex.closedFace c)
    (hy : y ∈ AbstractSimplicialComplex.closedFace c) :
    δ * ∑ v, |x v - y v| ≤ 2 * ((n : ℝ) + 1) * ‖toBox n N a δ x - toBox n N a δ y‖ := by
  have hd : ∀ w, w ∉ c → x w - y w = 0 := fun w hw => by rw [hx.2 w hw, hy.2 w hw, sub_self]
  have hsum : ∑ w, (x w - y w) = 0 := by
    rw [Finset.sum_sub_distrib, hx.1.2, hy.1.2, sub_self]
  have hΔ : toBox n N a δ x - toBox n N a δ y = ∑ w, (x w - y w) • pos n N a δ w := by
    simp only [toBox, sub_smul, Finset.sum_sub_distrib]
  rw [hΔ]
  have hpoint : ∀ v ∈ c, δ * |x v - y v| ≤ 2 * ‖∑ w, (x w - y w) • pos n N a δ w‖ := by
    intro v hv
    have h1 := mul_abs_sum_filter_le a hδ.le hc hd hsum (∑ i, (v i : ℕ))
    have h2 := mul_abs_sum_filter_le a hδ.le hc hd hsum ((∑ i, (v i : ℕ)) + 1)
    have h3 : c.filter (fun w => ∑ i, (v i : ℕ) ≤ ∑ i, (w i : ℕ)) =
        insert v (c.filter (fun w => (∑ i, (v i : ℕ)) + 1 ≤ ∑ i, (w i : ℕ))) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hle⟩
        by_cases hlt : (∑ i, (v i : ℕ)) + 1 ≤ ∑ i, (w i : ℕ)
        · exact Or.inr ⟨hw, hlt⟩
        · left
          have hle' : ∑ i, (w i : ℕ) ≤ ∑ i, (v i : ℕ) := by omega
          exact le_antisymm (le_of_sum_le hc hw hv hle') (le_of_sum_le hc hv hw hle)
      · rintro (rfl | ⟨hw, hlt⟩)
        · exact ⟨hv, le_rfl⟩
        · exact ⟨hw, by omega⟩
    have h4 : v ∉ c.filter (fun w => (∑ i, (v i : ℕ)) + 1 ≤ ∑ i, (w i : ℕ)) := by
      simp
    have h5 : x v - y v =
        (∑ w ∈ c.filter (fun w => ∑ i, (v i : ℕ) ≤ ∑ i, (w i : ℕ)), (x w - y w)) -
          ∑ w ∈ c.filter (fun w => (∑ i, (v i : ℕ)) + 1 ≤ ∑ i, (w i : ℕ)), (x w - y w) := by
      rw [h3, Finset.sum_insert h4]
      ring
    rw [h5]
    calc δ * |(∑ w ∈ c.filter (fun w => ∑ i, (v i : ℕ) ≤ ∑ i, (w i : ℕ)), (x w - y w)) -
          ∑ w ∈ c.filter (fun w => (∑ i, (v i : ℕ)) + 1 ≤ ∑ i, (w i : ℕ)), (x w - y w)|
        ≤ δ * (|∑ w ∈ c.filter (fun w => ∑ i, (v i : ℕ) ≤ ∑ i, (w i : ℕ)), (x w - y w)| +
          |∑ w ∈ c.filter (fun w => (∑ i, (v i : ℕ)) + 1 ≤ ∑ i, (w i : ℕ)), (x w - y w)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hδ.le
      _ ≤ 2 * ‖∑ w, (x w - y w) • pos n N a δ w‖ := by
          rw [mul_add, two_mul]
          exact add_le_add h1 h2
  have hsupp : ∑ v, |x v - y v| = ∑ v ∈ c, |x v - y v| := by
    symm
    exact Finset.sum_subset (Finset.subset_univ c) fun w _ hw => by rw [hd w hw, abs_zero]
  rw [hsupp, Finset.mul_sum]
  calc ∑ v ∈ c, δ * |x v - y v|
      ≤ ∑ v ∈ c, 2 * ‖∑ w, (x w - y w) • pos n N a δ w‖ := Finset.sum_le_sum hpoint
    _ = (c.card : ℝ) * (2 * ‖∑ w, (x w - y w) • pos n N a δ w‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * (2 * ‖∑ w, (x w - y w) • pos n N a δ w‖) := by
        have hcard : (c.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast card_le hc
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * ((n : ℝ) + 1) * ‖∑ w, (x w - y w) • pos n N a δ w‖ := by ring

/-- A simplex of the Kuhn complex lies within the mesh of each of its vertices. -/
theorem norm_toBox_sub_pos_le (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {c : Finset (Fin n → Fin (N + 1))}
    (hc : c ∈ (complex n N).faces) {x : (Fin n → Fin (N + 1)) → ℝ}
    (hx : x ∈ AbstractSimplicialComplex.closedFace c) {v : Fin n → Fin (N + 1)} (hv : v ∈ c) :
    ‖toBox n N a δ x - pos n N a δ v‖ ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hδ]
  intro i
  have hsum : ∑ w, x w = 1 := hx.1.2
  have h1 : (toBox n N a δ x - pos n N a δ v) i
      = ∑ w, x w * (δ * (((w i : ℕ) : ℝ) - ((v i : ℕ) : ℝ))) := by
    rw [Pi.sub_apply, toBox_apply]
    have h2 : pos n N a δ v i = ∑ w, x w * (a + δ * ((v i : ℕ) : ℝ)) := by
      rw [← Finset.sum_mul, hsum, one_mul]
      rfl
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [h1, Real.norm_eq_abs]
  calc |∑ w, x w * (δ * (((w i : ℕ) : ℝ) - ((v i : ℕ) : ℝ)))|
      ≤ ∑ w, |x w * (δ * (((w i : ℕ) : ℝ) - ((v i : ℕ) : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, x w * δ := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : w ∈ c
        · have hxw : 0 ≤ x w := hx.1.1 w
          have h3 : |((w i : ℕ) : ℝ) - ((v i : ℕ) : ℝ)| ≤ 1 := by
            have h4 := hc.2.2 v hv w hw i
            have h5 := hc.2.2 w hw v hv i
            rw [abs_le]
            constructor
            · have : ((v i : ℕ) : ℝ) ≤ ((w i : ℕ) : ℝ) + 1 := by exact_mod_cast h5
              linarith
            · have : ((w i : ℕ) : ℝ) ≤ ((v i : ℕ) : ℝ) + 1 := by exact_mod_cast h4
              linarith
          rw [abs_mul, abs_mul, abs_of_nonneg hxw, abs_of_nonneg hδ]
          have h6 : δ * |((w i : ℕ) : ℝ) - ((v i : ℕ) : ℝ)| ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left h3 hδ
          rw [mul_one] at h6
          exact mul_le_mul_of_nonneg_left h6 hxw
        · rw [hx.2 w hw, zero_mul, zero_mul, abs_zero]
    _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]

end Kuhn
