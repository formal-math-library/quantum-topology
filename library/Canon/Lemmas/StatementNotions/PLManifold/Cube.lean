import Canon.Lemmas.TopManifold.Boundary
import Canon.StatementNotions.PLHomeo

/-!
# Subsets that are locally piecewise-linear cubes

A subset of a normed space that has, at a point, a neighbourhood piecewise linearly homeomorphic to
a cube has arbitrarily small ones, so that this is a property of the germ of the subset.

## Main results

* `PLBlob.IsLocallyCube.exists_subset`: small cubes.
* `PLBlob.IsLocallyCube.of_germ`: invariance under homeomorphisms of germs.
* `PLBlob.isLocallyCube_orthant`: the closed orthant.
-/

open Set Topology

noncomputable section

namespace PLBlob

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

/-- The unit cube in `ℝᵏ`. -/
abbrev cube (k : ℕ) : Set (Fin k → ℝ) := Icc 0 1

/-- Near the point `x` the set `P` is a `k`-dimensional cube. -/
def IsLocallyCube (k : ℕ) (P : Set V) (x : V) : Prop :=
  ∃ B ⊆ P, B ∈ 𝓝[P] x ∧ Nonempty (PLHomeo B (cube k))

theorem nhdsWithin_eq_of_subset {X : Type*} [TopologicalSpace X] {S T : Set X} {x : X}
    (h : S ⊆ T) (hS : S ∈ 𝓝[T] x) : 𝓝[T] x = 𝓝[S] x := by
  rw [← nhdsWithin_inter_of_mem hS, inter_eq_left.2 h]

/-! ### Boxes -/

/-- The affine map that takes the box between `a` and `b` to the box between `c` and `d`. -/
def boxMap (a b c d : Fin k → ℝ) : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
  AffineMap.pi fun i => (AffineMap.lineMap (c i) (d i)).comp
    (((b i - a i)⁻¹ • (AffineMap.proj i - AffineMap.const ℝ (Fin k → ℝ) (a i))))

theorem boxMap_apply (a b c d z : Fin k → ℝ) (i : Fin k) :
    boxMap a b c d z i = c i + (b i - a i)⁻¹ * (z i - a i) * (d i - c i) := by
  simp [boxMap, AffineMap.lineMap_apply]
  ring

theorem boxMap_mem {a b c d z : Fin k → ℝ} (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i)
    (hz : z ∈ Icc a b) : boxMap a b c d z ∈ Icc c d := by
  have key : ∀ i, 0 ≤ (b i - a i)⁻¹ * (z i - a i) ∧ (b i - a i)⁻¹ * (z i - a i) ≤ 1 := fun i => by
    have h := sub_pos.2 (hab i)
    have h1 := hz.1 i
    have h2 := hz.2 i
    constructor
    · exact mul_nonneg (inv_nonneg.2 h.le) (sub_nonneg.2 h1)
    · rw [inv_mul_le_iff₀ h]; linarith
  constructor <;> intro i <;> rw [boxMap_apply] <;> have := key i <;> have := hcd i <;> nlinarith

theorem boxMap_boxMap {a b c d : Fin k → ℝ} (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i)
    (z : Fin k → ℝ) : boxMap c d a b (boxMap a b c d z) = z := by
  ext i
  rw [boxMap_apply, boxMap_apply]
  have h := (sub_pos.2 (hab i)).ne'
  have h' := (sub_pos.2 (hcd i)).ne'
  field_simp
  ring

/-- Boxes with nonempty interior are piecewise linearly homeomorphic. -/
def boxHomeo {a b c d : Fin k → ℝ} (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i) :
    PLHomeo (Icc a b) (Icc c d) :=
  .ofAffine (boxMap a b c d) (boxMap c d a b) (AffineMap.continuous_of_finiteDimensional _)
    (AffineMap.continuous_of_finiteDimensional _) (fun _ => boxMap_mem hab hcd)
    (fun _ => boxMap_mem hcd hab) (fun z _ => boxMap_boxMap hab hcd z)
    fun z _ => boxMap_boxMap hcd hab z

/-- A box with nonempty interior is a cube. -/
def boxToCube {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) : PLHomeo (Icc a b) (cube k) :=
  boxHomeo hab fun _ => zero_lt_one

/-! ### Germs -/

/-- A box has arbitrarily small boxes around each of its points. -/
theorem exists_box_subset {a b y : Fin k → ℝ} (hab : ∀ i, a i < b i) (hy : y ∈ Icc a b)
    {N : Set (Fin k → ℝ)} (hN : N ∈ 𝓝[Icc a b] y) :
    ∃ c d, (∀ i, c i < d i) ∧ Icc c d ⊆ Icc a b ∩ N ∧ Icc c d ∈ 𝓝[Icc a b] y := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 hN
  refine ⟨fun i => max (a i) (y i - ε / 2), fun i => min (b i) (y i + ε / 2), fun i => ?_,
    fun z hz => ?_, Metric.mem_nhdsWithin_iff.2 ⟨ε / 2, half_pos hε, fun z hz => ?_⟩⟩
  · have h1 := hy.1 i
    have h2 := hy.2 i
    exact max_lt (lt_min (hab i) (by linarith)) (lt_min (by linarith) (by linarith))
  · have hzab : z ∈ Icc a b := ⟨fun i => (le_max_left _ _).trans (hz.1 i),
      fun i => (hz.2 i).trans (min_le_left _ _)⟩
    refine ⟨hzab, hεN ⟨?_, hzab⟩⟩
    refine (((dist_pi_le_iff (half_pos hε).le).2 fun i => ?_).trans_lt (half_lt_self hε) :
      dist z y < ε)
    have h1 := (le_max_right _ _).trans (hz.1 i)
    have h2 := (hz.2 i).trans (min_le_right _ _)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · have h1 : ∀ i, |z i - y i| < ε / 2 := fun i => by
      rw [← Real.dist_eq]; exact (dist_le_pi_dist z y i).trans_lt hz.1
    refine ⟨fun i => max_le (hz.2.1 i) ?_, fun i => le_min (hz.2.2 i) ?_⟩ <;>
      have := abs_lt.1 (h1 i) <;> linarith

/-- Transport of a neighbourhood along a homeomorphism of germs: the part of `B` over `S`. -/
theorem exists_restrict {P B : Set V} {C S : Set W} {x : V} (hBP : B ⊆ P) (hB : B ∈ 𝓝[P] x)
    (e : PLHomeo B C) (hx : x ∈ B) (hSC : S ⊆ C) (hS : S ∈ 𝓝[C] (e ⟨x, hx⟩ : W)) :
    ∃ D ⊆ B, D ∈ 𝓝[P] x ∧ (∀ v : B, (v : V) ∈ D ↔ (e v : W) ∈ S) ∧ Nonempty (PLHomeo D S) := by
  let D : Set V := {v | ∃ h : v ∈ B, (e ⟨v, h⟩ : W) ∈ S}
  have hD : ∀ v : B, (v : V) ∈ D ↔ (e v : W) ∈ S := fun v => ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  refine ⟨D, fun v hv => hv.1, ?_, hD, ⟨e.restrict (fun v hv => hv.1) hSC hD⟩⟩
  rw [nhdsWithin_eq_of_subset hBP hB]
  refine (preimage_coe_mem_nhds_subtype (s := B) (a := ⟨x, hx⟩)).1 ?_
  filter_upwards [(map_continuous e).continuousAt.preimage_mem_nhds
    (preimage_coe_mem_nhds_subtype.2 hS)] with v hv
  exact (hD v).2 hv

/-- **Small cubes**: a set that is locally a cube at one of its points has arbitrarily small cubes
as neighbourhoods of that point. -/
theorem IsLocallyCube.exists_subset {P : Set V} {x : V} (h : IsLocallyCube k P x) (hxP : x ∈ P)
    {N : Set V} (hN : N ∈ 𝓝[P] x) :
    ∃ B ⊆ P ∩ N, B ∈ 𝓝[P] x ∧ Nonempty (PLHomeo B (cube k)) := by
  obtain ⟨B, hBP, hB, ⟨e⟩⟩ := h
  have hx : x ∈ B := mem_of_mem_nhdsWithin hxP hB
  have hO : Subtype.val '' {z : cube k | (e.symm z : V) ∈ N} ∈ 𝓝[cube k] (e ⟨x, hx⟩ : Fin k → ℝ) := by
    refine mem_nhds_subtype_iff_nhdsWithin.1 ?_
    refine (map_continuous e.symm).continuousAt.preimage_mem_nhds (t := Subtype.val ⁻¹' N) ?_
    rw [PLHomeo.symm_apply_apply]
    exact preimage_coe_mem_nhds_subtype.2 (nhdsWithin_eq_of_subset hBP hB ▸ hN)
  obtain ⟨c, d, hcd, hsub, hnhds⟩ := exists_box_subset (fun _ => zero_lt_one) (e ⟨x, hx⟩).2 hO
  obtain ⟨D, hDB, hD, hDe, ⟨e'⟩⟩ := exists_restrict hBP hB e hx (fun z hz => (hsub hz).1) hnhds
  refine ⟨D, fun v hv => ⟨hBP (hDB hv), ?_⟩, hD, ⟨e'.trans (boxToCube hcd)⟩⟩
  obtain ⟨w, hw, hwv⟩ := (hsub ((hDe ⟨v, hDB hv⟩).1 hv)).2
  rw [Subtype.ext hwv] at hw
  simpa using hw

/-- Being locally a cube is a property of the germ up to piecewise-linear homeomorphism. -/
theorem IsLocallyCube.of_germ {P B : Set V} {Q C : Set W} {x : V} (hBP : B ⊆ P)
    (hB : B ∈ 𝓝[P] x) (e : PLHomeo B C) (hx : x ∈ B) (hCQ : C ⊆ Q)
    (hC : C ∈ 𝓝[Q] (e ⟨x, hx⟩ : W)) (h : IsLocallyCube k Q (e ⟨x, hx⟩ : W)) :
    IsLocallyCube k P x := by
  obtain ⟨S, hSQ, hS, ⟨f⟩⟩ := h.exists_subset (hCQ (e ⟨x, hx⟩).2) hC
  rw [nhdsWithin_eq_of_subset hCQ hC] at hS
  obtain ⟨D, hDB, hD, -, ⟨e'⟩⟩ := exists_restrict hBP hB e hx (fun z hz => (hSQ hz).2) hS
  exact ⟨D, hDB.trans hBP, hD, ⟨e'.trans f⟩⟩

theorem isLocallyCube_cube {y : Fin k → ℝ} : IsLocallyCube k (cube k) y :=
  ⟨cube k, subset_rfl, self_mem_nhdsWithin, ⟨.refl _⟩⟩

/-- The closed orthant in `ℝᵏ`. -/
abbrev orthant (k : ℕ) : Set (Fin k → ℝ) := Ici 0

theorem isLocallyCube_orthant {y : Fin k → ℝ} (hy : y ∈ orthant k) :
    IsLocallyCube k (orthant k) y := by
  refine ⟨Icc 0 (fun i => y i + 1), fun z hz => hz.1, ?_, ⟨boxToCube fun i => ?_⟩⟩
  · have h : (⋂ i, {z : Fin k → ℝ | z i < y i + 1}) ∈ 𝓝 y := Filter.iInter_mem.2 fun i =>
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (lt_add_one (y i))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with z hz hz0
    exact ⟨hz0, fun i => (mem_iInter.1 hz i).le⟩
  · have := hy i
    simp only [Pi.zero_apply] at this ⊢
    linarith

/-- A neighbourhood in `ℝᵏ` is locally a cube. -/
theorem isLocallyCube_of_mem_nhds {P : Set (Fin k → ℝ)} {y : Fin k → ℝ} (hP : P ∈ 𝓝 y) :
    IsLocallyCube k P y := by
  have hN : P ∈ 𝓝[Icc (fun i => y i - 1) fun i => y i + 1] y := mem_nhdsWithin_of_mem_nhds hP
  obtain ⟨c, d, hcd, hsub, hnhds⟩ := exists_box_subset (fun i => by linarith)
    (⟨fun i => by simp, fun i => by simp⟩ : y ∈ Icc (fun i => y i - 1) fun i => y i + 1) hN
  refine ⟨Icc c d, fun z hz => (hsub hz).2, ?_, ⟨boxToCube hcd⟩⟩
  have h : Icc (fun i => y i - 1) (fun i => y i + 1) ∈ 𝓝 y := by
    have h : (⋂ i, {z : Fin k → ℝ | y i - 1 < z i ∧ z i < y i + 1}) ∈ 𝓝 y :=
      Filter.iInter_mem.2 fun i => ((isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)).mem_nhds
          ⟨sub_one_lt (y i), lt_add_one (y i)⟩
    filter_upwards [h] with z hz
    exact ⟨fun i => (mem_iInter.1 hz i).1.le, fun i => (mem_iInter.1 hz i).2.le⟩
  rw [nhdsWithin_eq_nhds.2 h] at hnhds
  exact mem_nhdsWithin_of_mem_nhds hnhds

/-! ### From cubes to orthants -/

open Classical in
/-- The reflection of the cube in the coordinates of `s`. -/
def reflect (s : Set (Fin k)) : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
  AffineMap.pi fun i =>
    if i ∈ s then AffineMap.const ℝ (Fin k → ℝ) (1 : ℝ) - AffineMap.proj i else AffineMap.proj i

open Classical in
theorem reflect_apply (s : Set (Fin k)) (z : Fin k → ℝ) (i : Fin k) :
    reflect s z i = if i ∈ s then 1 - z i else z i := by
  simp only [reflect, AffineMap.pi_apply]
  split_ifs <;> simp

theorem reflect_reflect (s : Set (Fin k)) (z : Fin k → ℝ) : reflect s (reflect s z) = z := by
  classical
  ext i
  simp only [reflect_apply]
  split_ifs <;> ring

theorem reflect_mem (s : Set (Fin k)) {z : Fin k → ℝ} (hz : z ∈ cube k) : reflect s z ∈ cube k := by
  classical
  constructor <;> intro i <;> rw [reflect_apply] <;> have h0 := hz.1 i <;> have h1 := hz.2 i <;>
    simp only [Pi.zero_apply, Pi.one_apply] at * <;> split_ifs <;> linarith

/-- A point of the cube has, after a reflection of the cube, a neighbourhood in the orthant. -/
theorem exists_cube_mem_nhdsWithin_orthant (y : cube k) :
    ∃ e : PLHomeo (cube k) (cube k), cube k ∈ 𝓝[orthant k] (e y : Fin k → ℝ) := by
  classical
  let s : Set (Fin k) := {i | 1 / 2 < y.1 i}
  have hc : Continuous (reflect s) := (reflect s).continuous_of_finiteDimensional
  refine ⟨.ofAffine (reflect s) (reflect s) hc hc (fun z hz => reflect_mem s hz)
    (fun z hz => reflect_mem s hz) (fun z _ => reflect_reflect s z)
    fun z _ => reflect_reflect s z, ?_⟩
  show cube k ∈ 𝓝[orthant k] (reflect s y)
  have h : (⋂ i, {z : Fin k → ℝ | z i < 1}) ∈ 𝓝 (reflect s y) := by
    refine Filter.iInter_mem.2 fun i => ?_
    refine (isOpen_lt (continuous_apply i) continuous_const).mem_nhds ?_
    show reflect s y i < 1
    rw [reflect_apply]
    split_ifs with hi
    · have : 1 / 2 < y.1 i := hi
      linarith
    · have : ¬ 1 / 2 < y.1 i := hi
      linarith
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with z hz hz0
  exact ⟨hz0, fun i => (mem_iInter.1 hz i).le⟩

end PLBlob

end
