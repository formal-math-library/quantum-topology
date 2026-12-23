/-
Simplices of a rational subdivision are separated by integer functions.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoSound
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation of the simplices of a subdivision

Two simplices of a subdivision meet in the hull of their common points only.  So a linear function
vanishes on the common points and tells the others apart, and as the points are rational it may
be taken with integer coefficients.  Images that fill a simplex and overlap in proper subspaces
only have determinants that add up to one.

## Main results

* `NormalSurfaces.Haken.sum_abs_det_eq_one`
* `NormalSurfaces.Haken.exists_separation`
-/

open Set Function MeasureTheory NormalSurface Manifold3

namespace NormalSurfaces.Haken

/-- **The determinants of images that fill a simplex add up to one**, when they overlap in proper
subspaces only. -/
theorem sum_abs_det_eq_one {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]
    (f : ι → (κ → ℝ) →ₗ[ℝ] κ → ℝ) (hmap : ∀ i, MapsTo (f i) (stdSimplex ℝ κ) (stdSimplex ℝ κ))
    (hover : ∀ i k, i ≠ k → ∃ s : Submodule ℝ (κ → ℝ), s ≠ ⊤ ∧
      f i '' solidSimplex κ ∩ f k '' solidSimplex κ ⊆ s)
    (hcover : interior (solidSimplex κ) ⊆ ⋃ i, f i '' solidSimplex κ) :
    ∑ i, |LinearMap.det (f i)| = 1 := by
  classical
  set C := solidSimplex κ
  set μ : Measure (κ → ℝ) := volume
  have hcpt : ∀ i, IsCompact (f i '' C) := fun i =>
    isCompact_solidSimplex.image (f i).continuous_of_finiteDimensional
  have hint : μ (interior C) = μ C :=
    le_antisymm (measure_mono interior_subset) <| by
      calc μ C ≤ μ (interior C ∪ frontier C) := measure_mono (by
            rw [← closure_eq_interior_union_frontier]; exact subset_closure)
        _ ≤ μ (interior C) + μ (frontier C) := measure_union_le _ _
        _ = μ (interior C) := by rw [Convex.addHaar_frontier μ convex_solidSimplex, add_zero]
  have hU : μ (⋃ i, f i '' C) = μ C := le_antisymm
    (measure_mono (iUnion_subset fun i => (mapsTo_solidSimplex (hmap i)).image_subset))
    (hint ▸ measure_mono hcover)
  have hpos : μ C ≠ 0 := fun h0 =>
    (isOpen_interior.measure_pos μ nonempty_interior_solidSimplex).ne'
      (measure_mono_null interior_subset h0)
  rw [measure_iUnion₀ (fun i k hik => ?_) fun i => (hcpt i).measurableSet.nullMeasurableSet,
    tsum_fintype] at hU
  · simp only [μ, Measure.addHaar_image_linearMap] at hU
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _] at hU
    have h1 := (ENNReal.mul_eq_right hpos isCompact_solidSimplex.measure_lt_top.ne).1 hU
    exact ENNReal.ofReal_eq_one.1 h1
  · obtain ⟨s, hs, hsub⟩ := hover i k hik
    exact measure_mono_null hsub (Measure.addHaar_submodule μ s hs)

variable {n : ℕ} {P L : List (List ℕ)}

/-- The numerators of a point are its coordinates times its denominator. -/
theorem point_mul_totalNat (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0) {j : ℕ}
    (hj : j < P.length) (v : Fin (n + 1)) :
    PLEncoding.point n P j v * totalNat P j = entryNat P j v :=
  div_mul_cancel₀ _ (sum_point_eq_one hP hj).1.ne'

variable {K : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ)}

/-- A combination of the points of a simplex vanishes only when its weights do. -/
theorem eq_zero_of_sum_smul_point (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0)
    {J : Finset ℕ} (hJ : ∀ j ∈ J, j < P.length) (hinj : InjOn (PLEncoding.point n P) J)
    (hK : J.image (PLEncoding.point n P) ∈ K.faces) (w : ℕ → ℝ)
    (hw : ∑ j ∈ J, w j • PLEncoding.point n P j = 0) : ∀ j ∈ J, w j = 0 := by
  classical
  have h0 : ∑ j ∈ J, w j = 0 := by
    have := congrArg (fun x : Fin (n + 1) → ℝ => ∑ v, x v) hw
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Finset.sum_const_zero] at this
    rw [Finset.sum_comm] at this
    refine (Finset.sum_congr rfl fun j hj => ?_).trans this
    rw [← Finset.mul_sum, (sum_point_eq_one hP (hJ j hj)).2, mul_one]
  let emb : J ↪ ↥(J.image (PLEncoding.point n P)) :=
    ⟨fun j => ⟨PLEncoding.point n P j, Finset.mem_image_of_mem _ j.2⟩,
      fun a b hab => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))⟩
  have hind := (K.indep hK).comp_embedding emb
  intro j hj
  have e0 : ∑ i : J, w i = 0 := (Finset.sum_coe_sort J w).trans h0
  have e1 : ∑ i : J, w i • PLEncoding.point n P i = 0 :=
    (Finset.sum_coe_sort J fun i => w i • PLEncoding.point n P i).trans hw
  exact affineIndependent_iff.1 hind Finset.univ (fun i => w i) e0 e1 ⟨j, hj⟩ (Finset.mem_univ _)

/-- Equal combinations of two simplices have no weight off the common points. -/
theorem eq_zero_of_mem_sdiff (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0) {I J : Finset ℕ}
    (hIJ : ∀ j ∈ I ∪ J, j < P.length) (hinj : InjOn (PLEncoding.point n P) ↑(I ∪ J))
    (hI : I.image (PLEncoding.point n P) ∈ K.faces) (hJ : J.image (PLEncoding.point n P) ∈ K.faces)
    {a b : ℕ → ℝ} (ha : ∀ j ∈ I, 0 ≤ a j) (hb : ∀ j ∈ J, 0 ≤ b j)
    (he : ∑ j ∈ I, a j • PLEncoding.point n P j = ∑ j ∈ J, b j • PLEncoding.point n P j) :
    ∀ j ∈ I, j ∉ J → a j = 0 := by
  classical
  intro i hi hiJ
  set p := PLEncoding.point n P
  have hIlt : ∀ j ∈ I, j < P.length := fun j hj => hIJ j (Finset.mem_union_left _ hj)
  have hJlt : ∀ j ∈ J, j < P.length := fun j hj => hIJ j (Finset.mem_union_right _ hj)
  have hs : ∑ j ∈ I, a j = ∑ j ∈ J, b j := by
    have := congrArg (fun x : Fin (n + 1) → ℝ => ∑ v, x v) he
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := J)] at this
    refine Eq.trans ?_ (this.trans (Finset.sum_congr rfl fun j hj => ?_))
    · exact Finset.sum_congr rfl fun j hj => by
        rw [← Finset.mul_sum, (sum_point_eq_one hP (hIlt j hj)).2, mul_one]
    · rw [← Finset.mul_sum, (sum_point_eq_one hP (hJlt j hj)).2, mul_one]
  set s := ∑ j ∈ I, a j
  rcases eq_or_lt_of_le (Finset.sum_nonneg ha) with h0 | hpos
  · exact (Finset.sum_eq_zero_iff_of_nonneg ha).1 h0.symm i hi
  have hmem : ∀ (F : Finset ℕ) (w : ℕ → ℝ), (∀ j ∈ F, 0 ≤ w j) → ∑ j ∈ F, w j = s →
      s⁻¹ • ∑ j ∈ F, w j • p j ∈ convexHull ℝ (↑(F.image p) : Set (Fin (n + 1) → ℝ)) := by
    intro F w hw hsum
    rw [Finset.smul_sum]
    simp only [smul_smul]
    refine (convex_convexHull ℝ _).sum_mem (fun j hj => mul_nonneg (inv_nonneg.2 hpos.le) (hw j hj))
      (by rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hpos.ne'])
      fun j hj => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))
  have hz := K.inter_subset_convexHull hI hJ
    ⟨hmem I a ha rfl, he ▸ hmem J b hb hs.symm⟩
  rw [← Finset.coe_inter, show I.image p ∩ J.image p = (I ∩ J).image p from
    (Finset.image_inter_of_injOn I J (by rwa [← Finset.coe_union])).symm,
    Finset.mem_convexHull'] at hz
  obtain ⟨t, -, -, ht⟩ := hz
  rw [Finset.sum_image (hinj.mono (Finset.coe_subset.2
    (Finset.inter_subset_left.trans Finset.subset_union_left))), Finset.smul_sum] at ht
  simp only [smul_smul] at ht
  have hzero := eq_zero_of_sum_smul_point hP hIlt
    (hinj.mono (Finset.coe_subset.2 Finset.subset_union_left)) hI
    (fun j => s⁻¹ * a j - if j ∈ J then t (p j) else 0) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_mem]
      rw [← ht, sub_self]) i hi
  simp only [if_neg hiJ, sub_zero] at hzero
  exact (mul_eq_zero.1 hzero).resolve_left (inv_ne_zero hpos.ne')

/-- Weights on the differences of two simplices that balance on the common points vanish. -/
theorem eq_zero_of_balanced (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0) {I J : Finset ℕ}
    (hIJ : ∀ j ∈ I ∪ J, j < P.length) (hinj : InjOn (PLEncoding.point n P) ↑(I ∪ J))
    (hI : I.image (PLEncoding.point n P) ∈ K.faces)
    (hJ : J.image (PLEncoding.point n P) ∈ K.faces) {w u : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hu : ∑ j ∈ I \ J, w j • PLEncoding.point n P j - ∑ j ∈ J \ I, w j • PLEncoding.point n P j =
      ∑ j ∈ I ∩ J, u j • PLEncoding.point n P j) :
    ∀ j ∈ (I \ J) ∪ (J \ I), w j = 0 := by
  classical
  set p := PLEncoding.point n P
  let a : ℕ → ℝ := fun j => if j ∈ I ∩ J then max (-u j) 0 else w j
  let b : ℕ → ℝ := fun j => if j ∈ I ∩ J then max (u j) 0 else w j
  have ha : ∀ j, 0 ≤ a j := fun j => by
    simp only [a]; split_ifs
    exacts [le_max_right _ _, hw j]
  have hb : ∀ j, 0 ≤ b j := fun j => by
    simp only [b]; split_ifs
    exacts [le_max_right _ _, hw j]
  have h1 : ∀ (g : ℕ → ℝ) (A B : Finset ℕ), ∑ j ∈ A, g j • p j =
      ∑ j ∈ A \ B, g j • p j + ∑ j ∈ A ∩ B, g j • p j := fun g A B => by
    rw [← Finset.sum_inter_add_sum_sdiff A B fun j => g j • p j]
    exact add_comm _ _
  have hsplit : ∑ j ∈ I, a j • p j = ∑ j ∈ J, b j • p j := by
    rw [h1 a I J, h1 b J I, Finset.inter_comm J I, ← sub_eq_zero]
    have e1 : ∑ j ∈ I \ J, a j • p j = ∑ j ∈ I \ J, w j • p j :=
      Finset.sum_congr rfl fun j hj => by simp [a, (Finset.mem_sdiff.1 hj).2]
    have e2 : ∑ j ∈ J \ I, b j • p j = ∑ j ∈ J \ I, w j • p j :=
      Finset.sum_congr rfl fun j hj => by simp [b, (Finset.mem_sdiff.1 hj).2]
    have e3 : ∑ j ∈ I ∩ J, b j • p j - ∑ j ∈ I ∩ J, a j • p j = ∑ j ∈ I ∩ J, u j • p j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [a, b, if_pos hj]
      rw [← sub_smul, max_zero_sub_eq_self]
    calc _ = (∑ j ∈ I \ J, w j • p j - ∑ j ∈ J \ I, w j • p j) -
          (∑ j ∈ I ∩ J, b j • p j - ∑ j ∈ I ∩ J, a j • p j) := by rw [e1, e2]; abel
      _ = 0 := by rw [hu, e3, sub_self]
  intro j hj
  rcases Finset.mem_union.1 hj with h | h <;> obtain ⟨hi, hiJ⟩ := Finset.mem_sdiff.1 h
  · simpa [a, hiJ] using eq_zero_of_mem_sdiff hP hIJ hinj hI hJ (fun j _ => ha j)
      (fun j _ => hb j) hsplit j hi hiJ
  · simpa [b, hiJ] using eq_zero_of_mem_sdiff hP (by rwa [Finset.union_comm])
      (by rwa [Finset.union_comm]) hJ hI (fun j _ => hb j) (fun j _ => ha j) hsplit.symm j hi hiJ

/-- **A linear function tells two simplices apart.** -/
theorem exists_separation_real (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0) {I J : Finset ℕ}
    (hIJ : ∀ j ∈ I ∪ J, j < P.length) (hinj : InjOn (PLEncoding.point n P) ↑(I ∪ J))
    (hI : I.image (PLEncoding.point n P) ∈ K.faces)
    (hJ : J.image (PLEncoding.point n P) ∈ K.faces) :
    ∃ q : Fin (n + 1) → ℝ, (∀ j ∈ I ∩ J, ∑ v, q v * entryNat P j v = 0) ∧
      (∀ j ∈ I \ J, 0 < ∑ v, q v * entryNat P j v) ∧
      ∀ j ∈ J \ I, ∑ v, q v * entryNat P j v < 0 := by
  classical
  set D : Finset ℕ := (I \ J) ∪ (J \ I)
  set p := PLEncoding.point n P
  let σ : ℕ → ℝ := fun j => if j ∈ I then 1 else -1
  let F := Fintype.linearCombination ℝ (fun j : D => σ j • p j)
  let G := Fintype.linearCombination ℝ (fun j : ↥(I ∩ J) => p j)
  have hdisj : Disjoint (F '' stdSimplex ℝ D) (G.range : Set (Fin (n + 1) → ℝ)) := by
    rw [disjoint_left]
    rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩ ⟨u, hu⟩
    simp only [F, G, Fintype.linearCombination_apply] at hu
    let wD : ℕ → ℝ := fun j => if h : j ∈ D then w ⟨j, h⟩ else 0
    let uC : ℕ → ℝ := fun j => if h : j ∈ I ∩ J then u ⟨j, h⟩ else 0
    have hwD : ∀ j, 0 ≤ wD j := fun j => by
      simp only [wD]
      split_ifs
      exacts [hw0 _, le_rfl]
    have h3 : ∑ j ∈ I \ J, wD j • p j - ∑ j ∈ J \ I, wD j • p j =
        ∑ j ∈ I ∩ J, uC j • p j := by
      calc _ = ∑ j ∈ D, wD j • σ j • p j := by
            rw [Finset.sum_union disjoint_sdiff_sdiff, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun j hj => ?_
            · simp [σ, (Finset.mem_sdiff.1 hj).1]
            · simp [σ, (Finset.mem_sdiff.1 hj).2]
        _ = ∑ j : D, w j • σ j • p j := by
            rw [← Finset.sum_coe_sort]
            exact Finset.sum_congr rfl fun j _ => by simp only [wD, dif_pos j.2]
        _ = ∑ j : ↥(I ∩ J), u j • p j := hu.symm
        _ = _ := by
            rw [← Finset.sum_coe_sort (I ∩ J)]
            exact Finset.sum_congr rfl fun j _ => by simp only [uC, dif_pos j.2]
    have hw : ∀ j : D, w j = 0 := fun ⟨j, hj⟩ => by
      simpa [wD, hj] using eq_zero_of_balanced hP hIJ hinj hI hJ hwD h3 j hj
    rw [Finset.sum_eq_zero fun j _ => hw j] at hw1
    exact zero_ne_one hw1
  obtain ⟨f, a₀, b₀, hneg, hab, hbound⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ D).linear_image F)
    ((isCompact_stdSimplex ℝ D).image F.continuous_of_finiteDimensional)
    G.range.convex G.range.closed_of_finiteDimensional hdisj
  have hker : ∀ x ∈ G.range, f x = 0 := fun x hx => by
    by_contra hne
    have := hbound _ (G.range.smul_mem ((b₀ - 1) / f x) hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hb₀ : b₀ < 0 := by simpa using hbound 0 G.range.zero_mem
  refine ⟨fun v => -f (Pi.single v 1), ?_⟩
  have hsum : ∀ j ∈ I ∪ J,
      ∑ v, (-f (Pi.single v 1)) * (entryNat P j v : ℝ) = -(totalNat P j * f (p j)) := by
    intro j hj
    conv_rhs => rw [pi_eq_sum_univ' (p j), map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, smul_eq_mul, ← point_mul_totalNat hP (hIJ j hj) v]
    ring
  have hD : ∀ j (hj : j ∈ D), σ j * f (p j) < 0 := fun j hj => by
    have := hneg (F (Pi.single ⟨j, hj⟩ 1)) ⟨_, single_mem_stdSimplex ℝ _, rfl⟩
    rw [Fintype.linearCombination_apply_single, one_smul, map_smul, smul_eq_mul] at this
    linarith
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hker (p j) ⟨Pi.single ⟨j, hj⟩ 1, by
      simp [G, Fintype.linearCombination_apply_single]⟩
    rw [hsum j (Finset.mem_union_left _ (Finset.mem_inter.1 hj).1), this, mul_zero, neg_zero]
  · have hI' := Finset.mem_union_left J (Finset.mem_sdiff.1 hj).1
    rw [hsum j hI']
    have := hD j (Finset.mem_union_left _ hj)
    rw [show σ j = 1 from if_pos (Finset.mem_sdiff.1 hj).1, one_mul] at this
    exact neg_pos.2 (mul_neg_of_pos_of_neg (sum_point_eq_one hP (hIJ j hI')).1 this)
  · have hJ' := Finset.mem_union_right I (Finset.mem_sdiff.1 hj).1
    rw [hsum j hJ']
    have := hD j (Finset.mem_union_right _ hj)
    rw [show σ j = -1 from if_neg (Finset.mem_sdiff.1 hj).2, neg_one_mul, neg_neg_iff_pos] at this
    exact neg_neg_iff_pos.2 (mul_pos (sum_point_eq_one hP (hIJ j hJ')).1 this)

/-- Rational functions dual to the common points of two simplices. -/
theorem exists_dual_entryNat (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0) {I J : Finset ℕ}
    (hIJ : ∀ j ∈ I ∪ J, j < P.length) (hinj : InjOn (PLEncoding.point n P) ↑(I ∪ J))
    (hI : I.image (PLEncoding.point n P) ∈ K.faces) :
    ∃ δ : ↥(I ∩ J) → Fin (n + 1) → ℚ, ∀ c i : ↥(I ∩ J),
      ∑ v, δ c v * (entryNat P i v : ℚ) = if i = c then 1 else 0 := by
  classical
  let F : (↥(I ∩ J) → ℚ) →ₗ[ℚ] Fin (n + 1) → ℚ :=
    Fintype.linearCombination ℚ fun (j : ↥(I ∩ J)) v => (entryNat P j v : ℚ)
  have hF : LinearMap.ker F = ⊥ := LinearMap.ker_eq_bot'.2 fun u hu => by
    funext j
    have hlt : ∀ i ∈ I, i < P.length := fun i hi => hIJ i (Finset.mem_union_left _ hi)
    let w : ℕ → ℝ := fun i =>
      if h : i ∈ I ∩ J then (u ⟨i, h⟩ : ℝ) * totalNat P i else 0
    have hzero := eq_zero_of_sum_smul_point hP hlt
      (hinj.mono (Finset.coe_subset.2 Finset.subset_union_left)) hI w (by
        funext v
        rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := I) (s₂ := J))
          fun i _ hi => by simp only [w, dif_neg hi, zero_smul],
          ← Finset.sum_coe_sort]
        have hv := congrArg (fun x : ℚ => (x : ℝ)) (congrFun hu v)
        simp only [F, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
          Rat.cast_zero] at hv
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans hv
        rw [← point_mul_totalNat hP (hlt i (Finset.mem_inter.1 i.2).1) v]
        simp only [w, dif_pos i.2]
        ring)
    have hj := hzero j (Finset.mem_inter.1 j.2).1
    simp only [w, dif_pos j.2, mul_eq_zero,
      (sum_point_eq_one hP (hlt j (Finset.mem_inter.1 j.2).1)).1.ne', or_false] at hj
    exact_mod_cast hj
  obtain ⟨g, hg⟩ := F.exists_leftInverse_of_injective hF
  refine ⟨fun c v => g (Pi.single v 1) c, fun c i => ?_⟩
  have e : (fun v : Fin (n + 1) => (entryNat P i v : ℚ)) = F (Pi.single i 1) := by
    rw [Fintype.linearCombination_apply_single, one_smul]
  have h1 := congrFun (LinearMap.congr_fun hg (Pi.single i (1 : ℚ))) c
  rw [LinearMap.comp_apply, ← e, LinearMap.id_apply,
    pi_eq_sum_univ' (fun v : Fin (n + 1) => (entryNat P i v : ℚ))] at h1
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at h1
  rw [← show (if c = i then (1 : ℚ) else 0) = if i = c then 1 else 0 by simp [eq_comm], ← h1]
  exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]

/-- A rational function is, up to a positive factor, the difference of two natural ones. -/
theorem exists_sepValue_eq_mul (P : List (List ℕ)) (r : Fin (n + 1) → ℚ) :
    ∃ w : List ℕ × List ℕ, ∃ M : ℝ, 0 < M ∧ ∀ j,
      (sepValue n P w.1 j : ℝ) - sepValue n P w.2 j = M * ∑ v, (r v : ℝ) * entryNat P j v := by
  let M : ℕ := ∏ v, (r v).den
  let z : Fin (n + 1) → ℤ := fun v => (r v).num * ∏ u ∈ Finset.univ.erase v, ((r u).den : ℤ)
  have hz : ∀ v, (z v : ℚ) = r v * M := fun v => by
    simp only [z, M, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), ← mul_assoc,
      Rat.mul_den_eq_num]
  have hM : (0 : ℝ) < M := by
    have : 0 < M := Finset.prod_pos fun v _ => (r v).den_pos
    exact_mod_cast this
  let w : List ℕ × List ℕ :=
    (List.ofFn fun v => (z v).toNat, List.ofFn fun v => (-z v).toNat)
  refine ⟨w, M, hM, fun j => ?_⟩
  simp only [sepValue, sumBelow_eq_univ, Nat.cast_sum, Nat.cast_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact v.isLt),
    List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact v.isLt),
    List.getElem_ofFn, List.getElem_ofFn, ← sub_mul,
    show ((z v).toNat : ℝ) - ((-z v).toNat : ℝ) = (z v : ℝ) by
      exact_mod_cast Int.toNat_sub_toNat_neg (z v)]
  have := congrArg (fun x : ℚ => (x : ℝ)) (hz v)
  push_cast at this
  rw [this]
  ring

/-- **Integer coefficients.** The separation may be taken with natural coefficients. -/
theorem exists_separation (hP : ∀ a ∈ P, a.length = n + 1 ∧ a.sum ≠ 0) {I J : Finset ℕ}
    (hIJ : ∀ j ∈ I ∪ J, j < P.length) (hinj : InjOn (PLEncoding.point n P) ↑(I ∪ J))
    (hI : I.image (PLEncoding.point n P) ∈ K.faces)
    (hJ : J.image (PLEncoding.point n P) ∈ K.faces) :
    ∃ w : List ℕ × List ℕ, (∀ j ∈ I ∩ J, sepValue n P w.1 j = sepValue n P w.2 j) ∧
      (∀ j ∈ I \ J, sepValue n P w.2 j < sepValue n P w.1 j) ∧
      ∀ j ∈ J \ I, sepValue n P w.1 j < sepValue n P w.2 j := by
  classical
  obtain ⟨q, hq0, hqp, hqn⟩ := exists_separation_real hP hIJ hinj hI hJ
  obtain ⟨δ, hδ⟩ := exists_dual_entryNat hP (J := J) hIJ hinj hI
  -- the correction of a function to zero at the common points
  let fix' : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y v =>
    y v - ∑ c : ↥(I ∩ J), (∑ u, y u * (entryNat P c u : ℝ)) * (δ c v : ℝ)
  have hfix : fix' q = q := funext fun v => by
    simp only [fix', sub_eq_self]
    exact Finset.sum_eq_zero fun c _ => by rw [hq0 c c.2, zero_mul]
  let O : Set (Fin (n + 1) → ℝ) := (⋂ j ∈ I \ J, {y | 0 < ∑ v, fix' y v * entryNat P j v}) ∩
    ⋂ j ∈ J \ I, {y | ∑ v, fix' y v * entryNat P j v < 0}
  have hO : IsOpen O := by
    refine (isOpen_biInter_finset fun j _ => isOpen_lt continuous_const ?_).inter
      (isOpen_biInter_finset fun j _ => isOpen_lt ?_ continuous_const) <;>
      (simp only [fix']; fun_prop)
  have hqO : q ∈ O := by
    simp only [O, mem_inter_iff, mem_iInter, mem_ofPred_eq, hfix]
    exact ⟨hqp, hqn⟩
  obtain ⟨r, hr⟩ := (DenseRange.piMap fun _ : Fin (n + 1) => Rat.denseRange_cast (𝕜 := ℝ))
    |>.exists_mem_open hO ⟨q, hqO⟩
  let r' : Fin (n + 1) → ℚ := fun v =>
    r v - ∑ c : ↥(I ∩ J), (∑ u, r u * (entryNat P c u : ℚ)) * δ c v
  have hr' : ∀ v, (r' v : ℝ) = fix' (Pi.map (fun _ : Fin (n + 1) => ((↑) : ℚ → ℝ)) r) v :=
    fun v => by simp [r', fix', Pi.map_apply]
  obtain ⟨w, M, hM, hval⟩ := exists_sepValue_eq_mul P r'
  obtain ⟨hrp, hrn⟩ := hr
  simp only [mem_iInter, mem_ofPred_eq, ← hr'] at hrp hrn
  refine ⟨w, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have h0 : ∑ v, r' v * (entryNat P j v : ℚ) = 0 := by
      set S := fun c : ↥(I ∩ J) => ∑ u, r u * (entryNat P c u : ℚ) with hS
      have e : ∑ v, (∑ c, S c * δ c v) * (entryNat P j v : ℚ) =
          ∑ c, S c * ∑ v, δ c v * (entryNat P j v : ℚ) := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      show ∑ v : Fin (n + 1), (r v - ∑ c, S c * δ c v) * (entryNat P j v : ℚ) = 0
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero, e]
      simp [hS, fun c => hδ c ⟨j, hj⟩]
    have := hval j
    rw [show ∑ v, (r' v : ℝ) * entryNat P j v = 0 by exact_mod_cast h0, mul_zero,
      sub_eq_zero] at this
    exact_mod_cast this
  · exact_mod_cast sub_pos.1 (hval j ▸ mul_pos hM (hrp j hj))
  · exact_mod_cast sub_neg.1 (hval j ▸ mul_neg_of_pos_of_neg hM (hrn j hj))

end NormalSurfaces.Haken
