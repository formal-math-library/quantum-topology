import Canon.Other.Proofs.Lemmas.Manifold.FlatSide
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Basic

/-!
# The sides bounded by crossing sets

Lenses of pinched products and regions between parts of two crossing surfaces are flat sides.
Off the rim a band is a chart, and at the rim the tube is one in which the two positive
coordinates are read as their least one. The closed lens is the pinched product over the part,
bounded by its two graphs, and it is connected with the part.

## Main results

* `Canon.Crossing.PieceRegion.isFlatSide_inner`
* `Canon.Crossing.Pinch.isFlatSide_lens`
* `Canon.Crossing.Pinch.closure_lens`, `Canon.Crossing.Pinch.frontier_lens`
* `Canon.Crossing.Pinch.isConnected_lens`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X]

/-- Near a point an open embedding read in a surface times the line gives a chart in which a set
is the part where the first coordinate is positive, if it is where the line is positive. -/
private theorem exists_flatChart {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (hY : HasPlaneCharts Y) {i : A → X} (hi : IsOpenEmbedding i) {φ : A → Y × ℝ}
    (hφ : IsOpenEmbedding φ) {U : Set X} {a : A} (h : ∀ᶠ z in 𝓝 a, i z ∈ U ↔ 0 < (φ z).2) :
    ∃ e : OpenPartialHomeomorph X E3,
      i a ∈ e.source ∧ ∀ y ∈ e.source, y ∈ U ↔ 0 < e y 0 := by
  obtain ⟨W, hWiff, hW, haW⟩ := eventually_nhds_iff.1 h
  obtain ⟨c, hc⟩ := hY (φ a).1
  have : Nonempty A := ⟨a⟩
  let L : ℂ × ℝ ≃ₜ E3 :=
    { toFun := fun a => !₂[a.2, a.1.re, a.1.im]
      invFun := fun v => (Complex.equivRealProdCLM.symm (v 1, v 2), v 0)
      left_inv := fun a => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set j := (hi.toOpenPartialHomeomorph i).symm.trans
    (((hφ.toOpenPartialHomeomorph φ).restrOpen W hW).trans
      ((c.prod (OpenPartialHomeomorph.refl ℝ)).trans L.toOpenPartialHomeomorph))
  refine ⟨j, by simp [j, hi.toOpenPartialHomeomorph_left_inv, haW, hc], fun y hy => ?_⟩
  obtain ⟨hyr, hy'⟩ := hy
  obtain ⟨z, rfl⟩ : y ∈ range i := by simpa using hyr
  have hz : (hi.toOpenPartialHomeomorph i).symm (i z) = z := hi.toOpenPartialHomeomorph_left_inv i
  have hzW : z ∈ W := by
    have := hy'.1.2
    simpa [hz] using this
  rw [hWiff z hzW]
  show _ ↔ 0 < L (c (φ ((hi.toOpenPartialHomeomorph i).symm (i z))).1,
    (φ ((hi.toOpenPartialHomeomorph i).symm (i z))).2) 0
  rw [hz]
  simp [L]

/-- The square of the tube read as a quarter of the difference of two coordinates and the least
of them. -/
private def leastCoord : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun x := ((x.1 - x.2) / 4, min x.1 x.2)
  invFun x := (x.2 + max (4 * x.1) 0, x.2 + max (-(4 * x.1)) 0)
  left_inv x := by
    rcases le_total x.1 x.2 with h | h
    · simp only [min_eq_left h]
      rw [max_eq_right (show 4 * ((x.1 - x.2) / 4) ≤ 0 by linarith),
        max_eq_left (show (0 : ℝ) ≤ -(4 * ((x.1 - x.2) / 4)) by linarith)]
      exact Prod.ext (add_zero _) (show _ = x.2 by ring)
    · simp only [min_eq_right h]
      rw [max_eq_left (show (0 : ℝ) ≤ 4 * ((x.1 - x.2) / 4) by linarith),
        max_eq_right (show -(4 * ((x.1 - x.2) / 4)) ≤ 0 by linarith)]
      exact Prod.ext (show _ = x.1 by ring) (add_zero _)
  right_inv x := by
    rcases le_total (0 : ℝ) (4 * x.1) with h | h
    · simp only [max_eq_left h, max_eq_right (neg_nonpos.2 h), add_zero]
      exact Prod.ext (show _ = x.1 by ring) (min_eq_right (by linarith))
    · simp only [max_eq_right h, max_eq_left (neg_nonneg.2 h), add_zero]
      exact Prod.ext (show _ = x.1 by ring) (min_eq_left (by linarith))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first coordinate replaced by its difference from the second. -/
private def differenceCoord : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun x := (x.1, x.2 - x.1)
  invFun x := (x.1, x.2 + x.1)
  left_inv x := Prod.ext rfl (sub_add_cancel _ _)
  right_inv x := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace Crossing

variable {S T O : Set X} {C : Crossing S T O}

/-- Coordinates of the square, the first again in the interval, read in the first set times the
line over the common part. -/
private theorem exists_tubeMap (C : Crossing S T O) (h : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (hh : ∀ a b : Ioo (-1 : ℝ) 1, (h (a, b)).1 ∈ Ioo (-1 : ℝ) 1) :
    ∃ φ : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → (S ∩ O : Set X) × ℝ,
      IsOpenEmbedding φ ∧ ∀ q, (φ q).2 = (h (q.2.1, q.2.2)).2 := by
  let ψ : Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 × ℝ :=
    fun q => (⟨_, hh q.1 q.2⟩, (h (q.1, q.2)).2)
  have hv : IsOpenEmbedding ((↑) : Ioo (-1 : ℝ) 1 → ℝ) := isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hψ : IsOpenEmbedding ψ := .of_comp ψ (hv.prodMap IsOpenEmbedding.id)
    (h.isOpenEmbedding.comp (hv.prodMap hv))
  exact ⟨fun q => (C.crossLeft (q.1, (ψ q.2).1), (ψ q.2).2),
    (C.isOpenEmbedding_crossLeft.prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hψ)),
    fun q => rfl⟩

/-- The first band read in the first set times the line. -/
private theorem isOpenEmbedding_bandMap {Y : Type*} [TopologicalSpace Y] :
    IsOpenEmbedding fun q : Y × Ioo (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)) :=
  IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal

private theorem eventually_tube_coords (R : C.Rim) {p} (hp : p ∈ R.rim) :
    ∀ᶠ z : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 in
      𝓝 (p, ⟨0, by simp⟩, ⟨0, by simp⟩),
      z.1 ∈ R.rim ∧ |(z.2.1 : ℝ)| < R.width / 2 ∧ |(z.2.2 : ℝ)| < R.width / 2 := by
  have hb : IsOpen {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < R.width / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact (R.isClopen_rim.isOpen.prod (hb.prod hb)).mem_nhds
    ⟨hp, by simp [R.width_pos], by simp [R.width_pos]⟩

/-- The inside of a region between parts of two crossing surfaces is a flat side. -/
theorem PieceRegion.isFlatSide_inner (R : C.PieceRegion)
    (hS : HasPlaneCharts (S ∩ O : Set X)) (hT : HasPlaneCharts (T ∩ O : Set X)) :
    IsFlatSide R.inner := by
  refine ⟨R.isOpen_inner, fun x hx => ?_⟩
  by_cases hr : x ∈ Subtype.val '' R.rim
  · obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨φ, hφ, hφ2⟩ := C.exists_tubeMap leastCoord fun a b =>
      ⟨show -1 < ((a : ℝ) - b) / 4 by linarith [a.2.1, b.2.2],
        show ((a : ℝ) - b) / 4 < 1 by linarith [a.2.2, b.2.1]⟩
    rw [← C.tube_zero p]
    refine exists_flatChart hS C.isOpenEmbedding_tube hφ ?_
    filter_upwards [eventually_tube_coords R.toRim hp] with ⟨q, a, b⟩ ⟨hq, ha, hb⟩
    have hw := R.width_pos
    rw [R.tube_mem_iff q hq a b (by linarith) (by linarith), hφ2]
    exact lt_min_iff.symm
  · rcases R.frontier_inner.subset hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [← C.left_zero y]
      exact exists_flatChart hS C.isOpenEmbedding_left isOpenEmbedding_bandMap
        (R.left_mem_iff y hy hr)
    · rw [← C.right_zero y]
      exact exists_flatChart hT C.isOpenEmbedding_right isOpenEmbedding_bandMap
        (R.right_mem_iff y hy hr)

theorem continuous_leftLine (C : Crossing S T O) : Continuous C.leftLine :=
  C.isOpenEmbedding_left.continuous.comp
    (continuous_fst.prodMk (continuous_halfClamp.comp continuous_snd))

namespace Pinch

variable (P : C.Pinch)

/-- The heights in the pinched product are in the middle half. -/
theorem abs_le_of_mem_region {q} (hq : q ∈ P.region) : |q.2| ≤ 1 / 2 := by
  rw [abs_of_nonneg hq.1]
  linarith [hq.2, (P.depth_mem_Icc q.1).2, P.width_le, P.width_pos]

/-- The pinched product goes into the band injectively. -/
theorem injOn_leftLine : InjOn C.leftLine P.region := fun a ha b hb e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_left.injective e)
  have := congrArg Subtype.val e2
  rw [halfClamp_of_abs_le (P.abs_le_of_mem_region ha),
    halfClamp_of_abs_le (P.abs_le_of_mem_region hb)] at this
  exact Prod.ext e1 this

/-- The lens consists of the points of the band strictly between the middle and the depth. -/
theorem lens_eq :
    P.lens = C.left '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < P.depth q.1} := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1, halfClamp q.2), ?_, rfl⟩
    show 0 < (halfClamp q.2 : ℝ) ∧ (halfClamp q.2 : ℝ) < P.depth q.1
    rwa [halfClamp_of_abs_le (P.abs_le_of_mem_region ⟨hq.1.le, hq.2.le⟩)]
  · rintro ⟨⟨y, t⟩, ht, rfl⟩
    exact ⟨(y, (t : ℝ)), ht, congrArg (fun s => C.left (y, s)) (Subtype.ext
      (halfClamp_of_abs_le (P.abs_le_of_mem_region (q := (y, (t : ℝ))) ⟨ht.1.le, ht.2.le⟩)))⟩

theorem left_mem_lens_iff (y) (t : Ioo (-1 : ℝ) 1) :
    C.left (y, t) ∈ P.lens ↔ 0 < (t : ℝ) ∧ (t : ℝ) < P.depth y := by
  rw [P.lens_eq, C.isOpenEmbedding_left.injective.mem_set_image]
  rfl

variable [T2Space X]

theorem isOpen_lens : IsOpen P.lens := by
  rw [P.lens_eq]
  have hv : Continuous fun q : (S ∩ O : Set X) × Ioo (-1 : ℝ) 1 => (q.2 : ℝ) := by fun_prop
  exact C.isOpenEmbedding_left.isOpenMap _ ((isOpen_lt continuous_const hv).inter
    (isOpen_lt hv (P.continuous_depth.comp continuous_fst)))

/-- The closed lens is the pinched product in the band. -/
theorem closure_lens : closure P.lens = C.leftLine '' P.region := by
  refine Subset.antisymm (closure_minimal (image_mono fun q hq => ⟨hq.1.le, hq.2.le⟩)
    (P.isCompact_region.image (continuous_leftLine C)).isClosed) ?_
  rintro _ ⟨⟨y, z⟩, ⟨h0, h1⟩, rfl⟩
  have hV : (y, z) ∈ closure {q : (S ∩ O : Set X) × ℝ | 0 < q.2 ∧ q.2 < P.depth q.1} := by
    simp only at h0 h1
    rcases (h0.trans h1).lt_or_eq with h | h
    · refine (Continuous.prodMk_right y).closure_preimage_subset _ ?_
      change z ∈ closure (Ioo 0 (P.depth y))
      rw [closure_Ioo h.ne]
      exact ⟨h0, h1⟩
    · obtain ⟨p, hp, rfl⟩ := P.eq_of_depth_eq_zero h.symm
      have hw := P.width_pos
      obtain rfl : z = 0 := le_antisymm (h1.trans h.ge) h0
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (f := fun t => (C.crossLeft (p, halfClamp t), t / 2)) ?_ ?_
      · refine (Continuous.tendsto' ?_ 0 _ ?_).mono_left nhdsWithin_le_nhds
        · exact (C.continuous_crossLeft.comp (continuous_const.prodMk continuous_halfClamp)).prodMk
            (by fun_prop)
        · rw [halfClamp_zero, zero_div]
      · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (half_pos hw)] with t ht0 ht
        have e : (halfClamp t : ℝ) = t := halfClamp_of_abs_le (by
          rw [abs_of_pos ht.1]
          linarith [P.width_le, ht.2])
        refine ⟨half_pos ht.1, ?_⟩
        rw [P.depth_crossLeft hp (by rw [e, abs_of_pos ht.1]; linarith [ht.2]), e,
          min_eq_right ht.2.le, max_eq_right (by linarith [ht.1])]
        linarith [ht.1]
  exact image_closure_subset_closure_image (continuous_leftLine C) ⟨_, hV, rfl⟩

/-- The frontier of the lens consists of the two graphs in the band. -/
theorem frontier_lens :
    frontier P.lens = C.leftLine '' {q ∈ P.region | q.2 = 0 ∨ q.2 = P.depth q.1} := by
  rw [P.isOpen_lens.frontier_eq, P.closure_lens, lens,
    ← P.injOn_leftLine.image_sdiff_subset fun q hq => ⟨hq.1.le, hq.2.le⟩]
  congr 1
  ext q
  refine ⟨fun ⟨hq, h⟩ => ⟨hq, ?_⟩, fun ⟨hq, h⟩ => ⟨hq, fun h' => ?_⟩⟩
  · by_contra hne
    push Not at hne
    exact h ⟨hq.1.lt_of_ne' hne.1, hq.2.lt_of_ne hne.2⟩
  · exact h.elim h'.1.ne' h'.2.ne

/-- A lens is a flat side. -/
theorem isFlatSide_lens (hS : HasPlaneCharts (S ∩ O : Set X)) : IsFlatSide P.lens := by
  refine ⟨P.isOpen_lens, fun x hx => ?_⟩
  obtain ⟨⟨y, z⟩, ⟨⟨h0, h1⟩, hz⟩, rfl⟩ := P.frontier_lens.subset hx
  have hd : Continuous fun q : (S ∩ O : Set X) × Ioo (-1 : ℝ) 1 => P.depth q.1 :=
    P.continuous_depth.comp continuous_fst
  simp only at h0 h1 hz
  have hz1 : |z| ≤ 1 / 2 := P.abs_le_of_mem_region (q := (y, z)) ⟨h0, h1⟩
  rcases (h0.trans h1).lt_or_eq with h | h
  · rcases hz with rfl | rfl
    · -- below
      rw [show C.leftLine (y, 0) = C.left (y, halfClamp 0) from rfl, halfClamp_zero]
      refine exists_flatChart hS C.isOpenEmbedding_left isOpenEmbedding_bandMap ?_
      filter_upwards [(isOpen_lt (continuous_subtype_val.comp continuous_snd) hd).mem_nhds
        (show ((⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) : ℝ) < P.depth y from h)] with ⟨u, t⟩ hu
      rw [P.left_mem_lens_iff]
      exact and_iff_left hu
    · -- above
      let σ : (S ∩ O : Set X) × ℝ ≃ₜ (S ∩ O : Set X) × ℝ :=
        { toFun := fun q => (q.1, P.depth q.1 - q.2)
          invFun := fun q => (q.1, P.depth q.1 - q.2)
          left_inv := fun q => Prod.ext rfl (sub_sub_cancel _ _)
          right_inv := fun q => Prod.ext rfl (sub_sub_cancel _ _)
          continuous_toFun := continuous_fst.prodMk
            ((P.continuous_depth.comp continuous_fst).sub continuous_snd)
          continuous_invFun := continuous_fst.prodMk
            ((P.continuous_depth.comp continuous_fst).sub continuous_snd) }
      refine exists_flatChart hS C.isOpenEmbedding_left
        (σ.isOpenEmbedding.comp isOpenEmbedding_bandMap) (a := (y, halfClamp (P.depth y))) ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).mem_nhds
        (show (0 : ℝ) < (halfClamp (P.depth y) : ℝ) by rwa [halfClamp_of_abs_le hz1])] with ⟨u, t⟩ hu
      rw [P.left_mem_lens_iff]
      exact (and_iff_right hu).trans sub_pos.symm
  · -- at the rim
    obtain ⟨p, hp, rfl⟩ := P.eq_of_depth_eq_zero h.symm
    obtain rfl : z = 0 := le_antisymm (h1.trans h.ge) h0
    obtain ⟨φ, hφ, hφ2⟩ := C.exists_tubeMap (differenceCoord.trans leastCoord) fun t b =>
      ⟨show -1 < ((t : ℝ) - (b - t)) / 4 by linarith [t.2.1, b.2.2],
        show ((t : ℝ) - (b - t)) / 4 < 1 by linarith [t.2.2, b.2.1]⟩
    rw [show C.leftLine (C.crossLeft (p, _), 0) = C.left (C.crossLeft (p, _), halfClamp 0) from rfl,
      halfClamp_zero, C.left_crossLeft]
    refine exists_flatChart hS C.isOpenEmbedding_tube hφ ?_
    filter_upwards [eventually_tube_coords P.toRim hp] with ⟨q, t, b⟩ ⟨hq, _, hb⟩
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    rw [← C.left_crossLeft (q, b) t, P.left_mem_lens_iff,
      P.depth_crossLeft hq (by linarith [P.width_pos]), min_eq_right hb2.le,
      max_eq_right hb1.le, hφ2]
    exact (and_congr_right' sub_pos.symm).trans lt_min_iff.symm

omit [T2Space X] in
/-- The part pushed along the band is off the rim. -/
theorem depth_shift_pos {y} (hy : y ∈ P.part) {t : ℝ} (ht : t < 0) :
    0 < P.depth (P.shift (y, t)) := by
  have hw := P.width_pos
  by_cases hb : y ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hb
    have hb0 : 0 ≤ (b : ℝ) := (P.mem_part_iff p hp b hb).1 hy
    have hc : P.smallClamp t < 0 :=
      max_lt (by linarith) (min_lt_of_right_lt ht)
    have hsh := P.abs_shifted_lt hb t
    have he := halfClamp_of_abs_le (hsh.le.trans P.width_le)
    rw [P.shift_crossLeft hp hb, P.depth_crossLeft hp (by rwa [he]), he]
    refine lt_max_of_lt_right (lt_min (half_pos hw) ?_)
    rcases hb0.lt_or_eq with h | h
    · nlinarith [(P.slope_mem_Icc (b : ℝ)).1]
    · rw [← h, P.slope_of_le (by simp; positivity)]
      linarith
  · rw [P.shift_of_notMem hb, depth, dif_neg hb, if_pos hy]
    positivity

/-- A lens over a connected part is connected. -/
theorem isConnected_lens (hc : IsConnected P.part) : IsConnected P.lens := by
  set D : Set (S ∩ O : Set X) := {y | 0 < P.depth y}
  have hs := P.continuous_shift
  obtain ⟨y₀, hy₀⟩ := hc.nonempty
  have hneg : -(P.width / 32) < 0 := by linarith [P.width_pos]
  -- the part pushed off the rim
  set A := (fun y => P.shift (y, -(P.width / 32))) '' P.part
  have hA : A ⊆ D := image_subset_iff.2 fun y hy => P.depth_shift_pos hy hneg
  have hD : IsConnected D := by
    refine ⟨⟨_, hA ⟨y₀, hy₀, rfl⟩⟩, isPreconnected_of_forall (P.shift (y₀, -(P.width / 32)))
      fun y hy => ?_⟩
    have hyp : y ∈ P.part := (P.depth_nonneg_iff y).1 (le_of_lt hy)
    refine ⟨A ∪ (fun t => P.shift (y, t)) '' Icc (-(P.width / 32)) 0, union_subset hA ?_,
      .inl ⟨y₀, hy₀, rfl⟩, .inr ⟨0, right_mem_Icc.2 hneg.le, P.shift_zero y⟩,
      (hc.isPreconnected.image _ (hs.comp (continuous_id.prodMk continuous_const)).continuousOn).union
        (P.shift (y, -(P.width / 32))) ⟨y, hyp, rfl⟩ ⟨_, left_mem_Icc.2 hneg.le, rfl⟩
        (isPreconnected_Icc.image _ (hs.comp (Continuous.prodMk_right y)).continuousOn)⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h | rfl
    · exact P.depth_shift_pos hyp h
    · show 0 < P.depth (P.shift (y, 0))
      rwa [P.shift_zero]
  have himg : P.lens =
      (fun q : (S ∩ O : Set X) × ℝ => C.leftLine (q.1, q.2 * P.depth q.1)) '' (D ×ˢ Ioo 0 1) := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨⟨y, z⟩, ⟨h0, h1⟩, rfl⟩
      have hy : 0 < P.depth y := lt_trans h0 h1
      exact ⟨(y, z / P.depth y), ⟨hy, div_pos h0 hy, (div_lt_one hy).2 h1⟩, by
        simp only [div_mul_cancel₀ z hy.ne']⟩
    · rintro ⟨⟨y, s⟩, ⟨hy, hs0, hs1⟩, rfl⟩
      exact ⟨(y, s * P.depth y), ⟨mul_pos hs0 hy, mul_lt_of_lt_one_left hy hs1⟩, rfl⟩
  rw [himg]
  exact (hD.prod (isConnected_Ioo zero_lt_one)).image _ ((continuous_leftLine C).comp
    (continuous_fst.prodMk (continuous_snd.mul (P.continuous_depth.comp continuous_fst)))).continuousOn

end Pinch

end Crossing

end Canon

end
