/-
The two sides of a closed curve of a decomposing surface in a component of `R(γ)`.
-/
import Canon.Lemmas.Checks.Sutured.CurveSides.NullHomologous
import Canon.Lemmas.Sutured.Proofs.TraceClass.DecomposingTube

/-!
# The sides of a closed curve in `R(γ)`

A boundary loop of a decomposing surface that runs in a component `V` of `R(γ)` has a band in `V`.
A piece of `V` that the loop cuts off contains exactly one side of the band.

## Main results

* `Sutured.NiceSurface.exists_sideBand`: the band.
* `Sutured.NiceSurface.exists_side`: the side that lies in a piece which misses the annuli.
* `Sutured.NiceSurface.piece_eq`: at most one piece misses the annuli.
-/

open Set Function Filter Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.NiceSurface

open TraceClass GoodSurface Checks.CurveSides

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ) {v : M} {b : Circle → S.Surface}

theorem isTube : IsTube γ S.tube :=
  (isDecomposingTube_iff.1 S.isDecomposingTube).1

/-- The boundary curve of a boundary loop. -/
theorem curve_eq (hb : IsBoundaryLoop o S.tube b) (z : Circle) :
    curve S ⟨b z, hb.mem_boundary z⟩ = range fun z => S.tube (b z, 0) := by
  have hc := isTube S
  have := hc.isEmbedding_zero.t2Space
  have h := hb.range_eq hc.contMDiff hc.bijective (fun x hx t => hc.mem_boundary hx t) z
  rw [connectedComponentIn_eq_image (hb.mem_boundary z)] at h
  rw [show (fun z => S.tube (b z, 0)) = (fun x => S.tube (x, 0)) ∘ b from rfl, range_comp, h,
    image_image]
  rfl

/-- A closed curve in `R(γ)` runs in the interior of one of the parts. -/
theorem exists_curve_subset_openPart (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v) (z : Circle) :
    ∃ σ, curve S ⟨b z, hb.mem_boundary z⟩ ⊆ openPart γ σ := by
  obtain ⟨σ, hσ⟩ := exists_mem_signedPart hv
  have h1 : curve S ⟨b z, hb.mem_boundary z⟩ ⊆ signedPart γ σ := by
    rw [curve_eq S hb]
    exact range_subset_iff.2 fun w => connectedComponentIn_surfaceR_subset hσ (hbV w)
  refine ⟨σ, subset_sdiff.2 ⟨h1, disjoint_annuli_of_subset_surfaceR S ?_⟩⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact .inl (by simpa using h1)
  · exact .inr (by simpa using h1)

/-- The fibres over a closed curve in a component of `R(γ)` stay in it. -/
theorem tube_mem_component (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v) (z : Circle) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : S.tube (b z, t) ∈ connectedComponentIn γ.surfaceR v := by
  obtain ⟨σ, hx⟩ := exists_curve_subset_openPart S hv hb hbV z
  have hp : curvePoint S ⟨b z, hb.mem_boundary z⟩ ∈ openPart γ σ :=
    hx (mem_image_of_mem _ mem_connectedComponent)
  have hc : Continuous fun s => S.tube (b z, s) :=
    (isTube S).contMDiff.continuous.comp (by fun_prop)
  rw [connectedComponentIn_eq (hbV z)]
  refine (isPreconnected_Icc.image (fun s => S.tube (b z, s))
    hc.continuousOn).subset_connectedComponentIn ⟨0, by simp, rfl⟩ ?_ ⟨t, ht, rfl⟩
  rintro _ ⟨r, hr, rfl⟩
  exact signedPart_subset_surfaceR σ (tube_mem_openPart S hp hr).1

/-- A homeomorphism of the line with the interval `(-1, 1)` that keeps signs. -/
def squeeze (s : ℝ) : ℝ := OpenPartialHomeomorph.univUnitBall s

theorem squeeze_eq (s : ℝ) : squeeze s = (√(1 + s ^ 2))⁻¹ * s := by
  rw [← sq_abs]
  rfl

theorem isOpenEmbedding_squeeze : IsOpenEmbedding squeeze :=
  OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl

theorem squeeze_mem (s : ℝ) : squeeze s ∈ Ioo (-1 : ℝ) 1 := by
  have h : squeeze s ∈ Metric.ball (0 : ℝ) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ s)
  rwa [Real.ball_eq_Ioo, zero_sub, zero_add] at h

theorem squeeze_pos {s : ℝ} (hs : 0 < s) : 0 < squeeze s := by
  rw [squeeze_eq]
  positivity

theorem squeeze_neg (s : ℝ) : squeeze (-s) = -squeeze s := by
  rw [squeeze_eq, squeeze_eq, neg_sq, mul_neg]

theorem squeeze_zero : squeeze 0 = 0 := by
  rw [squeeze_eq, mul_zero]

theorem squeeze_units_mul (σ : ℤˣ) (s : ℝ) :
    squeeze (((σ : ℤ) : ℝ) * s) = ((σ : ℤ) : ℝ) * squeeze s := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · simp [squeeze_neg]

theorem strictMono_squeeze : StrictMono squeeze :=
  (isOpenEmbedding_squeeze.continuous.strictMono_of_inj
    isOpenEmbedding_squeeze.injective).resolve_right fun h =>
      lt_asymm (h one_pos) (squeeze_zero.trans_lt (squeeze_pos one_pos))

theorem exists_squeeze_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : ∃ s, squeeze s = t :=
  ⟨OpenPartialHomeomorph.univUnitBall.symm t,
    OpenPartialHomeomorph.univUnitBall.right_inv (by
      show t ∈ Metric.ball (0 : ℝ) 1
      rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩

/-- **The band about a closed curve** in a component of `R(γ)`. -/
theorem exists_sideBand (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v) :
    ∃ u : Circle × ℝ → connectedComponentIn γ.surfaceR v, IsOpenEmbedding u ∧
      ∀ p, (u p : M) = S.tube (b p.1, squeeze p.2) := by
  have hc := isTube S
  let u : Circle × ℝ → connectedComponentIn γ.surfaceR v := fun p =>
    ⟨S.tube (b p.1, squeeze p.2),
      tube_mem_component S hv hb hbV _ (Ioo_subset_Icc_self (squeeze_mem _))⟩
  have huc : Continuous u := (hc.contMDiff.continuous.comp
    ((hb.contMDiff.continuous.comp continuous_fst).prodMk
      (isOpenEmbedding_squeeze.continuous.comp continuous_snd))).subtype_mk _
  have hui : Injective u := fun p q hpq => by
    have h1 := hc.isOpenEmbedding.injective (congrArg Subtype.val hpq)
    exact Prod.ext (hb.injective (congrArg Prod.fst h1))
      (isOpenEmbedding_squeeze.injective (congrArg Prod.snd h1))
  exact ⟨u, .of_continuous_injective_isOpenMap huc hui
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℝ)
      (F := EuclideanSpace ℝ (Fin 2)) (by simp) continuous_subtype_val Subtype.val_injective
      (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (.refl ℝ), by simp⟩)
      (isTopologicalManifold_component hv).exists_halfSpace_chart huc hui), fun _ => rfl⟩

/-- Two pieces off the middle circle of a band that contain both sides of the band are everything
but the circle. -/
theorem mem_of_forall_mem {Y : Type} [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    [LocallyConnectedSpace Y] {u : Circle × ℝ → Y} (hu : IsOpenEmbedding u) {w w' : Y}
    (hw : ∀ z, u (z, 0) ≠ w) (hw' : ∀ z, u (z, 0) ≠ w')
    (h : ∀ p : Circle × ℝ, p.2 ≠ 0 → u p ∈ connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w ∪
      connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w') {a : Y} (ha : ∀ z, u (z, 0) ≠ a) :
    a ∈ connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w ∪
      connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w' := by
  by_contra hau
  rw [mem_union, not_or] at hau
  have hcl := (exists_side_subset hu hw fun h' => hau.1 (h' ▸ mem_univ _)).1
  have hcl' := (exists_side_subset hu hw' fun h' => hau.2 (h' ▸ mem_univ _)).1
  set U := connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w
  set U' := connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w'
  have heq : (U ∪ U') ∪ range (core hu.continuous) = (U ∪ U') ∪ range u := by
    refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left ?_)
    · rintro _ ⟨z, rfl⟩
      exact mem_range_self (z, (0 : ℝ))
    · rintro _ ⟨⟨z, t⟩, rfl⟩
      by_cases ht : t = 0
      · exact .inr ⟨z, by rw [ht]; rfl⟩
      · exact .inl (h (z, t) ht)
  have hopen : IsOpen ((U ∪ U') ∪ range (core hu.continuous)) := by
    rw [heq]
    exact ((isOpen_off_middle hu.continuous).connectedComponentIn.union
      (isOpen_off_middle hu.continuous).connectedComponentIn).union hu.isOpen_range
  have hclosed : IsClosed ((U ∪ U') ∪ range (core hu.continuous)) := by
    have hc : IsClosed (range (core hu.continuous)) :=
      (isCompact_range (core hu.continuous).continuous).isClosed
    refine isClosed_of_closure_subset ?_
    rw [closure_union, closure_union, hc.closure_eq]
    exact union_subset (union_subset (hcl.trans (union_subset_union_left _ subset_union_left))
      (hcl'.trans (union_subset_union_left _ subset_union_right))) subset_union_right
  have huniv := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨u (1, 0), .inr ⟨1, rfl⟩⟩)
  rcases huniv.ge (mem_univ a) with h' | ⟨z, hz⟩
  · exact h'.elim hau.1 hau.2
  · exact ha z hz

/-- The pieces off a closed curve, in the component. -/
theorem mem_piece_iff {u : Circle × ℝ → connectedComponentIn γ.surfaceR v}
    (hub : ∀ p, (u p : M) = S.tube (b p.1, squeeze p.2))
    (w y : connectedComponentIn γ.surfaceR v) :
    (y : M) ∈ connectedComponentIn (connectedComponentIn γ.surfaceR v \
        range fun z => S.tube (b z, 0)) w ↔
      y ∈ connectedComponentIn {y | ∀ z, u (z, 0) ≠ y} w := by
  have hz : ∀ z, (u (z, 0) : M) = S.tube (b z, 0) := fun z => by rw [hub, squeeze_zero]
  have himg : Subtype.val '' {y : connectedComponentIn γ.surfaceR v | ∀ z, u (z, 0) ≠ y} =
      connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨z, hzq⟩
      exact hy z (Subtype.ext ((hz z).trans hzq))
    · rintro ⟨hq, hqC⟩
      exact ⟨⟨q, hq⟩, fun z hzq => hqC ⟨z, (hz z).symm.trans (congrArg Subtype.val hzq)⟩, rfl⟩
  rw [← himg, ← FloerTheory.BorderedUniqueness.image_connectedComponentIn_embedding
    IsEmbedding.subtypeVal, Subtype.val_injective.mem_set_image]

/-- **The side of a piece.**  A piece of a component `V` of `R(γ)` with boundary, cut off by a
closed curve and missing the annuli, contains exactly one of the two sides of the curve. -/
theorem exists_side (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v)
    (hA : (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty) {w : M}
    (hw : w ∈ connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0))
    (h : Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
      range fun z => S.tube (b z, 0)) w) γ.annuli) :
    ∃ σ : ℤˣ, ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1,
      S.tube (b z, ((σ : ℤ) : ℝ) * t) ∈ connectedComponentIn (connectedComponentIn γ.surfaceR v \
          range fun z => S.tube (b z, 0)) w ∧
        S.tube (b z, -((σ : ℤ) : ℝ) * t) ∉ connectedComponentIn
          (connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0)) w := by
  have hY := isTopologicalManifold_component hv
  have hband := exists_sideBand S hv hb hbV
  have hpiece := fun u hub => mem_piece_iff S (b := b) (v := v) (u := u) hub
  set V := connectedComponentIn γ.surfaceR v
  set C := range fun z => S.tube (b z, 0)
  obtain ⟨u, hu, hub⟩ := hband
  have : PreconnectedSpace V := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have := hY.locallyPathConnectedSpace
  let w' : V := ⟨w, hw.1⟩
  have hmem := hpiece u hub w'
  obtain ⟨a, haV, haA⟩ := hA
  have ha0 : ∀ z, u (z, 0) ≠ ⟨a, haV⟩ := fun z hza => notMem_boundary_band hu (z, 0)
    (hza ▸ (mem_boundary_component_iff hv ⟨a, haV⟩).2 haA)
  have hw' : ∀ z, u (z, 0) ≠ w' := fun z hzw =>
    hw.2 ⟨z, (show S.tube (b z, 0) = (u (z, 0) : M) by rw [hub, squeeze_zero]).trans
      (congrArg Subtype.val hzw)⟩
  have haU : (⟨a, haV⟩ : V) ∉ connectedComponentIn {y : V | ∀ z, u (z, 0) ≠ y} w' := fun ha =>
    disjoint_left.1 h ((hmem ⟨a, haV⟩).2 ha) haA
  obtain ⟨-, σ, hσ, hside⟩ := exists_side_subset hu hw' fun hu' => haU (hu' ▸ mem_univ _)
  -- not both sides
  have hother : ∀ p : Circle × ℝ, σ * p.2 < 0 →
      u p ∉ connectedComponentIn {y : V | ∀ z, u (z, 0) ≠ y} w' := fun p hp hpU => by
    have hU' : ∀ q : Circle × ℝ, σ * q.2 < 0 →
        u q ∈ connectedComponentIn {y : V | ∀ z, u (z, 0) ≠ y} w' := fun q hq => by
      have hpre : IsPreconnected {q : Circle × ℝ | σ * q.2 < 0} := by
        have h1 : {q : Circle × ℝ | σ * q.2 < 0} = univ ×ˢ ((fun t => σ * t) ⁻¹' Iio (0 : ℝ)) := by
          ext q
          simp
        rw [h1]
        exact isPreconnected_univ.prod
          ((convex_Iio (0 : ℝ)).linear_preimage (σ • LinearMap.id)).isPreconnected
      rw [connectedComponentIn_eq hpU]
      refine (hpre.image u hu.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem u hp) ?_ (mem_image_of_mem u hq)
      rintro _ ⟨r, hr, rfl⟩ z hzr
      have h0 : (0 : ℝ) = r.2 := congrArg Prod.snd (hu.injective hzr)
      have hr' : σ * r.2 < 0 := hr
      rw [← h0, mul_zero] at hr'
      exact lt_irrefl _ hr'
    have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
    refine haU ((mem_of_forall_mem hu hw' hw' (fun q hq => .inl ?_) ha0).elim id id)
    rcases lt_or_gt_of_ne (mul_ne_zero hσ0 hq) with h1 | h1
    exacts [hU' q h1, hside q h1]
  have key : ∀ τ : ℤˣ, ((τ : ℤ) : ℝ) = σ → ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1,
      S.tube (b z, ((τ : ℤ) : ℝ) * t) ∈ connectedComponentIn (V \ C) w ∧
        S.tube (b z, -((τ : ℤ) : ℝ) * t) ∉ connectedComponentIn (V \ C) w := by
    rintro τ rfl z t ht
    have hτ : ((τ : ℤ) : ℝ) * ((τ : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self τ
    obtain ⟨s, rfl⟩ := exists_squeeze_eq ⟨by linarith [ht.1], ht.2⟩
    have hs : 0 < s := strictMono_squeeze.lt_iff_lt.1 (squeeze_zero.trans_lt ht.1)
    have hn : -((τ : ℤ) : ℝ) = (((-τ : ℤˣ) : ℤ) : ℝ) := by simp
    constructor
    · rw [← squeeze_units_mul, ← hub (z, ((τ : ℤ) : ℝ) * s), hmem]
      refine hside _ ?_
      show 0 < ((τ : ℤ) : ℝ) * (((τ : ℤ) : ℝ) * s)
      rwa [← mul_assoc, hτ, one_mul]
    · rw [hn, ← squeeze_units_mul, ← hub (z, (((-τ : ℤˣ) : ℤ) : ℝ) * s), hmem]
      refine hother _ ?_
      show ((τ : ℤ) : ℝ) * ((((-τ : ℤˣ) : ℤ) : ℝ) * s) < 0
      rw [← hn, ← mul_assoc, mul_neg, hτ]
      linarith
  rcases eq_or_eq_neg_of_abs_eq hσ with h1 | h1
  · exact ⟨1, key 1 (by simp [h1])⟩
  · exact ⟨-1, key (-1) (by simp [h1])⟩

/-- **The interior is unique.**  At most one piece of a component of `R(γ)` with boundary, cut off
by a closed curve, misses the annuli. -/
theorem piece_eq (hv : v ∈ γ.surfaceR) (hb : IsBoundaryLoop o S.tube b)
    (hbV : ∀ z, S.tube (b z, 0) ∈ connectedComponentIn γ.surfaceR v)
    (hA : (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty) {w w' : M}
    (hw : w ∈ connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0))
    (hw' : w' ∈ connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0))
    (h : Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
      range fun z => S.tube (b z, 0)) w) γ.annuli)
    (h' : Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
      range fun z => S.tube (b z, 0)) w') γ.annuli) :
    connectedComponentIn (connectedComponentIn γ.surfaceR v \ range fun z => S.tube (b z, 0)) w =
      connectedComponentIn (connectedComponentIn γ.surfaceR v \
        range fun z => S.tube (b z, 0)) w' := by
  obtain ⟨σ, hσ⟩ := exists_side S hv hb hbV hA hw h
  obtain ⟨σ', hσ'⟩ := exists_side S hv hb hbV hA hw' h'
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  by_cases hne : σ' = σ
  · subst hne
    exact (connectedComponentIn_eq (hσ 1 _ hhalf).1).trans
      (connectedComponentIn_eq (hσ' 1 _ hhalf).1).symm
  exfalso
  obtain rfl : σ' = -σ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ' with rfl | rfl <;> simp_all
  have hY := isTopologicalManifold_component hv
  obtain ⟨u, hu, hub⟩ := exists_sideBand S hv hb hbV
  have : PreconnectedSpace (connectedComponentIn γ.surfaceR v) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have := hY.locallyPathConnectedSpace
  obtain ⟨a, haV, haA⟩ := hA
  have hoff : ∀ {x : M} (hx : x ∈ connectedComponentIn γ.surfaceR v \
      range fun z => S.tube (b z, 0)) z, u (z, 0) ≠ ⟨x, hx.1⟩ := fun hx z hzx =>
    hx.2 ⟨z, (show S.tube (b z, 0) = (u (z, 0) : M) by rw [hub, squeeze_zero]).trans
      (congrArg Subtype.val hzx)⟩
  have hmem := mem_of_forall_mem hu (hoff hw) (hoff hw') (fun p hp => ?_) (a := ⟨a, haV⟩)
    fun z hza => notMem_boundary_band hu (z, 0)
      (hza ▸ (mem_boundary_component_iff hv ⟨a, haV⟩).2 haA)
  · rw [mem_union, ← mem_piece_iff S hub, ← mem_piece_iff S hub] at hmem
    exact hmem.elim (fun ha => disjoint_left.1 h ha haA) fun ha => disjoint_left.1 h' ha haA
  · rw [mem_union, ← mem_piece_iff S hub, ← mem_piece_iff S hub, hub]
    have hσ2 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    have h1 := squeeze_mem (((σ : ℤ) : ℝ) * p.2)
    have h2 : squeeze p.2 = ((σ : ℤ) : ℝ) * squeeze (((σ : ℤ) : ℝ) * p.2) := by
      rw [← squeeze_units_mul, ← mul_assoc, hσ2, one_mul]
    have h3 : squeeze (((σ : ℤ) : ℝ) * p.2) ≠ 0 := fun h0 => hp
      (isOpenEmbedding_squeeze.injective (by rw [h2, h0, mul_zero, squeeze_zero]))
    rw [h2]
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · refine .inr ?_
      have h5 := (hσ' p.1 (-squeeze (((σ : ℤ) : ℝ) * p.2)) ⟨neg_pos.2 h4, by linarith [h1.1]⟩).1
      simpa using h5
    · exact .inl (hσ p.1 _ ⟨h4, h1.2⟩).1

end Sutured.NiceSurface
