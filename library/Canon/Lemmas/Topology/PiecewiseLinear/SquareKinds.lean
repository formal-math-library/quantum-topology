/-
Charts of the square, and kinds that its edge points do not have.
-/
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Lemmas.Topology.PiecewiseLinear.SkeletonModel
import Canon.Lemmas.Topology.SpineModels.PlanarPoint
import Canon.Lemmas.Topology.SpineModels.SquareChart
import Canon.Lemmas.SimplicialComplex.LinearImage

/-!
# The square as a simple polyhedron

* `SimplePolyhedronSanity.kind_square`: the kinds of the points of the square.
* `SimplePolyhedronSanity.isSpinePointOfKind_of_isPLPointOfKind`: PL kinds give topological ones.
* `SimplePolyhedronSanity.not_kind_edge`: an edge point of the square has a boundary kind only.
-/

noncomputable section

namespace SimplePolyhedronSanity

open Set Topology Geometry.SimplicialComplex SpineModel

/-- The square is a compact polyhedron. -/
theorem isCompactPolyhedron_disc : IsCompactPolyhedron disc :=
  disc_eq_Icc ▸ isCompactPolyhedron_Icc _ _

/-- Points near `x` in the square lie in a given neighbourhood box. -/
theorem mem_nhdsWithin_box {X Y : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ z ∈ X, (∀ i, |z i - x i| < ε) → z ∈ Y) : Y ∈ 𝓝[X] x := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε),
    self_mem_nhdsWithin] with z hz hzX
  refine h z hzX fun i => ?_
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_le_pi_dist z x i) hz

/-- A chart at an edge point of the square, with the two coordinates in either order. -/
theorem kind_halfDisc_edge {x : Fin 3 → ℝ} (hx : x ∈ disc) (p q : Fin 3) (hpq : p ≠ q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp : |x p| = 1) (hq : |x q| < 1) :
    IsPLPointOfKind disc halfDisc x := by
  classical
  set ε := (1 - |x q|) with hε
  have hε0 : 0 < ε := by linarith
  have hε1 : ε ≤ 1 := by linarith [abs_nonneg (x q)]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i =>
    if i = p then (-(x p) * ε) • LinearMap.proj 0 else if i = q then ε • LinearMap.proj 1 else 0
  let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) := L.toAffineMap + AffineMap.const ℝ _ x
  have hAp : ∀ y, A y p = x p * (1 - ε * y 0) := fun y => by simp [A, L]; ring
  have hAq : ∀ y, A y q = x q + ε * y 1 := fun y => by simp [A, L, hpq.symm]; ring
  have hA2 : ∀ y, A y 2 = 0 := fun y => by simp [A, L, hp2.symm, hq2.symm, hx.1]
  have h3 : ∀ i : Fin 3, i = p ∨ i = q ∨ i = 2 := by
    intro i
    fin_cases p <;> fin_cases q <;> fin_cases i <;> simp_all
  have hxp : x p ≠ 0 := fun h => by simp [h] at hp
  have hxp2 : x p * x p = 1 := by rw [← abs_mul_abs_self, hp, one_mul]
  refine ⟨A, isPLEmbeddingOn_affine (halfDisc_eq_Icc ▸ isCompactPolyhedron_Icc _ _) A ?_, ?_, ?_,
    ?_⟩
  · intro y hy z hz h
    have e0 := congrFun h p
    have e1 := congrFun h q
    rw [hAp, hAp] at e0
    rw [hAq, hAq] at e1
    ext i
    fin_cases i
    · show y 0 = z 0
      exact mul_left_cancel₀ hε0.ne' (by linarith [mul_left_cancel₀ hxp e0])
    · show y 1 = z 1
      exact mul_left_cancel₀ hε0.ne' (by linarith)
    · exact hy.1.1.trans hz.1.1.symm
  · ext i
    rcases h3 i with rfl | rfl | rfl
    · simp [hAp]
    · simp [hAq]
    · rw [hA2, hx.1]
  · rintro _ ⟨y, ⟨⟨-, hy0, hy1⟩, hy0'⟩, rfl⟩
    rw [abs_le] at hy0 hy1
    have e : ∀ i, i = p ∨ i = q → |A y i| ≤ 1 := by
      rintro i (rfl | rfl)
      · rw [hAp, abs_mul, hp, one_mul, abs_le]
        constructor <;> nlinarith
      · rw [hAq]
        calc |x i + ε * y 1| ≤ |x i| + ε * 1 := (abs_add_le _ _).trans (by
              rw [abs_mul, abs_of_pos hε0]
              gcongr
              exact abs_le.2 hy1)
          _ = 1 := by linarith
    refine ⟨hA2 y, e 0 ?_, e 1 ?_⟩
    · exact (h3 0).imp_right fun h => h.resolve_right (by decide)
    · exact (h3 1).imp_right fun h => h.resolve_right (by decide)
  · refine mem_nhdsWithin_box hε0 fun z hz hzx => ?_
    have habs : ∀ i, |z i| ≤ 1 := fun i => by
      fin_cases i
      exacts [hz.2.1, hz.2.2, show |z 2| ≤ 1 by simp [hz.1]]
    refine ⟨![(1 - x p * z p) / ε, (z q - x q) / ε, 0], ⟨⟨by simp, ?_, ?_⟩, ?_⟩, ?_⟩
    · have hzp := abs_le.1 (habs p)
      have hd := abs_lt.1 (hzx p)
      simp only [Matrix.cons_val_zero, abs_le]
      rw [le_div_iff₀ hε0, div_le_iff₀ hε0]
      rcases (abs_eq zero_le_one).1 hp with h | h <;> rw [h] at hd ⊢ <;>
        constructor <;> linarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_div, abs_of_pos hε0,
        div_le_one hε0]
      exact (hzx q).le
    · have hzp' := abs_le.1 (habs p)
      simp only [Matrix.cons_val_zero]
      refine div_nonneg ?_ hε0.le
      rcases (abs_eq zero_le_one).1 hp with h | h <;> rw [h] <;> linarith
    · ext i
      rcases h3 i with rfl | rfl | rfl
      · rw [hAp]
        simp only [Matrix.cons_val_zero]
        rw [mul_div_cancel₀ _ hε0.ne']
        calc x i * (1 - (1 - x i * z i)) = (x i * x i) * z i := by ring
          _ = z i := by rw [hxp2, one_mul]
      · rw [hAq]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_div_cancel₀ _ hε0.ne']
        ring
      · rw [hA2]
        exact hz.1.symm

/-- A chart at a corner of the square folds the half square onto a square. -/
theorem kind_halfDisc_corner {x : Fin 3 → ℝ} (hx : x ∈ disc) (ha : |x 0| = 1) (hb : |x 1| = 1) :
    IsPLPointOfKind disc halfDisc x := by
  classical
  let f : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y =>
    ![x 0 * (1 - 1 / 2 * (y 0 + max 0 (-y 1))), x 1 * (1 - 1 / 2 * (y 0 + max 0 (y 1))), 0]
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (![0, -1, 0] : Fin 3 → ℝ) ![1, 1, 0]
    (finite_singleton ((LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap))
  have hx0 : x 0 ≠ 0 := fun h => by simp [h] at ha
  have hx1 : x 1 ≠ 0 := fun h => by simp [h] at hb
  have ha2 : x 0 * x 0 = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
  have hb2 : x 1 * x 1 = 1 := by rw [← abs_mul_abs_self, hb, one_mul]
  refine ⟨f, isPLEmbeddingOn_of_cells T hT (hsp.trans halfDisc_eq_Icc.symm) ?_ fun σ hσ => ?_,
    ?_, ?_, ?_⟩
  · intro y hy z hz h
    have e0 := mul_left_cancel₀ hx0 (congrFun h 0)
    have e1 := mul_left_cancel₀ hx1 (congrFun h 1)
    ext i
    fin_cases i
    · rcases le_total (y 1) 0 with hy1 | hy1 <;> rcases le_total (z 1) 0 with hz1 | hz1 <;>
        simp [hy1, hz1] at e0 e1 ⊢ <;> linarith
    · rcases le_total (y 1) 0 with hy1 | hy1 <;> rcases le_total (z 1) 0 with hz1 | hz1 <;>
        simp [hy1, hz1] at e0 e1 ⊢ <;> linarith
    · exact hy.1.1.trans hz.1.1.symm
  · let l0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let l1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    rcases hsign σ hσ _ rfl with h | h
    · refine ⟨(LinearMap.pi ![(-(x 0) / 2) • l0, (-(x 1) / 2) • (l0 + l1), 0]).toAffineMap +
        AffineMap.const ℝ _ ![x 0, x 1, 0], fun y hy => ?_⟩
      have h' : 0 ≤ y 1 := h y hy
      ext i
      fin_cases i <;> simp [f, l0, l1, h'] <;> ring
    · refine ⟨(LinearMap.pi ![(-(x 0) / 2) • (l0 - l1), (-(x 1) / 2) • l0, 0]).toAffineMap +
        AffineMap.const ℝ _ ![x 0, x 1, 0], fun y hy => ?_⟩
      have h' : y 1 ≤ 0 := h y hy
      ext i
      fin_cases i <;> simp [f, l0, l1, h'] <;> ring
  · ext i
    fin_cases i <;> simp [f, hx.1]
  · rintro _ ⟨y, ⟨⟨-, hy0, hy1⟩, hy0'⟩, rfl⟩
    rw [abs_le] at hy0 hy1
    refine ⟨by simp [f], ?_, ?_⟩
    · simp only [f, Matrix.cons_val_zero, abs_mul, ha, one_mul, abs_le]
      rcases le_total (y 1) 0 with h | h <;> simp [h] <;> constructor <;> linarith
    · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, hb, one_mul, abs_le]
      rcases le_total (y 1) 0 with h | h <;> simp [h] <;> constructor <;> linarith
  · refine mem_nhdsWithin_box (ε := 1 / 2) (by norm_num) fun z hz hzx => ?_
    -- the coordinates of `z` measured from the corner, doubled
    set u := 2 * (1 - x 0 * z 0) with hu
    set v := 2 * (1 - x 1 * z 1) with hv
    have hu' : 0 ≤ u ∧ u ≤ 1 := by
      have h1 := abs_le.1 hz.2.1
      have h2 := abs_lt.1 (hzx 0)
      rcases (abs_eq zero_le_one).1 ha with h | h <;> rw [h] at h2 <;>
        simp only [hu, h] <;> constructor <;> linarith
    have hv' : 0 ≤ v ∧ v ≤ 1 := by
      have h1 := abs_le.1 hz.2.2
      have h2 := abs_lt.1 (hzx 1)
      rcases (abs_eq zero_le_one).1 hb with h | h <;> rw [h] at h2 <;>
        simp only [hv, h] <;> constructor <;> linarith
    refine ⟨![min u v, v - u, 0], ⟨⟨by simp, ?_, ?_⟩, ?_⟩, ?_⟩
    · simpa [abs_of_nonneg (le_min hu'.1 hv'.1)] using Or.inl hu'.2
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_le]
      constructor <;> linarith
    · simp [hu'.1, hv'.1]
    · ext i
      fin_cases i
      · simp only [f, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc x 0 * (1 - 1 / 2 * (min u v + max 0 (-(v - u))))
            = x 0 * (1 - 1 / 2 * u) := by
              rcases le_total u v with h | h <;> simp [h]
          _ = (x 0 * x 0) * z 0 := by rw [hu]; ring
          _ = z 0 := by rw [ha2, one_mul]
      · simp only [f, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc x 1 * (1 - 1 / 2 * (min u v + max 0 (v - u)))
            = x 1 * (1 - 1 / 2 * v) := by
              rcases le_total u v with h | h <;> simp [h]
          _ = (x 1 * x 1) * z 1 := by rw [hv]; ring
          _ = z 1 := by rw [hb2, one_mul]
      · simpa [f] using hz.1.symm

/-- A chart at an inner point of the square. -/
theorem kind_disc_inner {x : Fin 3 → ℝ} (hx : x ∈ disc) (ha : |x 0| < 1) (hb : |x 1| < 1) :
    IsPLPointOfKind disc disc x := by
  set ε := min (1 - |x 0|) (1 - |x 1|) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hle0 : ε ≤ 1 - |x 0| := min_le_left _ _
  have hle1 : ε ≤ 1 - |x 1| := min_le_right _ _
  let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
    (ε • LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] _).toAffineMap + AffineMap.const ℝ _ x
  have hA : ∀ y i, A y i = x i + ε * y i := fun y i => by simp [A]; ring
  refine ⟨A, isPLEmbeddingOn_affine isCompactPolyhedron_disc A ?_, ?_, ?_, ?_⟩
  · intro y _ z _ h
    ext i
    have := congrFun h i
    rw [hA, hA] at this
    exact mul_left_cancel₀ hε0.ne' (by linarith)
  · ext i
    simp [hA]
  · rintro _ ⟨y, ⟨hy2, hy0, hy1⟩, rfl⟩
    refine ⟨by simp [hA, hx.1, hy2], ?_, ?_⟩ <;> rw [hA] <;>
      refine (abs_add_le _ _).trans ?_ <;> rw [abs_mul, abs_of_pos hε0] <;> nlinarith
  · refine mem_nhdsWithin_box hε0 fun z hz hzx => ?_
    refine ⟨fun i => (z i - x i) / ε, ⟨by simp [hz.1, hx.1], ?_, ?_⟩, ?_⟩
    · simpa [abs_div, abs_of_pos hε0, div_le_one hε0] using (hzx 0).le
    · simpa [abs_div, abs_of_pos hε0, div_le_one hε0] using (hzx 1).le
    · ext i
      rw [hA, mul_div_cancel₀ _ hε0.ne']
      ring

/-- Every point of the square is of the disc or of the half disc kind. -/
theorem kind_square {x : Fin 3 → ℝ} (hx : x ∈ disc) :
    IsPLPointOfKind disc disc x ∧ |x 0| < 1 ∧ |x 1| < 1 ∨ IsPLPointOfKind disc halfDisc x := by
  rcases lt_or_eq_of_le hx.2.1 with ha | ha <;> rcases lt_or_eq_of_le hx.2.2 with hb | hb
  · exact .inl ⟨kind_disc_inner hx ha hb, ha, hb⟩
  · exact .inr (kind_halfDisc_edge hx 1 0 (by decide) (by decide) (by decide) hb ha)
  · exact .inr (kind_halfDisc_edge hx 0 1 (by decide) (by decide) (by decide) ha hb)
  · exact .inr (kind_halfDisc_corner hx ha hb)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the PL kind is of the topological kind. -/
theorem isSpinePointOfKind_of_isPLPointOfKind {X : Set E} {m : Set (Fin 3 → ℝ)} {x : E}
    (h0 : (0 : Fin 3 → ℝ) ∈ m) (hx : x ∈ X) (h : IsPLPointOfKind X m x) :
    IsSpinePointOfKind X m ⟨x, hx⟩ := by
  obtain ⟨f, ⟨hinj, T, hT, hpl⟩, hf0, hsub, hn⟩ := h
  have hm : IsCompact m := hT ▸ isCompact_space_of_finite_faces hpl.1
  have hc : Continuous fun p : m => f p := by
    obtain ⟨-, S, hS, hST, hS'⟩ := hpl
    have := continuous_of_forall_faces_exists_affineMap S hS hST (fun x : T.space => f x) hS'
    exact this.comp (continuous_subtype_val.subtype_mk fun p => hT.symm ▸ p.2)
  refine SpineWitness.exists_closed_nhds_homeomorph hm h0
    (fun p => ⟨f p, hsub (mem_image_of_mem f p.2)⟩) (hc.subtype_mk _)
    (fun p q h => Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val h))) (Subtype.ext hf0) ?_
  rw [nhds_subtype_eq_comap_nhdsWithin]
  refine Filter.mem_comap.2 ⟨_, hn, ?_⟩
  rintro z ⟨p, hp, hpz⟩
  exact ⟨⟨p, hp⟩, Subtype.ext hpz⟩

/-- A kind with a centre that is not planar is not had by a planar point. -/
theorem not_kind_of_isPlanarAt {X : Set E} {m : Set (Fin 3 → ℝ)} {x : E} (hx : x ∈ X)
    (h0 : (0 : Fin 3 → ℝ) ∈ m) (hp : SpineWitness.IsPlanarAt (⟨x, hx⟩ : X))
    (hm : ¬SpineWitness.IsPlanarAt (⟨0, h0⟩ : m)) : ¬IsPLPointOfKind X m x := by
  intro h
  obtain ⟨N, hN, -, e, hxN, he⟩ := isSpinePointOfKind_of_isPLPointOfKind h0 hx h
  have := (SpineWitness.isPlanarAt_iff e (y := ⟨_, hxN⟩) hN).1 hp
  rw [show e ⟨_, hxN⟩ = ⟨0, h0⟩ from Subtype.ext he] at this
  exact hm this

/-- Every point of the square is planar. -/
theorem isPlanarAt_disc (y : disc) : SpineWitness.IsPlanarAt y :=
  ⟨univ, Filter.univ_mem, fun z => ((z : Fin 3 → ℝ) 0, (z : Fin 3 → ℝ) 1),
    (Continuous.prodMk ((continuous_apply 0).comp continuous_subtype_val)
      ((continuous_apply 1).comp continuous_subtype_val)).continuousOn, fun a _ b _ h => by
    simp only [Prod.mk.injEq] at h
    ext i
    fin_cases i
    exacts [h.1, h.2, a.2.1.trans b.2.1.symm]⟩

/-- The centre of the triple line is not planar. -/
theorem not_isPlanarAt_tripleLine (h0 : (0 : Fin 3 → ℝ) ∈ tripleLine) :
    ¬SpineWitness.IsPlanarAt (⟨0, h0⟩ : tripleLine) :=
  SpineWitness.not_isPlanarAt_wings (fun _ hx => mem_tripleLine_iff.2 hx) (by simp) rfl rfl

/-- The end of the triple line is not planar. -/
theorem not_isPlanarAt_tripleLineEnd (h0 : (0 : Fin 3 → ℝ) ∈ tripleLineEnd) :
    ¬SpineWitness.IsPlanarAt (⟨0, h0⟩ : tripleLineEnd) := by
  classical
  rintro ⟨U, hU, f, hf, hinj⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  set t := min (δ / 2) (1 / 2) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  let S : Set (ℝ × ℝ) := Ioo (-t) t ×ˢ Ioo (-1) 1
  let G : ℝ × ℝ → Fin 3 → ℝ := fun p => ![t + p.1, max p.2 0, max (-p.2) 0]
  let C : ℝ → Fin 3 → ℝ := fun r => ![t, -min (max r 0) 1, -min (max r 0) 1]
  have hG : ∀ p ∈ S, G p ∈ tripleLineEnd := by
    rintro ⟨a, b⟩ ⟨⟨a1, a2⟩, b1, b2⟩
    refine ⟨mem_tripleLine_iff.2 ⟨by simp [G, abs_le]; constructor <;> linarith, ?_⟩,
      by simp [G]; linarith⟩
    rcases le_total b 0 with h | h
    · exact .inr (.inl ⟨by simp [G, h], by simp [G], by simp [G, h]; linarith⟩)
    · exact .inl ⟨by simp [G, h], by simp [G], by simp [G, h]; linarith⟩
  have hC : ∀ r, C r ∈ tripleLineEnd := fun r =>
    ⟨mem_tripleLine_iff.2 ⟨by simp [C, abs_le]; constructor <;> linarith,
      .inr (.inr ⟨by simp [C], by simp [C], by simp [C]⟩)⟩, by simp [C, ht0.le]⟩
  let y : tripleLineEnd := ⟨G 0, hG 0 ⟨⟨by simp [ht0], by simp [ht0]⟩, by simp, by simp⟩⟩
  let g : ℝ × ℝ → tripleLineEnd := fun p => if hp : p ∈ S then ⟨G p, hG p hp⟩ else y
  have hgv : ∀ p ∈ S, (g p : Fin 3 → ℝ) = G p := fun p hp => by simp [g, hp]
  have hS0 : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨⟨by simp [ht0], by simp [ht0]⟩, by simp, by simp⟩
  have hy : U ∈ 𝓝 y := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds y (ε := δ - t) (by
      linarith [min_le_left (δ / 2) (1 / 2)])) fun z hz => hball ?_
    refine lt_of_le_of_lt (dist_triangle z y _) ?_
    have : dist y (⟨0, h0⟩ : tripleLineEnd) ≤ t := by
      refine (dist_pi_le_iff ht0.le).2 fun i => ?_
      fin_cases i <;> simp [y, G, ht0.le, abs_of_pos ht0]
    linarith [Metric.mem_ball.1 hz]
  refine SpineWitness.not_isPlanarAt g (fun r => ⟨C r, hC r⟩) (S := S)
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hS0) ?_ ?_ ?_ ?_ ?_ one_pos ?_ ⟨U, hy, f, hf, hinj⟩
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact ContinuousOn.congr (by fun_prop) hgv
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
    have h' := congrArg Subtype.val h
    rw [hgv _ hp, hgv _ hq] at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    have e2 := congrFun h' 2
    simp [G] at e0 e1 e2
    refine Prod.ext e0 ?_
    rcases le_total b 0 with hb | hb <;> rcases le_total b' 0 with hb' | hb' <;>
      simp [hb, hb'] at e1 e2 ⊢ <;> linarith
  · exact Subtype.ext (by rw [hgv 0 hS0])
  · refine Continuous.continuousAt ?_
    fun_prop
  · exact Subtype.ext (by ext i; fin_cases i <;> simp [C, y, G])
  · rintro r hr0 hr1 p hp h
    have h' := congrArg Subtype.val h
    rw [hgv p hp] at h'
    have e1 := congrFun h' 1
    simp [G, C, hr0.le, hr1.le] at e1
    linarith [le_max_right p.2 0]

/-- The centre of the vertex model is not planar. -/
theorem not_isPlanarAt_vertexCone (h0 : (0 : Fin 3 → ℝ) ∈ vertexCone) :
    ¬SpineWitness.IsPlanarAt (⟨0, h0⟩ : vertexCone) := by
  classical
  obtain ⟨Λ, -, hinv, -, -⟩ := exists_weights
  -- the weights over the plane of the three triangles opposite to the last ray, and on that ray
  let W : ℝ × ℝ → Fin 4 → ℝ := fun p =>
    ![p.1 + max 0 (max (-p.1) (-p.2)), p.2 + max 0 (max (-p.1) (-p.2)),
      max 0 (max (-p.1) (-p.2)), 0]
  let S : Set (ℝ × ℝ) := Ioo (-(1 / 8)) (1 / 8) ×ˢ Ioo (-(1 / 8)) (1 / 8)
  let G : ℝ × ℝ → Fin 3 → ℝ := fun p => ∑ i, W p i • tetrahedronCorner i
  let C : ℝ → Fin 3 → ℝ := fun r => min (max r 0) 1 • tetrahedronCorner 3
  have hy : ∀ p ∈ S, G p ∈ vertexCone ∧ ∀ i, Λ (G p) (some i) = W p i := by
    rintro ⟨a, b⟩ ⟨⟨a1, a2⟩, b1, b2⟩
    have hm : 0 ≤ max 0 (max (-a) (-b)) := le_max_left _ _
    have hm' : max 0 (max (-a) (-b)) ≤ 1 / 8 :=
      max_le (by norm_num) (max_le (by linarith) (by linarith))
    have ha : -a ≤ max 0 (max (-a) (-b)) := (le_max_left _ _).trans (le_max_right _ _)
    have hb : -b ≤ max 0 (max (-a) (-b)) := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨h1, h2⟩ := hinv (fun o => o.elim (1 - ∑ i, W (a, b) i) (W (a, b))) (fun o => by
      cases o with
      | none => simp [W, Fin.sum_univ_four]; linarith
      | some i => fin_cases i <;> simp [W] <;> linarith)
      (by simp [Fintype.sum_option]) (by
        -- one of the first three weights is zero
        by_cases h : 0 ≤ a ∧ 0 ≤ b
        · refine ⟨0, 1, fun i hi hj => ?_⟩
          fin_cases i <;> simp [W, h.1, h.2] at hi hj ⊢
        · rcases le_total a b with hab | hab
          · have ha0 : a ≤ 0 := by
              by_contra hh
              exact h ⟨by linarith, by linarith⟩
            refine ⟨1, 2, fun i hi hj => ?_⟩
            fin_cases i <;> simp [W, ha0, hab, max_eq_left, max_eq_right] at hi hj ⊢
          · have hb0 : b ≤ 0 := by
              by_contra hh
              exact h ⟨by linarith, by linarith⟩
            refine ⟨0, 2, fun i hi hj => ?_⟩
            fin_cases i <;> simp [W, hb0, hab, max_eq_left, max_eq_right] at hi hj ⊢)
    exact ⟨h1, fun i => congrFun h2 (some i)⟩
  have hray : ∀ r, C r ∈ vertexCone ∧ Λ (C r) (some 3) = min (max r 0) 1 := fun r => by
    set c := min (max r 0) 1
    have hc0 : 0 ≤ c := le_min (le_max_right _ _) zero_le_one
    have hc1 : c ≤ 1 := min_le_right _ _
    obtain ⟨h1, h2⟩ := hinv (fun o => o.elim (1 - c) fun i => if i = 3 then c else 0) (fun o => by
      cases o with
      | none => simpa using hc1
      | some i => simp only [Option.elim]; split_ifs <;> simp [hc0])
      (by simp [Fintype.sum_option]) ⟨3, 3, fun k hk _ => by simp [hk]⟩
    have e : ∑ i : Fin 4, (if i = 3 then c else 0) • tetrahedronCorner i = C r := by
      simp [C, c, ite_smul]
    simp only [Option.elim] at h1 h2
    rw [e] at h1 h2
    exact ⟨h1, by rw [h2]; simp⟩
  let g : ℝ × ℝ → vertexCone := fun p => if hp : p ∈ S then ⟨G p, (hy p hp).1⟩ else ⟨0, h0⟩
  have hgv : ∀ p ∈ S, (g p : Fin 3 → ℝ) = G p := fun p hp => by simp [g, hp]
  have hS0 : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine SpineWitness.not_isPlanarAt g (fun r => ⟨C r, (hray r).1⟩) (S := S)
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hS0) ?_ ?_ ?_ ?_ ?_ one_pos ?_
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ hgv
    simp only [G, W, Fin.sum_univ_four]
    fun_prop
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
    have h' := congrArg Subtype.val h
    rw [hgv _ hp, hgv _ hq] at h'
    have e : ∀ i, W (a, b) i = W (a', b') i := fun i => by
      rw [← (hy _ hp).2 i, ← (hy _ hq).2 i, h']
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp [W] at e0 e1 e2
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
  · exact Subtype.ext (by rw [hgv 0 hS0]; simp [G, W, Fin.sum_univ_four])
  · refine Continuous.continuousAt ?_
    fun_prop
  · exact Subtype.ext (by simp [C])
  · rintro r hr0 hr1 p hp h
    have h' := congrArg Subtype.val h
    rw [hgv p hp] at h'
    have e := (hy p hp).2 3
    rw [h', (hray r).2] at e
    simp [W, hr0.le, hr1.le] at e
    linarith

/-- An edge point of the square is not of the disc kind: by invariance of domain such a point is
inner in the plane. -/
theorem not_kind_disc_of_edge : ¬IsPLPointOfKind disc disc ![1, 0, 0] := by
  rintro ⟨f, ⟨hinj, T, hT, -, S, hS, hST, hS'⟩, hf0, hsub, -⟩
  have hc : Continuous fun p : T.space => f p :=
    continuous_of_forall_faces_exists_affineMap S hS hST (fun x : T.space => f x) hS'
  let U : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1
  let a : ℝ × ℝ → Fin 3 → ℝ := fun p => ![p.1, p.2, 0]
  have ha : ∀ p ∈ U, a p ∈ disc := fun p hp =>
    ⟨by simp [a], by simpa [a] using abs_le.2 ⟨hp.1.1.le, hp.1.2.le⟩,
      by simpa [a] using abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (f (a p) 0, f (a p) 1)
  have hac : ContinuousOn (fun p => f (a p)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.comp (((by fun_prop : Continuous a).comp continuous_subtype_val).subtype_mk
      fun p : U => hT.symm ▸ ha p p.2)
  have hopen : IsOpen (g '' U) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (isOpen_Ioo.prod isOpen_Ioo) ?_ ?_
    · exact ((continuous_apply 0).comp_continuousOn hac).prodMk
        ((continuous_apply 1).comp_continuousOn hac)
    · intro p hp q hq h
      simp only [g, Prod.mk.injEq] at h
      have hpq : f (a p) = f (a q) := by
        ext i
        fin_cases i
        exacts [h.1, h.2, (hsub ⟨_, ha p hp, rfl⟩).1.trans (hsub ⟨_, ha q hq, rfl⟩).1.symm]
      have he := hinj (ha p hp) (ha q hq) hpq
      exact Prod.ext (congrFun he 0) (congrFun he 1)
  have h0U : (0 : ℝ × ℝ) ∈ U := ⟨by simp, by simp⟩
  have hg0 : g 0 = (1, 0) := by
    have : a 0 = 0 := by ext i; fin_cases i <;> simp [a]
    simp [g, this, hf0]
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), ((r, 0) : ℝ × ℝ) ∈ g '' U ∧ 1 < r :=
    Filter.Eventually.and (nhdsWithin_le_nhds ((by fun_prop : Continuous fun r : ℝ =>
      ((r, 0) : ℝ × ℝ)).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds ⟨0, h0U, hg0⟩))) self_mem_nhdsWithin
  obtain ⟨r, ⟨p, hp, hpr⟩, hr⟩ := hev.exists
  have hb := (abs_le.mp (hsub ⟨_, ha p hp, rfl⟩).2.1).2
  have := congrArg Prod.fst hpr
  simp only [g] at this
  linarith

/-- An edge point of the square is of none of the kinds of the models without boundary, nor of
the end of a triple line. -/
theorem not_kind_edge :
    ¬IsPLPointOfKind disc disc ![1, 0, 0] ∧ ¬IsPLPointOfKind disc tripleLine ![1, 0, 0] ∧
      ¬IsPLPointOfKind disc vertexCone ![1, 0, 0] ∧
        ¬IsPLPointOfKind disc tripleLineEnd ![1, 0, 0] := by
  have hx : (![1, 0, 0] : Fin 3 → ℝ) ∈ disc := ⟨by simp, by simp, by simp⟩
  have h3 : (0 : Fin 3 → ℝ) ∈ tripleLine := mem_tripleLine_iff.2 ⟨by simp, by simp⟩
  have h4 : (0 : Fin 3 → ℝ) ∈ vertexCone := by
    simp only [vertexCone, mem_iUnion]
    exact ⟨0, 1, by decide, subset_convexHull ℝ _ (mem_insert _ _)⟩
  refine ⟨not_kind_disc_of_edge,
    not_kind_of_isPlanarAt hx h3 (isPlanarAt_disc _) (not_isPlanarAt_tripleLine h3),
    not_kind_of_isPlanarAt hx h4 (isPlanarAt_disc _) (not_isPlanarAt_vertexCone h4),
    not_kind_of_isPlanarAt hx zero_mem_tripleLineEnd (isPlanarAt_disc _)
      (not_isPlanarAt_tripleLineEnd _)⟩

end SimplePolyhedronSanity
