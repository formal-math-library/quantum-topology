/-
The double of a space along a closed product end, and a torus between two hyperbolic pieces.
-/
import Canon.Lemmas.Manifold3.HorotorusPieces

/-!
# Doubling along a closed end

Let `E : F × [1, ∞) → Y` be a closed end of a space `Y`, as in `ClosedEnd`. Two copies of `Y` are
glued along the open end `E (F × (1, ∞))`, a point `E (a, 1 + exp t)` of the first copy being
identified with the point `E (a, 1 + exp (-t))` of the second. The result is the double of the
part of `Y` off the open end, with the two copies of its frontier joined by a tube `F × ℝ`; the
level `E (F × {2})`, the middle of the tube, has one copy of `Y` minus `E (F × [2, ∞))` on each
side.

For a cusped hyperbolic 3-manifold of finite volume with a boundary plane attached in one cusp,
doubled along another cusp, the middle level is a two-sided incompressible torus between two
hyperbolic pieces, neither of them Seifert fibred.

## Main statements

* `ClosedEnd.reversedCollar`: the collar of the level `E (F × {2})` with the line reversed.
* `ClosedEnd.t2Space_glued_collar`, `ClosedEnd.isTopologicalManifold_glued_collar`: the double
  is Hausdorff, and it is a manifold if the space is.
* `ClosedEnd.compl_image_inl_level`, `ClosedEnd.disjoint_image_inl_image_inr`,
  `ClosedEnd.connectedComponentIn_compl_level_inl`,
  `ClosedEnd.connectedComponentIn_compl_level_inr`: the two sides of the middle level.
* `ClosedEnd.exists_continuous_fold`: the double folds onto `Y` along the middle level.
* `Manifold3.nonempty_homeomorph_inl_level`, `Manifold3.isTwoSided_inl_level`,
  `Manifold3.isLoopContractible_inl_level`: for a closed end `(S¹ × S¹) × [1, ∞)` the middle
  level is a two-sided torus, and the boundary loops of its compressing discs are null-homotopic
  in it if discs with boundary on the level `E (F × {2})` of `Y` can be replaced by discs in
  this level.
* `Manifold3.exists_completeStructure_compl_inl_level`: the sides of the middle level are
  hyperbolic if the complement of `E (F × [2, ∞))` in `Y` is.
* `Manifold3.exists_closedEnd_glued_halfSpace`: a cusp of a cusped hyperbolic manifold with a
  boundary plane in another cusp is such a closed end.
* `Manifold3.exists_torus_double_horotorus`: the torus between two hyperbolic pieces.
-/

open Set Topology Function

namespace ClosedEnd

variable {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F] {E : F × Ici (1 : ℝ) → Y}

/-- The product neighbourhood of the level `E (F × {2})` of a closed end with the line reversed:
the point `(a, t)` goes to `E (a, 1 + exp (-t))`. -/
noncomputable def reversedCollar (E : F × Ici (1 : ℝ) → Y) (p : F × ℝ) : Y :=
  collar E (p.1, -p.2)

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The reversed product neighbourhood is the product neighbourhood at the opposite height. -/
theorem reversedCollar_apply (E : F × Ici (1 : ℝ) → Y) (a : F) (t : ℝ) :
    reversedCollar E (a, t) = collar E (a, -t) := rfl

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The reversed product neighbourhood fills the same open end as the product neighbourhood. -/
theorem range_reversedCollar (E : F × Ici (1 : ℝ) → Y) :
    range (reversedCollar E) = range (collar E) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, -p.2), by rw [reversedCollar_apply, neg_neg]⟩

/-- The reversed product neighbourhood is an open embedding of `F × ℝ`. -/
theorem isOpenEmbedding_reversedCollar (hE : IsEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) : IsOpenEmbedding (reversedCollar E) :=
  (isOpenEmbedding_collar hE hopen).comp
    ((Homeomorph.refl F).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The point `E (a, 1 + exp t)` lies at level at least two exactly when `t` is not negative. -/
theorem collar_mem_image_le_iff (hE : Injective E) {a : F} {t : ℝ} :
    collar E (a, t) ∈ E '' {q | 2 ≤ (q.2 : ℝ)} ↔ 0 ≤ t := by
  constructor
  · rintro ⟨q, hq, h⟩
    have h1 : q = (a, level ⟨1, self_mem_Ici⟩ t) := hE h
    rw [h1] at hq
    have h2 : (2 : ℝ) ≤ 1 + Real.exp t := hq
    exact Real.one_le_exp_iff.1 (by linarith)
  · intro ht
    refine ⟨(a, level ⟨1, self_mem_Ici⟩ t), ?_, rfl⟩
    change (2 : ℝ) ≤ 1 + Real.exp t
    linarith [Real.one_le_exp_iff.2 ht]

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The point `E (a, 1 + exp t)` lies at level two exactly when `t` is zero. -/
theorem collar_mem_image_eq_iff (hE : Injective E) {a : F} {t : ℝ} :
    collar E (a, t) ∈ E '' {q | (q.2 : ℝ) = 2} ↔ t = 0 := by
  constructor
  · rintro ⟨q, hq, h⟩
    have h1 : q = (a, level ⟨1, self_mem_Ici⟩ t) := hE h
    rw [h1] at hq
    have h2 : 1 + Real.exp t = 2 := hq
    exact (Real.exp_eq_one_iff t).1 (by linarith)
  · rintro rfl
    refine ⟨(a, level ⟨1, self_mem_Ici⟩ 0), ?_, rfl⟩
    change 1 + Real.exp 0 = 2
    rw [Real.exp_zero]
    norm_num

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The levels from two on lie in the open end. -/
theorem image_le_subset_range_collar (E : F × Ici (1 : ℝ) → Y) :
    E '' {q | 2 ≤ (q.2 : ℝ)} ⊆ range (collar E) := by
  rw [range_collar]
  exact image_mono fun q hq => lt_of_lt_of_le one_lt_two (show (2 : ℝ) ≤ q.2 from hq)

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The level two lies in the levels from two on. -/
theorem image_eq_subset_image_le (E : F × Ici (1 : ℝ) → Y) :
    E '' {q | (q.2 : ℝ) = 2} ⊆ E '' {q | 2 ≤ (q.2 : ℝ)} :=
  image_mono fun q hq => show (2 : ℝ) ≤ q.2 from le_of_eq (Eq.symm hq)

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The product neighbourhood of an injective end is injective. -/
theorem collar_injective (hE : Injective E) : Injective (collar E) := by
  intro p p' h
  have h1 := Prod.mk.inj (hE h)
  exact Prod.ext h1.1 ((isOpenEmbedding_level _).injective h1.2)

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The reversed product neighbourhood of an injective end is injective. -/
theorem reversedCollar_injective (hE : Injective E) : Injective (reversedCollar E) := by
  intro p p' h
  have h1 := Prod.mk.inj (collar_injective hE h)
  exact Prod.ext h1.1 (neg_injective h1.2)

section Double

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- In the double, a point of the open end of the first copy is the point of the second copy at
the reversed height. -/
theorem inl_collar (E : F × Ici (1 : ℝ) → Y) (a : F) (t : ℝ) :
    GluedSpace.inl (collar E) (reversedCollar E) (collar E (a, t)) =
      GluedSpace.inr (collar E) (reversedCollar E) (collar E (a, -t)) :=
  GluedSpace.inl_seam (a := collar E) (b := reversedCollar E) (a, t)

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- In the double, a point of the first copy equals a point of the second copy exactly when they
are points of the open end at opposite heights. -/
theorem inl_eq_inr_iff (hE : Injective E) {y y' : Y} :
    GluedSpace.inl (collar E) (reversedCollar E) y =
        GluedSpace.inr (collar E) (reversedCollar E) y' ↔
      ∃ (a : F) (t : ℝ), y = collar E (a, t) ∧ y' = collar E (a, -t) := by
  rw [GluedSpace.inl_eq_inr_iff (collar_injective hE) (reversedCollar_injective hE)]
  constructor
  · rintro ⟨⟨a, t⟩, rfl, rfl⟩
    exact ⟨a, t, rfl, rfl⟩
  · rintro ⟨a, t, rfl, rfl⟩
    exact ⟨(a, t), rfl, rfl⟩

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The middle level of the double is the same subset in both copies. -/
theorem image_inl_level_eq (E : F × Ici (1 : ℝ) → Y) :
    GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}) =
      GluedSpace.inr (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}) := by
  rw [← range_collar_zero]
  ext z
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, by rw [inl_collar, neg_zero]⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, by rw [inl_collar, neg_zero]⟩

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The two sides of the middle level of the double are disjoint. -/
theorem disjoint_image_inl_image_inr (hE : Injective E) :
    Disjoint (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ)
      (GluedSpace.inr (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ) := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
  obtain ⟨a, t, rfl, rfl⟩ := (inl_eq_inr_iff hE).1 h.symm
  rw [mem_compl_iff, collar_mem_image_le_iff hE] at hy hy'
  linarith

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The complement of the middle level of the double is the union of its two sides, each a copy
of the complement of the levels from two on. -/
theorem compl_image_inl_level (hE : Injective E) :
    (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}))ᶜ =
      GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ ∪
        GluedSpace.inr (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := by
  ext z
  constructor
  · intro hz
    rcases GluedSpace.exists_inl_or_inr z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · by_cases hy : y ∈ E '' {q | 2 ≤ (q.2 : ℝ)}
      · obtain ⟨⟨a, t⟩, rfl⟩ := image_le_subset_range_collar E hy
        have ht : 0 ≤ t := (collar_mem_image_le_iff hE).1 hy
        have ht0 : t ≠ 0 := fun h0 => hz ⟨_, (collar_mem_image_eq_iff hE).2 h0, rfl⟩
        refine Or.inr ⟨collar E (a, -t), ?_, (inl_collar E a t).symm⟩
        rw [mem_compl_iff, collar_mem_image_le_iff hE]
        intro h
        exact ht0 (le_antisymm (by linarith) ht)
      · exact Or.inl ⟨y, hy, rfl⟩
    · by_cases hy : y ∈ E '' {q | 2 ≤ (q.2 : ℝ)}
      · obtain ⟨⟨a, t⟩, rfl⟩ := image_le_subset_range_collar E hy
        have ht : 0 ≤ t := (collar_mem_image_le_iff hE).1 hy
        have ht0 : t ≠ 0 := by
          intro h0
          apply hz
          rw [image_inl_level_eq]
          exact ⟨_, (collar_mem_image_eq_iff hE).2 h0, rfl⟩
        refine Or.inl ⟨collar E (a, -t), ?_, ?_⟩
        · rw [mem_compl_iff, collar_mem_image_le_iff hE]
          intro h
          exact ht0 (le_antisymm (by linarith) ht)
        · rw [inl_collar, neg_neg]
      · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) ⟨x, hx, h⟩
    · rw [GluedSpace.inl_injective (collar_injective hE) (reversedCollar_injective hE) h] at hx
      exact hy (image_eq_subset_image_le E hx)
    · obtain ⟨a, t, rfl, rfl⟩ := (inl_eq_inr_iff hE).1 h
      have ht : t = 0 := (collar_mem_image_eq_iff hE).1 hx
      rw [mem_compl_iff, collar_mem_image_le_iff hE, ht] at hy
      exact hy (by norm_num)

/-- The double of a Hausdorff space along a closed end is Hausdorff: a point of the first copy
off the open end and a point of the second copy off the open end are separated by the two sides
of the middle level. -/
theorem t2Space_glued_collar [T2Space Y] (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) :
    T2Space (GluedSpace (collar E) (reversedCollar E)) := by
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hb := isOpenEmbedding_reversedCollar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hC : IsClosed (E '' {q | 2 ≤ (q.2 : ℝ)}) :=
    hE.isClosedMap _ (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
  have left : ∀ p p' : Y, GluedSpace.inl (collar E) (reversedCollar E) p ≠
      GluedSpace.inl (collar E) (reversedCollar E) p' →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inl (collar E) (reversedCollar E) p ∈ U ∧
        GluedSpace.inl (collar E) (reversedCollar E) p' ∈ V ∧ Disjoint U V := by
    intro p p' h
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := t2_separation (fun h' => h (congrArg _ h') : p ≠ p')
    exact ⟨_, _, hinl.isOpenMap _ hU, hinl.isOpenMap _ hV, ⟨p, hpU, rfl⟩, ⟨p', hpV, rfl⟩,
      (disjoint_image_iff hinl.injective).2 hUV⟩
  have right : ∀ q q' : Y, GluedSpace.inr (collar E) (reversedCollar E) q ≠
      GluedSpace.inr (collar E) (reversedCollar E) q' →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inr (collar E) (reversedCollar E) q ∈ U ∧
        GluedSpace.inr (collar E) (reversedCollar E) q' ∈ V ∧ Disjoint U V := by
    intro q q' h
    obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation (fun h' => h (congrArg _ h') : q ≠ q')
    exact ⟨_, _, hinr.isOpenMap _ hU, hinr.isOpenMap _ hV, ⟨q, hqU, rfl⟩, ⟨q', hqV, rfl⟩,
      (disjoint_image_iff hinr.injective).2 hUV⟩
  have mixed : ∀ p q : Y, GluedSpace.inl (collar E) (reversedCollar E) p ≠
      GluedSpace.inr (collar E) (reversedCollar E) q →
      ∃ U V, IsOpen U ∧ IsOpen V ∧ GluedSpace.inl (collar E) (reversedCollar E) p ∈ U ∧
        GluedSpace.inr (collar E) (reversedCollar E) q ∈ V ∧ Disjoint U V := by
    intro p q hpq
    by_cases hq : q ∈ range (reversedCollar E)
    · obtain ⟨y, rfl⟩ := hq
      rw [← GluedSpace.inl_seam y] at hpq ⊢
      exact left p (collar E y) hpq
    by_cases hp : p ∈ range (collar E)
    · obtain ⟨y, rfl⟩ := hp
      rw [GluedSpace.inl_seam y] at hpq ⊢
      exact right (reversedCollar E y) q hpq
    rw [range_reversedCollar] at hq
    exact ⟨_, _, hinl.isOpenMap _ hC.isOpen_compl, hinr.isOpenMap _ hC.isOpen_compl,
      ⟨p, fun h => hp (image_le_subset_range_collar E h), rfl⟩,
      ⟨q, fun h => hq (image_le_subset_range_collar E h), rfl⟩,
      disjoint_image_inl_image_inr hE.injective⟩
  refine ⟨fun x y hxy => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases GluedSpace.exists_inl_or_inr y with ⟨p', rfl⟩ | ⟨q', rfl⟩
  · exact left p p' hxy
  · exact mixed p q' hxy
  · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := mixed p' q hxy.symm
    exact ⟨V, U, hV, hU, hqV, hpU, hUV.symm⟩
  · exact right q q' hxy

/-- The double of a manifold along a closed end is a manifold of the same dimension: it is
Hausdorff, and the two copies are open in it. -/
theorem isTopologicalManifold_glued_collar {n : ℕ} [NeZero n] (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) (hY : TopManifold.IsTopologicalManifold n Y) :
    TopManifold.IsTopologicalManifold n (GluedSpace (collar E) (reversedCollar E)) :=
  have := hY.t2Space
  have := t2Space_glued_collar hE hopen
  GluedSpace.isTopologicalManifold_of_isOpenEmbedding (isOpenEmbedding_collar hE.isEmbedding hopen)
    (isOpenEmbedding_reversedCollar hE.isEmbedding hopen) hY hY

/-- The double folds onto the space along its middle level: there is a continuous map from the
double to `Y` that is the identity on the middle level. On both copies it is the map of `Y` that
reflects the levels above two to the levels below two. -/
theorem exists_continuous_fold [Nonempty F] (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) :
    ∃ φ : GluedSpace (collar E) (reversedCollar E) → Y, Continuous φ ∧
      ∀ y ∈ E '' {q | (q.2 : ℝ) = 2}, φ (GluedSpace.inl (collar E) (reversedCollar E) y) = y := by
  classical
  have hc := isOpenEmbedding_collar hE.isEmbedding hopen
  have hCo : IsOpen (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ :=
    (hE.isClosedMap _ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).isOpen_compl
  set ψ := hc.toOpenPartialHomeomorph (collar E) with hψ
  have hψinv : ∀ p, ψ.symm (collar E p) = p := fun p => hc.toOpenPartialHomeomorph_left_inv
  have hψc : ContinuousOn ψ.symm (range (collar E)) := by
    have h := ψ.continuousOn_symm
    rwa [hψ, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  set ρ : Y → Y := fun y =>
    if y ∈ range (collar E) then collar E ((ψ.symm y).1, -|(ψ.symm y).2|) else y with hρ
  have hρc : ∀ a t, ρ (collar E (a, t)) = collar E (a, -|t|) := by
    intro a t
    rw [hρ]
    simp only [mem_range_self, if_true, hψinv]
  have hρid : ∀ y ∉ E '' {q | 2 ≤ (q.2 : ℝ)}, ρ y = y := by
    intro y hy
    by_cases hyr : y ∈ range (collar E)
    · obtain ⟨⟨a, t⟩, rfl⟩ := hyr
      have ht : t < 0 := not_le.1 fun h => hy ((collar_mem_image_le_iff hE.injective).2 h)
      rw [hρc, abs_of_neg ht, neg_neg]
    · rw [hρ]
      simp only [hyr, if_false]
  have hρcont : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ E '' {q | 2 ≤ (q.2 : ℝ)}
    · have hyr : y ∈ range (collar E) := image_le_subset_range_collar E hy
      have h1 : ContinuousOn (fun y => ((ψ.symm y).1, -|(ψ.symm y).2|)) (range (collar E)) :=
        (continuous_fst.comp_continuousOn hψc).prodMk
          (continuous_abs.comp_continuousOn (continuous_snd.comp_continuousOn hψc)).neg
      have h2 : ContinuousOn ρ (range (collar E)) :=
        (hc.continuous.comp_continuousOn h1).congr fun y hy => by
          rw [hρ]
          simp only [hy, if_true, comp_apply]
      exact h2.continuousAt (hc.isOpen_range.mem_nhds hyr)
    · exact continuousAt_id.congr
        (Filter.eventuallyEq_of_mem (hCo.mem_nhds hy) fun y' hy' => (hρid y' hy').symm)
  have hseam : ∀ p, ρ (collar E p) = ρ (reversedCollar E p) := by
    rintro ⟨a, t⟩
    rw [reversedCollar_apply, hρc, hρc, abs_neg]
  refine ⟨GluedSpace.desc ρ ρ hseam, GluedSpace.continuous_desc hseam hρcont hρcont,
    fun y hy => ?_⟩
  rw [← range_collar_zero] at hy
  obtain ⟨a, rfl⟩ := hy
  rw [GluedSpace.desc_inl, hρc, abs_zero, neg_zero]

omit [TopologicalSpace Y] [TopologicalSpace F] in
/-- The complement of the level two of an end is the union of the complement of the levels from
two on and of the levels above two. -/
theorem compl_image_level (hE : Injective E) :
    (E '' {q | (q.2 : ℝ) = 2})ᶜ = (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ ∪ E '' {q | 2 < (q.2 : ℝ)} := by
  ext y
  constructor
  · intro hy
    by_cases hyC : y ∈ E '' {q | 2 ≤ (q.2 : ℝ)}
    · obtain ⟨q, hq, rfl⟩ := hyC
      rcases lt_or_eq_of_le (show (2 : ℝ) ≤ q.2 from hq) with h | h
      · exact Or.inr ⟨q, h, rfl⟩
      · exact absurd ⟨q, h.symm, rfl⟩ hy
    · exact Or.inl hyC
  · rintro (hy | ⟨q, hq, rfl⟩)
    · exact fun h => hy (image_eq_subset_image_le E h)
    · rintro ⟨q', hq', h⟩
      rw [hE h] at hq'
      exact lt_irrefl (2 : ℝ) (lt_of_lt_of_eq (show (2 : ℝ) < q.2 from hq) hq')

/-- The piece of the double on the side of the first copy: the component of a point of the first
copy below the middle level, in the complement of the middle level, is the copy of the complement
of the levels from two on. -/
theorem connectedComponentIn_compl_level_inl (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))
    (hconn : IsPreconnected (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ) {y : Y}
    (hy : y ∉ E '' {q | 2 ≤ (q.2 : ℝ)}) :
    connectedComponentIn
        (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}))ᶜ
        (GluedSpace.inl (collar E) (reversedCollar E) y) =
      GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := by
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hb := isOpenEmbedding_reversedCollar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hCo : IsOpen (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ :=
    (hE.isClosedMap _ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).isOpen_compl
  rw [compl_image_inl_level hE.injective]
  exact connectedComponentIn_eq_of_mem (hinl.isOpenMap _ hCo) (hinr.isOpenMap _ hCo)
    (disjoint_image_inl_image_inr hE.injective) (hconn.image _ hinl.continuous.continuousOn)
    ⟨y, hy, rfl⟩

/-- The piece of the double on the side of the second copy. -/
theorem connectedComponentIn_compl_level_inr (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))
    (hconn : IsPreconnected (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ) {y : Y}
    (hy : y ∉ E '' {q | 2 ≤ (q.2 : ℝ)}) :
    connectedComponentIn
        (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}))ᶜ
        (GluedSpace.inr (collar E) (reversedCollar E) y) =
      GluedSpace.inr (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := by
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hb := isOpenEmbedding_reversedCollar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hCo : IsOpen (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ :=
    (hE.isClosedMap _ (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd))).isOpen_compl
  rw [compl_image_inl_level hE.injective, union_comm]
  exact connectedComponentIn_eq_of_mem (hinr.isOpenMap _ hCo) (hinl.isOpenMap _ hCo)
    (disjoint_image_inl_image_inr hE.injective).symm
    (hconn.image _ hinr.continuous.continuousOn) ⟨y, hy, rfl⟩

end Double

end ClosedEnd

namespace Manifold3

open Hyperbolic Hyperbolic.UpperHalfSpace ClosedEnd Metric Matrix

section Double

variable {Y : Type*} [TopologicalSpace Y] {E : (Circle × Circle) × Ici (1 : ℝ) → Y}

/-- The middle level of the double of a space along a closed end `(S¹ × S¹) × [1, ∞)` is a
torus. -/
theorem nonempty_homeomorph_inl_level (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) :
    Nonempty (↥(GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2})) ≃ₜ
      Circle × Circle) := by
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha
    (isOpenEmbedding_reversedCollar hE.isEmbedding hopen)
  rw [← range_collar_zero, ← range_comp]
  exact ⟨((hinl.isEmbedding.comp
    (ha.isEmbedding.comp (isEmbedding_prodMkLeft 0))).toHomeomorph).symm⟩

/-- The middle level of the double of a space along a closed end is two-sided. -/
theorem isTwoSided_inl_level (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)})) :
    IsTwoSided (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2})) := by
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha
    (isOpenEmbedding_reversedCollar hE.isEmbedding hopen)
  rw [← range_collar_zero, ← range_comp]
  exact isTwoSided_range_of_isOpenEmbedding_real (hinl.comp ha)

/-- The middle level of the double satisfies the loop condition of incompressibility in its
homotopy form, if every disc in `Y` with boundary on the level `E (F × {2})` can be replaced by a
disc in this level with the same boundary: a compressing disc in the double is folded into
`Y`. -/
theorem isLoopContractible_inl_level (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))
    (H : ∀ d : closedBall (0 : ℂ) 1 → Y, Continuous d →
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ E '' {q | (q.2 : ℝ) = 2}) →
      ∃ e : closedBall (0 : ℂ) 1 → Y, Continuous e ∧ range e ⊆ E '' {q | (q.2 : ℝ) = 2} ∧
        ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = d z) :
    IsLoopContractible
      (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2})) := by
  obtain ⟨φ, hφc, hφid⟩ := exists_continuous_fold hE hopen
  intro d hd hdS
  have hbdry : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∃ y ∈ E '' {q | (q.2 : ℝ) = 2}, GluedSpace.inl (collar E) (reversedCollar E) y = d z := by
    intro z hz
    have hz' : z ∈ d ⁻¹' (GluedSpace.inl (collar E) (reversedCollar E) ''
        (E '' {q | (q.2 : ℝ) = 2})) := by
      rw [hdS]
      exact hz
    exact hz'
  obtain ⟨e, hec, her, hed⟩ := H (fun z => φ (d z)) (hφc.comp hd.continuous) fun z hz => by
    obtain ⟨y, hy, hyd⟩ := hbdry z hz
    rw [← hyd, hφid y hy]
    exact hy
  refine ⟨fun z => GluedSpace.inl (collar E) (reversedCollar E) (e z),
    GluedSpace.continuous_inl.comp hec, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨e z, her ⟨z, rfl⟩, rfl⟩
  · obtain ⟨y, hy, hyd⟩ := hbdry z hz
    change GluedSpace.inl (collar E) (reversedCollar E) (e z) = d z
    rw [hed z hz, ← hyd, hφid y hy]

/-- The pieces of the double of a space along a closed end, cut along its middle level, are
hyperbolic if the complement of the levels from two on is: if this complement is connected and
its part off the boundary carries a complete hyperbolic structure of finite volume, then so does
the part off the boundary of every component of the complement of the middle level. -/
theorem exists_completeStructure_compl_inl_level (hE : IsClosedEmbedding E)
    (hopen : IsOpen (E '' {q | 1 < (q.2 : ℝ)}))
    (hconn : IsPreconnected (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ)
    (S : CompleteStructure ↥((E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ \ TopManifold.boundary 3 Y))
    (hS : S.volume < ⊤) {z : GluedSpace (collar E) (reversedCollar E)}
    (hz : z ∉ GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2})) :
    ∃ S' : CompleteStructure ↥(connectedComponentIn
        (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}))ᶜ z \
          TopManifold.boundary 3 (GluedSpace (collar E) (reversedCollar E))),
      S'.volume < ⊤ := by
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hb := isOpenEmbedding_reversedCollar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hsetl : GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ \
      TopManifold.boundary 3 (GluedSpace (collar E) (reversedCollar E)) =
      GluedSpace.inl (collar E) (reversedCollar E) ''
        ((E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ \ TopManifold.boundary 3 Y) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hb⟩
      exact ⟨y, ⟨hy, fun h => hb ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hinl y).2 h)⟩,
        rfl⟩
    · rintro ⟨y, ⟨hy, hb⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩,
        fun h => hb ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hinl y).1 h)⟩
  have hsetr : GluedSpace.inr (collar E) (reversedCollar E) '' (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ \
      TopManifold.boundary 3 (GluedSpace (collar E) (reversedCollar E)) =
      GluedSpace.inr (collar E) (reversedCollar E) ''
        ((E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ \ TopManifold.boundary 3 Y) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hb⟩
      exact ⟨y, ⟨hy, fun h => hb ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hinr y).2 h)⟩,
        rfl⟩
    · rintro ⟨y, ⟨hy, hb⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩,
        fun h => hb ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hinr y).1 h)⟩
  have hz' : z ∈ (GluedSpace.inl (collar E) (reversedCollar E) ''
      (E '' {q | (q.2 : ℝ) = 2}))ᶜ := hz
  rw [compl_image_inl_level hE.injective] at hz'
  rcases hz' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [connectedComponentIn_compl_level_inl hE hopen hconn hy, hsetl]
    exact ⟨S.transport (hinl.isEmbedding.homeomorphImage _).symm,
      by rw [S.transport_volume]; exact hS⟩
  · rw [connectedComponentIn_compl_level_inr hE hopen hconn hy, hsetr]
    exact ⟨S.transport (hinr.isEmbedding.homeomorphImage _).symm,
      by rw [S.transport_volume]; exact hS⟩

end Double

section Horotorus

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X] (S : CompleteStructure X)
  {G : Circle × Circle × Ici (1 : ℝ) → X} {g : SpecialLinearGroup (Fin 2) ℂ}

/-- A cusp of a cusped hyperbolic manifold with a boundary plane attached in another cusp is a
closed end of the space with the plane. The complement of its levels from two on is connected, has
no Seifert fibration, and off the boundary plane it carries a complete hyperbolic structure with
the volume of the manifold; a disc with boundary on the level two, the horotorus of height two,
can be replaced by a disc in this level with the same boundary. -/
theorem exists_closedEnd_glued_halfSpace (hG : IsClosedEmbedding G) (hg : S.IsCuspHoroball g)
    (hdisj : Disjoint (range G) (S.proj '' closedHoroball g)) :
    ∃ E : (Circle × Circle) × Ici (1 : ℝ) → GluedSpace (cuspChart G) toHalfSpace,
      IsClosedEmbedding E ∧ IsOpen (E '' {q | 1 < (q.2 : ℝ)}) ∧
      IsConnected (E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ ∧
      (∀ d : closedBall (0 : ℂ) 1 → GluedSpace (cuspChart G) toHalfSpace, Continuous d →
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ E '' {q | (q.2 : ℝ) = 2}) →
        ∃ e : closedBall (0 : ℂ) 1 → GluedSpace (cuspChart G) toHalfSpace, Continuous e ∧
          range e ⊆ E '' {q | (q.2 : ℝ) = 2} ∧
          ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → e z = d z) ∧
      IsEmpty (SeifertFibration ↥(E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ) ∧
      ∃ S' : CompleteStructure ↥((E '' {q | 2 ≤ (q.2 : ℝ)})ᶜ \
          TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace)),
        S'.volume = S.volume := by
  have ha := isOpenEmbedding_cuspChart S hG
  have hb := isOpenEmbedding_toHalfSpace
  have hX := S.boundary_eq_empty
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  have hXc : ConnectedSpace X := S.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have hYc : ConnectedSpace (GluedSpace (cuspChart G) toHalfSpace) :=
    GluedSpace.connectedSpace_of_nonempty
  obtain ⟨E, hE, hopen, hrange, hT, -, -⟩ := exists_isClosedEmbedding_horotorus S hg
  set ι := GluedSpace.inl (cuspChart G) toHalfSpace with hι
  have hbd : (TopManifold.boundary 3 (GluedSpace (cuspChart G) toHalfSpace))ᶜ = range ι :=
    compl_boundary_glued_halfSpace ha hX
  have hEa : ∀ x ∈ range E, x ∉ range (cuspChart G) := by
    rintro x hx ⟨p, rfl⟩
    rw [hrange] at hx
    exact disjoint_left.1 hdisj ⟨_, rfl⟩ hx
  have himg : ∀ s : Set ((Circle × Circle) × Ici (1 : ℝ)),
      (fun q => ι (E q)) '' s = ι '' (E '' s) := fun s => (image_image ι E s).symm
  have hcl : IsClosed (range fun q => ι (E q)) := by
    have h1 : (range fun q => ι (E q)) = ι '' range E := by
      rw [← image_univ, himg, image_univ]
    have h2 : (ι '' range E)ᶜ =
        ι '' (range E)ᶜ ∪ range (GluedSpace.inr (cuspChart G) toHalfSpace) := by
      ext y
      constructor
      · intro hy
        rcases GluedSpace.exists_inl_or_inr y with ⟨x, rfl⟩ | ⟨z, rfl⟩
        · exact Or.inl ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
        · exact Or.inr ⟨z, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨z, rfl⟩)
        · rintro ⟨x', hx', h⟩
          exact hx (hinl.injective h ▸ hx')
        · rintro ⟨x, hx, h⟩
          obtain ⟨p, hp, -⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
          exact hEa x hx ⟨p, hp.symm⟩
    rw [h1, ← isOpen_compl_iff, h2]
    exact (hinl.isOpenMap _ hE.isClosed_range.isOpen_compl).union hinr.isOpen_range
  have hE' : IsClosedEmbedding fun q => ι (E q) :=
    ⟨hinl.isEmbedding.comp hE.isEmbedding, hcl⟩
  have hopen' : IsOpen ((fun q => ι (E q)) '' {q | 1 < (q.2 : ℝ)}) := by
    rw [himg]
    exact hinl.isOpenMap _ hopen
  obtain ⟨Φ, -⟩ := ClosedEnd.exists_homeomorph_compl hE' hopen'
  have hconn : IsConnected ((fun q => ι (E q)) '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := by
    have : ConnectedSpace ↥((fun q => ι (E q)) '' {q | 2 ≤ (q.2 : ℝ)})ᶜ :=
      Φ.surjective.connectedSpace Φ.continuous
    exact isConnected_iff_connectedSpace.2 this
  have hT' : (fun q => ι (E q)) '' {q | (q.2 : ℝ) = 2} =
      ι '' (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})) := by
    rw [himg, hT]
  obtain ⟨x₀, hx₀⟩ := boundary_glued_halfSpace_nonempty S hG
  have hx₀ι : ∀ x, ι x ≠ x₀ := by
    rintro x rfl
    have h1 : ι x ∈ range ι := ⟨_, rfl⟩
    rw [← hbd] at h1
    exact h1 hx₀
  have hsnd : Continuous fun q : (Circle × Circle) × Ici (1 : ℝ) => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hCo : IsOpen ((fun q => ι (E q)) '' {q | 2 ≤ (q.2 : ℝ)})ᶜ :=
    (hE'.isClosedMap _ (isClosed_le continuous_const hsnd)).isOpen_compl
  have hPo : IsOpen ((fun q => ι (E q)) '' {q | 2 < (q.2 : ℝ)}) :=
    ClosedEnd.isOpen_image hE'.isEmbedding hopen' (isOpen_lt continuous_const hsnd)
      fun q hq => show (1 : ℝ) < q.2 from lt_trans one_lt_two hq
  have hcomp : connectedComponentIn
      (ι '' (S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2})))ᶜ x₀ =
      ((fun q => ι (E q)) '' {q | 2 ≤ (q.2 : ℝ)})ᶜ := by
    rw [← hT', ClosedEnd.compl_image_level hE'.injective]
    exact ClosedEnd.connectedComponentIn_eq_of_mem hCo hPo
      (disjoint_compl_left.mono_right
        (image_mono fun q hq => show (2 : ℝ) ≤ q.2 from le_of_lt hq))
      hconn.isPreconnected fun ⟨q, _, h⟩ => hx₀ι _ h
  have hSF := isEmpty_seifertFibration_connectedComponentIn_compl_horotorus S hG hg hdisj hx₀
  refine ⟨fun q => ι (E q), hE', hopen', hconn, ?_, ?_, ?_⟩
  · intro d hd hdT
    rw [hT'] at hdT ⊢
    exact exists_continuous_range_subset_horotorus_glued S hG hg hdisj hd hdT
  · rw [hcomp] at hSF
    exact hSF
  · rcases nonempty_seifertFibration_or_exists_completeStructure_horotorus S hG hg hdisj
      (fun ⟨x, _, h⟩ => hx₀ι x h : x₀ ∉ ι '' (S.proj ''
        ((fun p : UpperHalfSpace => g • p) '' {p | p.t = 2}))) with ⟨⟨F⟩⟩ | h2
    · exact (hSF.false F).elim
    · rw [hcomp] at h2
      exact h2

/-- **A torus between two hyperbolic pieces.** A complete hyperbolic 3-manifold of finite volume
with two disjoint cusps gives a connected Hausdorff space and a two-sided incompressible torus in
it whose complement has exactly two components; neither of them has a Seifert fibration, and the
part of each off the boundary carries a complete hyperbolic structure of finite volume. The space
is the double, along the second cusp, of the manifold with a boundary plane attached in the first
cusp; the torus is the horotorus of height two of the second cusp. -/
theorem exists_torus_double_horotorus (hG : IsClosedEmbedding G)
    (hg : S.IsCuspHoroball g) (hdisj : Disjoint (range G) (S.proj '' closedHoroball g))
    (hvol : S.volume < ⊤) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (T : Set M), T2Space M ∧ ConnectedSpace M ∧
      Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T ∧
      (∀ x ∉ T, IsEmpty (SeifertFibration ↥(connectedComponentIn Tᶜ x))) ∧
      (∀ x ∉ T, ∃ S' : CompleteStructure
          ↥(connectedComponentIn Tᶜ x \ TopManifold.boundary 3 M), S'.volume < ⊤) ∧
      ∃ x y, x ∉ T ∧ y ∉ T ∧
        Disjoint (connectedComponentIn Tᶜ x) (connectedComponentIn Tᶜ y) ∧
        Tᶜ = connectedComponentIn Tᶜ x ∪ connectedComponentIn Tᶜ y := by
  obtain ⟨E, hE, hopen, hconn, H, hSF, S', hS'⟩ :=
    exists_closedEnd_glued_halfSpace S hG hg hdisj
  have hT2 : T2Space (GluedSpace (cuspChart G) toHalfSpace) :=
    t2Space_glued_halfSpace (isOpenEmbedding_cuspChart S hG)
      (exists_nhds_forall_cuspChart_notMem hG)
  have hXc : ConnectedSpace X := S.connectedSpace
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have hYc : ConnectedSpace (GluedSpace (cuspChart G) toHalfSpace) :=
    GluedSpace.connectedSpace_of_nonempty
  have ha := isOpenEmbedding_collar hE.isEmbedding hopen
  have hb := isOpenEmbedding_reversedCollar hE.isEmbedding hopen
  have hinl := GluedSpace.isOpenEmbedding_inl_of_isOpenEmbedding ha hb
  have hinr := GluedSpace.isOpenEmbedding_inr_of_isOpenEmbedding ha hb
  obtain ⟨y₀, hy₀⟩ := hconn.nonempty
  have hl := connectedComponentIn_compl_level_inl hE hopen hconn.isPreconnected hy₀
  have hr := connectedComponentIn_compl_level_inr hE hopen hconn.isPreconnected hy₀
  have hcompl := compl_image_inl_level hE.injective
  refine ⟨GluedSpace (collar E) (reversedCollar E), inferInstance,
    GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}),
    t2Space_glued_collar hE hopen, GluedSpace.connectedSpace_of_nonempty,
    nonempty_homeomorph_inl_level hE hopen, isTwoSided_inl_level hE hopen,
    (isLoopContractible_inl_level hE hopen H).isIncompressible_of_torus
      (isTopologicalManifold_glued_collar hE hopen (isTopologicalManifold_glued_cuspChart S hG))
      (nonempty_homeomorph_inl_level hE hopen), ?_,
    fun z hz => exists_completeStructure_compl_inl_level hE hopen hconn.isPreconnected S'
      (by rw [hS']; exact hvol) hz,
    GluedSpace.inl (collar E) (reversedCollar E) y₀,
    GluedSpace.inr (collar E) (reversedCollar E) y₀, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ (GluedSpace.inl (collar E) (reversedCollar E) ''
        (E '' {q | (q.2 : ℝ) = 2}))ᶜ := hz
    rw [hcompl] at hz'
    rcases hz' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [connectedComponentIn_compl_level_inl hE hopen hconn.isPreconnected hy]
      exact ⟨fun F => hSF.false (F.map (hinl.isEmbedding.homeomorphImage _).symm)⟩
    · rw [connectedComponentIn_compl_level_inr hE hopen hconn.isPreconnected hy]
      exact ⟨fun F => hSF.false (F.map (hinr.isEmbedding.homeomorphImage _).symm)⟩
  · have h : GluedSpace.inl (collar E) (reversedCollar E) y₀ ∈
        (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}))ᶜ := by
      rw [hcompl]
      exact Or.inl ⟨y₀, hy₀, rfl⟩
    exact h
  · have h : GluedSpace.inr (collar E) (reversedCollar E) y₀ ∈
        (GluedSpace.inl (collar E) (reversedCollar E) '' (E '' {q | (q.2 : ℝ) = 2}))ᶜ := by
      rw [hcompl]
      exact Or.inr ⟨y₀, hy₀, rfl⟩
    exact h
  · rw [hl, hr]
    exact disjoint_image_inl_image_inr hE.injective
  · rw [hl, hr]
    exact hcompl

end Horotorus

end Manifold3
