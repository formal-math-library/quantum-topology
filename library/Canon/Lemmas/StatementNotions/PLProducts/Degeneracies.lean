import Canon.Lemmas.StatementNotions.PLPolytope.Ball
import Canon.Lemmas.StatementNotions.PLPolytope.Pieces
import Canon.Lemmas.StatementNotions.PLTopology.SimplexCharts

/-!
# Regions below functions and degeneracy maps

Let `φ` be a piecewise-linear function on a compact piecewise-linear manifold that is positive, or
zero exactly on the boundary.  Then the projection of the region between `0` and `φ` is, near each
of its fibres, a degeneracy map of simplices.

## Main definitions

* `FurtherNotions.PinchedProducts.regionBelow φ`: the region between `0` and a function on a manifold.

## Main results

* `FurtherNotions.PinchedProducts.exists_degeneracy`: the projection near a fibre.
-/

open Set Topology PLBlob PLTopology Function FurtherNotions.SimplexCharts
open scoped Manifold

noncomputable section

namespace FurtherNotions.PinchedProducts

variable {k : ℕ}

/-! ### Stretching intervals -/

/-- A map that takes the interval `[0, c]` to `[0, d]`, for `d` between `ε * c` and `M * c`. -/
def stretch (ε M c d t : ℝ) : ℝ := max (ε * t) (M * (t - c) + d)

section Stretch

variable {ε M c d : ℝ}

theorem strictMono_stretch (hε : 0 < ε) (hM : 0 < M) : StrictMono (stretch ε M c d) :=
  fun _ _ hst ↦ max_lt_max (mul_lt_mul_of_pos_left hst hε)
    (add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hst c) hM) d)

theorem stretch_zero (h : d ≤ M * c) : stretch ε M c d 0 = 0 := by
  rw [stretch, mul_zero, zero_sub, mul_neg]
  exact max_eq_left (by linarith)

theorem stretch_self (h : ε * c ≤ d) : stretch ε M c d c = d := by
  rw [stretch, sub_self, mul_zero, zero_add]
  exact max_eq_right h

theorem isPLOn_stretch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}
    {u v t : V → ℝ} (hu : IsPLOn u s) (hv : IsPLOn v s) (ht : IsPLOn t s) :
    IsPLOn (fun x ↦ stretch ε M (u x) (v x) (t x)) s := by
  have h (a : ℝ) {f : V → ℝ} (hf : IsPLOn f s) : IsPLOn (fun x ↦ a * f x) s :=
    (isPLOn_affine (a • AffineMap.id ℝ ℝ) univ).comp hf (mapsTo_univ _ _)
  exact (h ε ht).max ((h M (ht.sub hu)).add hv)

end Stretch

/-- On a part of the simplex where it vanishes with the first coordinate, a piecewise-linear
function and this coordinate bound each other up to factors. -/
theorem exists_bounds {F : (Fin (k + 1) → ℝ) → ℝ} (hF : IsPLOn F (stdSimplex ℝ (Fin (k + 1))))
    {δ : ℝ} (h : ∀ c ∈ stdSimplex ℝ (Fin (k + 1)), δ ≤ c 0 → 0 ≤ F c ∧ (F c = 0 ↔ c 0 = 0)) :
    ∃ ε M, 0 < ε ∧ 0 < M ∧ ∀ c ∈ stdSimplex ℝ (Fin (k + 1)), δ ≤ c 0 → ε * c 0 ≤ F c ∧
      F c ≤ M * c 0 := by
  classical
  let l : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := .proj 0 - .const ℝ _ δ
  have hΔ : IsPolytope (stdSimplex ℝ (Fin (k + 1)) ∩ {c | 0 ≤ l c}) := by
    refine IsPolytope.inter ⟨Finset.univ.image fun m ↦ Pi.single m 1, ?_⟩ (isPolyhedron_halfSpace l)
    rw [Finset.coe_image, Finset.coe_univ, image_univ, convexHull_rangle_single_eq_stdSimplex]
  have hP {c} (hc : c ∈ stdSimplex ℝ (Fin (k + 1)) ∩ {c | 0 ≤ l c}) := h c hc.1 (sub_nonneg.1 hc.2)
  have h1 : IsPLOn (fun c : Fin (k + 1) → ℝ ↦ c 0) (stdSimplex ℝ (Fin (k + 1)) ∩ {c | 0 ≤ l c}) :=
    isPLOn_apply 0 _
  obtain ⟨M, hM⟩ := hΔ.exists_forall_le_mul h1 (hF.mono inter_subset_left) (fun c hc ↦ hc.1.1 0)
    fun c hc h ↦ ((hP hc).2.2 h).le
  obtain ⟨C, hC⟩ := hΔ.exists_forall_le_mul (hF.mono inter_subset_left) h1 (fun c hc ↦ (hP hc).1)
    fun c hc h ↦ ((hP hc).2.1 h).le
  refine ⟨(max C 1)⁻¹, max M 1, by positivity, by positivity, fun c hc hδ ↦ ?_⟩
  have hc' : c ∈ stdSimplex ℝ (Fin (k + 1)) ∩ {c | 0 ≤ l c} := ⟨hc, sub_nonneg.2 hδ⟩
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact (hC c hc').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hP hc').1)
  · exact (hM c hc').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hc.1 0))

/-! ### The degeneracy map -/

/-- The degeneracy map that doubles the first vertex. -/
theorem map_predAbove_zero (x : stdSimplex ℝ (Fin (k + 2))) :
    (stdSimplex.map (Fin.predAbove (0 : Fin (k + 1))) x).1 =
      Fin.cons (x.1 0 + x.1 1) fun j ↦ x.1 j.succ.succ := by
  have h (m : Fin (k + 1)) : (stdSimplex.map (Fin.predAbove (0 : Fin (k + 1))) x).1 m =
      (if m = 0 then x.1 0 else 0) + x.1 m.succ := by
    refine (FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans ?_
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp [eq_comm]
    rfl
  exact funext <| Fin.cases (by simp [h]) fun j ↦ by simp [h]

/-- The region between `0` and a function on a manifold. -/
def regionBelow {Y : Manifold k} (φ : Y → ℝ) : Set ((Fin Y.ambientDim → ℝ) × ℝ) :=
  {p | ∃ h : p.1 ∈ Y.carrier, p.2 ∈ Icc 0 (φ ⟨p.1, h⟩)}

/-- Over a part of a simplex in which the function vanishes with the first coordinate, the
projection of the region is the degeneracy map that doubles the first vertex. -/
theorem exists_bijOn {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y} {φ : Y → ℝ}
    (hφ : PL.IsPLMap 𝓘(ℝ, ℝ) φ) (h0 : ∀ y, 0 ≤ φ y) (e : PLHomeo E.carrier (regionBelow φ))
    (he : ∀ x, (e x).1.1 = π x) {i : stdSimplex ℝ (Fin (k + 1)) → Y} (hi : IsPL i) {δ : ℝ}
    (hδ : ∀ c, δ ≤ c.1 0 → (φ (i c) = 0 ↔ c.1 0 = 0)) :
    ∃ j : stdSimplex ℝ (Fin (k + 2)) → E, IsPL j ∧ ∀ c : stdSimplex ℝ (Fin (k + 1)), δ ≤ c.1 0 →
      BijOn j (stdSimplex.map (Fin.predAbove (0 : Fin (k + 1))) ⁻¹' {c}) (π ⁻¹' {i c}) := by
  obtain ⟨f, hf⟩ := exists_extension fun y : Y ↦ (⟨φ y, trivial⟩ : (univ : Set ℝ))
  obtain ⟨I, hI⟩ := exists_extension i
  have hfY := isPLOn_of_isCompact Y.isCompact ((isPL_iff_isPLOn hf).1 hφ)
  have hIΔ := isPLOn_of_isCompact (isCompact_stdSimplex ℝ _) ((isPL_iff_isPLOn hI).1 hi)
  have hIY : MapsTo I (stdSimplex ℝ (Fin (k + 1))) Y.carrier :=
    fun c hc ↦ hI ⟨c, hc⟩ ▸ (i ⟨c, hc⟩).2
  have hF := hfY.comp hIΔ hIY
  have hFφ (c : stdSimplex ℝ (Fin (k + 1))) : (f ∘ I) c.1 = φ (i c) :=
    (congrArg f (hI c)).trans (hf (i c))
  obtain ⟨ε, M, hε, hM, hb⟩ := exists_bounds hF (δ := δ) fun c hc hc' ↦
    hFφ ⟨c, hc⟩ ▸ ⟨h0 _, hδ ⟨c, hc⟩ hc'⟩
  let D : (Fin (k + 2) → ℝ) →ₗ[ℝ] Fin (k + 1) → ℝ := FunOnFinite.linearMap ℝ ℝ (Fin.predAbove 0)
  have hD : IsPLOn D (stdSimplex ℝ (Fin (k + 2))) := isPLOn_affine D.toAffineMap _
  have hDΔ : MapsTo D (stdSimplex ℝ (Fin (k + 2))) (stdSimplex ℝ (Fin (k + 1))) :=
    fun x hx ↦ (stdSimplex.map (Fin.predAbove 0) ⟨x, hx⟩).2
  let J (x : Fin (k + 2) → ℝ) : (Fin Y.ambientDim → ℝ) × ℝ :=
    (I (D x), min (f (I (D x))) (stretch ε M (D x 0) (f (I (D x))) (x 1)))
  have hJ : IsPLOn J (stdSimplex ℝ (Fin (k + 2))) :=
    (hIΔ.comp hD hDΔ).prodMk ((hF.comp hD hDΔ).min
      (isPLOn_stretch ((isPLOn_apply 0 _).comp hD hDΔ) (hF.comp hD hDΔ) (isPLOn_apply 1 _)))
  have hJr (x : stdSimplex ℝ (Fin (k + 2))) : J x.1 ∈ regionBelow φ :=
    ⟨hIY (hDΔ x.2), le_min ((h0 _).trans_eq (hFφ ⟨_, hDΔ x.2⟩).symm)
      (le_max_of_le_left (mul_nonneg hε.le (x.2.1 1))), (min_le_left _ _).trans_eq (hf ⟨_, _⟩)⟩
  let j (x : stdSimplex ℝ (Fin (k + 2))) : E := e.symm ⟨J x.1, hJr x⟩
  refine ⟨j, e.symm.isPL.comp ((isPL_iff_isPLOn (f' := J) fun _ ↦ rfl).2 fun _ _ ↦
    ⟨_, self_mem_nhdsWithin, hJ⟩), fun c hc ↦ ?_⟩
  have hbc := hb c.1 c.2 hc
  rw [hFφ] at hbc
  have hx0 {x} (hx : stdSimplex.map (Fin.predAbove (0 : Fin (k + 1))) x = c) :
      c.1 = Fin.cons (x.1 0 + x.1 1) fun m ↦ x.1 m.succ.succ := hx ▸ map_predAbove_zero x
  have key {x} (hx : stdSimplex.map (Fin.predAbove (0 : Fin (k + 1))) x = c) :
      (e (j x)).1 = ((i c).1, stretch ε M (c.1 0) (φ (i c)) (x.1 1)) := by
    have h1 : x.1 1 ≤ c.1 0 := by
      rw [hx0 hx, Fin.cons_zero]
      exact le_add_of_nonneg_left (x.2.1 0)
    have h2 : D x.1 = c.1 := congrArg Subtype.val hx
    rw [e.apply_symm_apply]
    refine Prod.ext ((congrArg I h2).trans (hI c)) ?_
    change min (f (I (D x.1))) (stretch ε M (D x.1 0) (f (I (D x.1))) (x.1 1)) = _
    rw [h2, hI, hf]
    exact min_eq_right (((strictMono_stretch hε hM).monotone h1).trans_eq (stretch_self hbc.1))
  refine ⟨fun x hx ↦ Subtype.ext ((he _).symm.trans (congrArg Prod.fst (key hx))),
    fun x hx x' hx' h ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 : x.1 1 = x'.1 1 := (strictMono_stretch hε hM).injective
      (congrArg Prod.snd ((key hx).symm.trans ((congrArg (fun z ↦ (e z).1) h).trans (key hx'))))
    have h2 := (hx0 hx).symm.trans (hx0 hx')
    have h3 : x.1 0 + x.1 1 = x'.1 0 + x'.1 1 := congrFun h2 0
    exact Subtype.ext <| funext <| Fin.cases (by linarith) <| Fin.cases h1 fun m ↦
      congrFun h2 m.succ
  · have h1 : (e z).1.1 = i c := (he z).trans (congrArg Subtype.val hz)
    obtain ⟨h2, h3⟩ := (e z).2
    rw [(Subtype.ext h1 : (⟨_, h2⟩ : Y) = i c)] at h3
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (c.2.1 0) (f := stretch ε M (c.1 0) (φ (i c)))
      (by unfold stretch; fun_prop) (by rwa [stretch_zero hbc.2, stretch_self hbc.1])
    let x : Fin (k + 2) → ℝ := Fin.cons (c.1 0 - t) (Fin.cons t fun m ↦ c.1 m.succ)
    have hx : x ∈ stdSimplex ℝ (Fin (k + 2)) := by
      refine ⟨Fin.cases (sub_nonneg.2 ht.2) (Fin.cases ht.1 fun m ↦ c.2.1 m.succ), ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← c.2.2, Fin.sum_univ_succ]
      simp only [x, Fin.cons_zero, Fin.cons_succ]
      ring
    have hxc : stdSimplex.map (Fin.predAbove (0 : Fin (k + 1))) ⟨x, hx⟩ = c :=
      Subtype.ext <| (map_predAbove_zero _).trans <| funext <|
        Fin.cases (sub_add_cancel _ _) fun _ ↦ rfl
    exact ⟨⟨x, hx⟩, hxc, EquivLike.injective e (Subtype.ext ((key hxc).trans
      (Prod.ext h1.symm hts)))⟩

/-- The degeneracy map that doubles the first vertex takes only the first two to the same. -/
theorem nontrivial_preimage_iff {a : Fin (k + 1)} :
    (Fin.predAboveOrderHom (0 : Fin (k + 1)) ⁻¹' {a}).Nontrivial ↔ a = 0 := by
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, ?_⟩
  · by_contra ha
    have h {x : Fin (k + 2)} (hx : Fin.predAbove (0 : Fin (k + 1)) x = a) : x = a.succ := by
      induction x using Fin.cases with
      | zero => exact absurd hx.symm ha
      | succ x => rw [← hx, Fin.predAbove_zero_succ]
    exact hxy ((h hx).trans (h hy).symm)
  · rintro rfl
    exact ⟨0, rfl, 1, rfl, zero_ne_one⟩

/-- The projection of a region is, near each of its fibres, **a degeneracy map of simplices**.  The
fibre is pinched if the function is zero. -/
theorem exists_degeneracy {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y} {φ : Y → ℝ}
    (hφ : PL.IsPLMap 𝓘(ℝ, ℝ) φ) (h0 : (∀ y, 0 < φ y) ∨ ∀ y, 0 ≤ φ y ∧ (φ y = 0 ↔ y ∈ Y.rim))
    (e : PLHomeo E.carrier (regionBelow φ)) (he : ∀ x, (e x).1.1 = π x) (y : Y) :
    ∃ (s : Fin (k + 1 + 1) →o Fin (k + 1)) (b : stdSimplex ℝ (Fin (k + 1))), Surjective s ∧
      (∃ (i : stdSimplex ℝ (Fin (k + 1)) → Y) (j : stdSimplex ℝ (Fin (k + 1 + 1)) → E),
        IsPL i ∧ IsPL j ∧ i b = y ∧ ∃ B ∈ 𝓝 b, IsClosed B ∧ InjOn i B ∧ i '' B ∈ 𝓝 y ∧
          ∀ c ∈ B, BijOn j (stdSimplex.map s ⁻¹' {c}) (π ⁻¹' {i c})) ∧
      (φ y = 0 ↔ ∃ a, (s ⁻¹' {a}).Nontrivial ∧ b.1 a = 0) := by
  obtain ⟨b, i, hi, hinj, rfl, hiy, hφb, hφi⟩ : ∃ (b : stdSimplex ℝ (Fin (k + 1)))
      (i : stdSimplex ℝ (Fin (k + 1)) → Y), IsPL i ∧ Injective i ∧ i b = y ∧ range i ∈ 𝓝 y ∧
        (φ y = 0 ↔ b.1 0 = 0) ∧ ∀ c, φ (i c) = 0 ↔ b.1 0 = 0 ∧ c.1 0 = 0 := by
    rcases h0 with h | h
    · obtain ⟨b, i, hi, hinj, hib, hiy, hb, -⟩ := exists_simplex y (Fin.last k)
      have hb0 : b.1 0 ≠ 0 := by
        cases k with
        | zero => exact (stdSimplex.eq_one_of_unique (X := Fin 1) b 0).trans_ne one_ne_zero
        | succ k => exact (hb 0 (Fin.last_pos.ne)).ne'
      exact ⟨b, i, hi, hinj, hib, hiy, iff_of_false (h y).ne' hb0, fun c ↦
        iff_of_false (h _).ne' fun hc ↦ hb0 hc.1⟩
    · obtain ⟨b, i, hi, hinj, hib, hiy, -, hrim⟩ := exists_simplex y 0
      exact ⟨b, i, hi, hinj, hib, hiy, (h y).2.trans (hib ▸ (hrim b).trans (and_self_iff)),
        fun c ↦ (h _).2.trans (hrim c)⟩
  have hc0 : Continuous fun c : stdSimplex ℝ (Fin (k + 1)) ↦ c.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hb0 : 0 ≤ b.1 0 := b.2.1 0
  obtain ⟨j, hj, hij⟩ := exists_bijOn hφ (h0.elim (fun h y ↦ (h y).le) fun h y ↦ (h y).1) e he hi
    (δ := b.1 0 / 2) fun c hc ↦ (hφi c).trans <| and_iff_right_of_imp fun h ↦ by linarith
  have hB : {c : stdSimplex ℝ (Fin (k + 1)) | b.1 0 / 2 ≤ c.1 0} ∈ 𝓝 b := by
    rcases hb0.eq_or_lt with h | h
    · exact Filter.mem_of_superset Filter.univ_mem fun c _ ↦ by simpa [← h] using c.2.1 0
    · filter_upwards [hc0.continuousAt.eventually_const_lt (half_lt_self h)] with c hc using hc.le
  refine ⟨Fin.predAboveOrderHom 0, b, fun l ↦ ⟨l.succ, by simp⟩, ⟨i, j, hi, hj, rfl, _, hB,
    isClosed_le continuous_const hc0, hinj.injOn, ?_, hij⟩, hφb.trans ?_⟩
  · have := (hi.continuous.isClosedEmbedding hinj).isEmbedding.map_nhds_of_mem b hiy
    exact this ▸ Filter.image_mem_map hB
  · simp only [nontrivial_preimage_iff, exists_eq_left]

end FurtherNotions.PinchedProducts
