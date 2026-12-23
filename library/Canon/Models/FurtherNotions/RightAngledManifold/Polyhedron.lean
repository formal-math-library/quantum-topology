/-
The glued copies of a right-angled polyhedron: compactness and connectedness.
-/
import Canon.Lemmas.Hyperbolic.ConvexRegionVolume
import Canon.Models.FurtherNotions.RightAngledManifold.Chart

/-!
# Compactness and connectedness of glued polyhedra

The copies of a compact polyhedron form a compact space.  The polyhedron is convex, so that each
copy is connected, and it has a point on each of its faces, so that two copies glued along a face
are connected to each other.

## Main results

* `ComparisonTheorems.RightAngled.exists_value_apply_eq`: an isometry carries any oriented plane to any
  other.
* `ComparisonTheorems.RightAngled.isCompact_space`, `ComparisonTheorems.RightAngled.isPreconnected_space`.
-/

open Hyperbolic Hyperbolic.Wall Set

noncomputable section

namespace ComparisonTheorems.RightAngled

/-- Two oriented planes with product less than one are exchanged by a reflection. -/
theorem exists_value_refl_eq {v w : Wall} (h : v.inner w < 1) :
    ∃ m : Wall, ∀ p, v.value (m.refl p) = w.value p := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = 2 - 2 * v.inner w :=
    ⟨√(2 - 2 * v.inner w), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have hn : Complex.normSq ((v.b - w.b) / c) - (v.a - w.a) / c * ((v.d - w.d) / c) = 1 := by
    have hv := v.normal
    have hw := w.normal
    have hi : v.inner w = v.b.re * w.b.re + v.b.im * w.b.im - (v.a * w.d + w.a * v.d) / 2 := by
      simp [Wall.inner]
    rw [hi] at hc
    rw [Complex.normSq_apply] at hv hw
    rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    field_simp
    linear_combination hv + hw - hc
  let m : Wall := ⟨(v.a - w.a) / c, (v.b - w.b) / c, (v.d - w.d) / c, hn⟩
  refine ⟨m, fun p => ?_⟩
  have h1 : m.value p = (v.value p - w.value p) / c := by
    simp only [m, value, map_div₀, map_sub, Complex.conj_ofReal, Complex.mul_re,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  have h2 : m.inner v = (v.inner v - v.inner w) / c := by
    simp only [m, Wall.inner, map_div₀, map_sub, Complex.conj_ofReal, Complex.mul_re,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [value_refl, h1, h2, inner_self]
  field_simp
  linear_combination (v.value p - w.value p) * hc

/-- **An isometry carries any oriented plane to any other.** -/
theorem exists_value_apply_eq (v w : Wall) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, v.value (g p) = w.value p := by
  rcases lt_or_ge (v.inner w) 1 with h | h
  · obtain ⟨m, hm⟩ := exists_value_refl_eq h
    exact ⟨m.refl, hm⟩
  · let w' : Wall := ⟨-w.a, -w.b, -w.d, by simpa using w.normal⟩
    have h1 : v.inner w' = -v.inner w := by
      simp only [w', Wall.inner, Complex.mul_re, Complex.neg_re, Complex.neg_im]
      ring
    have h2 : ∀ p, w'.value p = -w.value p := fun p => by
      simp only [w', value, map_neg, Complex.mul_re, Complex.neg_re, Complex.neg_im]
      ring
    obtain ⟨m, hm⟩ := exists_value_refl_eq (v := v) (w := w') (by linarith)
    exact ⟨m.refl * w.refl, fun p => by
      rw [IsometryEquiv.mul_apply, hm, h2, value_refl_self, neg_neg]⟩

/-- A closed half-space contains the geodesic segment of two of its points. -/
theorem value_nonneg_of_dist_add_eq (v : Wall) {p q x : UpperHalfSpace} (hp : 0 ≤ v.value p)
    (hq : 0 ≤ v.value q) (h : dist p x + dist x q = dist p q) : 0 ≤ v.value x := by
  obtain ⟨g, hg⟩ := exists_value_apply_eq v ⟨0, -1, 0, by simp⟩
  have key : ∀ y, 0 ≤ v.value y ↔ (g.symm y).z.re ≤ 0 := fun y => by
    have ht := (g.symm y).t_pos
    have h1 := hg (g.symm y)
    rw [g.apply_symm_apply] at h1
    rw [h1]
    simp only [value, coordW, coordN, coordD, map_neg, map_one, Complex.neg_re, zero_mul, neg_mul,
      one_mul, Complex.div_ofReal_re, zero_add, add_zero, mul_neg]
    rw [neg_nonneg, ← mul_div_assoc, div_le_iff₀ ht, zero_mul]
    constructor <;> intro h <;> linarith
  rw [key] at hp hq ⊢
  exact UpperHalfSpace.re_le_of_dist_add_eq hp hq (by simpa only [g.symm.dist_eq] using h)

variable {ι : Type*} {u : ι → Wall} {b : ι}

/-- A polyhedron is convex, so it is connected. -/
theorem isPreconnected_polyhedron (s : Set ι) :
    IsPreconnected {p | ∀ i ∈ s, 0 ≤ (u i).value p} := by
  rcases eq_empty_or_nonempty {p | ∀ i ∈ s, 0 ≤ (u i).value p} with h | h
  · rw [h]
    exact isPreconnected_empty
  · exact (UpperHalfSpace.isPathConnected_of_convex h fun p hp q hq x hx i hi =>
      value_nonneg_of_dist_add_eq _ (hp i hi) (hq i hi) hx).isConnected.isPreconnected

/-- A polyhedron without obtuse angles has a point on each of its faces. -/
theorem exists_value_eq_zero {o : UpperHalfSpace} (ho : ∀ i, 0 < (u i).value o)
    (hu : ∀ i j, i ≠ j → (u i).inner (u j) ≤ 0) (i : ι) :
    ∃ p, (u i).value p = 0 ∧ ∀ j, 0 ≤ (u j).value p := by
  have h1 : o ∈ {p | ∀ j ∈ {j | j ≠ i}, 0 ≤ (u j).value p} := fun j _ => (ho j).le
  have h2 : (u i).refl o ∈ {p | ∀ j ∈ {j | j ≠ i}, 0 ≤ (u j).value p} := fun j hj => by
    rw [value_refl]
    nlinarith [ho i, ho j, hu i j (Ne.symm hj)]
  obtain ⟨p, hp, hp0⟩ := (isPreconnected_polyhedron _).intermediate_value h2 h1
    (continuous_value (u i)).continuousOn ⟨by rw [value_refl_self]; linarith [ho i], (ho i).le⟩
  exact ⟨p, hp0, fun j => (eq_or_ne j i).elim (fun h => h ▸ hp0.ge) (hp j)⟩

/-- The copy of the polyhedron with the signs `ε`. -/
def sheet (u : ι → Wall) (ε : ι → ℤˣ) (p : UpperHalfSpace) : UpperHalfSpace × (ι → ℝ) :=
  (p, fun i => (ε i : ℤ) * √((u i).value p))

/-- A copy of the polyhedron depends continuously on its points. -/
theorem continuous_sheet (ε : ι → ℤˣ) : Continuous (sheet u ε) :=
  continuous_id.prodMk (continuous_pi fun _ => continuous_const.mul (continuous_value _).sqrt)

/-- A copy of the polyhedron is a part of the glued space. -/
theorem sheet_mem {ε : ι → ℤˣ} (hε : ε b = 1) {p : UpperHalfSpace} (hp : ∀ i, 0 ≤ (u i).value p) :
    sheet u ε p ∈ space u b := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases Int.units_eq_one_or (ε i) with h | h <;> simp [sheet, h, Real.sq_sqrt (hp i)]
  · simp [sheet, hε]

/-- The copies of the polyhedron cover the glued space. -/
theorem exists_sheet_eq {x : UpperHalfSpace × (ι → ℝ)} (hx : x ∈ space u b) :
    ∃ ε : ι → ℤˣ, ε b = 1 ∧ sheet u ε x.1 = x := by
  classical
  refine ⟨fun i => if x.2 i < 0 then -1 else 1, if_neg (not_lt.2 hx.2), Prod.ext rfl ?_⟩
  funext i
  simp only [sheet, ← hx.1, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · simp [abs_of_neg h]
  · simp [abs_of_nonneg (not_lt.1 h)]

/-- The points of the glued space lie over the polyhedron. -/
theorem value_nonneg {x : UpperHalfSpace × (ι → ℝ)} (hx : x ∈ space u b) (i : ι) :
    0 ≤ (u i).value x.1 := by
  rw [← hx.1]
  exact sq_nonneg _

/-- **The copies of a compact polyhedron form a compact space.** -/
theorem isCompact_space [Finite ι] (h : IsCompact {p | ∀ i, 0 ≤ (u i).value p}) :
    IsCompact (space u b) := by
  have : space u b = ⋃ ε ∈ {ε : ι → ℤˣ | ε b = 1}, sheet u ε '' {p | ∀ i, 0 ≤ (u i).value p} := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun ε hε => ?_)
    · obtain ⟨ε, hε, h⟩ := exists_sheet_eq hx
      exact mem_iUnion₂.2 ⟨ε, hε, x.1, value_nonneg hx, h⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact sheet_mem hε hp
  rw [this]
  exact (toFinite _).isCompact_biUnion fun ε _ => h.image (continuous_sheet ε)

/-- **The copies of a polyhedron without obtuse angles form a connected space.** -/
theorem isPreconnected_space [Finite ι] {o : UpperHalfSpace} (ho : ∀ i, 0 < (u i).value o)
    (hu : ∀ i j, i ≠ j → (u i).inner (u j) ≤ 0) : IsPreconnected (space u b) := by
  classical
  have := Fintype.ofFinite ι
  set P := {p : UpperHalfSpace | ∀ i, 0 ≤ (u i).value p} with hP
  have hPc : IsPreconnected P := by simpa using isPreconnected_polyhedron (u := u) univ
  have key : ∀ (n : ℕ) (ε : ι → ℤˣ), ε b = 1 → ({i | ε i = -1} : Finset ι).card = n →
      ∃ t ⊆ space u b, sheet u 1 o ∈ t ∧ sheet u ε '' P ⊆ t ∧ IsPreconnected t := by
    intro n
    induction n with
    | zero =>
      intro ε hε hn
      have h1 : ε = 1 := funext fun i => (Int.units_eq_one_or _).resolve_right fun h =>
        Finset.notMem_empty i
          (Finset.card_eq_zero.1 hn ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      subst h1
      refine ⟨sheet u 1 '' P, ?_, ⟨o, fun i => (ho i).le, rfl⟩, subset_rfl,
        hPc.image _ (continuous_sheet 1).continuousOn⟩
      rintro _ ⟨p, hp, rfl⟩
      exact sheet_mem (ε := 1) rfl hp
    | succ n ih =>
      intro ε hε hn
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
      have hi' : ε i = -1 := (Finset.mem_filter.1 hi).2
      have hib : b ≠ i := fun h => by
        rw [← h, hε] at hi'
        exact absurd hi' (by decide)
      obtain ⟨t, hts, hot, ht, htc⟩ := ih (Function.update ε i 1)
        (by rw [Function.update_of_ne hib, hε]) (by
          have : ({j | Function.update ε i 1 j = -1} : Finset ι) =
              ({j | ε j = -1} : Finset ι).erase i := by
            ext j
            rcases eq_or_ne j i with rfl | hj
            · simp only [Finset.mem_filter, Function.update_self, Finset.notMem_erase, iff_false]
              exact fun h => absurd h.2 (by decide)
            · simp [hj]
          rw [this, Finset.card_erase_of_mem hi, hn, Nat.add_sub_cancel])
      obtain ⟨p, hp0, hp⟩ := exists_value_eq_zero ho hu i
      have he : sheet u (Function.update ε i 1) p = sheet u ε p := by
        refine Prod.ext rfl (funext fun j => ?_)
        rcases eq_or_ne j i with rfl | hj
        · simp [sheet, hp0]
        · simp [sheet, Function.update_of_ne hj]
      refine ⟨t ∪ sheet u ε '' P, union_subset hts ?_, Or.inl hot, subset_union_right,
        htc.union' ⟨sheet u ε p, ht ⟨p, hp, he⟩, p, hp, rfl⟩
          (hPc.image _ (continuous_sheet ε).continuousOn)⟩
      rintro _ ⟨q, hq, rfl⟩
      exact sheet_mem hε hq
  refine isPreconnected_of_forall (sheet u 1 o) fun x hx => ?_
  obtain ⟨ε, hε, h⟩ := exists_sheet_eq hx
  obtain ⟨t, hts, hot, ht, htc⟩ := key _ ε hε rfl
  exact ⟨t, hts, hot, h ▸ ht ⟨x.1, value_nonneg hx, rfl⟩, htc⟩

end ComparisonTheorems.RightAngled
