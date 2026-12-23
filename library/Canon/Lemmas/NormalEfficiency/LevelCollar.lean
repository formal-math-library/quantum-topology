/-
Levels near the ideal vertices of a triangulation are two-sided.
-/
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.NormalEfficiency.LevelSurface
import Canon.Lemmas.NormalEfficiency.TruncatedIsotopy

/-!
# Collars of levels near the ideal vertices

If all vertices are ideal, an isotopy of the triangulated space slides the points near the vertices
towards them or away from them.  It carries one level to the levels around it, so this level is
two-sided, whether the space is orientable or not.

## Main definitions and results

* `ComparisonTheorems.NormalEfficiency.slide`: the motion in one tetrahedron.
* `ComparisonTheorems.NormalEfficiency.exists_slide`: the isotopy.
* `ComparisonTheorems.NormalEfficiency.isTwoSided_heightSet`: a level near an ideal vertex is two-sided.
-/

open Set Topology TuraevViro

noncomputable section

namespace ComparisonTheorems.NormalEfficiency

/-- How far a point at the height `r` has moved towards the vertex at the time `s`, as a part of its
way to the vertex.  Heights up to `1 / 2` and the height `2 / 3` are fixed. -/
def slideWeight (s r : ℝ) : ℝ :=
  (2 * s - 1) * (max r (1 / 2) - 1 / 2) * (4 - 6 * max r (1 / 2)) /
    ((2 - s + (2 * s - 1) * (6 * max r (1 / 2) - 3)) * (1 - max r (1 / 2)))

/-- Heights up to `1 / 2` are fixed. -/
theorem slideWeight_of_le {s r : ℝ} (hr : r ≤ 1 / 2) : slideWeight s r = 0 := by
  rw [slideWeight, max_eq_right hr]
  simp

section Height

variable {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h2 : r ≤ 2 / 3)
include hs h2

/-- The denominator in the formula for the new height is positive. -/
theorem slideDenom_pos (h1 : 1 / 2 ≤ r) : 0 < 2 - s + (2 * s - 1) * (6 * r - 3) := by
  nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h2)]

/-- The new height of a point. -/
theorem add_slideWeight_mul (h1 : 1 / 2 ≤ r) : r + slideWeight s r * (1 - r) =
    1 / 2 + (1 + s) * (r - 1 / 2) / (2 - s + (2 * s - 1) * (6 * r - 3)) := by
  have hd := (slideDenom_pos hs h2 h1).ne'
  have hr : 1 - r ≠ 0 := by linarith
  rw [slideWeight, max_eq_left h1]
  obtain ⟨D, hD⟩ : ∃ D, D = 2 - s + (2 * s - 1) * (6 * r - 3) := ⟨_, rfl⟩
  rw [← hD] at hd ⊢
  field_simp
  rw [hD]
  ring

/-- The new height lies in the same range as the old one. -/
theorem add_slideWeight_mem (h1 : 1 / 2 < r) :
    1 / 2 < r + slideWeight s r * (1 - r) ∧ r + slideWeight s r * (1 - r) ≤ 2 / 3 := by
  have hd := slideDenom_pos hs h2 h1.le
  rw [add_slideWeight_mul hs h2 h1.le]
  refine ⟨lt_add_of_pos_right _ (div_pos (mul_pos (by linarith [hs.1]) (by linarith)) hd), ?_⟩
  rw [← le_sub_iff_add_le', div_le_iff₀ hd]
  nlinarith [hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h2)]

/-- At the opposite time a point moves back. -/
theorem slideWeight_reverse (h1 : 1 / 2 < r) :
    (1 - slideWeight (1 - s) (r + slideWeight s r * (1 - r))) * (1 - slideWeight s r) = 1 := by
  obtain ⟨h3, h4⟩ := add_slideWeight_mem hs h2 h1
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h5 := add_slideWeight_mul hs' h4 h3.le
  have h6 := add_slideWeight_mul hs h2 h1.le
  have hd := slideDenom_pos hs h2 h1.le
  have hd' := slideDenom_pos hs' h4 h3.le
  obtain ⟨H, hH⟩ : ∃ H, H = r + slideWeight s r * (1 - r) := ⟨_, rfl⟩
  rw [← hH] at h3 h4 h5 h6 hd' ⊢
  have h7 : H + slideWeight (1 - s) H * (1 - H) = r := by
    rw [h5]
    have hD : (2 - (1 - s) + (2 * (1 - s) - 1) * (6 * H - 3)) *
        (2 - s + (2 * s - 1) * (6 * r - 3)) = (1 + s) * (2 - s) := by
      rw [h6]
      field_simp
      ring
    have hH' : (H - 1 / 2) * (2 - s + (2 * s - 1) * (6 * r - 3)) = (1 + s) * (r - 1 / 2) := by
      rw [h6, add_sub_cancel_left, div_mul_cancel₀ _ hd.ne']
    rw [← eq_sub_iff_add_eq', div_eq_iff hd'.ne']
    refine mul_right_cancel₀ hd.ne' ?_
    linear_combination (2 - s) * hH' - (r - 1 / 2) * hD
  have h8 : (1 - slideWeight (1 - s) H) * (1 - H) = 1 - r := by linarith
  have h9 : (1 - slideWeight s r) * (1 - r) = 1 - H := by linarith
  refine mul_right_cancel₀ (show 1 - r ≠ 0 by linarith) ?_
  rw [mul_assoc, h9, h8, one_mul]

end Height

/-- The motion depends continuously on the time and on the height. -/
theorem continuous_slideWeight {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf' : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg' : ∀ x, g x ≤ 2 / 3) :
    Continuous fun x => slideWeight (f x) (g x) := by
  have hm := hg.max (continuous_const (y := (1 / 2 : ℝ)))
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have h2 : max (g x) (1 / 2) ≤ 2 / 3 := max_le (hg' x) (by norm_num)
  exact mul_ne_zero (slideDenom_pos (hf' x) h2 (le_max_right _ _)).ne' (by linarith)

/-- The points of a tetrahedron near a vertex, moved towards it or away from it. -/
def slide (s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  x + ∑ a, slideWeight s (x a) • (Pi.single a 1 - x)

variable {s : ℝ} {x : Fin 4 → ℝ}

/-- Points with no coordinate above `1 / 2` are fixed. -/
theorem slide_of_le (h : ∀ a, x a ≤ 1 / 2) : slide s x = x := by
  simp [slide, slideWeight_of_le (h _)]

/-- A point near a vertex moves on the line through this vertex. -/
theorem slide_of_lt (hx : x ∈ stdSimplex ℝ (Fin 4)) {a : Fin 4} (h : 1 / 2 < x a) :
    slide s x = x + slideWeight s (x a) • (Pi.single a 1 - x) := by
  rw [slide, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
  rw [slideWeight_of_le, zero_smul]
  have : x b + x a ≤ 1 := add_coord_le_one ⟨x, hx⟩ hb
  linarith

/-- The motion commutes with the permutations of the coordinates. -/
theorem slide_comp (σ : Equiv.Perm (Fin 4)) : slide s (x ∘ σ) = slide s x ∘ σ := by
  ext i
  simp only [slide, Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  conv_rhs => rw [← Equiv.sum_comp σ]
  simp [Pi.single_apply]

/-- The motion keeps the faces of the tetrahedron. -/
theorem slide_eq_zero {i : Fin 4} (h : x i = 0) : slide s x i = 0 := by
  simp only [slide, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h,
    zero_add, sub_zero, Pi.single_apply]
  simp [h, slideWeight_of_le]

section Truncated

variable {I : Fin 4 → Prop} (hI : ∀ a, I a) (hs : s ∈ Icc (0 : ℝ) 1)
  (hx : x ∈ TuraevViro.truncatedTetrahedron I)
include hI hs hx

/-- The height of a slid point. -/
theorem slide_apply {a : Fin 4} (ha : 1 / 2 < x a) :
    slide s x a = 1 / 2 + (1 + s) * (x a - 1 / 2) / (2 - s + (2 * s - 1) * (6 * x a - 3)) := by
  rw [← add_slideWeight_mul hs (hx.2 a (hI a)) ha.le, slide_of_lt hx.1 ha]
  simp

/-- Sliding keeps the truncated tetrahedron and is undone at the opposite time. -/
theorem slide_mem :
    slide s x ∈ TuraevViro.truncatedTetrahedron I ∧ slide (1 - s) (slide s x) = x := by
  by_cases h : ∃ a, 1 / 2 < x a
  · obtain ⟨a, ha⟩ := h
    have h2 := hx.2 a (hI a)
    obtain ⟨h3, h4⟩ := add_slideWeight_mem hs h2 ha
    have h5 := slideWeight_reverse hs h2 ha
    have e := slide_of_lt hx.1 ha (s := s)
    obtain ⟨w, hw⟩ : ∃ w, w = slideWeight s (x a) := ⟨_, rfl⟩
    rw [← hw] at h3 h4 h5 e
    have hea : slide s x a = x a + w * (1 - x a) := by simp [e]
    have hmem : slide s x ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun i => ?_, ?_⟩
      · rcases eq_or_ne i a with rfl | hi
        · linarith
        · have hei : slide s x i = x i * (1 - w) := by
            simp [e, hi]
            ring
          rw [hei]
          exact mul_nonneg (hx.1.1 i) (by nlinarith)
      · have := hx.1.2
        simp only [e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, this]
        simp
    refine ⟨⟨hmem, fun i _ => ?_⟩, ?_⟩
    · rcases eq_or_ne i a with rfl | hi
      · rwa [hea]
      · have : slide s x i + slide s x a ≤ 1 := add_coord_le_one ⟨_, hmem⟩ hi
        linarith
    · rw [slide_of_lt hmem (a := a) (by rwa [hea]), hea, e]
      obtain ⟨w', hw'⟩ : ∃ w', w' = slideWeight (1 - s) (x a + w * (1 - x a)) := ⟨_, rfl⟩
      rw [← hw'] at h5 ⊢
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (x i - (Pi.single a 1 : Fin 4 → ℝ) i) * h5
  · push Not at h
    rw [slide_of_le h, slide_of_le h]
    exact ⟨hx, rfl⟩

end Truncated

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
include hI

/-- **The isotopy that slides the levels** near the ideal vertices. -/
theorem exists_slide :
    ∃ H : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => H p.1 p.2) ∧
      ∀ (s : unitInterval) t (x : TuraevViro.truncatedTetrahedron (T.ideal t)),
        ∃ hx, H s (T.homeo (Quot.mk _ ⟨t, x⟩)) = T.homeo (Quot.mk _ ⟨t, slide s x, hx⟩) := by
  let k (s : unitInterval) (t : T.Tet) : TuraevViro.truncatedTetrahedron (T.ideal t) ≃
      TuraevViro.truncatedTetrahedron (T.ideal t) :=
    { toFun x := ⟨slide s x, (slide_mem (hI t) s.2 x.2).1⟩
      invFun x := ⟨slide (1 - s) x, (slide_mem (hI t) (unitInterval.symm s).2 x.2).1⟩
      left_inv x := Subtype.ext (slide_mem (hI t) s.2 x.2).2
      right_inv x := Subtype.ext (by
        simpa using (slide_mem (hI t) (unitInterval.symm s).2 x.2).2) }
  have hk : ∀ t, Continuous fun p : unitInterval × TuraevViro.truncatedTetrahedron (T.ideal t) =>
      k p.1 t p.2 := fun t => by
    refine Continuous.subtype_mk ?_ _
    have hx : Continuous fun p : unitInterval × TuraevViro.truncatedTetrahedron (T.ideal t) =>
        (p.2 : Fin 4 → ℝ) := continuous_subtype_val.comp continuous_snd
    refine hx.add (continuous_finsetSum _ fun a _ => ?_)
    have := continuous_slideWeight (continuous_subtype_val.comp continuous_fst)
      ((continuous_apply a).comp hx) (fun p => p.1.2) fun p => p.2.2.2 a (hI t a)
    exact this.smul (by fun_prop)
  have hstep : ∀ s p q, GlueStep T.side T.perm T.ideal p q ↔
      GlueStep T.side T.perm T.ideal ⟨p.1, k s p.1 p.2⟩ ⟨q.1, k s q.1 q.2⟩ := by
    refine fun s p q => exists_congr fun f => and_congr_right fun _ => and_congr ?_
      (and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩)
    · refine ⟨fun h => slide_eq_zero h, fun h => ?_⟩
      rw [← (slide_mem (hI _) s.2 p.2.2).2]
      exact slide_eq_zero h
    · exact (congrArg (slide s) h).trans (slide_comp _)
    · have := (congrArg (slide (1 - s)) h).trans (slide_comp _)
      exact (slide_mem (hI _) s.2 q.2.2).2.symm.trans (this.trans
        (congrArg (· ∘ (T.perm f).symm) (slide_mem (hI _) s.2 p.2.2).2))
  obtain ⟨H, hH, hHx⟩ := exists_isotopy_of_glueStep k hk hstep
  exact ⟨H, hH, fun s t x => ⟨_, hHx s t x⟩⟩

/-- **A level near an ideal vertex is two-sided.** -/
theorem isTwoSided_heightSet (h : T.Cusp) :
    Manifold3.IsTwoSided (heightSet T fun k r => k = h ∧ r = 7 / 12) := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  have := compactSpace_of_gluedTetrahedra T
  have := g.t2Space_space
  have : T2Space M := (isClosedEmbedding_inclusion hg).isEmbedding.t2Space
  obtain ⟨H, hH, hHx⟩ := exists_slide (T := T) hI
  have hcl : IsClosed (heightSet T fun k r => k = h ∧ r = 7 / 12) := by
    refine isClosed_heightSet (fun k r hr => by rw [hr.2]; norm_num) fun k => ?_
    by_cases hk : k = h <;> simp [hk]
  have : CompactSpace (heightSet T fun k r => k = h ∧ r = 7 / 12) :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  let σ (u : Icc (-1 : ℝ) 1) : unitInterval :=
    ⟨(1 + u) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩
  have hσ : Continuous σ := Continuous.subtype_mk (by fun_prop) _
  -- the level that is reached at the time `s`
  have hlevel : ∀ (s : unitInterval) m, m ∈ heightSet T (fun k r => k = h ∧ r = 7 / 12) →
      H s m ∈ heightSet T fun k r => k = h ∧ r = 1 / 2 + (1 + s) / 18 := by
    rintro s _ ⟨t, x, a, ⟨ha, hxa⟩, rfl⟩
    obtain ⟨hy, e⟩ := hHx s t x
    rw [e]
    refine ⟨t, ⟨_, hy⟩, a, ⟨ha, (slide_apply (hI t) s.2 x.2 (by rw [hxa]; norm_num)).trans ?_⟩, rfl⟩
    rw [hxa]
    ring
  refine Manifold3.isTwoSided_iff.2 ⟨fun p => H (σ p.2) p.1, ?_, fun x t ht => ?_, ?_,
    fun x t => ?_⟩
  · refine (Continuous.isClosedEmbedding (hH.comp ((hσ.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))) ?_).isEmbedding
    rintro ⟨m, u⟩ ⟨m', u'⟩ (hm : H (σ u) m = H (σ u') m')
    have h1 := hlevel (σ u) m m.2
    have h2 := hlevel (σ u') m' m'.2
    obtain ⟨t, x, hx⟩ := exists_homeo_mk_eq T (H (σ u) m)
    have hpos : ∀ (s : unitInterval) (k : T.Cusp) (r : ℝ), k = h ∧ r = 1 / 2 + (1 + s) / 18 →
        0 < r := fun s k r hr => by
      rw [hr.2]
      linarith [s.2.1]
    rw [← hm] at h2
    rw [← hx, homeo_mem_heightSet_iff (hpos _)] at h1 h2
    obtain ⟨a, -, ha⟩ := h1
    obtain ⟨b, -, hb⟩ := h2
    obtain rfl : a = b := by
      by_contra hab
      have : (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b ≤ 1 := add_coord_le_one ⟨x, x.2.1⟩ hab
      linarith [(σ u).2.1, (σ u').2.1]
    obtain rfl : u = u' := Subtype.ext (by
      have e : (1 + (1 + (u : ℝ)) / 2) / 18 = (1 + (1 + (u' : ℝ)) / 2) / 18 := by
        simpa [σ] using ha.symm.trans hb
      linarith)
    exact Prod.ext (Subtype.ext ((H _).injective hm)) rfl
  · show H (σ t) x = x
    obtain ⟨t', y, hy⟩ := exists_homeo_mk_eq T (x : M)
    rw [← hy]
    obtain ⟨hz, e⟩ := hHx (σ t) t' y
    refine e.trans (congrArg (fun z => T.homeo (Quot.mk _ ⟨t', z⟩)) (Subtype.ext ?_))
    simp [slide, slideWeight, σ, ht]
  · have ho : IsOpen (heightSet T fun k r => k = h ∧ 5 / 9 < r ∧ r < 11 / 18) := by
      refine isOpen_heightSet (fun k r hr => by linarith [hr.2.1]) fun k => ?_
      by_cases hk : k = h
      · simp only [hk, true_and]
        exact isOpen_Ioo
      · simp [hk]
    refine Filter.mem_of_superset (ho.mem_nhdsSet.2 ?_) ?_
    · rintro _ ⟨t, x, a, ⟨ha, hxa⟩, rfl⟩
      exact ⟨t, x, a, ⟨ha, by rw [hxa]; norm_num, by rw [hxa]; norm_num⟩, rfl⟩
    · rintro _ ⟨t, x, a, ⟨ha, h1, h2⟩, rfl⟩
      obtain ⟨s, hs, hr⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (x : Fin 4 → ℝ) a = 1 / 2 + (1 + s) / 18 :=
        ⟨18 * ((x : Fin 4 → ℝ) a - 1 / 2) - 1, ⟨by linarith, by linarith⟩, by ring⟩
      have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      obtain ⟨hy, e⟩ := slide_mem (hI t) hs' x.2
      rw [sub_sub_cancel] at e
      have hu : 2 * s - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨(⟨T.homeo (Quot.mk _ ⟨t, _, hy⟩), t, ⟨_, hy⟩, a, ⟨ha, ?_⟩, rfl⟩, ⟨_, hu⟩), ?_⟩
      · refine (slide_apply (hI t) hs' x.2 (by linarith)).trans ?_
        have h3 : 1 + s ≠ 0 := by linarith [hs.1]
        have h4 : 2 - s ≠ 0 := by linarith [hs.2]
        rw [hr, show 2 - (1 - s) + (2 * (1 - s) - 1) * (6 * (1 / 2 + (1 + s) / 18) - 3) =
          (1 + s) * (2 - s) * (2 / 3) by ring]
        field_simp
        ring
      · obtain ⟨hz, e'⟩ := hHx ⟨s, hs⟩ t ⟨_, hy⟩
        show H (σ _) _ = _
        rw [show σ ⟨_, hu⟩ = ⟨s, hs⟩ from Subtype.ext (by simp [σ])]
        exact e'.trans (congrArg (fun z => T.homeo (Quot.mk _ ⟨t, z⟩)) (Subtype.ext e))
  · show H (σ t) x ∈ _ ↔ _
    conv_lhs => rw [← TopManifold.image_boundary (H (σ t)), (H (σ t)).injective.mem_set_image]

end ComparisonTheorems.NormalEfficiency

end
