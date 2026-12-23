/-
The homology classes of two systems of loops which agree off a set that lies in a ball.
-/
import Canon.Lemmas.Homfly.FramedSkein.LoopDegreeSum
import Canon.Models.FurtherTheory.Homfly.HomologyGrading.Arcs

/-!
# Total homology classes of systems of loops

Two families of bands whose centre lines are the same oriented arcs off a closed set `S`, inside
which arcs are differences of values at their ends, have the same total class in homology.  The
proof follows `Homfly.sum_degree_eq_of_runsAlong`, with arcs in place of angles.

## Main results

* `FurtherTheory.SkeinHomology.sum_arc_eq_of_runsAlong`: the two total classes agree.
-/

noncomputable section

namespace FurtherTheory.SkeinHomology

open scoped Manifold ContDiff
open FirstHomology Set Function Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The centre line of a band. -/
def centre {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i : Fin n) : C(ℝ, M) :=
  ⟨fun s => b i (s, 0), (hb.1 i).continuous.comp (Continuous.prodMk_left 0)⟩

/-- A curve which lies in a closed set or on finitely many points, each of which it meets at most
once, lies in the closed set. -/
theorem mem_of_mem_union {γ : C(ℝ, M)} {S F : Set M} (hS : IsClosed S) (hF : F.Finite) {u v : ℝ}
    (huv : u < v) (hinj : InjOn γ (Ioo u v)) (h : ∀ s ∈ Ioo u v, γ s ∈ S ∪ F) :
    ∀ s ∈ Icc u v, γ s ∈ S := by
  intro s hs
  by_contra hsS
  rw [← closure_Ioo huv.ne] at hs
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hs _ (hS.isOpen_compl.preimage γ.continuous) hsS
  have hinf : (γ ⁻¹' Sᶜ ∩ Ioo u v).Infinite := infinite_of_mem_nhds y
    (((hS.isOpen_compl.preimage γ.continuous).inter isOpen_Ioo).mem_nhds ⟨hyU, hy⟩)
  exact (infinite_of_injOn_mapsTo (hinj.mono inter_subset_right)
    (fun w hw => (h w hw.2).resolve_left hw.1) hinf) hF

/-- Let the centre lines of two families of bands be the same oriented arcs off a closed set `S`
inside which arcs are the differences of the values of a function, and let those of the first meet
`S` in the translates of finitely many intervals.  The two total classes agree. -/
theorem sum_arc_eq_of_runsAlong [T2Space M] {n m : ℕ}
    {b : Fin n → ℝ × ℝ → M} {c : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hc : IsBandFamily I c) {S : Set M} (hS : IsClosed S)
    {f : M → (singularComplex ℤ M).opcycles 1}
    (hf : ∀ (γ : C(ℝ, M)) (u v : ℝ), u ≤ v → (∀ s ∈ Icc u v, γ s ∈ S) →
      arc γ u v = f (γ v) - f (γ u)) (hbc : RunsAlong S b c) (hcb : RunsAlong S c b)
    {K : Type*} [Fintype K] (ι : K → Fin n) (lo hi : K → ℝ)
    (hpre : ∀ i s, b i (s, 0) ∈ S ↔ ∃ k, ι k = i ∧ ∃ r : ℤ, lo k + r ≤ s ∧ s ≤ hi k + r) :
    ∑ i, arc (centre hb i) 0 1 = ∑ j, arc (centre hc j) 0 1 := by
  classical
  have hcz : ∀ j u (r : ℤ), c j (u + r, 0) = c j (u, 0) := fun j u r => by
    simpa using (show Function.Periodic (fun u : ℝ => c j (u, 0)) 1
      from fun u => hc.2.1 j u 0).int_mul r u
  have hbz : ∀ i u (r : ℤ), b i (u + r, 0) = b i (u, 0) := fun i u r => by
    simpa using (show Function.Periodic (fun u : ℝ => b i (u, 0)) 1
      from fun u => hb.2.1 i u 0).int_mul r u
  -- the marks of the parameters
  set B : Finset ℝ := {0, 1} ∪ (Finset.univ.image fun k => Int.fract (lo k)) ∪
    Finset.univ.image fun k => Int.fract (hi k) with hB
  have h0B : (0 : ℝ) ∈ B := by simp [hB]
  have h1B : (1 : ℝ) ∈ B := by simp [hB]
  have hB01 : ∀ y ∈ B, y ∈ Icc (0 : ℝ) 1 := fun y hy => by
    simp only [hB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with ((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · simp
    · simp
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let nx : ℝ → ℝ := fun x =>
    if h : (B.filter fun y => x < y).Nonempty then (B.filter fun y => x < y).min' h else 1
  have hnx : ∀ x, x < 1 → x < nx x ∧ nx x ∈ B ∧ ∀ y ∈ B, x < y → nx x ≤ y := by
    intro x hx
    have hne : (B.filter fun y => x < y).Nonempty := ⟨1, Finset.mem_filter.2 ⟨h1B, hx⟩⟩
    have hm := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    simp only [nx, dif_pos hne]
    exact ⟨hm.2, hm.1, fun y hy hxy => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, hxy⟩)⟩
  have hgap : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ B → ∃ x ∈ B, x < 1 ∧ x < s ∧ s < nx x := by
    intro s hs hsB
    have hne : (B.filter fun y => y < s).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨h0B, hs.1.lt_of_ne fun h => hsB (h ▸ h0B)⟩⟩
    have hm := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    set x := (B.filter fun y => y < s).max' hne
    have hx1 : x < 1 := hm.2.trans_le hs.2
    refine ⟨x, hm.1, hx1, hm.2, lt_of_not_ge fun hle => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · have hle' : nx x ≤ x := Finset.le_max' (B.filter fun y => y < s) _
        (Finset.mem_filter.2 ⟨(hnx x hx1).2.1, hlt⟩)
      linarith [(hnx x hx1).1]
    · exact hsB (heq ▸ (hnx x hx1).2.1)
  -- membership in `S` is constant on a gap
  have hconst : ∀ i x, x ∈ B → x < 1 → ∀ u ∈ Ioo x (nx x), ∀ v ∈ Ioo x (nx x),
      b i (u, 0) ∈ S → b i (v, 0) ∈ S := by
    intro i x hxB hx u hu v hv hmem
    obtain ⟨k, hk, r, h1, h2⟩ := (hpre i u).1 hmem
    have hno : ∀ w, w ∈ Ioo x (nx x) → Int.fract w ∈ B → False := by
      intro w hw hwB
      have hw0 : Int.fract w = w := Int.fract_eq_self.2
        ⟨by linarith [(hB01 x hxB).1, hw.1], by linarith [(hB01 _ (hnx x hx).2.1).2, hw.2]⟩
      rw [hw0] at hwB
      linarith [(hnx x hx).2.2 w hwB hw.1, hw.2]
    refine (hpre i v).2 ⟨k, hk, r, ?_, ?_⟩
    · by_contra hlt
      refine hno (lo k + r) ⟨hv.1.trans (not_le.1 hlt), h1.trans_lt hu.2⟩ ?_
      rw [Int.fract_add_intCast]
      simp [hB]
    · by_contra hlt
      refine hno (hi k + r) ⟨hu.1.trans_le h2, (not_le.1 hlt).trans hv.2⟩ ?_
      rw [Int.fract_add_intCast]
      simp [hB]
  -- the marked points are added to `S`
  set F : Set M := (fun q : Fin n × ℝ => b q.1 (q.2, 0)) '' (univ ×ˢ (B : Set ℝ)) with hF
  have hFfin : F.Finite := (finite_univ.prod B.finite_toSet).image _
  have hmark : ∀ i, ∀ x ∈ B, b i (x, 0) ∈ S ∪ F := fun i x hx =>
    Or.inr ⟨(i, x), ⟨mem_univ _, hx⟩, rfl⟩
  -- the gaps outside `S`
  let Γ := {q : Fin n × B // (q.2 : ℝ) < 1 ∧
    b q.1 (((q.2 : ℝ) + nx q.2) / 2, 0) ∉ S}
  let gi : Γ → Fin n := fun g => g.1.1
  let gx : Γ → ℝ := fun g => (g.1.2 : ℝ)
  let gy : Γ → ℝ := fun g => nx g.1.2
  have hgB : ∀ g, gx g ∈ B := fun g => g.1.2.2
  have hg01 : ∀ g, 0 ≤ gx g ∧ gx g < gy g ∧ gy g ≤ 1 := fun g =>
    ⟨(hB01 _ (hgB g)).1, (hnx _ g.2.1).1, (hB01 _ (hnx _ g.2.1).2.1).2⟩
  have hgS' : ∀ g, ∀ u ∈ Ioo (gx g) (gy g), b (gi g) (u, 0) ∉ S ∪ F := by
    intro g u hu
    rintro (h | ⟨⟨i, w⟩, ⟨-, hw⟩, hwe⟩)
    · exact g.2.2 (hconst _ _ (hgB g) g.2.1 u hu _ ⟨by linarith [(hg01 g).2.1],
        by linarith [(hg01 g).2.1]⟩ h)
    · obtain ⟨-, r, hr⟩ := IsBandFamily.eq_of_centre_eq hb hwe
      have hw01 := hB01 _ hw
      have hr0 : |(r : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hw01.1, hw01.2, hg01 g]
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hr0
      rw [hr0, Int.cast_zero, add_zero] at hr
      subst hr
      linarith [(hnx _ g.2.1).2.2 _ hw hu.1, hu.2]
  have hguniq : ∀ g g', gi g = gi g' → ∀ u, u ∈ Ioo (gx g) (gy g) → u ∈ Ioo (gx g') (gy g') →
      g = g' := by
    intro g g' hi u hu hu'
    have hx : gx g = gx g' := by
      rcases lt_trichotomy (gx g) (gx g') with h | h | h
      · linarith [(hnx _ g.2.1).2.2 _ (hgB g') h, hu.2, hu'.1]
      · exact h
      · linarith [(hnx _ g'.2.1).2.2 _ (hgB g) h, hu'.2, hu.1]
    exact Subtype.ext (Prod.ext hi (Subtype.ext hx))
  have hbcover : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, b i (s, 0) ∈ S ∪ F ∨
      ∃ g, gi g = i ∧ s ∈ Ioo (gx g) (gy g) := by
    intro i s hs
    by_cases hsB : s ∈ B
    · exact Or.inl (hmark i s hsB)
    obtain ⟨x, hxB, hx, h1, h2⟩ := hgap s hs hsB
    by_cases hm : b i ((x + nx x) / 2, 0) ∈ S
    · exact Or.inl (Or.inl (hconst i x hxB hx _ ⟨by linarith, by linarith⟩ s ⟨h1, h2⟩ hm))
    · exact Or.inr ⟨⟨(i, ⟨x, hxB⟩), hx, hm⟩, rfl, h1, h2⟩
  -- the gaps on the other family
  have hrun : ∀ g : Γ, ∃ (j : Fin m) (φ : ℝ → ℝ), Continuous φ ∧
      StrictMonoOn φ (Icc (gx g) (gy g)) ∧
      (∀ u, c j (φ u, 0) = b (gi g) (max (gx g) (min (gy g) u), 0)) ∧
      φ (gy g) ≤ φ (gx g) + 1 := fun g =>
    exists_reparam_of_runsAlong hb hc hbc (gi g) (hg01 g).2.1 (by linarith [hg01 g])
      fun u hu h => hgS' g u hu (Or.inl h)
  choose J φ hφc hφm hφe hφlen using hrun
  have hclamp : ∀ g, ∀ u ∈ Icc (gx g) (gy g), c (J g) (φ g u, 0) = b (gi g) (u, 0) :=
    fun g u hu => by rw [hφe, min_eq_right hu.2, max_eq_right hu.1]
  -- every point of the second family off `S ∪ F` is in the image of a gap
  have hccover : ∀ j s, c j (s, 0) ∉ S ∪ F → ∃ g, J g = j ∧ ∃ r : ℤ,
      s + r ∈ Ioo (φ g (gx g)) (φ g (gy g)) := by
    intro j s hs
    obtain ⟨i, ε, ρ, hε, -, hρ⟩ := hcb j s fun h => hs (Or.inl h)
    have hiu : b i (Int.fract (ρ s), 0) = c j (s, 0) := by
      rw [← hρ s ⟨by linarith, by linarith⟩, Int.fract, sub_eq_add_neg, ← Int.cast_neg, hbz]
    obtain ⟨g, hg, hu⟩ :=
      (hbcover i _ ⟨Int.fract_nonneg (ρ s), (Int.fract_lt_one _).le⟩).resolve_left (by rwa [hiu])
    have h1 := hclamp g _ (Ioo_subset_Icc_self hu)
    rw [hg, hiu] at h1
    obtain ⟨hj, r, hr⟩ := IsBandFamily.eq_of_centre_eq hc h1.symm
    refine ⟨g, hj.symm, r, ?_⟩
    rw [← hr]
    exact ⟨hφm g (left_mem_Icc.2 (hg01 g).2.1.le) (Ioo_subset_Icc_self hu) hu.1,
      hφm g (Ioo_subset_Icc_self hu) (right_mem_Icc.2 (hg01 g).2.1.le) hu.2⟩
  have hend : ∀ g, c (J g) (φ g (gx g), 0) ∈ S ∪ F ∧ c (J g) (φ g (gy g), 0) ∈ S ∪ F := fun g => by
    rw [hclamp g _ (left_mem_Icc.2 (hg01 g).2.1.le), hclamp g _ (right_mem_Icc.2 (hg01 g).2.1.le)]
    exact ⟨hmark _ _ (hgB g), hmark _ _ (hnx _ g.2.1).2.1⟩
  have hstart : ∀ j, ∃ t, c j (t, 0) ∈ S ∪ F := by
    intro j
    by_cases h : c j (0, 0) ∈ S ∪ F
    · exact ⟨0, h⟩
    · obtain ⟨g, rfl, -⟩ := hccover j 0 h
      exact ⟨_, (hend g).1⟩
  choose t ht using hstart
  -- an arc in `S ∪ F` of length at most one period lies in `S`
  have hinS : ∀ {p : ℕ} {d : Fin p → ℝ × ℝ → M} (hd : IsBandFamily I d) (i : Fin p) {u v : ℝ},
      u ≤ v → v ≤ u + 1 → (∀ s ∈ Ioo u v, d i (s, 0) ∈ S ∪ F) →
        arc (centre hd i) u v = f (d i (v, 0)) - f (d i (u, 0)) := by
    intro p d hd i u v huv hlen h
    rcases huv.eq_or_lt with rfl | hlt
    · rw [arc_self, sub_self]
    refine hf _ u v huv (mem_of_mem_union hS hFfin hlt (fun x hx y hy hxy => ?_) h)
    obtain ⟨-, r, hr⟩ := IsBandFamily.eq_of_centre_eq hd hxy
    have hr0 : |(r : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hr0
    rw [hr, hr0, Int.cast_zero, add_zero]
  -- the first family
  let w : Γ → (singularComplex ℤ M).opcycles 1 := fun g =>
    arc (centre hb (gi g)) (gx g) (gy g) - (f (b (gi g) (gy g, 0)) - f (b (gi g) (gx g, 0)))
  have hbsum : ∀ i, arc (centre hb i) 0 1 = ∑ g : {g : Γ // gi g = i}, w g := by
    intro i
    have h := sub_eq_sum_gaps (fun u => arc (centre hb i) 0 u - f (b i (u, 0)))
      (fun g : {g : Γ // gi g = i} => gx g) (fun g => gy g) (fun g => (hg01 g.1).2.1)
      Finset.univ (t := 0)
      (fun g _ g' _ u hu hu' => Subtype.ext (hguniq _ _ (g.2.trans g'.2.symm) u hu hu')) 1
      zero_le_one (fun g _ => ⟨(hg01 g.1).1, (hg01 g.1).2.2⟩) fun u v hu huv hv hk => ?_
    · have h1 := hbz i 0 1
      rw [Int.cast_one, zero_add] at h1
      rw [arc_self, h1, sub_sub_sub_cancel_right, sub_zero] at h
      rw [h]
      refine Finset.sum_congr rfl fun g _ => ?_
      obtain ⟨g, rfl⟩ := g
      simp only [w, ← arc_sub (centre hb (gi g)) 0 (gx g) (gy g)]
      abel
    · have h1 := hinS hb i huv (by linarith) fun s hs => (hbcover i s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).resolve_right fun ⟨g, hg, hsg⟩ => by
          rcases hk ⟨g, hg⟩ (Finset.mem_univ _) with h | h
          · linarith [hs.1, hsg.2]
          · linarith [hs.2, hsg.1]
      rw [← arc_sub _ 0] at h1
      rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub, h1, neg_sub]
  -- the second family, every gap moved into the period which begins at the start
  have hshift : ∀ j (r : ℤ) u v, arc (centre hc j) (u + r) (v + r) = arc (centre hc j) u v :=
    fun j r u v => (arc_comp (centre hc j) ⟨fun x => x + r, by fun_prop⟩ u v).symm.trans
      (congrArg (fun γ => arc γ u v) (ContinuousMap.ext fun x => hcz j x r))
  have hcsum : ∀ j, arc (centre hc j) 0 1 = ∑ g : {g : Γ // J g = j}, w g := by
    intro j
    set N : Γ → ℤ := fun g => ⌊φ g (gx g) - t j⌋ with hN
    have hlt : ∀ g, φ g (gx g) < φ g (gy g) := fun g =>
      hφm g (left_mem_Icc.2 (hg01 g).2.1.le) (right_mem_Icc.2 (hg01 g).2.1.le) (hg01 g).2.1
    have hcN : ∀ u (r : ℤ), c j (u - r, 0) = c j (u, 0) := fun u r => by
      rw [sub_eq_add_neg, ← Int.cast_neg, hcz]
    have hinside : ∀ g : {g : Γ // J g = j}, ∀ s ∈ Ioo (φ g.1 (gx g.1) - N g.1)
        (φ g.1 (gy g.1) - N g.1),
        ∃ u ∈ Ioo (gx g.1) (gy g.1), φ g.1 u = s + N g.1 ∧ b (gi g.1) (u, 0) = c j (s, 0) := by
      intro g s hs
      obtain ⟨u, hu, hφu⟩ := intermediate_value_Ioo (hg01 g.1).2.1.le (hφc g.1).continuousOn
        (show s + N g.1 ∈ Ioo (φ g.1 (gx g.1)) (φ g.1 (gy g.1)) from
          ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      refine ⟨u, hu, hφu, ?_⟩
      rw [← hclamp g.1 u (Ioo_subset_Icc_self hu), g.2, hφu, hcz]
    have hmem : ∀ g : {g : Γ // J g = j},
        t j ≤ φ g.1 (gx g.1) - N g.1 ∧ φ g.1 (gy g.1) - N g.1 ≤ t j + 1 := by
      intro g
      have h1 := Int.floor_le (φ g.1 (gx g.1) - t j)
      have h2 := Int.lt_floor_add_one (φ g.1 (gx g.1) - t j)
      refine ⟨by simp only [hN]; linarith, ?_⟩
      by_contra hgt
      obtain ⟨u, hu, -, hbu⟩ := hinside g (t j + 1)
        ⟨by simp only [hN]; linarith, not_le.1 hgt⟩
      refine hgS' g.1 u hu ?_
      rw [hbu, hc.2.1]
      exact ht j
    have h := sub_eq_sum_gaps (fun u => arc (centre hc j) (t j) u - f (c j (u, 0)))
      (fun g : {g : Γ // J g = j} => φ g.1 (gx g.1) - N g.1) (fun g => φ g.1 (gy g.1) - N g.1)
      (fun g => by linarith [hlt g.1]) Finset.univ (t := t j) ?_ (t j + 1) (by linarith)
      (fun g _ => hmem g) ?_
    · have h1 := hcz j (t j) 1
      have h2 : arc (centre hc j) (t j) (t j + 1) = arc (centre hc j) 0 1 := by
        have h3 := hshift j 1 0 (t j)
        rw [Int.cast_one, zero_add] at h3
        rw [← arc_sub _ 0, ← arc_add _ 0 1, h3, add_sub_cancel_right]
      rw [Int.cast_one] at h1
      rw [arc_self, h1, sub_sub_sub_cancel_right, sub_zero, h2] at h
      rw [h]
      refine Finset.sum_congr rfl fun g _ => ?_
      obtain ⟨g, rfl⟩ := g
      have h4 : arc (centre hc (J g)) (φ g (gx g) - N g) (φ g (gy g) - N g) =
          arc (centre hb (gi g)) (gx g) (gy g) := by
        have h5 := hshift (J g) (N g) (φ g (gx g) - N g) (φ g (gy g) - N g)
        rw [sub_add_cancel, sub_add_cancel] at h5
        rw [← h5]
        have h6 : (centre hc (J g)).comp ⟨φ g, hφc g⟩ =
            (centre hb (gi g)).comp ⟨fun u => max (gx g) (min (gy g) u), by fun_prop⟩ :=
          ContinuousMap.ext fun u => hφe g u
        have h7 := arc_comp (centre hc (J g)) ⟨φ g, hφc g⟩ (gx g) (gy g)
        rw [h6, arc_comp] at h7
        have h8 := (hg01 g).2.1.le
        simpa [h8] using h7.symm
      have h9 := hclamp g _ (left_mem_Icc.2 (hg01 g).2.1.le)
      have h10 := hclamp g _ (right_mem_Icc.2 (hg01 g).2.1.le)
      simp only [w]
      rw [← h4, ← arc_sub (centre hc (J g)) (t (J g)) (φ g (gx g) - N g), ← h9, ← h10, hcN, hcN]
      abel
    · intro g _ g' _ s hs hs'
      obtain ⟨u, hu, -, hbu⟩ := hinside g s hs
      obtain ⟨u', hu', -, hbu'⟩ := hinside g' s hs'
      obtain ⟨hii, r, hr⟩ := IsBandFamily.eq_of_centre_eq hb (hbu.trans hbu'.symm)
      have hr0 : |(r : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2, hg01 g.1, hg01 g'.1]
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hr0
      rw [hr0, Int.cast_zero, add_zero] at hr
      subst hr
      exact Subtype.ext (hguniq _ _ hii _ hu hu')
    · intro u v hu huv hv hk
      have h1 := hinS hc j huv (by linarith) fun s hs => by
        by_contra hsS
        obtain ⟨g, hg, r, hr⟩ := hccover j s hsS
        have hm := hmem ⟨g, hg⟩
        have hrN : r = N g := by
          have h1 : |((r - N g : ℤ) : ℝ)| < 1 := by
            push_cast
            rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, hm.1, hm.2, hs.1, hs.2]
          rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
          omega
        have hrN' : (r : ℝ) = N g := congrArg _ hrN
        rcases hk ⟨g, hg⟩ (Finset.mem_univ _) with h | h
        · linarith [hs.1, hr.2]
        · linarith [hs.2, hr.1]
      rw [← arc_sub _ (t j)] at h1
      rw [sub_eq_sub_iff_sub_eq_sub, ← neg_sub, h1, neg_sub]
  rw [Finset.sum_congr rfl fun i _ => hbsum i, Finset.sum_congr rfl fun j _ => hcsum j,
    Fintype.sum_fiberwise, Fintype.sum_fiberwise]

end FurtherTheory.SkeinHomology

end
