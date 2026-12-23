/-
Stellar subdivisions of geometric simplicial complexes at points of their simplices.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Lemmas.SimplicialComplex.LinearBijOn

/-!
# Stellar subdivision at a point

A point of the polyhedron of a complex has unique barycentric weights, supported on a face. A
downward closed family of finite sets of points on whose convex combinations the point determines
the weights is a complex. In this way the stellar subdivision of a complex at a point in the
relative interior of a face is a complex with the same polyhedron.

## Main definitions

* `Geometry.SimplicialComplex.weights`: the barycentric weights supported on the members of a
  family of sets.
* `Geometry.SimplicialComplex.starring`: the stellar subdivision at a point.

## Main results

* `Geometry.SimplicialComplex.injOn_weights`: barycentric weights on a complex are unique.
* `Geometry.SimplicialComplex.space_starring`: the subdivision has the same polyhedron.
* `Geometry.SimplicialComplex.bijOn_linearCombination_space`: a linear map carrying an abstract
  complex, one-to-one on its vertices, onto the faces of a complex is a bijection of polyhedra.
-/

open Finset Finsupp

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The barycentric weights supported on a member of the family `F`: nonnegative, of sum `1`. -/
def weights (F : Set (Finset E)) : Set (E →₀ ℝ) :=
  {c | c.support ∈ F ∧ (∀ v, 0 ≤ c v) ∧ linearCombination ℝ (fun _ => (1 : ℝ)) c = 1}

/-- A point lies in the convex hull of a finite set exactly when it is a combination with
nonnegative weights of sum `1` supported on the set. -/
theorem mem_convexHull_iff_exists_finsupp {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔ ∃ c : E →₀ ℝ, c.support ⊆ s ∧ (∀ v, 0 ≤ c v) ∧
      linearCombination ℝ (fun _ => (1 : ℝ)) c = 1 ∧ linearCombination ℝ id c = x := by
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw, h1, hx⟩
    refine ⟨indicator s fun a _ => w a, support_indicator_subset _ _, fun v => ?_, ?_, ?_⟩
    · by_cases hv : v ∈ s
      · rw [indicator_of_mem hv]; exact hw v hv
      · rw [indicator_of_notMem hv]
    all_goals
      rw [linearCombination_apply,
        sum_of_support_subset _ (support_indicator_subset s fun a _ => w a) _ (by simp)]
    · exact (sum_congr rfl fun a ha => by
        rw [indicator_of_mem ha, smul_eq_mul, mul_one]).trans h1
    · exact (sum_congr rfl fun a ha => by rw [indicator_of_mem ha, id]).trans hx
  · rintro ⟨c, hc, h0, h1, hx⟩
    refine ⟨c, fun v _ => h0 v, ?_, ?_⟩
    · refine Eq.trans ?_ h1
      rw [linearCombination_apply, sum_of_support_subset c hc _ (by simp)]
      simp
    · rw [← hx, linearCombination_apply, sum_of_support_subset c hc _ (by simp)]
      rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- Weights of sum `1` are not all zero. -/
theorem support_nonempty_of_weight_sum {c : E →₀ ℝ}
    (h : linearCombination ℝ (fun _ => (1 : ℝ)) c = 1) : c.support.Nonempty :=
  support_nonempty_iff.2 fun h0 => by simp [h0] at h

/-- The weights of a point of a face are weights on the complex. -/
theorem mem_weights_of_support_subset {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {c : E →₀ ℝ} (hc : c.support ⊆ s) (h0 : ∀ v, 0 ≤ c v)
    (h1 : linearCombination ℝ (fun _ => (1 : ℝ)) c = 1) : c ∈ weights K.faces :=
  ⟨K.down_closed hs hc (support_nonempty_of_weight_sum h1), h0, h1⟩

/-- The polyhedron is the set of values of the weights. -/
theorem mem_space_iff_exists_weights {K : SimplicialComplex ℝ E} {x : E} :
    x ∈ K.space ↔ ∃ c ∈ weights K.faces, linearCombination ℝ id c = x := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨c, hc, h0, h1, hx⟩ := mem_convexHull_iff_exists_finsupp.1 hx
    exact ⟨c, mem_weights_of_support_subset hs hc h0 h1, hx⟩
  · rintro ⟨c, ⟨hc, h0, h1⟩, hx⟩
    exact ⟨c.support, hc, mem_convexHull_iff_exists_finsupp.2 ⟨c, subset_rfl, h0, h1, hx⟩⟩

/-- **Barycentric weights are unique** on a complex. -/
theorem injOn_weights (K : SimplicialComplex ℝ E) :
    Set.InjOn (linearCombination ℝ id) (weights K.faces) := by
  classical
  rintro c ⟨hc, hc0, hc1⟩ d ⟨hd, hd0, hd1⟩ h
  have hmem : linearCombination ℝ id c ∈
      convexHull ℝ ((c.support : Set E) ∩ (d.support : Set E)) :=
    K.inter_subset_convexHull hc hd
      ⟨mem_convexHull_iff_exists_finsupp.2 ⟨c, subset_rfl, hc0, hc1, rfl⟩,
        mem_convexHull_iff_exists_finsupp.2 ⟨d, subset_rfl, hd0, hd1, h.symm⟩⟩
  rw [← Finset.coe_inter] at hmem
  obtain ⟨e, he, he0, he1, hex⟩ := mem_convexHull_iff_exists_finsupp.1 hmem
  have aux : ∀ {c' : E →₀ ℝ}, c'.support ∈ K.faces →
      linearCombination ℝ (fun _ => (1 : ℝ)) c' = 1 → e.support ⊆ c'.support →
      linearCombination ℝ id c' = linearCombination ℝ id e → c' = e := by
    intro c' hc' h1' hsub hval
    ext v
    by_cases hv : v ∈ c'.support
    · have key := affineIndependent_iff.1 (K.indep hc') univ (fun a => (c' - e) (a : E)) ?_ ?_
        ⟨v, hv⟩ (mem_univ _)
      · exact sub_eq_zero.1 (by simpa using key)
      · have : linearCombination ℝ (fun _ => (1 : ℝ)) (c' - e) = 0 := by
          rw [map_sub, h1', he1, sub_self]
        rw [linearCombination_apply,
          sum_of_support_subset (c' - e)
            (support_sub.trans (union_subset subset_rfl hsub)) _ (by simp)] at this
        simpa [← Finset.sum_coe_sort c'.support] using this
      · have : linearCombination ℝ id (c' - e) = 0 := by rw [map_sub, hval, sub_self]
        rw [linearCombination_apply,
          sum_of_support_subset (c' - e)
            (support_sub.trans (union_subset subset_rfl hsub)) _ (by simp)] at this
        simpa [← Finset.sum_coe_sort c'.support] using this
    · rw [notMem_support_iff.1 hv, notMem_support_iff.1 fun h => hv (hsub h)]
  rw [aux hc hc1 (he.trans inter_subset_left) hex.symm,
    aux hd hd1 (he.trans inter_subset_right) (h.symm.trans hex.symm)]

/-- A downward closed family of finite sets of points on whose weights the value is injective is
a complex. -/
def ofInjOnWeights (P : PreAbstractSimplicialComplex E)
    (h : Set.InjOn (linearCombination ℝ id) (weights P.faces)) : SimplicialComplex ℝ E where
  toPreAbstractSimplicialComplex := P
  indep {s} hs := by
    classical
    rw [affineIndependent_iff]
    intro t w hw hwv
    by_contra hne
    push Not at hne
    let p : E →₀ ℝ := ∑ i ∈ t, Finsupp.single (i : E) (max (w i) 0)
    let q : E →₀ ℝ := ∑ i ∈ t, Finsupp.single (i : E) (max (-w i) 0)
    set P' := ∑ i ∈ t, max (w i) 0 with hP'
    have hQ : ∑ i ∈ t, max (-w i) 0 = P' := by
      rw [hP', eq_comm, ← sub_eq_zero, ← sum_sub_distrib]
      refine Eq.trans ?_ hw
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (w i) 0 with hi | hi
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.2 hi)]; ring
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.2 hi)]; ring
    have happ : ∀ (g : s → ℝ) (i : s), i ∈ t →
        (∑ j ∈ t, Finsupp.single (j : E) (g j)) (i : E) = g i := by
      intro g i hi
      rw [finsetSum_apply, sum_eq_single_of_mem i hi fun j _ hji =>
        single_eq_of_ne fun e => hji (Subtype.ext e.symm)]
      simp
    have hval : linearCombination ℝ id p = linearCombination ℝ id q := by
      rw [← sub_eq_zero, ← map_sub, ← sum_sub_distrib, map_sum]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) hwv
      rcases le_total (w i) 0 with hi | hi <;> simp [hi]
    have hpos : 0 < P' := by
      refine (sum_nonneg fun i _ => le_max_right (w i) 0).lt_of_ne fun h0 => ?_
      obtain ⟨i, hi, hwi⟩ := hne
      have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => le_max_right (w i) 0).1 h0.symm i hi
      have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => le_max_right (-w i) 0).1
        (hQ.trans h0.symm) i hi
      rcases lt_trichotomy (w i) 0 with hlt | heq | hgt
      · rw [max_eq_left (neg_pos.2 hlt).le] at h2; exact hwi (neg_eq_zero.1 h2)
      · exact hwi heq
      · rw [max_eq_left hgt.le] at h1; exact hwi h1
    have hmem : ∀ g : s → ℝ, (∀ i, 0 ≤ g i) → ∑ i ∈ t, g i = P' →
        P'⁻¹ • (∑ i ∈ t, Finsupp.single (i : E) (g i)) ∈ weights P.faces := by
      intro g hg hsum
      have h1 : linearCombination ℝ (fun _ => (1 : ℝ))
          (P'⁻¹ • ∑ i ∈ t, Finsupp.single (i : E) (g i)) = 1 := by
        simp [hsum, hpos.ne']
      refine ⟨(P.isRelLowerSet_faces hs).2 (support_smul.trans (support_finsetSum.trans
        (biUnion_subset.2 fun i _ => support_single_subset.trans (singleton_subset_iff.2 i.2))))
        (support_nonempty_of_weight_sum h1), fun v => ?_, h1⟩
      simp only [Finsupp.smul_apply, finsetSum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hpos.le)
        (sum_nonneg fun i _ => by rw [single_apply]; split <;> simp [hg])
    have heq := h (hmem _ (fun i => le_max_right (w i) 0) rfl)
      (hmem _ (fun i => le_max_right (-w i) 0) hQ) (by rw [map_smul, map_smul, hval])
    obtain ⟨i, hi, hwi⟩ := hne
    have := DFunLike.congr_fun heq (i : E)
    rw [Finsupp.smul_apply, Finsupp.smul_apply, happ _ i hi, happ _ i hi, smul_eq_mul, smul_eq_mul,
      mul_right_inj' (inv_ne_zero hpos.ne')] at this
    rcases le_total (w i) 0 with hi' | hi' <;> simp [hi'] at this <;> exact hwi (by linarith)
  inter_subset_convexHull {s t} hs ht := by
    classical
    rintro x ⟨hxs, hxt⟩
    obtain ⟨c, hc, hc0, hc1, hcx⟩ := mem_convexHull_iff_exists_finsupp.1 hxs
    obtain ⟨d, hd, hd0, hd1, hdx⟩ := mem_convexHull_iff_exists_finsupp.1 hxt
    have hcd : c = d := h
      ⟨(P.isRelLowerSet_faces hs).2 hc (support_nonempty_of_weight_sum hc1), hc0, hc1⟩
      ⟨(P.isRelLowerSet_faces ht).2 hd (support_nonempty_of_weight_sum hd1), hd0, hd1⟩
      (hcx.trans hdx.symm)
    rw [← Finset.coe_inter]
    exact mem_convexHull_iff_exists_finsupp.2
      ⟨c, subset_inter hc (hcd ▸ hd), hc0, hc1, hcx⟩

section Starring

variable [DecidableEq E] (K : SimplicialComplex ℝ E) {l : E →₀ ℝ} (hl : l ∈ weights K.faces)

/-- Only the faces containing the support of the weights contain their value as a vertex. -/
theorem support_subset_of_value_mem {t : Finset E} (hl : l ∈ weights K.faces) (ht : t ∈ K.faces)
    (h : linearCombination ℝ id l ∈ t) : l.support ⊆ t := by
  have hv : Finsupp.single (linearCombination ℝ id l) (1 : ℝ) ∈ weights K.faces :=
    mem_weights_of_support_subset ht
      (support_single_subset.trans (singleton_subset_iff.2 h))
      (fun v => by rw [single_apply]; split <;> norm_num) (by simp)
  have he : l = Finsupp.single (linearCombination ℝ id l) 1 :=
    K.injOn_weights hl hv (by simp)
  rw [he]
  exact support_single_subset.trans (singleton_subset_iff.2 h)

/-- The faces of the stellar subdivision of `K` at the value of the weights `l`, as an abstract
complex: those not containing the carrier of `l`, and the cone on the boundary of its star. -/
def starringFaces (K : SimplicialComplex ℝ E) (l : E →₀ ℝ) : PreAbstractSimplicialComplex E where
  faces := {t | t ∈ K.faces ∧ ¬ l.support ⊆ t} ∪
    insert (linearCombination ℝ id l) '' {u | ¬ l.support ⊆ u ∧ u ∪ l.support ∈ K.faces}
  isRelLowerSet_faces := by
    rintro s (⟨hs, hls⟩ | ⟨u, ⟨hlu, hu⟩, rfl⟩)
    · exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht =>
        Or.inl ⟨K.down_closed hs hts ht, fun h => hls (h.trans hts)⟩⟩
    · refine ⟨insert_nonempty _ _, fun t hts ht => ?_⟩
      set b := linearCombination ℝ id l
      have hsub : t.erase b ⊆ u := subset_insert_iff.1 hts
      by_cases hb : b ∈ t
      · refine Or.inr ⟨t.erase b, ⟨fun h => hlu (h.trans hsub), K.down_closed hu
          (union_subset_union_left hsub) ?_⟩, insert_erase hb⟩
        rcases l.support.eq_empty_or_nonempty with h | h
        · exact absurd (h ▸ empty_subset u) hlu
        · exact h.mono subset_union_right
      · rw [erase_eq_of_notMem hb] at hsub
        exact Or.inl ⟨K.down_closed hu (hsub.trans subset_union_left) ht,
          fun h => hlu (h.trans hsub)⟩

include hl

/-- The coefficient of the new point and the weights of the old complex determine each other. -/
theorem starringFaces_weights_iff {d : E →₀ ℝ} (hd : d ∈ weights (starringFaces K l).faces) :
    d.erase (linearCombination ℝ id l) + d (linearCombination ℝ id l) • l ∈ weights K.faces ∧
      linearCombination ℝ id
          (d.erase (linearCombination ℝ id l) + d (linearCombination ℝ id l) • l) =
        linearCombination ℝ id d ∧
      ∃ v ∈ l.support, d.erase (linearCombination ℝ id l) v = 0 := by
  obtain ⟨hs, h0, h1⟩ := hd
  set b := linearCombination ℝ id l
  obtain ⟨hls, hl0, hl1⟩ := hl
  have hde : d.erase b + Finsupp.single b (d b) = d := erase_add_single b d
  have hsum : linearCombination ℝ (fun _ => (1 : ℝ)) (d.erase b + d b • l) = 1 := by
    refine Eq.trans ?_ h1
    conv_rhs => rw [← hde]
    simp [hl1]
  have hnn : ∀ v, 0 ≤ (d.erase b + d b • l) v := by
    intro v
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.erase_apply]
    split
    · simpa using mul_nonneg (h0 b) (hl0 v)
    · exact add_nonneg (h0 v) (mul_nonneg (h0 b) (hl0 v))
  have hval : linearCombination ℝ id (d.erase b + d b • l) = linearCombination ℝ id d := by
    conv_rhs => rw [← hde]
    simp [b]
  have hne : l.support.Nonempty := support_nonempty_of_weight_sum hl1
  rcases hs with ⟨ht, hlt⟩ | ⟨u, ⟨hlu, hu⟩, hs⟩
  · obtain ⟨v, hv, hvt⟩ := not_subset.1 hlt
    have hb : d b = 0 := notMem_support_iff.1 fun hb =>
      hlt (K.support_subset_of_value_mem ⟨hls, hl0, hl1⟩ ht hb)
    refine ⟨mem_weights_of_support_subset ht ?_ hnn hsum, hval, v, hv, ?_⟩
    · rw [hb, zero_smul, add_zero, support_erase]
      exact erase_subset _ _
    · rw [← notMem_support_iff, support_erase]
      exact fun h => hvt (mem_of_mem_erase h)
  · obtain ⟨v, hv, hvu⟩ := not_subset.1 hlu
    have hsub : (d.erase b).support ⊆ u := by
      rw [support_erase, ← hs]
      exact erase_insert_subset _ _
    exact ⟨mem_weights_of_support_subset hu (support_add.trans (union_subset_union hsub
      support_smul)) hnn hsum, hval, v, hv, notMem_support_iff.1 fun h => hvu (hsub h)⟩

/-- The weights on the subdivision are determined by their value. -/
theorem injOn_weights_starringFaces :
    Set.InjOn (linearCombination ℝ id) (weights (starringFaces K l).faces) := by
  intro d hd e he h
  set b := linearCombination ℝ id l
  obtain ⟨hdK, hdv, v, hv, hdv0⟩ := K.starringFaces_weights_iff hl hd
  obtain ⟨heK, hev, w, hw, hew0⟩ := K.starringFaces_weights_iff hl he
  have hce := K.injOn_weights hdK heK (hdv.trans (h.trans hev.symm))
  have hpos : ∀ u ∈ l.support, 0 < l u := fun u hu =>
    (hl.2.1 u).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.1 hu))
  have hnn : ∀ {d : E →₀ ℝ}, (∀ u, 0 ≤ d u) → ∀ u, 0 ≤ d.erase b u := fun h0 u => by
    rw [Finsupp.erase_apply]; split <;> simp [h0]
  have key : d b = e b := by
    have h1 := DFunLike.congr_fun hce v
    have h2 := DFunLike.congr_fun hce w
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1 h2
    change d.erase b v = 0 at hdv0
    change e.erase b w = 0 at hew0
    rw [hdv0] at h1
    rw [hew0] at h2
    nlinarith [hpos v hv, hpos w hw, hnn he.2.1 v, hnn hd.2.1 w]
  rw [← erase_add_single b d, ← erase_add_single b e, key]
  rw [key] at hce
  rw [add_right_cancel hce]

/-- The stellar subdivision of `K` at the value of the weights `l`. -/
def starring : SimplicialComplex ℝ E :=
  ofInjOnWeights (starringFaces K l) (K.injOn_weights_starringFaces hl)

omit hl in
/-- The subdivision of a finite complex is finite. -/
theorem finite_faces_starring (hK : K.faces.Finite) (hl : l ∈ weights K.faces) :
    (K.starring hl).faces.Finite := by
  refine (hK.sep _).union ((Set.Finite.subset
    (hK.biUnion fun s _ => s.powerset.finite_toSet) ?_).image _)
  rintro u ⟨-, hu⟩
  exact Set.mem_biUnion hu (mem_powerset.2 subset_union_left)

/-- Each simplex of the subdivision lies in a simplex of the complex. -/
theorem exists_convexHull_subset_of_mem_starring {t : Finset E}
    (ht : t ∈ (K.starring hl).faces) :
    ∃ s ∈ K.faces, convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s : Set E) := by
  rcases ht with ⟨ht, -⟩ | ⟨u, ⟨-, hu⟩, rfl⟩
  · exact ⟨t, ht, subset_rfl⟩
  · refine ⟨_, hu, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    rw [Finset.coe_insert]
    rintro x (rfl | hx)
    · exact convexHull_mono (coe_subset.2 subset_union_right)
        (mem_convexHull_iff_exists_finsupp.2 ⟨l, subset_rfl, hl.2.1, hl.2.2, rfl⟩)
    · exact subset_convexHull ℝ _ (coe_subset.2 subset_union_left hx)

/-- **The stellar subdivision has the same polyhedron.** -/
theorem space_starring : (K.starring hl).space = K.space := by
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨s, hs, hts⟩ := K.exists_convexHull_subset_of_mem_starring hl ht
    exact K.convexHull_subset_space hs (hts hxt)
  obtain ⟨c, ⟨hc, hc0, hc1⟩, rfl⟩ := mem_space_iff_exists_weights.1 hx
  set b := linearCombination ℝ id l with hb
  have hne : l.support.Nonempty := support_nonempty_of_weight_sum hl.2.2
  obtain ⟨v, hv, hmin⟩ := l.support.exists_min_image (fun u => c u / l u) hne
  set m := c v / l v with hm
  have hpos : ∀ u ∈ l.support, 0 < l u := fun u hu =>
    (hl.2.1 u).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.1 hu))
  have hm0 : 0 ≤ m := div_nonneg (hc0 v) (hl.2.1 v)
  have hnn : ∀ u, 0 ≤ (c - m • l) u := by
    intro u
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_nonneg]
    by_cases hu : u ∈ l.support
    · exact (le_div_iff₀ (hpos u hu)).1 (hmin u hu)
    · rw [notMem_support_iff.1 hu, mul_zero]; exact hc0 u
  have hv0 : (c - m • l) v = 0 := by simp [hm, (hpos v hv).ne']
  have h1 : linearCombination ℝ (fun _ => (1 : ℝ))
      (c - m • l + Finsupp.single b m) = 1 := by
    simp only [map_add, map_sub, map_smul, hc1, hl.2.2, linearCombination_single]
    simp
  refine mem_space_iff_exists_weights.2
    ⟨c - m • l + Finsupp.single b m, ⟨?_, fun u => ?_, h1⟩, by simp [hb]⟩
  · rcases hm0.eq_or_lt with hm' | hm'
    · rw [← hm'] at h1 hv0 ⊢
      simp only [zero_smul, sub_zero, Finsupp.single_zero, add_zero] at h1 hv0 ⊢
      exact Or.inl ⟨hc, fun h => notMem_support_iff.2 hv0 (h hv)⟩
    · have hlc : l.support ⊆ c.support := fun u hu => Finsupp.mem_support_iff.2 fun h => by
        have := hmin u hu
        rw [h, zero_div] at this
        exact absurd (hm ▸ this) hm'.not_ge
      have hsub : (c - m • l).support ⊆ c.support :=
        support_sub.trans (union_subset subset_rfl (support_smul.trans hlc))
      have hbn : b ∉ (c - m • l).support := fun h => by
        have hlb := K.support_subset_of_value_mem hl (t := {b})
          (K.down_closed hc (singleton_subset_iff.2 (hsub h)) (singleton_nonempty _))
          (mem_singleton_self _)
        rw [mem_singleton.1 (hlb hv)] at hv0
        exact Finsupp.mem_support_iff.1 h hv0
      refine Or.inr ⟨(c - m • l).support,
        ⟨fun h => notMem_support_iff.2 hv0 (h hv), ?_⟩, ?_⟩
      · exact K.down_closed hc (union_subset hsub hlc) (hne.mono subset_union_right)
      · rw [support_add_eq, support_single _ hm'.ne', insert_eq, union_comm]
        rw [support_single _ hm'.ne']
        exact disjoint_singleton_right.2 hbn
  · rw [Finsupp.add_apply]
    refine add_nonneg (hnn u) ?_
    rw [single_apply]
    split <;> simp [hm0]

end Starring

/-- A linear map that carries the faces of an abstract complex, one-to-one on its vertices, onto
the faces of a geometric complex carries its standard realisation bijectively onto the
polyhedron. -/
theorem bijOn_linearCombination_space {κ : Type*} [DecidableEq κ] [DecidableEq E]
    (P : PreAbstractSimplicialComplex κ) (φ : κ → E) (K : SimplicialComplex ℝ E)
    (hinj : Set.InjOn φ {i | {i} ∈ P.faces})
    (hK : K.faces = (fun s => s.image φ) '' P.faces) :
    Set.BijOn (linearCombination ℝ φ) (onFinsupp (𝕜 := ℝ) P).space K.space := by
  classical
  have hX : ∀ s ∈ P.faces, Set.InjOn φ (s : Set κ) := fun s hs =>
    hinj.mono fun i hi =>
      (P.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hi) (singleton_nonempty i)
  have himg : ∀ s : Finset κ, linearCombination ℝ φ '' convexHull ℝ
      (↑(s.image fun i => Finsupp.single i (1 : ℝ)) : Set (κ →₀ ℝ)) =
        convexHull ℝ (↑(s.image φ) : Set E) := fun s => by
    rw [LinearMap.image_convexHull, ← Finset.coe_image, Finset.image_image]
    congr 2
    exact image_congr fun i _ => by simp
  have hspace : linearCombination ℝ φ '' (onFinsupp (𝕜 := ℝ) P).space = K.space := by
    ext y
    simp only [Set.mem_image, mem_space_iff]
    constructor
    · rintro ⟨x, ⟨t, ⟨s, hs, rfl⟩, hx⟩, rfl⟩
      exact ⟨_, hK.symm ▸ Set.mem_image_of_mem _ hs, himg s ▸ Set.mem_image_of_mem _ hx⟩
    · rintro ⟨t, ht, hy⟩
      rw [hK] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      rw [← himg] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨_, ⟨s, hs, rfl⟩, hx⟩, rfl⟩
  refine hspace ▸ Set.InjOn.bijOn_image ?_
  intro x hx y hy h
  have key : ∀ x ∈ (onFinsupp (𝕜 := ℝ) P).space, ∃ s ∈ P.faces, x.support ⊆ s ∧
      x.mapDomain φ ∈ weights K.faces ∧
        linearCombination ℝ id (x.mapDomain φ) = linearCombination ℝ φ x := by
    intro x hx
    obtain ⟨t, ⟨s, hs, rfl⟩, hxs⟩ := mem_space_iff.1 hx
    rw [Finset.coe_image] at hxs
    obtain ⟨w, hw0, hw1, hwx⟩ := by
      rw [← Finset.coe_image] at hxs
      exact Finset.mem_convexHull'.1 hxs
    rw [sum_image fun i _ j _ e => Finsupp.single_left_injective one_ne_zero e] at hw1 hwx
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at hwx
    set g : κ → ℝ := fun i => w (Finsupp.single i 1) with hg
    have hxdef : x = ∑ i ∈ s, Finsupp.single i (g i) := hwx.symm
    have hmd : x.mapDomain φ = ∑ i ∈ s, Finsupp.single (φ i) (g i) := by
      rw [hxdef, mapDomain_finsetSum]
      simp
    refine ⟨s, hs, ?_, ?_, by simp [linearCombination_mapDomain]⟩
    · rw [hxdef]
      exact support_finsetSum.trans (biUnion_subset.2 fun i hi =>
        support_single_subset.trans (singleton_subset_iff.2 hi))
    · rw [hmd]
      refine mem_weights_of_support_subset (hK.symm ▸ Set.mem_image_of_mem _ hs)
        (support_finsetSum.trans (biUnion_subset.2 fun i hi =>
          support_single_subset.trans (singleton_subset_iff.2 (mem_image_of_mem φ hi))))
        (fun v => ?_) ?_
      · rw [finsetSum_apply]
        exact sum_nonneg fun i hi => by
          rw [single_apply]; split
          · exact hw0 _ (mem_image_of_mem _ hi)
          · rfl
      · simpa [hg] using hw1
  obtain ⟨s, hs, hxs, hxw, hxv⟩ := key x hx
  obtain ⟨t, ht, hyt, hyw, hyv⟩ := key y hy
  have hxy := K.injOn_weights hxw hyw (hxv.trans (h.trans hyv.symm))
  refine mapDomain_injOn {i | {i} ∈ P.faces} hinj ?_ ?_ hxy
  · exact fun i hi => (P.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 (hxs hi))
      (singleton_nonempty i)
  · exact fun i hi => (P.isRelLowerSet_faces ht).2 (singleton_subset_iff.2 (hyt hi))
      (singleton_nonempty i)

end Geometry.SimplicialComplex
