/-
The subdivision of a simplicial complex at an inner point of an edge.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric

/-!
# Subdividing a simplicial complex at an inner point of an edge

Let `a ≠ b` be points of a real vector space `E` and `0 < θ < 1`, and let `p` be the point
`AffineMap.lineMap a b θ` of the open segment from `a` to `b`. For a simplicial complex `K` in `E`
the complex `K.splitEdge hab h0 h1` is the stellar subdivision of `K` at the edge `{a, b}` with
the new vertex `p`: each face that contains both `a` and `b` is cut in two along `p`.

It is built from the standard realisation of an abstract complex on `Option E`
(`Geometry.SimplicialComplex.abstractSplitEdge`, the new vertex is `none`), as its image under the
linear map that sends the basis vector of `some v` to `v` and that of `none` to `p`.

* `Geometry.SimplicialComplex.space_splitEdge`: the polyhedron does not change.
* `Geometry.SimplicialComplex.finite_faces_splitEdge`: finitely many faces stay finitely many.
* `Geometry.SimplicialComplex.exists_of_mem_faces_splitEdge`: each face of the subdivision is
  `t` or `insert p t` for a subset `t` of a face `s` of `K` that does not contain both `a` and
  `b`; in the second case `s` contains `a` and `b`.
* `Geometry.SimplicialComplex.exists_convexHull_subset_of_mem_faces_splitEdge`: each face of the
  subdivision lies in the convex hull of a face of `K`.

The file rests on Mathlib and on lemma files of this folder alone.
-/

open Set

namespace Geometry.SimplicialComplex

section Abstract

variable {ι : Type*} [DecidableEq ι]

/-- The abstract complex on `Option ι` obtained from the abstract complex `P` on `ι` by starring
the edge `{a, b}` at the new vertex `none`: its faces are the faces of `P` that do not contain
both `a` and `b`, and the sets `t ∪ {none}` for `t` not containing both `a` and `b` such that
`t ∪ {a, b}` is a face of `P`. -/
def abstractSplitEdge (P : PreAbstractSimplicialComplex ι) (a b : ι) :
    PreAbstractSimplicialComplex (Option ι) where
  faces := {u | u.Nonempty ∧ ¬ ({a, b} ⊆ Finset.eraseNone u) ∧
    (none ∈ u → Finset.eraseNone u ∪ {a, b} ∈ P.faces) ∧
    (none ∉ u → Finset.eraseNone u ∈ P.faces)}
  isRelLowerSet_faces := by
    rintro u ⟨hne, hab, h1, h2⟩
    refine ⟨hne, fun v hvu hv => ⟨hv, fun h => hab (h.trans (Finset.eraseNone.monotone hvu)),
      fun hn => ?_, fun hn => ?_⟩⟩
    · exact (P.isRelLowerSet_faces (h1 (hvu hn))).2
        (Finset.union_subset_union_left (Finset.eraseNone.monotone hvu))
        ((Finset.insert_nonempty a {b}).mono Finset.subset_union_right)
    · have hv' : (Finset.eraseNone v).Nonempty := by
        obtain ⟨o, ho⟩ := hv
        cases o with
        | none => exact absurd ho hn
        | some i => exact ⟨i, Finset.mem_eraseNone.2 ho⟩
      by_cases hu : none ∈ u
      · exact (P.isRelLowerSet_faces (h1 hu)).2
          ((Finset.eraseNone.monotone hvu).trans Finset.subset_union_left) hv'
      · exact (P.isRelLowerSet_faces (h2 hu)).2 (Finset.eraseNone.monotone hvu) hv'

/-- The faces of the complex with the edge `{a, b}` split, spelled out: a nonempty set of old
vertices and possibly the new one whose old vertices do not contain both `a` and `b` and form,
with `a` and `b` added when the new vertex is present, a face of the given complex. -/
theorem mem_faces_abstractSplitEdge {P : PreAbstractSimplicialComplex ι} {a b : ι}
    {u : Finset (Option ι)} :
    u ∈ (abstractSplitEdge P a b).faces ↔ u.Nonempty ∧ ¬ ({a, b} ⊆ Finset.eraseNone u) ∧
      (none ∈ u → Finset.eraseNone u ∪ {a, b} ∈ P.faces) ∧
      (none ∉ u → Finset.eraseNone u ∈ P.faces) :=
  Iff.rfl

/-- Starring an edge of a complex with finitely many faces gives finitely many faces. -/
theorem finite_faces_abstractSplitEdge {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite)
    (a b : ι) : (abstractSplitEdge P a b).faces.Finite := by
  have hfin : (insert ∅ P.faces).Finite := hP.insert ∅
  refine ((hfin.image fun t => t.map Function.Embedding.some).union
    (hfin.image fun t => Finset.insertNone t)).subset ?_
  rintro u ⟨-, -, h1, h2⟩
  by_cases hu : none ∈ u
  · refine Or.inr ⟨Finset.eraseNone u, ?_, ?_⟩
    · rcases (Finset.eraseNone u).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr ((P.isRelLowerSet_faces (h1 hu)).2 Finset.subset_union_left h)
    · show Finset.insertNone (Finset.eraseNone u) = u
      rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hu]
  · refine Or.inl ⟨Finset.eraseNone u, Or.inr (h2 hu), ?_⟩
    show (Finset.eraseNone u).map Function.Embedding.some = u
    rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem hu]

/-- The linear map from `Option ι →₀ ℝ` to `ι →₀ ℝ` that sends the basis vector of `some i` to
the basis vector of `i`, and the basis vector of `none` to the point that divides the segment
between the basis vectors of `a` and of `b` in the ratio `θ : 1 - θ`. -/
noncomputable def splitMap (a b : ι) (θ : ℝ) : (Option ι →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun o : Option ι =>
    o.elim (Finsupp.single a (1 - θ) + Finsupp.single b θ) fun i => Finsupp.single i 1

omit [DecidableEq ι] in
/-- The split map sends a point to its old coordinates plus its coordinate at the new vertex
times the point of the edge with parameter `θ`. -/
theorem splitMap_eq (a b : ι) (θ : ℝ) (y : Option ι →₀ ℝ) :
    splitMap a b θ y = y none • (Finsupp.single a (1 - θ) + Finsupp.single b θ) + y.some := by
  rw [splitMap, Finsupp.linearCombination_option]
  congr 1
  rw [Finsupp.linearCombination_apply]
  simp only [Function.comp_apply, Option.elim_some, Finsupp.smul_single_one]
  exact Finsupp.sum_single _

omit [DecidableEq ι] in
/-- The split map sends the new vertex, with weight `c`, to `c` times the point of the edge
with parameter `θ`. -/
@[simp]
theorem splitMap_single_none (a b : ι) (θ c : ℝ) :
    splitMap a b θ (Finsupp.single none c) =
      c • (Finsupp.single a (1 - θ) + Finsupp.single b θ) := by
  simp [splitMap]

omit [DecidableEq ι] in
/-- The split map fixes the old vertices, with their weights. -/
@[simp]
theorem splitMap_single_some (a b i : ι) (θ c : ℝ) :
    splitMap a b θ (Finsupp.single (some i) c) = Finsupp.single i c := by
  simp [splitMap]

/-- The coordinates of the image of a point under the split map: the old coordinate, plus the
coordinate at the new vertex times `1 - θ` at `a` and times `θ` at `b`. -/
theorem splitMap_apply (a b : ι) (θ : ℝ) (y : Option ι →₀ ℝ) (i : ι) :
    splitMap a b θ y i =
      y (some i) + y none * ((if i = a then 1 - θ else 0) + if i = b then θ else 0) := by
  rw [splitMap_eq]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, Finsupp.some_apply, eq_comm (a := i)]
  exact add_comm _ _

omit [DecidableEq ι] in
/-- The map does not change the sum of the coordinates. -/
theorem coordSum_splitMap (a b : ι) (θ : ℝ) (y : Option ι →₀ ℝ) :
    coordSum ι (splitMap a b θ y) = coordSum (Option ι) y := by
  rw [splitMap_eq, map_add, map_smul, map_add, coordSum_single, coordSum_single]
  rw [coordSum, coordSum, Finsupp.linearCombination_option]
  simp only [smul_eq_mul, Function.comp_def]
  ring

variable {P : PreAbstractSimplicialComplex ι} {a b : ι} {θ : ℝ}

/-- The map takes the polyhedron of the standard realisation of the starred complex into that of
the complex. -/
theorem splitMap_mem_space (h0 : 0 < θ) (h1 : θ < 1) {y : Option ι →₀ ℝ}
    (hy : y ∈ (onFinsupp (𝕜 := ℝ) (abstractSplitEdge P a b)).space) :
    splitMap a b θ y ∈ (onFinsupp (𝕜 := ℝ) P).space := by
  obtain ⟨hnn, hsum, -, -, hs1, hs2⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
  have hz : ∀ i, 0 ≤ splitMap a b θ y i := fun i => by
    rw [splitMap_apply]
    have h3 : (0 : ℝ) ≤ (if i = a then 1 - θ else 0) + if i = b then θ else 0 := by
      split_ifs <;> linarith
    exact add_nonneg (hnn _) (mul_nonneg (hnn _) h3)
  have hsum' : coordSum ι (splitMap a b θ y) = 1 := (coordSum_splitMap a b θ y).trans hsum
  rw [mem_space_onFinsupp]
  by_cases hn : none ∈ y.support
  · refine ⟨_, hs1 hn, hz, ?_, ?_⟩
    all_goals
      have hzero : ∀ i, i ∉ Finset.eraseNone y.support ∪ {a, b} → splitMap a b θ y i = 0 := by
        intro i hi
        rw [Finset.mem_union, Finset.mem_eraseNone, Finset.mem_insert, Finset.mem_singleton,
          Finsupp.mem_support_iff] at hi
        push Not at hi
        rw [splitMap_apply, hi.1, if_neg hi.2.1, if_neg hi.2.2]
        ring
    · exact (coordSum_eq_sum hzero).symm.trans hsum'
    · exact hzero
  · refine ⟨_, hs2 hn, hz, ?_, ?_⟩
    all_goals
      have hzero : ∀ i, i ∉ Finset.eraseNone y.support → splitMap a b θ y i = 0 := by
        intro i hi
        rw [Finset.mem_eraseNone, Finsupp.mem_support_iff, not_not] at hi
        rw [splitMap_apply, hi, Finsupp.notMem_support_iff.1 hn]
        ring
    · exact (coordSum_eq_sum hzero).symm.trans hsum'
    · exact hzero

/-- The map is injective on the polyhedron of the standard realisation of the starred complex. -/
theorem injOn_splitMap (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    InjOn (splitMap a b θ) (onFinsupp (𝕜 := ℝ) (abstractSplitEdge P a b)).space := by
  intro y hy y' hy' h
  obtain ⟨hnn, -, -, hab1, -, -⟩ := (mem_space_onFinsupp_iff_support _ y).1 hy
  obtain ⟨hnn', -, -, hab2, -, -⟩ := (mem_space_onFinsupp_iff_support _ y').1 hy'
  have hor : y (some a) = 0 ∨ y (some b) = 0 := by
    by_contra hcon
    push Not at hcon
    exact hab1 (by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_eraseNone,
        Finset.mem_eraseNone, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact hcon)
  have hor' : y' (some a) = 0 ∨ y' (some b) = 0 := by
    by_contra hcon
    push Not at hcon
    exact hab2 (by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_eraseNone,
        Finset.mem_eraseNone, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      exact hcon)
  have hcoord : ∀ i, y (some i) + y none * ((if i = a then 1 - θ else 0) + if i = b then θ else 0) =
      y' (some i) + y' none * ((if i = a then 1 - θ else 0) + if i = b then θ else 0) := fun i => by
    rw [← splitMap_apply, ← splitMap_apply, h]
  have ha := hcoord a
  have hb := hcoord b
  rw [if_pos rfl, if_neg hab, add_zero] at ha
  rw [if_neg hab.symm, if_pos rfl, zero_add] at hb
  have hθ : 0 < 1 - θ := sub_pos.2 h1
  have hnone : y none = y' none := by
    rcases lt_trichotomy (y none) (y' none) with hlt | heq | hgt
    · have e1 : 0 < y (some a) := by nlinarith [hnn' (some a), mul_pos (sub_pos.2 hlt) hθ]
      have e2 : 0 < y (some b) := by nlinarith [hnn' (some b), mul_pos (sub_pos.2 hlt) h0]
      rcases hor with h | h <;> linarith
    · exact heq
    · have e1 : 0 < y' (some a) := by nlinarith [hnn (some a), mul_pos (sub_pos.2 hgt) hθ]
      have e2 : 0 < y' (some b) := by nlinarith [hnn (some b), mul_pos (sub_pos.2 hgt) h0]
      rcases hor' with h | h <;> linarith
  ext (_ | i)
  · exact hnone
  · have hi := hcoord i
    rw [hnone] at hi
    exact add_right_cancel hi

/-- The map takes the polyhedron of the standard realisation of the starred complex onto that of
the complex. -/
theorem image_splitMap_space (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    splitMap a b θ '' (onFinsupp (𝕜 := ℝ) (abstractSplitEdge P a b)).space =
      (onFinsupp (𝕜 := ℝ) P).space := by
  refine Subset.antisymm (image_subset_iff.2 fun y hy => splitMap_mem_space h0 h1 hy) ?_
  intro z hz
  obtain ⟨hnn, hsum, hsupp⟩ := (mem_space_onFinsupp_iff_support _ z).1 hz
  have hθ : 0 < 1 - θ := sub_pos.2 h1
  set n : ℝ := min (z a / (1 - θ)) (z b / θ) with hn
  have hn0 : 0 ≤ n := le_min (div_nonneg (hnn a) hθ.le) (div_nonneg (hnn b) h0.le)
  have hna : n * (1 - θ) ≤ z a := (le_div_iff₀ hθ).1 (min_le_left _ _)
  have hnb : n * θ ≤ z b := (le_div_iff₀ h0).1 (min_le_right _ _)
  set q : ι →₀ ℝ := Finsupp.single a (1 - θ) + Finsupp.single b θ with hq
  set y : Option ι →₀ ℝ := Finsupp.optionElim n (z - n • q) with hy
  have hynone : y none = n := Finsupp.optionElim_apply_none _ _
  have hysome : ∀ i, y (some i) =
      z i - n * ((if i = a then 1 - θ else 0) + if i = b then θ else 0) := fun i => by
    rw [hy, Finsupp.optionElim_apply_some, hq]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, eq_comm (a := i)]
  have hmap : splitMap a b θ y = z := by
    rw [splitMap_eq, hynone, hy, Finsupp.some_optionElim, ← hq]
    abel
  have hya : y (some a) = z a - n * (1 - θ) := by
    rw [hysome, if_pos rfl, if_neg hab, add_zero]
  have hyb : y (some b) = z b - n * θ := by
    rw [hysome, if_neg hab.symm, if_pos rfl, zero_add]
  have hynn : ∀ o, 0 ≤ y o := by
    rintro (_ | i)
    · rw [hynone]
      exact hn0
    · by_cases hia : i = a
      · subst hia
        rw [hya]
        linarith
      · by_cases hib : i = b
        · subst hib
          rw [hyb]
          exact sub_nonneg.2 hnb
        · rw [hysome, if_neg hia, if_neg hib]
          simpa using hnn i
  have hysum : coordSum (Option ι) y = 1 := by
    rw [← coordSum_splitMap a b θ y, hmap, hsum]
  have hle : ∀ i, y (some i) ≠ 0 → z i ≠ 0 := by
    intro i hi hzi
    have h3 : (0 : ℝ) ≤ (if i = a then 1 - θ else 0) + if i = b then θ else 0 := by
      split_ifs <;> linarith
    have h4 := hynn (some i)
    rw [hysome, hzi] at h4
    have h5 : y (some i) = 0 := by
      rw [hysome, hzi]
      nlinarith [mul_nonneg hn0 h3]
    exact hi h5
  have hsub : Finset.eraseNone y.support ⊆ z.support := fun i hi => by
    rw [Finset.mem_eraseNone, Finsupp.mem_support_iff] at hi
    exact Finsupp.mem_support_iff.2 (hle i hi)
  have hyne : y.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [Finsupp.support_eq_empty] at h
    rw [h, map_zero] at hysum
    exact zero_ne_one hysum
  refine ⟨y, (mem_space_onFinsupp_iff_support _ y).2 ⟨hynn, hysum, hyne, ?_, ?_, ?_⟩, hmap⟩
  · intro hcon
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_eraseNone,
      Finset.mem_eraseNone, Finsupp.mem_support_iff, Finsupp.mem_support_iff, hya, hyb] at hcon
    rcases min_choice (z a / (1 - θ)) (z b / θ) with h | h
    · refine hcon.1 ?_
      rw [hn, h, div_mul_cancel₀ _ hθ.ne', sub_self]
    · refine hcon.2 ?_
      rw [hn, h, div_mul_cancel₀ _ h0.ne', sub_self]
  · intro hnone
    rw [Finsupp.mem_support_iff, hynone] at hnone
    have hnpos : 0 < n := lt_of_le_of_ne hn0 (Ne.symm hnone)
    have hza : z a ≠ 0 := ne_of_gt (lt_of_lt_of_le (mul_pos hnpos hθ) hna)
    have hzb : z b ≠ 0 := ne_of_gt (lt_of_lt_of_le (mul_pos hnpos h0) hnb)
    refine (P.isRelLowerSet_faces hsupp).2 (Finset.union_subset hsub ?_)
      ((Finset.insert_nonempty a {b}).mono Finset.subset_union_right)
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff]
    exact ⟨hza, hzb⟩
  · intro hnone
    refine (P.isRelLowerSet_faces hsupp).2 hsub ?_
    obtain ⟨o, ho⟩ := hyne
    cases o with
    | none => exact absurd ho hnone
    | some i => exact ⟨i, Finset.mem_eraseNone.2 ho⟩

end Abstract

section Geometric

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- In a vector space the new vertex goes to the point of the segment from `a` to `b` with
parameter `θ`. -/
theorem weightedSum_splitMap_single_none (a b : E) (θ : ℝ) :
    weightedSum E (splitMap a b θ (Finsupp.single none 1)) = AffineMap.lineMap a b θ := by
  rw [splitMap_single_none, one_smul, map_add, weightedSum_single, weightedSum_single,
    AffineMap.lineMap_apply_module]

omit [DecidableEq E] in
/-- In a vector space an old vertex goes to itself. -/
theorem weightedSum_splitMap_single_some (a b v : E) (θ : ℝ) :
    weightedSum E (splitMap a b θ (Finsupp.single (some v) 1)) = v := by
  rw [splitMap_single_some, weightedSum_single, one_smul]

variable (K : SimplicialComplex ℝ E) {a b : E} {θ : ℝ}

/-- The composite of the two maps is injective on the polyhedron of the standard realisation of
the starred complex. -/
theorem injOn_weightedSum_comp_splitMap (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    InjOn (weightedSum E ∘ₗ splitMap a b θ)
      (onFinsupp (𝕜 := ℝ) (abstractSplitEdge K.toPreAbstractSimplicialComplex a b)).space := by
  intro y hy y' hy' h
  exact injOn_splitMap hab h0 h1 hy hy'
    (injOn_weightedSum K (splitMap_mem_space h0 h1 hy) (splitMap_mem_space h0 h1 hy') h)

/-- The subdivision of the complex `K` at the point `AffineMap.lineMap a b θ` of the segment from
`a` to `b`: the stellar subdivision of `K` at the edge `{a, b}` with this point as the new
vertex. If `{a, b}` is no face of `K`, it is `K`. -/
noncomputable def splitEdge (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) : SimplicialComplex ℝ E :=
  (onFinsupp (𝕜 := ℝ) (abstractSplitEdge K.toPreAbstractSimplicialComplex a b)).imageOfInjOn
    (weightedSum E ∘ₗ splitMap a b θ) (injOn_weightedSum_comp_splitMap K hab h0 h1)

variable {K}

/-- Subdividing at a point of an edge does not change the polyhedron. -/
theorem space_splitEdge (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    (K.splitEdge hab h0 h1).space = K.space := by
  rw [splitEdge, space_imageOfInjOn, LinearMap.coe_comp, Set.image_comp,
    image_splitMap_space hab h0 h1, image_weightedSum_space]

/-- Subdividing a complex with finitely many faces at a point of an edge gives finitely many
faces. -/
theorem finite_faces_splitEdge (hK : K.faces.Finite) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    (K.splitEdge hab h0 h1).faces.Finite :=
  finite_faces_imageOfInjOn _ _ _ ((finite_faces_abstractSplitEdge hK a b).image _)

/-- Each face of the subdivision is a subset `t` of a face `s` of `K` that does not contain both
`a` and `b`, or such a `t` together with the new vertex, where `s` contains `a` and `b`. -/
theorem exists_of_mem_faces_splitEdge (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) {σ : Finset E}
    (hσ : σ ∈ (K.splitEdge hab h0 h1).faces) :
    ∃ s ∈ K.faces, ∃ t ⊆ s, ¬ ({a, b} ⊆ t) ∧
      (σ = t ∨ (σ = insert (AffineMap.lineMap a b θ) t ∧ a ∈ s ∧ b ∈ s)) := by
  obtain ⟨_, ⟨u, ⟨hne, hab', hs1, hs2⟩, rfl⟩, rfl⟩ := hσ
  have himage : ∀ x, x ∈ ((u.image fun o => Finsupp.single o (1 : ℝ)).image
      (weightedSum E ∘ₗ splitMap a b θ)) ↔
      (none ∈ u ∧ x = AffineMap.lineMap a b θ) ∨ x ∈ Finset.eraseNone u := by
    intro x
    rw [Finset.image_image, Finset.mem_image, Finset.mem_eraseNone]
    constructor
    · rintro ⟨o, ho, rfl⟩
      cases o with
      | none => exact Or.inl ⟨ho, weightedSum_splitMap_single_none a b θ⟩
      | some v => exact Or.inr (by
          rw [Function.comp_apply, LinearMap.comp_apply, weightedSum_splitMap_single_some]
          exact ho)
    · rintro (⟨hn, rfl⟩ | hx)
      · exact ⟨none, hn, weightedSum_splitMap_single_none a b θ⟩
      · exact ⟨some x, hx, weightedSum_splitMap_single_some a b x θ⟩
  by_cases hn : none ∈ u
  · refine ⟨_, hs1 hn, Finset.eraseNone u, Finset.subset_union_left, hab', Or.inr ⟨?_, ?_, ?_⟩⟩
    · ext x
      rw [himage, Finset.mem_insert]
      exact ⟨fun h => h.imp (fun h => h.2) id, fun h => h.imp (fun h => ⟨hn, h⟩) id⟩
    · exact Finset.mem_union_right _ (Finset.mem_insert_self a _)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  · refine ⟨_, hs2 hn, Finset.eraseNone u, subset_rfl, hab', Or.inl ?_⟩
    ext x
    rw [himage]
    exact ⟨fun h => h.resolve_left fun h => hn h.1, Or.inr⟩

/-- The point at which an edge of `K` is subdivided is a vertex of the subdivision. -/
theorem singleton_lineMap_mem_faces_splitEdge (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1)
    (h : ({a, b} : Finset E) ∈ K.faces) :
    {AffineMap.lineMap a b θ} ∈ (K.splitEdge hab h0 h1).faces := by
  refine ⟨_, ⟨{none}, ⟨Finset.singleton_nonempty _, ?_, fun _ => ?_, fun hn => ?_⟩, rfl⟩, ?_⟩
  · intro hsub
    have ha : a ∈ Finset.eraseNone ({none} : Finset (Option E)) :=
      hsub (Finset.mem_insert_self a _)
    simp at ha
  · have he : Finset.eraseNone ({none} : Finset (Option E)) = ∅ := by
      ext x
      simp
    rw [he, Finset.empty_union]
    exact h
  · exact absurd (Finset.mem_singleton_self _) hn
  · beta_reduce
    rw [Finset.image_singleton, Finset.image_singleton, LinearMap.comp_apply,
      weightedSum_splitMap_single_none]

/-- The vertices of `K` are vertices of the subdivision. -/
theorem singleton_mem_faces_splitEdge (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) {v : E}
    (hv : ({v} : Finset E) ∈ K.faces) : {v} ∈ (K.splitEdge hab h0 h1).faces := by
  have he : Finset.eraseNone ({some v} : Finset (Option E)) = {v} := by
    ext x
    simp [eq_comm]
  refine ⟨_, ⟨{some v}, ⟨Finset.singleton_nonempty _, ?_, fun hn => ?_, fun _ => ?_⟩, rfl⟩, ?_⟩
  · rw [he]
    intro hsub
    have ha : a = v := Finset.mem_singleton.1 (hsub (Finset.mem_insert_self a _))
    have hb : b = v := Finset.mem_singleton.1
      (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    exact hab (ha.trans hb.symm)
  · simp at hn
  · rw [he]
    exact hv
  · beta_reduce
    rw [Finset.image_singleton, Finset.image_singleton, LinearMap.comp_apply,
      weightedSum_splitMap_single_some]

/-- Each face of the subdivision lies in the convex hull of a face of `K`. -/
theorem exists_convexHull_subset_of_mem_faces_splitEdge (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1)
    {σ : Finset E} (hσ : σ ∈ (K.splitEdge hab h0 h1).faces) :
    ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) := by
  obtain ⟨s, hs, t, hts, -, rfl | ⟨rfl, ha, hb⟩⟩ := exists_of_mem_faces_splitEdge hab h0 h1 hσ
  · exact ⟨s, hs, convexHull_mono (Finset.coe_subset.2 hts)⟩
  · refine ⟨s, hs, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨?_, (Finset.coe_subset.2 hts).trans (subset_convexHull ℝ _)⟩
    refine (convex_convexHull ℝ (s : Set E)).segment_subset (subset_convexHull ℝ _ ha)
      (subset_convexHull ℝ _ hb) ?_
    rw [segment_eq_image_lineMap]
    exact ⟨θ, ⟨h0.le, h1.le⟩, rfl⟩

end Geometric

end Geometry.SimplicialComplex
