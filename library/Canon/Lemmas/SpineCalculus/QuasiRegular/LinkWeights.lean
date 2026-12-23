/-
The open sets that the link of a vertex cuts out near it.
-/
import Canon.Lemmas.SpineCalculus.Moves.Weights.PointWeights
import Canon.Lemmas.SpineCalculus.QuasiRegular.VertexLink
import Mathlib.Data.ZMod.Basic

/-!
# Weights of edges and faces at a point

A point has a positive weight at an edge where a tetrahedron containing it gives both ends a
positive coordinate, and at a face likewise with its three corners. Near a vertex this reads a
function on the faces there as one on the overlaps of the open sets of the edges, locally constant
and a cocycle when the function adds up to zero round every tetrahedron.

## Main definitions

* `SpineCalculus.edgeWeightAt`, `SpineCalculus.faceWeightAt`: the weights.
* `SpineCalculus.faceValue`: a function on the faces read on the overlaps.

## Main results

* `SpineCalculus.eventually_faceValue_eq`: it is locally constant.
* `SpineCalculus.faceValue_add`: it is a cocycle.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Topology Filter

noncomputable section

namespace SpineCalculus

/-- Three different corners of a tetrahedron leave one. -/
theorem exists_fourth : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ ∀ d, d ≠ i → d = a ∨ d = b ∨ d = c := by
  decide

/-- Only one corner of a tetrahedron is off three given ones. -/
theorem fourth_unique : ∀ a b b' i j : Fin 4, a ≠ b → a ≠ b' → b ≠ b' → a ≠ i → a ≠ j → b ≠ i →
    b' ≠ i → b ≠ j → b' ≠ j → j = i := by
  omega

/-- Four different corners are all the corners of a tetrahedron. -/
theorem corner_eq_or : ∀ a b₁ b₂ b₃ d : Fin 4, a ≠ b₁ → a ≠ b₂ → a ≠ b₃ → b₁ ≠ b₂ → b₂ ≠ b₃ →
    b₁ ≠ b₃ → d = a ∨ d = b₁ ∨ d = b₂ ∨ d = b₃ := by
  decide

open scoped Classical

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Maps given continuously on the tetrahedra descend to continuous maps. -/
theorem continuous_descend [T2Space M] {Y : Type*} [TopologicalSpace Y] (hT : T.IsQuasiRegular)
    {g : T.Tet → stdSimplex ℝ (Fin 4) → Y}
    (hg : ∀ (f : T.Face) (x y : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
      (y : Fin 4 → ℝ) = x ∘ (T.perm f).symm →
        g (T.side (f, false)).1 x = g (T.side (f, true)).1 y)
    (hc : ∀ t, Continuous (g t)) : Continuous (descend hT g) :=
  (continuous_descend_family (P := Unit) hT (g := fun _ => g) (fun _ => hg)
    fun t => (hc t).comp continuous_snd).comp (Continuous.prodMk_right ())

/-- The products of the coordinates at the ends of an edge. -/
def edgeProduct (e : T.Edge) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  ∑ a, ∑ b, if a ≠ b ∧ edgeOf T t a b = e then (x : Fin 4 → ℝ) a * (x : Fin 4 → ℝ) b else 0

/-- The products of the coordinates at the corners of a face. -/
def faceProduct (f : T.Face) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  ∑ i, if (T.side.symm (t, i)).1 = f then ∏ b ∈ univ.erase i, (x : Fin 4 → ℝ) b else 0

/-- Glued points give an edge equal products. -/
theorem edgeProduct_glue (e : T.Edge) (g : T.Face) (x y : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) (T.side (g, false)).2 = 0) (hy : (y : Fin 4 → ℝ) = x ∘ (T.perm g).symm) :
    edgeProduct e (T.side (g, false)).1 x = edgeProduct e (T.side (g, true)).1 y := by
  unfold edgeProduct
  refine Fintype.sum_equiv (T.perm g) _ _ fun a => Fintype.sum_equiv (T.perm g) _ _ fun b => ?_
  simp only [hy, Function.comp_apply, Equiv.symm_apply_apply, (T.perm g).injective.ne_iff]
  by_cases ha : a = (T.side (g, false)).2
  · simp [ha, hx]
  by_cases hb : b = (T.side (g, false)).2
  · simp [hb, hx]
  by_cases hab : a ≠ b
  · rw [edgeOf_perm g hab ha hb]
  · simp [hab]

/-- Glued points give a face equal products. -/
theorem faceProduct_glue (f : T.Face) (g : T.Face) (x y : stdSimplex ℝ (Fin 4))
    (hx : (x : Fin 4 → ℝ) (T.side (g, false)).2 = 0) (hy : (y : Fin 4 → ℝ) = x ∘ (T.perm g).symm) :
    faceProduct f (T.side (g, false)).1 x = faceProduct f (T.side (g, true)).1 y := by
  unfold faceProduct
  refine Fintype.sum_equiv (T.perm g) _ _ fun i => ?_
  have hprod : ∏ b ∈ univ.erase (T.perm g i), (y : Fin 4 → ℝ) b =
      ∏ b ∈ univ.erase i, (x : Fin 4 → ℝ) b := by
    refine prod_equiv (T.perm g).symm (fun b => by simp [Equiv.symm_apply_eq]) fun b _ => ?_
    simp [hy]
  rw [hprod]
  by_cases hi : i = (T.side (g, false)).2
  · subst hi
    simp [T.perm_apex g]
  · rw [prod_eq_zero (mem_erase.2 ⟨Ne.symm hi, mem_univ _⟩) hx]
    simp

variable (hT : T.IsQuasiRegular)

/-- The weight of a point at an edge. -/
def edgeWeightAt (e : T.Edge) (q : M) : ℝ :=
  descend hT (edgeProduct e) q

/-- The weight of a point at a face. -/
def faceWeightAt (f : T.Face) (q : M) : ℝ :=
  descend hT (faceProduct f) q

/-- The weight at an edge is continuous. -/
theorem continuous_edgeWeightAt [T2Space M] (e : T.Edge) : Continuous (edgeWeightAt hT e) := by
  refine continuous_descend hT (edgeProduct_glue e) fun t => ?_
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · exact ((continuous_apply a).comp continuous_subtype_val).mul
      ((continuous_apply b).comp continuous_subtype_val)
  · exact continuous_const

/-- The weight at a face is continuous. -/
theorem continuous_faceWeightAt [T2Space M] (f : T.Face) : Continuous (faceWeightAt hT f) := by
  refine continuous_descend hT (faceProduct_glue f) fun t => ?_
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_finsetProd _ fun b _ => (continuous_apply b).comp continuous_subtype_val
  · exact continuous_const

/-- Where the weight at an edge is positive. -/
theorem edgeWeightAt_pos_iff {e : T.Edge} {t : T.Tet} {x : stdSimplex ℝ (Fin 4)} :
    0 < edgeWeightAt hT e (tetMap hT t x) ↔
      ∃ a b, a ≠ b ∧ edgeOf T t a b = e ∧ 0 < (x : Fin 4 → ℝ) a ∧ 0 < (x : Fin 4 → ℝ) b := by
  rw [edgeWeightAt, descend_tetMap hT (edgeProduct_glue e), edgeProduct]
  have hnn : ∀ a b, (0 : ℝ) ≤
      if a ≠ b ∧ edgeOf T t a b = e then (x : Fin 4 → ℝ) a * (x : Fin 4 → ℝ) b else 0 :=
    fun a b => by
    split_ifs
    · exact mul_nonneg (x.2.1 a) (x.2.1 b)
    · exact le_rfl
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    split_ifs at hb with hab
    · exact ⟨a, b, hab.1, hab.2, (x.2.1 a).lt_of_ne (Ne.symm (left_ne_zero_of_mul hb)),
        (x.2.1 b).lt_of_ne (Ne.symm (right_ne_zero_of_mul hb))⟩
    · exact absurd rfl hb
  · rintro ⟨a, b, hab, he, ha, hb⟩
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => hnn i j) ⟨a, mem_univ _, ?_⟩
    refine sum_pos' (fun j _ => hnn a j) ⟨b, mem_univ _, ?_⟩
    rw [if_pos ⟨hab, he⟩]
    exact mul_pos ha hb

/-- Where the weight at a face is positive. -/
theorem faceWeightAt_pos_iff {f : T.Face} {t : T.Tet} {x : stdSimplex ℝ (Fin 4)} :
    0 < faceWeightAt hT f (tetMap hT t x) ↔
      ∃ i, (T.side.symm (t, i)).1 = f ∧ ∀ b, b ≠ i → 0 < (x : Fin 4 → ℝ) b := by
  rw [faceWeightAt, descend_tetMap hT (faceProduct_glue f), faceProduct]
  have hnn : ∀ i, (0 : ℝ) ≤
      if (T.side.symm (t, i)).1 = f then ∏ b ∈ univ.erase i, (x : Fin 4 → ℝ) b else 0 := fun i => by
    split_ifs
    · exact prod_nonneg fun b _ => x.2.1 b
    · exact le_rfl
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    split_ifs at hi with hf
    · exact ⟨i, hf, fun b hb =>
        (x.2.1 b).lt_of_ne (Ne.symm (prod_ne_zero_iff.1 hi b (by simp [hb])))⟩
    · exact absurd rfl hi
  · rintro ⟨i, hi, hpos⟩
    refine sum_pos' (fun j _ => hnn j) ⟨i, mem_univ _, ?_⟩
    rw [if_pos hi]
    exact prod_pos fun b hb => hpos b (mem_erase.1 hb).1

variable {p : M}

/-- Where the weight at an edge at the point is positive. -/
theorem exists_of_edgeWeightAt_pos {e : StarEdge hT p} {t : T.Tet} {x : stdSimplex ℝ (Fin 4)}
    (h : 0 < edgeWeightAt hT e.1 (tetMap hT t x)) :
    ∃ a b, cornerPoint hT t a = p ∧ a ≠ b ∧ edgeOf T t a b = e.1 ∧ 0 < (x : Fin 4 → ℝ) a ∧
      0 < (x : Fin 4 → ℝ) b := by
  obtain ⟨a, b, hab, he, ha, hb⟩ := (edgeWeightAt_pos_iff hT).1 h
  have hp := e.2
  rw [← he, edgeEnds_edgeOf hT hab, Sym2.mem_iff] at hp
  rcases hp with hp | hp
  · exact ⟨a, b, hp.symm, hab, he, ha, hb⟩
  · exact ⟨b, a, hp.symm, hab.symm, (edgeOf_swap t a b).trans he, hb, ha⟩

/-- Where a tetrahedron at the point gives both ends of an edge there positive coordinates. -/
theorem exists_corner_of_edgeWeightAt_pos {e : StarEdge hT p} {t : T.Tet} {a : Fin 4}
    (ha : cornerPoint hT t a = p) {x : stdSimplex ℝ (Fin 4)}
    (h : 0 < edgeWeightAt hT e.1 (tetMap hT t x)) :
    ∃ b, a ≠ b ∧ edgeOf T t a b = e.1 ∧ 0 < (x : Fin 4 → ℝ) a ∧ 0 < (x : Fin 4 → ℝ) b := by
  obtain ⟨a', b, ha', hab, he, hxa, hxb⟩ := exists_of_edgeWeightAt_pos hT h
  obtain rfl := cornerPoint_injective hT t (ha.trans ha'.symm)
  exact ⟨b, hab, he, hxa, hxb⟩

/-- A function on the faces at a point read on the overlaps of the sets of two edges. -/
def faceValue (c : StarFace hT p → ZMod 2) (e e' : StarEdge hT p) (q : M) : ZMod 2 :=
  if e = e' then 0 else
    ∑ f, if e ∈ coneEnds hT p f ∧ e' ∈ coneEnds hT p f ∧ 0 < faceWeightAt hT f.1 q then c f else 0

/-- On an overlap the value is that of the one face there. -/
theorem faceValue_eq (c : StarFace hT p → ZMod 2) {e e' : StarEdge hT p} {q : M}
    (h : 0 < edgeWeightAt hT e.1 q) (h' : 0 < edgeWeightAt hT e'.1 q) (hne : e ≠ e')
    {f : StarFace hT p} (hf : e ∈ coneEnds hT p f) (hf' : e' ∈ coneEnds hT p f)
    (hpos : 0 < faceWeightAt hT f.1 q) : faceValue hT c e e' q = c f := by
  rw [faceValue, if_neg hne, sum_eq_single f, if_pos ⟨hf, hf', hpos⟩]
  · intro g _ hg
    refine if_neg fun ⟨hge, hge', hgpos⟩ => hg ?_
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
    obtain ⟨a, b, ha, hab, he, -, -⟩ := exists_of_edgeWeightAt_pos hT h
    obtain ⟨b', hab', he', -, -⟩ := exists_corner_of_edgeWeightAt_pos hT ha h'
    have hbb : b ≠ b' := fun hbb => hne (Subtype.ext (by rw [← he, hbb, he']))
    obtain ⟨i, hi, -⟩ := (faceWeightAt_pos_iff hT).1 hpos
    obtain ⟨j, hj, -⟩ := (faceWeightAt_pos_iff hT).1 hgpos
    have key : ∀ {f : StarFace hT p} {i : Fin 4}, (T.side.symm (t, i)).1 = f.1 →
        ∀ {e : StarEdge hT p}
        {b : Fin 4}, a ≠ b → edgeOf T t a b = e.1 → e ∈ coneEnds hT p f → b ≠ i :=
      fun {f i} hi {e b} hab he hm => by
        obtain ⟨d, hd, hda, hde⟩ := (mem_coneEnds_iff ha hi).1 hm
        rwa [edgeOf_injective_left hT hab hda.symm (he.trans hde.symm)]
    have hij := fourth_unique a b b' i j hab hab' hbb (ne_of_side_eq ha hi) (ne_of_side_eq ha hj)
      (key hi hab he hf) (key hi hab' he' hf') (key hj hab he hge) (key hj hab' he' hge')
    exact Subtype.ext (by rw [← hj, hij, hi])
  · simp

/-- On an overlap there is a face with both edges and a positive weight. -/
theorem exists_face_pos {e e' : StarEdge hT p} {q : M} (h : 0 < edgeWeightAt hT e.1 q)
    (h' : 0 < edgeWeightAt hT e'.1 q) (hne : e ≠ e') :
    ∃ f, e ∈ coneEnds hT p f ∧ e' ∈ coneEnds hT p f ∧ 0 < faceWeightAt hT f.1 q := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
  obtain ⟨a, b, ha, hab, he, hxa, hxb⟩ := exists_of_edgeWeightAt_pos hT h
  obtain ⟨b', hab', he', -, hxb'⟩ := exists_corner_of_edgeWeightAt_pos hT ha h'
  have hbb : b ≠ b' := fun hbb => hne (Subtype.ext (by rw [← he, hbb, he']))
  obtain ⟨i, hia, hib, hib', hall⟩ := exists_fourth a b b' hab hab' hbb
  refine ⟨coneFace ha hia.symm, (mem_coneEnds_iff ha rfl).2 ⟨b, hib.symm, hab.symm, he⟩,
    (mem_coneEnds_iff ha rfl).2 ⟨b', hib'.symm, hab'.symm, he'⟩,
    (faceWeightAt_pos_iff hT).2 ⟨i, rfl, fun d hd => ?_⟩⟩
  rcases hall d hd with rfl | rfl | rfl <;> assumption

/-- The value on an overlap is locally constant. -/
theorem eventually_faceValue_eq [T2Space M] (c : StarFace hT p → ZMod 2) {e e' : StarEdge hT p}
    {q : M} (h : 0 < edgeWeightAt hT e.1 q) (h' : 0 < edgeWeightAt hT e'.1 q) :
    ∀ᶠ r in 𝓝 q, faceValue hT c e e' r = faceValue hT c e e' q := by
  rcases eq_or_ne e e' with rfl | hne
  · exact Eventually.of_forall fun r => by simp [faceValue]
  obtain ⟨f, hf, hf', hpos⟩ := exists_face_pos hT h h' hne
  filter_upwards [(continuous_edgeWeightAt hT e.1).continuousAt.eventually (lt_mem_nhds h),
    (continuous_edgeWeightAt hT e'.1).continuousAt.eventually (lt_mem_nhds h'),
    (continuous_faceWeightAt hT f.1).continuousAt.eventually (lt_mem_nhds hpos)] with r h₁ h₂ h₃
  rw [faceValue_eq hT c h h' hne hf hf' hpos, faceValue_eq hT c h₁ h₂ hne hf hf' h₃]

/-- A function with sum zero round every tetrahedron gives a cocycle. -/
theorem faceValue_add {c : StarFace hT p → ZMod 2}
    (hc : ∀ t, ∑ f ∈ coneSides hT p t, c f = 0) {e₁ e₂ e₃ : StarEdge hT p} {q : M}
    (h₁ : 0 < edgeWeightAt hT e₁.1 q) (h₂ : 0 < edgeWeightAt hT e₂.1 q)
    (h₃ : 0 < edgeWeightAt hT e₃.1 q) :
    faceValue hT c e₁ e₃ q = faceValue hT c e₁ e₂ q + faceValue hT c e₂ e₃ q := by
  have hsymm : ∀ e e', faceValue hT c e e' q = faceValue hT c e' e q := fun e e' => by
    simp only [faceValue, eq_comm (a := e), and_left_comm]
  rcases eq_or_ne e₁ e₂ with rfl | h12
  · simp [faceValue]
  rcases eq_or_ne e₂ e₃ with rfl | h23
  · simp [faceValue]
  rcases eq_or_ne e₁ e₃ with rfl | h13
  · have key : ∀ z : ZMod 2, 0 = z + z := by decide
    rw [hsymm e₂ e₁, show faceValue hT c e₁ e₁ q = 0 by simp [faceValue]]
    exact key _
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
  obtain ⟨a, b₁, ha, hab₁, he₁, hxa, hx₁⟩ := exists_of_edgeWeightAt_pos hT h₁
  obtain ⟨b₂, hab₂, he₂, -, hx₂⟩ := exists_corner_of_edgeWeightAt_pos hT ha h₂
  obtain ⟨b₃, hab₃, he₃, -, hx₃⟩ := exists_corner_of_edgeWeightAt_pos hT ha h₃
  have n12 : b₁ ≠ b₂ := fun h => h12 (Subtype.ext (by rw [← he₁, h, he₂]))
  have n23 : b₂ ≠ b₃ := fun h => h23 (Subtype.ext (by rw [← he₂, h, he₃]))
  have n13 : b₁ ≠ b₃ := fun h => h13 (Subtype.ext (by rw [← he₁, h, he₃]))
  have hall : ∀ d, 0 < (x : Fin 4 → ℝ) d := fun d => by
    rcases corner_eq_or a b₁ b₂ b₃ d hab₁ hab₂ hab₃ n12 n23 n13 with rfl | rfl | rfl | rfl <;>
      assumption
  have hv : ∀ {e e' : StarEdge hT p} {b b' i : Fin 4} (hi : a ≠ i), a ≠ b → a ≠ b' →
      edgeOf T t a b = e.1 → edgeOf T t a b' = e'.1 → b ≠ i → b' ≠ i → e ≠ e' →
      0 < edgeWeightAt hT e.1 (tetMap hT t x) → 0 < edgeWeightAt hT e'.1 (tetMap hT t x) →
      faceValue hT c e e' (tetMap hT t x) = c (coneFace ha hi) :=
    fun {e e' b b' i} hi hab hab' he he' hbi hbi' hne h h' => faceValue_eq hT c h h' hne
      ((mem_coneEnds_iff ha rfl).2 ⟨b, hbi, hab.symm, he⟩)
      ((mem_coneEnds_iff ha rfl).2 ⟨b', hbi', hab'.symm, he'⟩)
      ((faceWeightAt_pos_iff hT).2 ⟨i, rfl, fun d _ => hall d⟩)
  rw [hv hab₂ hab₁ hab₃ he₁ he₃ n12 n23.symm h13 h₁ h₃,
    hv hab₃ hab₁ hab₂ he₁ he₂ n13 n23 h12 h₁ h₂,
    hv hab₁ hab₂ hab₃ he₂ he₃ n12.symm n13.symm h23 h₂ h₃]
  have hsum := hc ⟨t, a, ha⟩
  have hsides : coneSides hT p ⟨t, a, ha⟩ =
      {coneFace ha hab₂, coneFace ha hab₃, coneFace ha hab₁} := by
    refine (eq_of_subset_of_card_le (fun f hf => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> exact mem_coneSides.2 ⟨_, rfl⟩
    · rw [card_coneSides, card_insert_of_notMem, card_pair] <;>
        simp [Subtype.ext_iff, (sideFaces_injective hT t).eq_iff, n12.symm, n13.symm, n23]
  rw [hsides, sum_insert (by simp [Subtype.ext_iff, (sideFaces_injective hT t).eq_iff, n12.symm,
      n23]),
    sum_pair (by simp [Subtype.ext_iff, (sideFaces_injective hT t).eq_iff, n13.symm])] at hsum
  have key : ∀ u v w : ZMod 2, u + (v + w) = 0 → u = v + w := by decide
  exact key _ _ _ hsum

end SpineCalculus

end
