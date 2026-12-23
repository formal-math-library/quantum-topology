import Canon.Models.PLTorus.Header

open Geometry

noncomputable section

namespace PLTorusModel

/-- The coordinate of `x ∈ ℝ⁹` at the vertex `k`. -/
def cd (x : E9) (k : Vtx) : ℝ := x.ofLp (finProdFinEquiv k)

/-- The coordinates of the basis vector `vtx k`. -/
theorem cd_vtx (k m : Vtx) : cd (vtx k) m = if m = k then 1 else 0 := by
  simp only [cd, vtx, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
    finProdFinEquiv.injective.eq_iff]

/-- A point of `ℝ⁹` is determined by its coordinates on `Vtx`. -/
theorem eq_of_cd {x y : E9} (h : cd x = cd y) : x = y :=
  WithLp.ofLp_injective 2 (funext fun m => by
    simpa only [cd, Equiv.apply_symm_apply] using congrFun h (finProdFinEquiv.symm m))

/-- `x` is a weight vector on `u`: nonnegative, zero off `u`, of total weight `1`. -/
def IsWeight (u : Finset Vtx) (x : E9) : Prop :=
  (∀ k, 0 ≤ cd x k) ∧ (∀ k, k ∉ u → cd x k = 0) ∧ ∑ k, cd x k = 1

/-- The weight vectors on `u` form a convex set. -/
theorem convex_isWeight (u : Finset Vtx) : Convex ℝ {x | IsWeight u x} := by
  intro x hx y hy a b ha hb hab
  have hc : ∀ k, cd (a • x + b • y) k = a * cd x k + b * cd y k := fun k => rfl
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · rw [hc]
    exact add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k))
  · rw [hc, hx.2.1 k hk, hy.2.1 k hk, mul_zero, mul_zero, add_zero]
  · simp only [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2, mul_one, hab]

open scoped Classical in
/-- A point of the convex hull of the image of `u` is a weight vector on `u`. -/
theorem isWeight_of_mem_convexHull {u : Finset Vtx} {x : E9}
    (hx : x ∈ convexHull ℝ ((u.image vtx : Finset E9) : Set E9)) : IsWeight u x := by
  refine convexHull_min ?_ (convex_isWeight u) hx
  intro y hy
  rw [Finset.coe_image, Set.mem_image] at hy
  obtain ⟨k, hk, rfl⟩ := hy
  refine ⟨fun m => ?_, fun m hm => ?_, ?_⟩
  · rw [cd_vtx]
    split_ifs <;> norm_num
  · rw [cd_vtx, if_neg fun h : m = k => hm (h ▸ hk)]
  · simp only [cd_vtx, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A weight vector on `u` is one on any larger `t`. -/
theorem IsWeight.mono {u t : Finset Vtx} (h : u ⊆ t) {x : E9} (hx : IsWeight u x) :
    IsWeight t x :=
  ⟨hx.1, fun k hk => hx.2.1 k fun hu => hk (h hu), hx.2.2⟩

/-- Every face of the table lies in a triangle. -/
theorem faceTable_sub_triangle : ∀ u ∈ faceTable, ∃ t ∈ triangles, u ⊆ t := by
  decide +kernel

/-- Every face of the table misses a row and a column. -/
theorem faceTable_miss : ∀ u ∈ faceTable,
    (∃ i : Fin 3, ∀ k ∈ u, k.1 ≠ i) ∧ ∃ j : Fin 3, ∀ k ∈ u, k.2 ≠ j := by
  decide +kernel

/-- The triangles at `v` are faces of the table. -/
theorem tri_mem_faceTable : ∀ v : Vtx, lowTri v ∈ faceTable ∧ upTri v ∈ faceTable := by
  decide +kernel

/-- A translate of a triangle is a triangle. -/
theorem tri_shift_mem : ∀ t ∈ triangles, ∀ v : Vtx, t.image (· - v) ∈ triangles := by
  decide +kernel

/-- Every triangle is a translate of a triangle of the square at `0`. -/
theorem tri_shift_zero : ∀ t ∈ triangles, ∃ v : Vtx,
    t.image (· - v) = lowTri 0 ∨ t.image (· - v) = upTri 0 := by
  decide +kernel

/-- Membership in a translate. -/
theorem mem_image_sub {t : Finset Vtx} {v k : Vtx} : k ∈ t.image (· - v) ↔ k + v ∈ t := by
  refine ⟨?_, fun h => Finset.mem_image.2 ⟨k + v, h, add_sub_cancel_right k v⟩⟩
  rintro hk
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
  rwa [sub_add_cancel]

/-- A function on `Vtx` is fixed by its nine values. -/
theorem fun_eq_of_nine {a b : Vtx → ℝ}
    (h : a (0, 0) = b (0, 0) ∧ a (0, 1) = b (0, 1) ∧ a (0, 2) = b (0, 2) ∧
      a (1, 0) = b (1, 0) ∧ a (1, 1) = b (1, 1) ∧ a (1, 2) = b (1, 2) ∧
      a (2, 0) = b (2, 0) ∧ a (2, 1) = b (2, 1) ∧ a (2, 2) = b (2, 2)) : a = b := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]

/-- Nonnegative functions `a`, `b` on `Vtx`, zero off `t` and off `t'`, with the same row and
column sums, agree. -/
def SumsAgree (t t' : Finset Vtx) : Prop :=
  ∀ a b : Vtx → ℝ, (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) → (∀ k, k ∉ t → a k = 0) →
    (∀ k, k ∉ t' → b k = 0) → (∀ i, ∑ j, a (i, j) = ∑ j, b (i, j)) →
    (∀ j, ∑ i, a (i, j) = ∑ i, b (i, j)) → a = b

/-- One case of `SumsAgree` for concrete triangles: the zero coordinates off both triangles
(found by `decide`), the six sums and nonnegativity give the nine values by linear arithmetic. -/
local macro "sums_agree_case" : tactic => `(tactic| (
  intro a b ha hb hza hzb h1 h2
  have r0 := h1 0
  have r1 := h1 1
  have r2 := h1 2
  have c0 := h2 0
  have c1 := h2 1
  have c2 := h2 2
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
  (try have := hza (0, 0) (by decide +kernel))
  (try have := hza (0, 1) (by decide +kernel))
  (try have := hza (0, 2) (by decide +kernel))
  (try have := hza (1, 0) (by decide +kernel))
  (try have := hza (1, 1) (by decide +kernel))
  (try have := hza (1, 2) (by decide +kernel))
  (try have := hza (2, 0) (by decide +kernel))
  (try have := hza (2, 1) (by decide +kernel))
  (try have := hza (2, 2) (by decide +kernel))
  (try have := hzb (0, 0) (by decide +kernel))
  (try have := hzb (0, 1) (by decide +kernel))
  (try have := hzb (0, 2) (by decide +kernel))
  (try have := hzb (1, 0) (by decide +kernel))
  (try have := hzb (1, 1) (by decide +kernel))
  (try have := hzb (1, 2) (by decide +kernel))
  (try have := hzb (2, 0) (by decide +kernel))
  (try have := hzb (2, 1) (by decide +kernel))
  (try have := hzb (2, 2) (by decide +kernel))
  refine fun_eq_of_nine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  linarith [ha (0, 0), ha (0, 1), ha (0, 2), ha (1, 0), ha (1, 1), ha (1, 2), ha (2, 0),
    ha (2, 1), ha (2, 2), hb (0, 0), hb (0, 1), hb (0, 2), hb (1, 0), hb (1, 1), hb (1, 2),
    hb (2, 0), hb (2, 1), hb (2, 2)]))

/-- The lower triangle at `0` against every lower triangle. -/
theorem sumsAgree_low_low (w : Vtx) : SumsAgree (lowTri 0) (lowTri w) := by
  fin_cases w <;> sums_agree_case

/-- The lower triangle at `0` against every upper triangle. -/
theorem sumsAgree_low_up (w : Vtx) : SumsAgree (lowTri 0) (upTri w) := by
  fin_cases w <;> sums_agree_case

/-- The upper triangle at `0` against every lower triangle. -/
theorem sumsAgree_up_low (w : Vtx) : SumsAgree (upTri 0) (lowTri w) := by
  fin_cases w <;> sums_agree_case

/-- The upper triangle at `0` against every upper triangle. -/
theorem sumsAgree_up_up (w : Vtx) : SumsAgree (upTri 0) (upTri w) := by
  fin_cases w <;> sums_agree_case

/-- Uniqueness at the square at `0`: a triangle of the square at `0` against any triangle. -/
theorem sumsAgree_zero {t t' : Finset Vtx} (ht : t = lowTri 0 ∨ t = upTri 0)
    (ht' : t' ∈ triangles) : SumsAgree t t' := by
  simp only [triangles, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht'
  rcases ht with rfl | rfl <;> rcases ht' with ⟨w, rfl⟩ | ⟨w, rfl⟩
  exacts [sumsAgree_low_low w, sumsAgree_low_up w, sumsAgree_up_low w, sumsAgree_up_up w]

/-- Uniqueness of the coupling: two nonnegative functions on `Vtx`, each zero off a staircase
triangle, with the same row and column sums, agree. -/
theorem eq_of_sums (a b : Vtx → ℝ) {t t' : Finset Vtx} (ht : t ∈ triangles)
    (ht' : t' ∈ triangles) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hza : ∀ k, k ∉ t → a k = 0) (hzb : ∀ k, k ∉ t' → b k = 0)
    (h1 : ∀ i, ∑ j, a (i, j) = ∑ j, b (i, j)) (h2 : ∀ j, ∑ i, a (i, j) = ∑ i, b (i, j)) :
    a = b := by
  obtain ⟨v, hv⟩ := tri_shift_zero t ht
  have hrow : ∀ (f : Vtx → ℝ) i, ∑ j, f ((i, j) + v) = ∑ j, f (i + v.1, j) := fun f i =>
    Fintype.sum_equiv (Equiv.addRight v.2) _ _ fun _ => rfl
  have hcol : ∀ (f : Vtx → ℝ) j, ∑ i, f ((i, j) + v) = ∑ i, f (i, j + v.2) := fun f j =>
    Fintype.sum_equiv (Equiv.addRight v.1) _ _ fun _ => rfl
  have key : (fun k => a (k + v)) = fun k => b (k + v) :=
    sumsAgree_zero hv (tri_shift_mem t' ht' v) _ _ (fun k => ha _) (fun k => hb _)
      (fun k hk => hza _ fun h => hk (mem_image_sub.2 h))
      (fun k hk => hzb _ fun h => hk (mem_image_sub.2 h))
      (fun i => (hrow a i).trans ((h1 _).trans (hrow b i).symm))
      (fun j => (hcol a j).trans ((h2 _).trans (hcol b j).symm))
  funext k
  have := congrFun key (k - v)
  rwa [sub_add_cancel] at this

/-- The first marginal is additive. -/
theorem marg1_add (x y : E9) : marg1 (x + y) = marg1 x + marg1 y :=
  funext fun _ => Finset.sum_add_distrib

/-- The second marginal is additive. -/
theorem marg2_add (x y : E9) : marg2 (x + y) = marg2 x + marg2 y :=
  funext fun _ => Finset.sum_add_distrib

/-- The first marginal is homogeneous. -/
theorem marg1_smul (c : ℝ) (x : E9) : marg1 (c • x) = c • marg1 x :=
  funext fun _ => (Finset.mul_sum _ _ _).symm

/-- The second marginal is homogeneous. -/
theorem marg2_smul (c : ℝ) (x : E9) : marg2 (c • x) = c • marg2 x :=
  funext fun _ => (Finset.mul_sum _ _ _).symm

/-- The first marginal of the vertex `(i, j)` is the vertex `e_i` of `∂Δ²`. -/
theorem marg1_vtx (k : Vtx) : marg1 (vtx k) = Pi.single k.1 1 := by
  funext i
  change ∑ j, cd (vtx k) (i, j) = _
  by_cases h : i = k.1
  · simp only [cd_vtx, Prod.ext_iff, h, true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Pi.single_eq_same]
  · simp only [cd_vtx, Prod.ext_iff, h, false_and, if_false, Finset.sum_const_zero,
      Pi.single_apply]

/-- The second marginal of the vertex `(i, j)` is the vertex `e_j` of `∂Δ²`. -/
theorem marg2_vtx (k : Vtx) : marg2 (vtx k) = Pi.single k.2 1 := by
  funext j
  change ∑ i, cd (vtx k) (i, j) = _
  by_cases h : j = k.2
  · simp only [cd_vtx, Prod.ext_iff, h, and_true, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Pi.single_eq_same]
  · simp only [cd_vtx, Prod.ext_iff, h, and_false, if_false, Finset.sum_const_zero,
      Pi.single_apply]

/-- The first marginal of a weight vector on a face of the table is a point of `∂Δ²`. -/
theorem marg1_mem {u : Finset Vtx} (hu : u ∈ faceTable) {x : E9} (hx : IsWeight u x) :
    marg1 x ∈ stdSimplex ℝ (Fin 3) ∧ ∃ i, marg1 x i = 0 := by
  obtain ⟨i, hi⟩ := (faceTable_miss u hu).1
  refine ⟨⟨fun i => Finset.sum_nonneg fun j _ => hx.1 (i, j), ?_⟩, i, ?_⟩
  · exact (Fintype.sum_prod_type (cd x)).symm.trans hx.2.2
  · exact Finset.sum_eq_zero fun j _ => hx.2.1 (i, j) fun h => hi _ h rfl

/-- The second marginal of a weight vector on a face of the table is a point of `∂Δ²`. -/
theorem marg2_mem {u : Finset Vtx} (hu : u ∈ faceTable) {x : E9} (hx : IsWeight u x) :
    marg2 x ∈ stdSimplex ℝ (Fin 3) ∧ ∃ j, marg2 x j = 0 := by
  obtain ⟨j, hj⟩ := (faceTable_miss u hu).2
  refine ⟨⟨fun j => Finset.sum_nonneg fun i _ => hx.1 (i, j), ?_⟩, j, ?_⟩
  · exact (Fintype.sum_prod_type_right (cd x)).symm.trans hx.2.2
  · exact Finset.sum_eq_zero fun i _ => hx.2.1 (i, j) fun h => hj _ h rfl

/-- Every `i : Fin 3` is `0`, `1` or `2`. -/
theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-- A point of `∂Δ²` lies on an edge `e_i → e_{i+1}`: it is `(1 - s) e_i + s e_{i+1}`,
`s = p (i + 1) ∈ [0, 1]`. -/
theorem circ_edge (p : Circ) : ∃ i : Fin 3, 0 ≤ p.1 (i + 1) ∧ p.1 (i + 1) ≤ 1 ∧
    p.1 = (1 - p.1 (i + 1)) • Pi.single i 1 + p.1 (i + 1) • Pi.single (i + 1) 1 := by
  obtain ⟨⟨h0, hs⟩, i, hi⟩ := p.2
  rw [Fin.sum_univ_three] at hs
  have n0 := h0 0
  have n1 := h0 1
  have n2 := h0 2
  refine ⟨i + 1, ?_⟩
  rcases fin3_cases i with rfl | rfl | rfl <;>
  · simp only [Fin.isValue, Fin.reduceAdd]
    refine ⟨h0 _, by linarith, funext fun k => ?_⟩
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.isValue,
        Fin.reduceEq, if_true, if_false, mul_one, mul_zero] <;> linarith

/-- A convex combination of three points of a convex set lies in it. -/
theorem Convex.comb3_mem {S : Set E9} (hS : Convex ℝ S) {P Q R : E9} (hP : P ∈ S) (hQ : Q ∈ S)
    (hR : R ∈ S) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a • P + b • Q + c • R ∈ S := by
  have := hS.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![P, Q, R])
    (fun i _ => by rcases fin3_cases i with rfl | rfl | rfl <;> assumption)
    (by rw [Fin.sum_univ_three]; exact h)
    (fun i _ => by rcases fin3_cases i with rfl | rfl | rfl <;> assumption)
  rwa [Fin.sum_univ_three] at this

section Space

variable {K : SimplicialComplex ℝ E9} (hK : K.faces = staircaseFaces)
include hK

open scoped Classical in
/-- A point of `|K|` is a weight vector on a face of the table. -/
theorem exists_weight {x : E9} (hx : x ∈ K.space) : ∃ u ∈ faceTable, IsWeight u x := by
  rw [SimplicialComplex.mem_space_iff, hK] at hx
  obtain ⟨s, ⟨u, hu, rfl⟩, hxs⟩ := hx
  exact ⟨u, hu, isWeight_of_mem_convexHull hxs⟩

/-- The pair of marginals `|K| → Circ × Circ`. -/
def margMap (x : K.space) : Circ × Circ :=
  (⟨marg1 x, marg1_mem (exists_weight hK x.2).choose_spec.1
      (exists_weight hK x.2).choose_spec.2⟩,
    ⟨marg2 x, marg2_mem (exists_weight hK x.2).choose_spec.1
      (exists_weight hK x.2).choose_spec.2⟩)

/-- The pair of marginals is continuous. -/
theorem continuous_margMap : Continuous (margMap hK) := by
  have hc : ∀ k : Vtx, Continuous fun x : K.space => cd x k := fun k =>
    (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;>
    exact continuous_pi fun i => continuous_finsetSum _ fun j _ => hc _

/-- The pair of marginals is injective: the coupling is unique. -/
theorem margMap_injective : Function.Injective (margMap hK) := by
  intro x y hxy
  have h1 : marg1 x = marg1 y := congrArg (fun p : Circ × Circ => p.1.1) hxy
  have h2 : marg2 x = marg2 y := congrArg (fun p : Circ × Circ => p.2.1) hxy
  obtain ⟨u, hu, hx⟩ := exists_weight hK x.2
  obtain ⟨u', hu', hy⟩ := exists_weight hK y.2
  obtain ⟨t, ht, hut⟩ := faceTable_sub_triangle u hu
  obtain ⟨t', ht', hut'⟩ := faceTable_sub_triangle u' hu'
  exact Subtype.ext (eq_of_cd (eq_of_sums _ _ ht ht' hx.1 hy.1 (hx.mono hut).2.1
    (hy.mono hut').2.1 (congrFun h1) (congrFun h2)))

open scoped Classical in
/-- A convex combination of three vertices of a face of the table lies in `|K|`. -/
theorem comb3_mem_space {u : Finset Vtx} (hu : u ∈ faceTable) {P Q R : Vtx} (hP : P ∈ u)
    (hQ : Q ∈ u) (hR : R ∈ u) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : a • vtx P + b • vtx Q + c • vtx R ∈ K.space := by
  have hs : u.image vtx ∈ K.faces := by
    rw [hK]
    exact ⟨u, hu, rfl⟩
  have hm : ∀ {k}, k ∈ u → vtx k ∈ convexHull ℝ ((u.image vtx : Finset E9) : Set E9) :=
    fun hk => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem vtx hk))
  exact K.convexHull_subset_space hs
    (Convex.comb3_mem (convex_convexHull ℝ _) (hm hP) (hm hQ) (hm hR) ha hb hc h)

/-- The pair of marginals is surjective: the comonotone coupling of `(1 - s) e_i + s e_{i+1}`
and `(1 - t) e_j + t e_{j+1}` lies on the lower triangle at `(i, j)` if `t ≤ s`, on the upper
one if `s ≤ t`. -/
theorem margMap_surjective : Function.Surjective (margMap hK) := by
  rintro ⟨p, q⟩
  obtain ⟨i, hs0, hs1, hp⟩ := circ_edge p
  obtain ⟨j, ht0, ht1, hq⟩ := circ_edge q
  set s := p.1 (i + 1)
  set t := q.1 (j + 1)
  have hm : ∀ (x : E9) (hx : x ∈ K.space), marg1 x = p.1 → marg2 x = q.1 →
      margMap hK ⟨x, hx⟩ = (p, q) :=
    fun x hx h1 h2 => Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  rcases le_total t s with hts | hst
  · refine ⟨⟨_, comb3_mem_space hK (tri_mem_faceTable (i, j)).1 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (sub_nonneg.2 hs1) (sub_nonneg.2 hts) ht0 (by ring)⟩, hm _ _ ?_ ?_⟩
    · simp only [marg1_add, marg1_smul, marg1_vtx, hp]
      module
    · simp only [marg2_add, marg2_smul, marg2_vtx, hq]
      module
  · refine ⟨⟨_, comb3_mem_space hK (tri_mem_faceTable (i, j)).2 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (sub_nonneg.2 ht1) (sub_nonneg.2 hst) hs0 (by ring)⟩, hm _ _ ?_ ?_⟩
    · simp only [marg1_add, marg1_smul, marg1_vtx, hp]
      module
    · simp only [marg2_add, marg2_smul, marg2_vtx, hq]
      module

/-- `|K|` is compact: a finite union of convex hulls of finite sets. -/
theorem isCompact_space : IsCompact K.space := by
  have hf : K.faces.Finite := by
    rw [hK]
    exact faceTable.finite_toSet.image _
  exact hf.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

end Space

/-- The marginals are a homeomorphism `|K| ≃ₜ Circ × Circ` for every complex `K` with the
staircase faces: a continuous bijection from a compact space to a Hausdorff one. -/
theorem staircaseHomeoGoal : StaircaseHomeoGoal := by
  intro K hK
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 (isCompact_space hK)
  exact ⟨(continuous_margMap hK).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨margMap_injective hK, margMap_surjective hK⟩),
    fun _ => ⟨rfl, rfl⟩⟩

end PLTorusModel
