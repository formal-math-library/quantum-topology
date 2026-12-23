/-
Alexander's trick for piecewise-linear families of homeomorphisms of a cube.
-/
import Canon.Lemmas.StatementNotions.PLManifold.CubeManifold
import Canon.StatementNotions.PLHomeoGroup
import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Alexander's trick

A homeomorphism of a cube that fixes the boundary is joined to the identity: at time `u` it acts on
the cube of side length `u` in the corner, shrunk by the factor `u`.  The same works for
piecewise-linear families over a simplex, and gives piecewise-linear families over the cone on the
simplex.  So the simplicial set of the homeomorphisms of a ball that fix the boundary is
contractible.

## Main definitions

* `PLBlob.AlexanderTrick.cone f`: the family over the cone that joins the identity to `f`.
* `PLBlob.AlexanderTrick.contraction`: a simplicial set of families is contractible if it contains
  the cones of its families.
* `PLBlob.AlexanderTrick.homeoContraction e`: the contraction of the homeomorphisms of a ball.

## Main results

* `PLBlob.AlexanderTrick.continuous_cone`, `PLBlob.AlexanderTrick.isPLFamily_cone`: the cone of `f`
  is continuous or piecewise linear if `f` is.
-/

open CategoryTheory Function Opposite Set Topology

noncomputable section

namespace PLBlob.AlexanderTrick

variable {m n l : ℕ}

/-! ### Shrinking a map of the cube -/

/-- The point of the cube next to a point. -/
def toCube (y : Fin m → ℝ) : cube m :=
  ⟨(y ⊔ 0) ⊓ 1, le_inf le_sup_right zero_le_one, inf_le_right⟩

theorem toCube_of_mem {y : Fin m → ℝ} (h : y ∈ cube m) : toCube y = ⟨y, h⟩ :=
  Subtype.ext (by simp [toCube, sup_eq_left.2 h.1, inf_eq_left.2 h.2])

open Classical in
/-- The map `g` of the cube, carried to the cube of side length `u` with the same corner `0`.  The
points outside this cube are fixed. -/
def shrink (u : ℝ) (g : cube m → cube m) (y : Fin m → ℝ) : Fin m → ℝ :=
  if ∀ i, y i ≤ u then u • (g (toCube (u⁻¹ • y))).1 else y

/-- On the small cube the map is the shrunk one. -/
theorem shrink_smul {u : ℝ} (hu : 0 ≤ u) (g : cube m → cube m) (x : cube m) :
    shrink u g (u • x.1) = u • (g x).1 := by
  refine (if_pos fun i => mul_le_of_le_one_right hu (x.2.2 i)).trans ?_
  obtain rfl | hu := hu.eq_or_lt
  · rw [zero_smul, zero_smul]
  · rw [inv_smul_smul₀ hu.ne', toCube_of_mem x.2]

theorem shrink_eq_self (u : ℝ) (g : cube m → cube m) {y : Fin m → ℝ} (h : ¬∀ i, y i ≤ u) :
    shrink u g y = y := if_neg h

/-- The points of the small cube. -/
theorem exists_eq_smul {u : ℝ} {y : Fin m → ℝ} (hy : y ∈ cube m) (h : ∀ i, y i ≤ u) :
    ∃ x : cube m, u • x.1 = y := by
  obtain rfl | hu := eq_or_ne u 0
  · exact ⟨⟨y, hy⟩, (zero_smul ℝ y).trans (funext fun i => le_antisymm (hy.1 i) (h i))⟩
  · exact ⟨⟨u⁻¹ • y, fun i => mul_nonneg (inv_nonneg.2 ((hy.1 i).trans (h i))) (hy.1 i), fun i =>
      inv_mul_le_one_of_le₀ (h i) ((hy.1 i).trans (h i))⟩, smul_inv_smul₀ hu y⟩

theorem shrink_zero (g : cube m → cube m) (y : cube m) : shrink 0 g y = y := by
  by_cases h : ∀ i, y.1 i ≤ 0
  · obtain ⟨x, hx⟩ := exists_eq_smul y.2 h
    rw [← hx, shrink_smul le_rfl, zero_smul, zero_smul]
  · exact shrink_eq_self 0 _ h

section

variable {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
include hu

theorem shrink_mem (g : cube m → cube m) (y : cube m) : shrink u g y.1 ∈ cube m := by
  by_cases h : ∀ i, y.1 i ≤ u
  · obtain ⟨x, hx⟩ := exists_eq_smul y.2 h
    rw [← hx, shrink_smul hu.1]
    exact ⟨smul_nonneg hu.1 (g x).2.1, fun i => mul_le_one₀ hu.2 ((g x).2.1 i) ((g x).2.2 i)⟩
  · rw [shrink_eq_self u g h]
    exact y.2

theorem shrink_shrink (g g' : cube m → cube m) (y : cube m) :
    shrink u g (shrink u g' y) = shrink u (g ∘ g') y.1 := by
  by_cases h : ∀ i, y.1 i ≤ u
  · obtain ⟨x, hx⟩ := exists_eq_smul y.2 h
    rw [← hx, shrink_smul hu.1, shrink_smul hu.1, shrink_smul hu.1, comp_apply]
  · rw [shrink_eq_self u g' h, shrink_eq_self u g h, shrink_eq_self u _ h]

theorem shrink_id (y : cube m) : shrink u id y.1 = y := by
  by_cases h : ∀ i, y.1 i ≤ u
  · obtain ⟨x, hx⟩ := exists_eq_smul y.2 h
    rw [← hx, shrink_smul hu.1, id]
  · exact shrink_eq_self u _ h

/-- If the boundary points are fixed, then so are the points of the boundary and those outside the
small cube. -/
theorem shrink_of_fix {g : cube m → cube m} (hg : ∀ x, (∃ i, x.1 i = 0 ∨ x.1 i = 1) → g x = x)
    {y : cube m} (hy : ∃ i, y.1 i = 0 ∨ u ≤ y.1 i) : shrink u g y = y := by
  by_cases h : ∀ i, y.1 i ≤ u
  · obtain ⟨x, hx⟩ := exists_eq_smul y.2 h
    obtain rfl | hu' := eq_or_ne u 0
    · exact shrink_zero g y
    rw [← hx, shrink_smul hu.1, hg]
    obtain ⟨i, hi⟩ := hy
    have hi' : u * x.1 i = y.1 i := congrFun hx i
    refine ⟨i, hi.imp (fun h0 => ?_) fun h1 => ?_⟩
    · exact (mul_eq_zero.1 (hi'.trans h0)).resolve_left hu'
    · exact (x.2.2 i).antisymm (le_of_mul_le_mul_left (hi' ▸ (mul_one u).trans_le h1)
        (hu.1.lt_of_ne' hu'))
  · exact shrink_eq_self u _ h

end

/-! ### The cone on a simplex -/

/-- The point at height `u` on the segment from the first vertex to the point `t` of the opposite
face. -/
def join (u : Icc (0 : ℝ) 1) (t : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (n + 2)) :=
  ⟨Fin.cons (1 - u.1) (u.1 • t.1), by
    refine ⟨Fin.cases (sub_nonneg.2 u.2.2) fun i => mul_nonneg u.2.1 (t.2.1 i), ?_⟩
    rw [Fin.sum_univ_succ]
    simp [← Finset.mul_sum, t.2.2]⟩

theorem exists_join (s : stdSimplex ℝ (Fin (n + 2))) : ∃ u t, join u t = s := by
  have h := s.2.2
  rw [Fin.sum_univ_succ] at h
  have hi : ∑ i : Fin (n + 1), s.1 i.succ = 1 - s.1 0 := by linarith
  let u : Icc (0 : ℝ) 1 := ⟨1 - s.1 0, hi ▸ Finset.sum_nonneg fun i _ => s.2.1 _,
    sub_le_self _ (s.2.1 0)⟩
  have h0 : 1 - u.1 = s.1 0 := sub_sub_cancel _ _
  obtain hu | hu := eq_or_ne u.1 0
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => s.2.1 (Fin.succ i)).1 (hi.trans hu)
    exact ⟨u, stdSimplex.vertex 0, Subtype.ext (funext (Fin.cases h0 fun i =>
      ((congrArg (· * _) hu).trans (zero_mul _)).trans (h1 i (Finset.mem_univ i)).symm))⟩
  · refine ⟨u, ⟨fun i => u.1⁻¹ * s.1 i.succ, fun i => mul_nonneg (inv_nonneg.2 u.2.1) (s.2.1 _),
      ?_⟩, Subtype.ext (funext (Fin.cases h0 fun i => mul_inv_cancel_left₀ hu _))⟩
    rw [← Finset.mul_sum, hi, inv_mul_cancel₀ hu]

theorem eq_of_join_eq {u u' : Icc (0 : ℝ) 1} {t t' : stdSimplex ℝ (Fin (n + 1))}
    (h : join u' t' = join u t) : u' = u ∧ (u.1 ≠ 0 → t' = t) := by
  have hu : u' = u := Subtype.ext (sub_right_injective (congrFun (congrArg Subtype.val h) 0))
  subst hu
  exact ⟨rfl, fun h0 => Subtype.ext (funext fun i =>
    mul_left_cancel₀ h0 (congrFun (congrArg Subtype.val h) i.succ))⟩

/-- A map of the vertices that keeps the first one. -/
theorem map_join (θ : Fin (l + 1) → Fin (n + 1)) (u : Icc (0 : ℝ) 1)
    (t : stdSimplex ℝ (Fin (l + 1))) :
    stdSimplex.map (Fin.cases 0 (Fin.succ ∘ θ)) (join u t) = join u (stdSimplex.map θ t) := by
  classical
  refine Subtype.ext (funext fun i => ?_)
  show FunOnFinite.linearMap ℝ ℝ _ (join u t).1 i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [join]
  · have h : (join u (stdSimplex.map θ t)).1 i.succ = u.1 * FunOnFinite.linearMap ℝ ℝ θ t.1 i := rfl
    rw [h, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Finset.mul_sum]
    simp [join, (Fin.succ_ne_zero i).symm]

/-- The face opposite to the first vertex. -/
theorem map_succ (t : stdSimplex ℝ (Fin (n + 1))) : stdSimplex.map Fin.succ t = join 1 t := by
  classical
  refine Subtype.ext (funext fun i => ?_)
  show FunOnFinite.linearMap ℝ ℝ _ t.1 i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [join]

/-- The first vertex. -/
theorem map_const_zero (t : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map (fun _ => 0) t = join 0 t := by
  classical
  refine Subtype.ext (funext fun i => ?_)
  show FunOnFinite.linearMap ℝ ℝ _ t.1 i = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [join, t.2.2, (Fin.succ_ne_zero _).symm]

/-! ### The cone of a family -/

/-- The **cone** of a family of maps of the cube: it joins the identity, at the first vertex, to the
family, on the opposite face. -/
def cone (f : stdSimplex ℝ (Fin (n + 1)) → cube m → cube m) (s : stdSimplex ℝ (Fin (n + 2)))
    (y : cube m) : cube m :=
  ⟨shrink (exists_join s).choose (f (exists_join s).choose_spec.choose) y,
    shrink_mem (exists_join s).choose.2 _ _⟩

theorem cone_join (f : stdSimplex ℝ (Fin (n + 1)) → cube m → cube m) (u : Icc (0 : ℝ) 1)
    (t : stdSimplex ℝ (Fin (n + 1))) (y : cube m) : (cone f (join u t) y).1 = shrink u (f t) y := by
  obtain ⟨hu, ht⟩ := eq_of_join_eq (exists_join (join u t)).choose_spec.choose_spec
  refine (congrArg (fun v : Icc (0 : ℝ) 1 => shrink v _ _) hu).trans ?_
  obtain h0 | h0 := eq_or_ne u.1 0
  · rw [h0, shrink_zero, shrink_zero]
  · rw [ht h0]

variable {f : stdSimplex ℝ (Fin (n + 1)) → cube m → cube m}

theorem bijective_cone (hf : ∀ t, Bijective (f t)) (s) : Bijective (cone f s) := by
  obtain ⟨u, t, rfl⟩ := exists_join s
  obtain ⟨g, h1, h2⟩ := bijective_iff_has_inverse.1 (hf t)
  refine bijective_iff_has_inverse.2 ⟨cone (fun _ => g) (join u t), fun y => ?_, fun y => ?_⟩
  all_goals
    refine Subtype.ext ?_
    rw [cone_join, cone_join, shrink_shrink u.2]
  · rw [h1.comp_eq_id, shrink_id u.2]
  · rw [h2.comp_eq_id, shrink_id u.2]

theorem continuous_cone (hf : Continuous (uncurry f))
    (hfix : ∀ t x, (∃ i, x.1 i = 0 ∨ x.1 i = 1) → f t x = x) : Continuous (uncurry (cone f)) := by
  refine .subtype_mk (f := fun z : stdSimplex ℝ (Fin (n + 2)) × cube m => (cone f z.1 z.2).1) ?_ _
  have : CompactSpace (cube m) := isCompact_iff_compactSpace.1 isCompact_Icc
  let q (p : Icc (0 : ℝ) 1 × stdSimplex ℝ (Fin (n + 1)) × cube m) :
      stdSimplex ℝ (Fin (n + 2)) × cube m :=
    (join p.1 p.2.1, ⟨p.1.1 • p.2.2.1, smul_nonneg p.1.2.1 p.2.2.2.1, fun i =>
      mul_le_one₀ p.1.2.2 (p.2.2.2.1 i) (p.2.2.2.2 i)⟩)
  have hq : Continuous q := by
    refine .prodMk (.subtype_mk (continuous_pi (Fin.cases ?_ fun i => ?_)) _) (by fun_prop)
    · exact (by fun_prop : Continuous fun p : Icc (0 : ℝ) 1 × stdSimplex ℝ (Fin (n + 1)) × cube m =>
        1 - p.1.1)
    · exact (continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hc : Continuous fun p : Icc (0 : ℝ) 1 × stdSimplex ℝ (Fin (n + 1)) × cube m =>
      p.1.1 • (f p.2.1 p.2.2).1 :=
    (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (hf.comp continuous_snd))
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have h1 := hq.isClosedMap _ (hC.preimage hc)
  have h2 : IsClosed (⋃ i, {z : stdSimplex ℝ (Fin (n + 2)) × cube m | 1 - z.1.1 0 ≤ z.2.1 i}) :=
    isClosed_iUnion_of_finite fun i => isClosed_le (continuous_const.sub
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)))
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  convert h1.union ((hC.preimage (continuous_subtype_val.comp continuous_snd)).inter h2) using 1
  ext ⟨s, y⟩
  constructor
  · intro h
    obtain ⟨u, t, rfl⟩ := exists_join s
    have h : shrink u (f t) y ∈ C := cone_join f u t y ▸ h
    by_cases hy : ∀ i, y.1 i ≤ u
    · obtain ⟨x, hx⟩ := exists_eq_smul y.2 hy
      refine .inl ⟨(u, t, x), ?_, Prod.ext rfl (Subtype.ext hx)⟩
      rwa [← hx, shrink_smul u.2.1] at h
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      rw [shrink_eq_self _ _ fun h' => (h' i).not_gt hi] at h
      exact .inr ⟨h, mem_iUnion.2 ⟨i, (sub_sub_cancel _ _).trans_le hi.le⟩⟩
  · rintro (⟨⟨u, t, x⟩, h, hz⟩ | ⟨h, h'⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
      show (cone f (join u t) _).1 ∈ C
      rw [cone_join, shrink_smul u.2.1]
      exact h
    · obtain ⟨u, t, rfl⟩ := exists_join s
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      show (cone f (join u t) _).1 ∈ C
      rw [cone_join, shrink_of_fix u.2 (hfix t) ⟨i, .inr ((sub_sub_cancel _ _).symm.trans_le hi)⟩]
      exact h

/-- If `f t x` is the value of the affine map `a` at `(t, x)`, then the value of the cone at the
points at height `u` over `t` and `x` is linear in these points. -/
theorem isPLFamily_cone (hf : IsPLFamily f)
    (hfix : ∀ t x, (∃ i, x.1 i = 0 ∨ x.1 i = 1) → f t x = x) : IsPLFamily (cone f) := by
  classical
  obtain ⟨A, hA⟩ := IsPL.exists_finset hf ((isCompact_stdSimplex ℝ _).prod isCompact_Icc)
  let L (a : (Fin (n + 1) → ℝ) × (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) :
      (Fin (n + 2) → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    a.linear ∘ₗ (LinearMap.funLeft ℝ ℝ Fin.succ).prodMap .id +
      LinearMap.toSpanSingleton ℝ _ (a 0) ∘ₗ (∑ i : Fin (n + 1), .proj i.succ) ∘ₗ .fst ℝ _ _
  have hL (a) (u : Icc (0 : ℝ) 1) (t : stdSimplex ℝ (Fin (n + 1))) (x : cube m) :
      L a ((join u t).1, u.1 • x.1) = u.1 • a (t.1, x.1) := by
    have h1 : ∑ i : Fin (n + 1), (join u t).1 i.succ = u := by
      show ∑ i, u.1 * t.1 i = u
      rw [← Finset.mul_sum, t.2.2, mul_one]
    have h2 : a.linear ((join u t).1 ∘ Fin.succ, u.1 • x.1) = u.1 • a.linear (t.1, x.1) :=
      (map_smul a.linear u.1 (t.1, x.1)).symm ▸ rfl
    have h3 := congrFun a.decomp (t.1, x.1)
    simp [L, h1, h2, h3, LinearMap.funLeft, smul_add]
  refine isPL_iff.2 ⟨(continuous_cone hf.continuous_uncurry hfix).comp (by fun_prop : Continuous
    fun z : (stdSimplex ℝ (Fin (n + 2)) ×ˢ cube m : Set _) =>
      ((⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩) : stdSimplex ℝ (Fin (n + 2)) × cube m)),
    fun _ => ⟨univ, Filter.univ_mem, insert AffineMap.snd (A.image fun a => (L a).toAffineMap),
      ?_⟩⟩
  rintro ⟨⟨s, y⟩, hs, hy⟩ -
  obtain ⟨u, t, h⟩ := exists_join ⟨s, hs⟩
  obtain rfl : (join u t).1 = s := congrArg Subtype.val h
  have key : (cone f ⟨_, hs⟩ ⟨y, hy⟩).1 = shrink u (f t) y := cone_join f u t ⟨y, hy⟩
  by_cases hu : ∀ i, y i ≤ u
  · obtain ⟨x, rfl⟩ := exists_eq_smul hy hu
    obtain ⟨a, ha, h⟩ := hA ⟨(t.1, x.1), t.2, x.2⟩
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha),
      key.trans ((shrink_smul u.2.1 _ x).trans ((congrArg (u.1 • ·) h).trans (hL a u t x).symm))⟩
  · exact ⟨_, Finset.mem_insert_self _ _, key.trans (shrink_eq_self _ _ hu)⟩

/-! ### Simplicial sets of families -/

/-- A simplicial set, with the map to a point. -/
def augmented (T : SSet.{0}) : SimplicialObject.Augmented Type where
  left := T
  right := PUnit
  hom := { app _ := TypeCat.ofHom fun _ => PUnit.unit }

section

variable {T : SSet.{0}}
  {ev : ∀ {n}, T.obj (op (.mk n)) → stdSimplex ℝ (Fin (n + 1)) → cube m → cube m}
  (hev : ∀ n, (ev (n := n)).Injective)
  (hmap : ∀ {l n} (θ : SimplexCategory.mk l ⟶ .mk n) σ t,
    ev (T.map θ.op σ) t = ev σ (stdSimplex.map θ t))
  {c : ∀ {n}, T.obj (op (.mk n)) → T.obj (op (.mk (n + 1)))}
  (hc : ∀ {n} σ, ev (c (n := n) σ) = cone (ev σ))
include hev hmap hc

/-- The restriction of a cone. -/
theorem map_cone (θ : SimplexCategory.mk l ⟶ .mk n)
    (θ' : SimplexCategory.mk (l + 1) ⟶ .mk (n + 1))
    (h : ∀ i, θ' i = Fin.cases 0 (Fin.succ ∘ θ) i) (σ) :
    T.map θ'.op (c σ) = c (T.map θ.op σ) := by
  refine hev _ (funext fun s => funext fun y => ?_)
  obtain ⟨u, t, rfl⟩ := exists_join s
  rw [hmap, hc, hc, funext h, map_join]
  exact Subtype.ext ((cone_join _ u _ y).trans
    ((cone_join _ u t y).trans congr(shrink u $(hmap θ σ t) y)).symm)

/-- **Alexander's trick.**  A simplicial set of families of maps of the cube is contractible if it
contains the identity and the cone of each of its families. -/
def contraction (i : T.obj (op (.mk 0))) (hi : ev i = fun _ => id) :
    (augmented T).ExtraDegeneracy where
  s' := TypeCat.ofHom fun _ => i
  s _ := TypeCat.ofHom c
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    ext σ
    refine hev 0 (funext fun t => (hmap (SimplexCategory.δ (1 : Fin 2)) (c σ) t).trans ?_)
    rw [show ⇑(SimplexCategory.δ (1 : Fin 2)) = fun _ => (0 : Fin 2) from
      funext (Fin.forall_fin_one.2 rfl), map_const_zero]
    exact funext fun y => ((congrFun₂ (hc σ) _ _).trans (Subtype.ext ((cone_join _ _ _ _).trans
      (shrink_zero _ _)))).trans (congrFun₂ hi t y).symm
  s_comp_δ₀ n := by
    ext σ
    refine hev n (funext fun t => funext fun y => ?_)
    have h := shrink_smul zero_le_one (ev (n := n) σ t) y
    rw [one_smul, one_smul] at h
    exact congr($(hmap (SimplexCategory.δ (0 : Fin (n + 2))) (c σ) t) y).trans
      (congr($(hc σ) $(map_succ t) y).trans (Subtype.ext ((cone_join _ _ _ _).trans h)))
  s_comp_δ n i := by
    ext σ
    exact map_cone hev hmap hc (SimplexCategory.δ i) (SimplexCategory.δ i.succ)
      (Fin.cases rfl (Fin.succ_succAbove_succ i)) σ
  s_comp_σ n i := by
    ext σ
    exact map_cone hev hmap hc (SimplexCategory.σ i) (SimplexCategory.σ i.succ)
      (Fin.cases rfl (Fin.succ_predAbove_succ i)) σ

end

/-! ### The homeomorphisms of a ball -/

variable {k : ℕ} {X : Manifold (k + 1)} (e : X.Homeo (cubeManifold (k + 1)))

/-- The cone of a family of maps of a ball, with the coordinates `e` in the cube. -/
def ballCone (f : stdSimplex ℝ (Fin (n + 1)) → X → X) (s : stdSimplex ℝ (Fin (n + 2))) : X → X :=
  e.symm ∘ cone (fun t => e ∘ f t ∘ e.symm) s ∘ e

section

variable {f : stdSimplex ℝ (Fin (n + 1)) → X → X}

theorem bijective_ballCone (hf : ∀ t, Bijective (f t)) (s) : Bijective (ballCone e f s) :=
  (EquivLike.bijective e.symm).comp ((bijective_cone (fun t => (EquivLike.bijective e).comp
    ((hf t).comp (EquivLike.bijective e.symm))) s).comp (EquivLike.bijective e))

variable (hf : ∀ t x, f t (X.incl x) = X.incl x)
include hf

theorem apply_eq_self (t) (y : cube (k + 1)) (hy : ∃ i, y.1 i = 0 ∨ y.1 i = 1) :
    e (f t (e.symm y)) = y := by
  obtain ⟨x, rfl⟩ : ∃ x, e x = y := EquivLike.surjective e y
  rw [e.symm_apply_apply]
  exact congrArg e (hf t ⟨x.1, (X.mem_boundary_iff e x).2
    ((mem_boundarySet_Icc_iff (fun _ => zero_lt_one) (e x).2).2 hy)⟩)

theorem ballCone_incl (s) (x : X.boundary) : ballCone e f s (X.incl x) = X.incl x := by
  obtain ⟨u, t, rfl⟩ := exists_join s
  obtain ⟨i, hi⟩ := (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) (e (X.incl x)).2).1
    ((X.mem_boundary_iff e (X.incl x)).1 x.2)
  exact (congrArg e.symm (Subtype.ext ((cone_join _ u t _).trans (shrink_of_fix u.2
    (apply_eq_self e hf t) ⟨i, hi.imp_right fun h => u.2.2.trans_eq h.symm⟩)))).trans
      (e.symm_apply_apply _)

end

/-- The **contraction** of the homeomorphisms of a ball that fix the boundary. -/
def homeoContraction : (augmented (homeoSimplices X X 1)).ExtraDegeneracy :=
  contraction (ev := fun σ t => e ∘ homeoSimplices.eval σ t ∘ e.symm)
    (fun _ σ τ h => homeoSimplices.ext (funext fun t => funext fun x => by
      simpa using congrFun₂ h t (e x)))
    (fun _ _ _ => rfl)
    (c := fun σ => homeoSimplices.mk (ballCone e (homeoSimplices.eval σ))
      (e.symm.isPL.isPLFamily.comp ((isPLFamily_cone (e.isPL.isPLFamily.comp
        ((homeoSimplices.isPLFamily_eval σ).comp e.symm.isPL.isPLFamily))
          (apply_eq_self e (homeoSimplices.eval_incl σ))).comp e.isPL.isPLFamily))
      (bijective_ballCone e (homeoSimplices.bijective_eval σ))
      (ballCone_incl e (homeoSimplices.eval_incl σ)))
    (fun _ => funext fun _ => funext fun y =>
      (e.apply_symm_apply _).trans (congrArg _ (e.apply_symm_apply y)))
    (homeoSimplices.mk (fun _ => id) isPL_id.isPLFamily (fun _ => bijective_id) fun _ _ => rfl)
    (funext fun _ => funext e.apply_symm_apply)

/-- The contraction of the homeomorphisms of the cube. -/
def extraDegeneracy (k : ℕ) :
    (augmented (homeoSimplices (cubeManifold (k + 1)) (cubeManifold (k + 1)) 1)).ExtraDegeneracy :=
  homeoContraction (.refl _)

end PLBlob.AlexanderTrick

end
