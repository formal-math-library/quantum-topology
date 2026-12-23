/-
The cross product of fundamental cycles of two oriented manifolds.
-/
import Canon.Lemmas.Manifold.LocalCycleHomotopy
import Canon.Lemmas.RelativeCohomology.CrossEvaluation
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Staircase
import Canon.Manifold.Orientation.Prod
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The cross product of fundamental cycles

The cross product of two fundamental cycles is a fundamental cycle of the product, with the product
orientation.  The cross product of two simplices is a signed sum of simplices, one of which runs
along the first factor first.  The edges of this one have the product orientation.  It is the only
one that contains a point for which the last coordinate in the first simplex and the first
coordinate in the second simplex add up to more than one.

## Main results

* `Manifold.IsLocalCycleAt.crossChain`: chains which represent the orientations at two points.
* `Manifold.IsFundamentalCycle.crossChain`: fundamental cycles.
* `Manifold.IsFundamentalCycle.linearCombination_cochainCup_prod`: the value of a product of classes
  on the fundamental class of a product.
-/

open Set Module AlgebraicTopology CategoryTheory Simplicial
open StableMappingClass.Moduli.VertexList
open StableMappingClass.Moduli (crossChain readList readList_single pairSimplex listVertices
  toMap_pairSimplex_reindex)
open scoped Manifold

universe u

noncomputable section

namespace StableMappingClass.Moduli.VertexList

/-- Apart from the list which runs along the first factor first, the lists of a shuffle product
avoid the last vertex of the first factor together with the first one of the second. -/
theorem exists_shuffle_eq_single_add {A B : Type*} (a : A) (a' : List A) (b : B) (b' : List B)
    (ha : (a :: a').Nodup) (hb : b ∉ b') :
    ∃ R, shuffle (a :: a') (b :: b') = Finsupp.single ((a :: a').map (·, b) ++
          b'.map ((a :: a').getLast (List.cons_ne_nil _ _), ·)) 1 + R ∧
      ∀ l ∈ R.support, ((a :: a').getLast (List.cons_ne_nil _ _), b) ∉ l := by
  classical
  induction a' generalizing a with
  | nil => exact ⟨0, by rw [shuffle_singleton_left]; simp, by simp⟩
  | cons x a' ih =>
    obtain ⟨R, hR, hmem⟩ := ih x (List.nodup_cons.1 ha).2
    have hne : (x :: a').getLast (List.cons_ne_nil _ _) ≠ a := fun h =>
      (List.nodup_cons.1 ha).1 (h ▸ List.getLast_mem _)
    refine ⟨consChain ℤ (a, b) (R + (-1) ^ (x :: a').length • shuffle (a :: x :: a') b'), ?_, ?_⟩
    · rw [shuffle, hR, List.getLast_cons (List.cons_ne_nil _ _)]
      simp only [pointTerm, map_add, consChain_single, zero_add, List.map_cons,
        List.cons_append, add_assoc]
    · intro l hl
      rw [consChain, Finsupp.lmapDomain_apply] at hl
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.mem_cons, not_or]
      refine ⟨fun h => hne (congrArg Prod.fst h), fun h => ?_⟩
      rcases Finset.mem_union.1 (Finsupp.support_add hl') with h' | h'
      · exact hmem l' h' h
      · exact hb (mem_of_mem_support_shuffle (Finsupp.support_smul h') h).2

end StableMappingClass.Moduli.VertexList

namespace AlgebraicTopology

section Corner

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

/-- The vertices of the simplex of a product of two simplices which runs along the first factor
first. -/
def cornerVertex (m n : ℕ) (k : Fin (m + n + 1)) : Fin (m + 1) × Fin (n + 1) :=
  (⟨min k m, by omega⟩, ⟨k - m, by omega⟩)

/-- The simplex of the cross product of two simplices which runs along the first one first. -/
def cornerSimplex (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of (X × Y))) _⦋m + n⦌ :=
  pairSimplex (SingularSimplex.reindex (Prod.fst ∘ cornerVertex m n) σ)
    (SingularSimplex.reindex (Prod.snd ∘ cornerVertex m n) τ)

/-- A point for which the last coordinate in the first simplex and the first coordinate in the
second add up to more than one lies in one simplex of the cross product only. -/
theorem homologousRel_cornerSimplex (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) {x : X} {y : Y}
    {t₀ : stdSimplex ℝ (Fin (m + 1))} {s₀ : stdSimplex ℝ (Fin (n + 1))}
    (hσ : ∀ t, SingularSimplex.toMap σ t = x → t = t₀)
    (hτ : ∀ s, SingularSimplex.toMap τ s = y → s = s₀) (h : 1 < t₀ (Fin.last m) + s₀ 0) :
    HomologousRel {(x, y)}ᶜ (Finsupp.single (cornerSimplex σ τ) 1)
      (crossChain (m + n) (Finsupp.single σ 1) (Finsupp.single τ 1)) := by
  classical
  obtain ⟨R, hR, hmem⟩ := exists_shuffle_eq_single_add (0 : Fin (m + 1))
    ((List.finRange m).map Fin.succ) (0 : Fin (n + 1)) ((List.finRange n).map Fin.succ)
    (by rw [← List.finRange_succ]; exact List.nodup_finRange _)
    (by simp [Fin.succ_ne_zero])
  have hlast : ((0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ).getLast
      (List.cons_ne_nil _ _) = Fin.last m := by
    rw [List.getLast_eq_getElem]
    apply Fin.ext
    simp only [← List.finRange_succ, List.getElem_finRange, List.length_finRange]
    simp
  rw [hlast] at hR hmem
  rw [← List.finRange_succ, ← List.finRange_succ] at hR
  set L := (List.finRange (m + 1)).map (·, (0 : Fin (n + 1))) ++
    ((List.finRange n).map Fin.succ).map (Fin.last m, ·) with hL
  have hlen : L.length = m + n + 1 := by simp [hL]; omega
  have hv : listVertices L hlen = cornerVertex m n := by
    funext k
    simp only [listVertices, hL]
    rw [List.getElem_append]
    split_ifs with hk
    · simp at hk
      simp [cornerVertex]
      omega
    · simp at hk
      simp only [List.map_map, List.getElem_map, Function.comp_apply, List.getElem_finRange,
        cornerVertex, Prod.mk.injEq, Fin.ext_iff, List.length_map, List.length_finRange]
      simp
      omega
  refine ⟨0, readList (m + n) σ τ R, ?_, ?_⟩
  · rw [readList, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
    split_ifs with hl'
    · refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
      intro ht
      rw [mem_singleton_iff, toMap_pairSimplex_reindex, Prod.mk.injEq] at ht
      have h1 := congrArg (fun s : stdSimplex ℝ (Fin (m + 1)) => s (Fin.last m)) (hσ _ ht.1)
      have h2 := congrArg (fun s : stdSimplex ℝ (Fin (n + 1)) => s 0) (hτ _ ht.2)
      simp only [stdSimplex_map_apply] at h1 h2
      rw [← h1, ← h2, ← Finset.sum_union] at h
      · exact absurd (h.trans_le ((Finset.sum_le_univ_sum_of_nonneg fun k => t.2.1 k).trans_eq
          t.2.2)) (lt_irrefl _)
      · refine Finset.disjoint_filter.2 fun k _ hk hk' => hmem l hl ?_
        have : listVertices l hl' k ∈ l := List.getElem_mem _
        rwa [← hk, ← hk']
    · exact Submodule.zero_mem _
  · rw [map_zero, crossChain, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul, hR, map_add, readList_single _ _ _ _ hlen, hv]
    simp [cornerSimplex]

/-- If all coordinates of a point are positive, the last coordinate of its first projection and the
first coordinate of its second projection add up to more than one. -/
theorem one_lt_map_cornerVertex (m n : ℕ) {r : stdSimplex ℝ (Fin (m + n + 1))}
    (hr : ∀ k, 0 < r k) :
    1 < stdSimplex.map (Prod.fst ∘ cornerVertex m n) r (Fin.last m) +
      stdSimplex.map (Prod.snd ∘ cornerVertex m n) r 0 := by
  classical
  rw [stdSimplex_map_apply, stdSimplex_map_apply, ← Finset.sum_union_inter]
  have hu : (Finset.univ.filter fun k => (Prod.fst ∘ cornerVertex m n) k = Fin.last m) ∪
      (Finset.univ.filter fun k => (Prod.snd ∘ cornerVertex m n) k = 0) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, cornerVertex,
      Function.comp_apply, Fin.ext_iff, Fin.val_last, Fin.val_zero, iff_true]
    omega
  rw [hu, stdSimplex.sum_eq_one, lt_add_iff_pos_right]
  refine Finset.sum_pos (fun k _ => hr k) ⟨⟨m, by omega⟩, ?_⟩
  simp [cornerVertex, Fin.ext_iff]

/-- If all coordinates of a point are positive, so are those of its two projections. -/
theorem map_cornerVertex_pos (m n : ℕ) {r : stdSimplex ℝ (Fin (m + n + 1))} (hr : ∀ k, 0 < r k) :
    (∀ k, 0 < stdSimplex.map (Prod.fst ∘ cornerVertex m n) r k) ∧
      ∀ k, 0 < stdSimplex.map (Prod.snd ∘ cornerVertex m n) r k := by
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> rw [stdSimplex_map_apply]
  · refine Finset.sum_pos (fun k _ => hr k) ⟨⟨k, by omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cornerVertex, Function.comp_apply,
      Fin.ext_iff]
    omega
  · refine Finset.sum_pos (fun k _ => hr k) ⟨⟨m + k, by omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cornerVertex, Function.comp_apply,
      Fin.ext_iff]
    omega

end Corner

section Homologous

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

/-- The cross product of a chain carried by `A` and a chain is carried by the part over `A`. -/
theorem crossChain_mem_singularChainsIn_left {A : Set X} {r : ℕ} {c : singularChain X m}
    (hc : c ∈ singularChainsIn X A m) (z : singularChain Y n) :
    crossChain r c z ∈ singularChainsIn (X × Y) (Prod.fst ⁻¹' A) r := by
  have h := singularChainPush_mem_singularChainsIn r
    (⟨Prod.swap, continuous_swap⟩ : C(Y × X, X × Y)) (S := Prod.snd ⁻¹' A) (T := Prod.fst ⁻¹' A)
    (fun p hp => hp) (crossChain_mem_singularChainsIn (r := r) z hc)
  rw [StableMappingClass.Moduli.singularChainPush_swap_crossChain] at h
  have h' := Submodule.smul_mem _ ((-1 : ℤ) ^ (n * m)) h
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h'

/-- The cross products of homologous chains with a relative cycle are homologous. -/
theorem HomologousRel.crossChain_left {A : Set X} {B : Set Y} {z z' : singularChain X m}
    (h : HomologousRel A z z') {w : singularChain Y n}
    (hw : singularChainBoundary Y n w ∈ singularChainsIn Y B (n - 1)) :
    HomologousRel (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) (crossChain (m + n) z w)
      (crossChain (m + n) z' w) := by
  obtain ⟨v, u, hu, hv⟩ := h
  refine ⟨crossChain (m + n + 1) v w, crossChain (m + n) u w - (-1 : ℤ) ^ (m + 1) •
    crossChain (m + n) v (singularChainBoundary Y n w), ?_, ?_⟩
  · exact Submodule.sub_mem _
      (singularChainsIn_mono subset_union_left _ (crossChain_mem_singularChainsIn_left hu w))
      (Submodule.smul_mem _ _
        (singularChainsIn_mono subset_union_right _ (crossChain_mem_singularChainsIn v hw)))
  · have hsub : ∀ c c' : singularChain X m, crossChain (m + n) (c - c') w =
        crossChain (m + n) c w - crossChain (m + n) c' w := fun _ _ => map_sub _ _ _
    refine (CrossProduct.singularChainBoundary_crossChain (by omega) v w).trans ?_
    rw [hv]
    refine (congrArg (· + _) ((hsub _ _).trans (congrArg (· - _) (hsub _ _)))).trans ?_
    abel

/-- The cross products of a relative cycle with homologous chains are homologous. -/
theorem HomologousRel.crossChain_right {A : Set X} {B : Set Y} {z : singularChain X m}
    (hz : singularChainBoundary X m z ∈ singularChainsIn X A (m - 1)) {w w' : singularChain Y n}
    (h : HomologousRel B w w') :
    HomologousRel (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) (crossChain (m + n) z w)
      (crossChain (m + n) z w') := by
  obtain ⟨v, u, hu, hv⟩ := h
  have hs : (-1 : ℤ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨(-1 : ℤ) ^ m • crossChain (m + n + 1) z v, crossChain (m + n) z u - (-1 : ℤ) ^ m •
    crossChain (m + n) (singularChainBoundary X m z) v, ?_, ?_⟩
  · exact Submodule.sub_mem _
      (singularChainsIn_mono subset_union_right _ (crossChain_mem_singularChainsIn z hu))
      (Submodule.smul_mem _ _
        (singularChainsIn_mono subset_union_left _ (crossChain_mem_singularChainsIn_left hz v)))
  · have hsub : ∀ c c' : singularChain Y n, crossChain (m + n) z (c - c') =
        crossChain (m + n) z c - crossChain (m + n) z c' := fun c c' => by
      simp only [crossChain, map_sub, Finsupp.linearCombination_apply, smul_sub, Finsupp.sum_sub]
    rw [map_zsmul]
    refine (congrArg _ (CrossProduct.singularChainBoundary_crossChain (by omega) z v)).trans ?_
    rw [hv, smul_add, smul_smul, hs, one_smul]
    refine (congrArg (fun c : singularChain (X × Y) (m + n) => _ + c)
      ((hsub _ _).trans (congrArg (· - _) (hsub _ _)))).trans ?_
    abel

end Homologous

/-- Barycentric coordinates in a simplex with linearly independent edges are unique. -/
theorem eq_of_affine_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {m : ℕ} {a : Fin (m + 1) → E} {v : Fin m → E}
    (hv : LinearIndependent ℝ v) (ha : ∀ i, v i = a i.succ - a 0)
    {s t : stdSimplex ℝ (Fin (m + 1))}
    (h : SingularSimplex.affine a s = SingularSimplex.affine a t) : s = t := by
  obtain rfl : v = fun i => a i.succ - a 0 := funext ha
  rw [eq_simplexAround (stdSimplex.sum_eq_one t) (SingularSimplex.affine_apply a t).symm,
    affine_simplexAround, affine_simplexAround, add_right_inj, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at h
  have h1 : ∀ i : Fin m, s i.succ = t i.succ := fun i => by
    have h2 := Fintype.linearIndependent_iff.1 hv (fun i => s i.succ - t i.succ)
      (by rw [← h]; exact Finset.sum_congr rfl fun i _ => by module) i
    exact sub_eq_zero.1 h2
  have hs := stdSimplex.sum_eq_one s
  have ht := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => h1 i] at hs
  rw [Fin.sum_univ_succ] at ht
  refine stdSimplex.ext (funext fun k => Fin.cases ?_ h1 k)
  linarith

end AlgebraicTopology

namespace Manifold

/-- The edges of the simplex which runs along the first factor first have the product
orientation. -/
theorem exists_basis_cornerVertex {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (v : Basis (Fin (finrank ℝ E)) ℝ E) (v' : Basis (Fin (finrank ℝ F)) ℝ F)
    {a : Fin (finrank ℝ E + 1) → E} {b : Fin (finrank ℝ F + 1) → F}
    (ha : ∀ i, v i = a i.succ - a 0) (hb : ∀ i, v' i = b i.succ - b 0) :
    ∃ B : Basis (Fin (finrank ℝ (E × F))) ℝ (E × F),
      B.orientation = _root_.Orientation.prod v.orientation v'.orientation ∧
      ∀ (i : Fin (finrank ℝ (E × F))) (k : Fin (finrank ℝ E + finrank ℝ F + 1)), (k : ℕ) = i + 1 →
        B i = (a (cornerVertex _ _ k).1 - a 0, b (cornerVertex _ _ k).2 - b 0) := by
  let f : Dual ℝ (E × F) := v'.constr ℝ (fun _ => (1 : ℝ)) ∘ₗ LinearMap.snd ℝ E F
  have hf : f (a (Fin.last _) - a 0, 0) = 0 := by simp [f]
  refine ⟨((v.prod v').reindex (_root_.Orientation.finSumFinrankEquiv ℝ E F)).map
    (LinearEquiv.transvection hf), ?_, ?_⟩
  · rw [_root_.Orientation.prod_basis_orientation, Basis.orientation_map,
      _root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _), ← LinearEquiv.coe_det,
      LinearEquiv.transvection.det_eq_one, Units.val_one]
    exact one_pos
  · intro i k hk
    obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective i
    rw [Basis.map_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
      LinearEquiv.transvection.apply]
    rcases s with i | j
    · have hk' : cornerVertex (finrank ℝ E) (finrank ℝ F) k = (i.succ, 0) := by
        have hi := i.isLt
        simp only [_root_.Orientation.finSumFinrankEquiv, Equiv.trans_apply,
          finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd] at hk
        simp only [cornerVertex, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
        omega
      rw [hk']
      simp [f, ha]
    · have hk' : cornerVertex (finrank ℝ E) (finrank ℝ F) k = (Fin.last _, j.succ) := by
        simp only [_root_.Orientation.finSumFinrankEquiv, Equiv.trans_apply,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at hk
        simp only [cornerVertex, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_last]
        omega
      have hj : v.prod v' (Sum.inr j) = (0, v' j) :=
        Prod.ext (Basis.prod_apply_inr_fst _ _ _) (Basis.prod_apply_inr_snd _ _ _)
      have hfj : f (0, v' j) = 1 := by simp [f]
      rw [hk', hj, hfj]
      simp [← hb]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Around an interior point there is a simplex of the preferred chart in which the point has given
barycentric coordinates. -/
theorem exists_affine_eq_extChartAt [FiniteDimensional ℝ E] {m : ℕ} (hm : finrank ℝ E = m) {x : M}
    (hx : I.IsInteriorPoint x) (t : stdSimplex ℝ (Fin (m + 1))) :
    ∃ (a : Fin (m + 1) → E) (v : Basis (Fin m) ℝ E),
      (∀ i, v i = a i.succ - a 0) ∧ SingularSimplex.affine a t = extChartAt I x x ∧
      ∀ s, SingularSimplex.affine a s ∈ (extChartAt I x).target := by
  subst hm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ (I.isInteriorPoint_iff.1 hx)
  obtain ⟨v, hv⟩ := exists_basis_sum_norm_lt E hr
  refine ⟨simplexAround (extChartAt I x x) v t, v, fun i => (simplexAround_succ_sub _ _ _ i).symm,
    ?_, fun s => interior_subset (hball ?_)⟩
  · exact (SingularSimplex.affine_apply _ _).trans
      (sum_smul_simplexAround _ v (stdSimplex.sum_eq_one t))
  · rw [mem_ball_iff_norm, affine_simplexAround, add_sub_cancel_left]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans_lt hv
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) (abs_sub_le_iff.2 ?_)
    have h1 := stdSimplex.le_one s i.succ
    have h2 := stdSimplex.le_one t i.succ
    have h3 := stdSimplex.zero_le s i.succ
    have h4 := stdSimplex.zero_le t i.succ
    constructor <;> linarith

/-- A point has one set of barycentric coordinates in a simplex of its preferred chart. -/
theorem eq_of_toMap_affineSimplexOn_eq {m : ℕ} {x : M} {a : Fin (m + 1) → E}
    {v : Basis (Fin m) ℝ E} (ha : ∀ i, v i = a i.succ - a 0) {t₀ : stdSimplex ℝ (Fin (m + 1))}
    (ht₀ : SingularSimplex.affine a t₀ = extChartAt I x x)
    (haD : ∀ s, SingularSimplex.affine a s ∈ (extChartAt I x).target)
    (t : stdSimplex ℝ (Fin (m + 1)))
    (h : SingularSimplex.toMap
      (affineSimplexOn (continuousOn_extChartAt_symm (I := I) x) a haD) t = x) : t = t₀ := by
  rw [affineSimplexOn, SingularSimplex.toMap_ofMap] at h
  refine eq_of_affine_eq v.linearIndependent ha ?_
  rw [ht₀, ← (extChartAt I x).right_inv (haD t)]
  exact congrArg _ h

variable [IsManifold I 1 M]

/-- A simplex of the preferred chart around the point represents the orientation, with a sign. -/
theorem isLocalCycleAt_single_of_affine {o : Orientation I M} {x : M}
    {a : Fin (finrank ℝ E + 1) → E} {v : Basis (Fin (finrank ℝ E)) ℝ E}
    (ha : ∀ i, v i = a i.succ - a 0) {t₀ : stdSimplex ℝ (Fin (finrank ℝ E + 1))}
    (hpos : ∀ k, 0 < t₀ k) (ht₀ : SingularSimplex.affine a t₀ = extChartAt I x x)
    (haD : ∀ s, SingularSimplex.affine a s ∈ (extChartAt I x).target) {c : ℤ}
    (hc : v.orientation = o.toFun x ∧ c = 1 ∨ v.orientation = -o.toFun x ∧ c = -1) :
    IsLocalCycleAt o (Finsupp.single
      (affineSimplexOn (continuousOn_extChartAt_symm (I := I) x) a haD) c) x := by
  refine ⟨a, v, t₀, affineSimplexOn (continuousOn_extChartAt_symm (I := I) x) a haD, 0, 0, c,
    fun i k hk => ?_, hc, hpos, ht₀,
    fun t => ⟨haD t, DFunLike.congr_fun (SingularSimplex.toMap_ofMap _) t⟩,
    Submodule.zero_mem _, by simp⟩
  obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
  exact ha i

variable [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] {o : Orientation I M}
  {o' : Orientation J N} {m n : ℕ} {z : singularChain M m} {w : singularChain N n}

/-- **The cross product of chains which represent the orientations** of two manifolds at `x` and at
`y` represents the product orientation at `(x, y)`. -/
theorem IsLocalCycleAt.crossChain (hm : finrank ℝ E = m) (hn : finrank ℝ F = n) {x : M} {y : N}
    (hx : I.IsInteriorPoint x) (hy : J.IsInteriorPoint y) (hz : IsLocalCycleAt o z x)
    (hw : IsLocalCycleAt o' w y) : IsLocalCycleAt (o.prod o') (crossChain (m + n) z w) (x, y) := by
  classical
  subst hm hn
  let r : stdSimplex ℝ (Fin (finrank ℝ E + finrank ℝ F + 1)) := stdSimplex.barycenter
  have hr : ∀ k, 0 < r k := fun k => inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hsign : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (v : Basis (Fin (finrank ℝ V)) ℝ V) (q : _root_.Orientation ℝ V (Fin (finrank ℝ V))),
      ∃ c : ℤ, v.orientation = q ∧ c = 1 ∨ v.orientation = -q ∧ c = -1 := fun v q => by
    rcases v.orientation_eq_or_eq_neg q with h | h
    · exact ⟨1, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨h ▸ (neg_neg v.orientation).symm, rfl⟩⟩
  obtain ⟨a, v, ha, hat, haD⟩ := exists_affine_eq_extChartAt rfl hx
    (stdSimplex.map (Prod.fst ∘ cornerVertex _ (finrank ℝ F)) r)
  obtain ⟨b, v', hb, hbs, hbD⟩ := exists_affine_eq_extChartAt rfl hy
    (stdSimplex.map (Prod.snd ∘ cornerVertex (finrank ℝ E) _) r)
  obtain ⟨c, hc⟩ := hsign v (o.toFun x)
  obtain ⟨d, hd⟩ := hsign v' (o'.toFun y)
  set σ := affineSimplexOn (continuousOn_extChartAt_symm (I := I) x) a haD with hσ
  set τ := affineSimplexOn (continuousOn_extChartAt_symm (I := J) y) b hbD with hτ
  have hσx : IsLocalCycleAt o (Finsupp.single σ c) x :=
    isLocalCycleAt_single_of_affine ha (map_cornerVertex_pos _ _ hr).1 hat haD hc
  have hτy : IsLocalCycleAt o' (Finsupp.single τ d) y :=
    isLocalCycleAt_single_of_affine hb (map_cornerVertex_pos _ _ hr).2 hbs hbD hd
  have hcompl : Prod.fst ⁻¹' {x}ᶜ ∪ Prod.snd ⁻¹' {y}ᶜ = ({(x, y)}ᶜ : Set (M × N)) := by
    ext p
    simp [Prod.ext_iff, -not_and, not_and_or]
  -- the cross product is homologous to that of two simplices, and to one simplex of the latter
  have h1 := (hz.homologousRel rfl hx hσx).crossChain_left (hw.singularChainBoundary_mem rfl)
  have h2 := HomologousRel.crossChain_right (hσx.singularChainBoundary_mem rfl)
    (hw.homologousRel rfl hy hτy)
  have h3 := (homologousRel_cornerSimplex σ τ (eq_of_toMap_affineSimplexOn_eq ha hat haD)
    (eq_of_toMap_affineSimplexOn_eq hb hbs hbD) (one_lt_map_cornerVertex _ _ hr)).zsmul (c * d)
  have h4 : StableMappingClass.Moduli.crossChain (finrank ℝ E + finrank ℝ F) (Finsupp.single σ c)
      (Finsupp.single τ d) = (c * d) • StableMappingClass.Moduli.crossChain
        (finrank ℝ E + finrank ℝ F) (Finsupp.single σ 1) (Finsupp.single τ 1) := by
    rw [CrossProduct.crossChain_single, CrossProduct.crossChain_single, one_smul, one_smul,
      smul_smul]
  rw [hcompl] at h1 h2
  rw [h4] at h2
  refine IsLocalCycleAt.of_homologousRel ?_ (h3.trans (h1.trans h2).symm)
  -- this simplex is a simplex of the preferred chart, with the sign of the product orientation
  obtain ⟨B, hB, hBk⟩ := exists_basis_cornerVertex v v' ha hb
  have hsum : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + finrank ℝ F + 1)),
      ∑ k, t.1 k • ((a (cornerVertex _ (finrank ℝ F) k).1, b (cornerVertex (finrank ℝ E) _ k).2) :
        E × F) = (SingularSimplex.affine a (stdSimplex.map (Prod.fst ∘ cornerVertex _ _) t),
          SingularSimplex.affine b (stdSimplex.map (Prod.snd ∘ cornerVertex _ _) t)) := fun t => by
    rw [SingularSimplex.affine_map, SingularSimplex.affine_map, SingularSimplex.affine_apply,
      SingularSimplex.affine_apply]
    simp only [Prod.smul_mk, Function.comp_apply]
    exact Prod.ext Prod.fst_sum Prod.snd_sum
  refine ⟨fun k => (a (cornerVertex _ _ k).1, b (cornerVertex _ _ k).2), B, r, cornerSimplex σ τ, 0,
    0, c * d, fun i k hk => ?_, ?_, hr, ?_, fun t => ?_, Submodule.zero_mem _, by simp⟩
  · refine (hBk i k hk).trans ?_
    have h0 : cornerVertex (finrank ℝ E) (finrank ℝ F) 0 = (0, 0) := by
      simp [cornerVertex]
    beta_reduce
    rw [h0]
    rfl
  · let q : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x
    let q' : _root_.Orientation ℝ F (Fin (finrank ℝ F)) := o'.toFun y
    change B.orientation = _root_.Orientation.prod q q' ∧ _ ∨
      B.orientation = -_root_.Orientation.prod q q' ∧ _
    rw [hB]
    rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hd with ⟨h', rfl⟩ | ⟨h', rfl⟩
    · exact Or.inl ⟨congrArg₂ _ h h', rfl⟩
    · exact Or.inr ⟨(congrArg₂ _ h h').trans (_root_.Orientation.prod_neg_right _ _), rfl⟩
    · exact Or.inr ⟨(congrArg₂ _ h h').trans (_root_.Orientation.prod_neg_left _ _), rfl⟩
    · exact Or.inl ⟨(congrArg₂ _ h h').trans (_root_.Orientation.prod_neg_neg _ _), rfl⟩
  · rw [hsum, extChartAt_prod, hat, hbs]
    rfl
  · rw [hsum, extChartAt_prod]
    refine ⟨⟨haD _, hbD _⟩, (toMap_pairSimplex_reindex σ τ (cornerVertex _ _) t).trans ?_⟩
    rw [hσ, hτ, affineSimplexOn, affineSimplexOn, SingularSimplex.toMap_ofMap,
      SingularSimplex.toMap_ofMap]
    rfl

/-- **The cross product of fundamental cycles** is a fundamental cycle of the product. -/
theorem IsFundamentalCycle.crossChain (hz : IsFundamentalCycle o z)
    (hw : IsFundamentalCycle o' w) : IsFundamentalCycle (o.prod o') (crossChain (m + n) z w) := by
  obtain ⟨hm, hzb, hzx⟩ := isFundamentalCycle_iff.1 hz
  obtain ⟨hn, hwb, hwy⟩ := isFundamentalCycle_iff.1 hw
  refine isFundamentalCycle_iff.2 ⟨by rw [finrank_prod, hm, hn], ?_, fun p hp => ?_⟩
  · obtain hr | ⟨r, hr⟩ : m + n = 0 ∨ ∃ r, m + n = r + 1 := by
      rcases m + n with _ | r
      · exact Or.inl rfl
      · exact Or.inr ⟨r, rfl⟩
    · rw [hr]
      exact Submodule.zero_mem _
    · rw [hr, CrossProduct.singularChainBoundary_crossChain hr, ModelWithCorners.boundary_prod]
      exact Submodule.add_mem _ (singularChainsIn_mono (fun p hp => Or.inr ⟨hp, mem_univ _⟩) _
        (crossChain_mem_singularChainsIn_left hzb w)) (Submodule.smul_mem _ _
        (singularChainsIn_mono (fun p hp => Or.inl ⟨mem_univ _, hp⟩) _
          (crossChain_mem_singularChainsIn z hwb)))
  · obtain ⟨hx, hy⟩ : I.IsInteriorPoint p.1 ∧ J.IsInteriorPoint p.2 :=
      (Set.ext_iff.1 (ModelWithCorners.interior_prod (I := I) (J := J)) p).1 hp
    exact IsLocalCycleAt.crossChain hm hn hx hy (hzx _ hx) (hwy _ hy)

/-- **The value of a product of classes on the fundamental class of a product** of two closed
manifolds is the product of the values on the fundamental classes of the factors. -/
theorem IsFundamentalCycle.linearCombination_cochainCup_prod [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space N] [CompactSpace N] [BoundarylessManifold J N]
    {c : singularChain (M × N) (m + n)} (hz : IsFundamentalCycle o z)
    (hw : IsFundamentalCycle o' w) (hc : IsFundamentalCycle (o.prod o') c) {R : Type} [CommRing R]
    {φ : singularCochain M R m} (hφ : φ ∈ singularCocyclesB R M R m) {ψ : singularCochain N R n}
    (hψ : ψ ∈ singularCocyclesB R N R n) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) m n
        (singularCochainMap R R m (⟨Prod.fst, continuous_fst⟩ : C(M × N, M)) φ)
        (singularCochainMap R R n (⟨Prod.snd, continuous_snd⟩ : C(M × N, N)) ψ)) c =
      Finsupp.linearCombination ℤ φ z * Finsupp.linearCombination ℤ ψ w := by
  set χ := cochainCup (LinearMap.mul R R) m n
    (singularCochainMap R R m (⟨Prod.fst, continuous_fst⟩ : C(M × N, M)) φ)
    (singularCochainMap R R n (⟨Prod.snd, continuous_snd⟩ : C(M × N, N)) ψ)
  obtain ⟨v, hv⟩ := (hz.crossChain hw).exists_boundary_eq_sub hc
  have hχ : singularCoboundary R (M × N) R (m + n) χ = 0 :=
    cochainCup_mem_singularCocycles _
      (singularCocycleMap R R m (⟨Prod.fst, continuous_fst⟩ : C(M × N, M)) ⟨φ, hφ⟩).2
      (singularCocycleMap R R n (⟨Prod.snd, continuous_snd⟩ : C(M × N, N)) ⟨ψ, hψ⟩).2
  have h0 : Finsupp.linearCombination ℤ χ c =
      Finsupp.linearCombination ℤ χ (StableMappingClass.Moduli.crossChain (m + n) z w) := by
    rw [← sub_eq_zero, ← map_sub, ← hv]
    refine (linearCombination_singularCoboundary_eq (R := R) (m + n) χ v).symm.trans ?_
    rw [hχ]
    exact Finsupp.linearCombination_zero_apply ..
  rw [h0]
  refine linearCombination_cochainCup_crossChain (B := ∅) (fun θ => ?_) ?_ rfl hφ ⟨?_, hψ⟩
  · rw [hz.boundary_eq_zero]
    exact map_zero _
  · rw [hw.boundary_eq_zero]
    exact Submodule.zero_mem _
  · exact mem_relativeCochains_iff_forall.2 fun _ hσ => (hσ (Classical.arbitrary _)).elim

end Manifold
