import Canon.Lemmas.SingularHomology.EuclideanDegree
import Canon.Lemmas.SingularHomology.ZeroSetClass

/-!
# The class of a finite zero set as a sum of local signs

Let `c = (U, f)` be a chart on a Hausdorff space whose zeros are finitely many points `eᵢ 0`,
centres of coordinate parametrisations `eᵢ : ℝ^ι → X`.  If near each of them every coordinate of
`f ∘ eᵢ` has the sign `sᵢⱼ` times the sign of the same coordinate of the argument, the class of
`c` is `∑ᵢ (∏ⱼ sᵢⱼ)` times the class of the parametrisation.  For a manifold with its orientation
class this is the count of the intersection points with their signs.

## Main definitions and results

* `AlgebraicTopology.ZeroSetChart.coordChart`: the chart of a parametrisation.
* `AlgebraicTopology.ZeroSetChart.localClass_coordChart_eq_of_homotopic`: parametrisations that
  differ by a map homotopic to the identity have the same class.
* `AlgebraicTopology.ZeroSetChart.localClass_eq_sum_signs`: the sum of local signs.
-/

open CategoryTheory Set Topology Matrix Filter

universe v

namespace AlgebraicTopology

namespace ZeroSetChart

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X] {ι : Type}

/-- The zero set of the inverse of an open embedding is the image of zero. -/
theorem image_preimage_symm_toHomeomorph (e : C(ι → ℝ, X)) (he : IsOpenEmbedding e) :
    Subtype.val '' ((he.isEmbedding.toHomeomorph.symm : C(range e, ι → ℝ)) ⁻¹' {0}) = {e 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : he.isEmbedding.toHomeomorph.symm y = 0 := hy
    rw [← he.isEmbedding.toHomeomorph.apply_symm_apply y, h]
    rfl
  · rintro rfl
    exact ⟨⟨e 0, mem_range_self 0⟩, he.isEmbedding.toHomeomorph.symm_apply_apply 0, rfl⟩

/-- The chart of a parametrisation of an open subset: its inverse. -/
noncomputable def coordChart [T1Space X] (e : C(ι → ℝ, X)) (he : IsOpenEmbedding e) :
    ZeroSetChart X (ι → ℝ) where
  nhd := range e
  isOpen_nhd := he.isOpen_range
  toMap := (he.isEmbedding.toHomeomorph.symm : C(range e, ι → ℝ))
  isClosed_zeroSet := by
    rw [image_preimage_symm_toHomeomorph e he]
    exact isClosed_singleton

/-- The chart of a parametrisation vanishes at the image of zero only. -/
theorem zeroSet_coordChart [T1Space X] (e : C(ι → ℝ, X)) (he : IsOpenEmbedding e) :
    (coordChart e he).zeroSet = {e 0} :=
  image_preimage_symm_toHomeomorph e he

/-- The chart of a parametrisation inverts it. -/
theorem coordChart_toMap_apply [T1Space X] (e : C(ι → ℝ, X)) (he : IsOpenEmbedding e) (y : ι → ℝ)
    (h : e y ∈ range e) : (coordChart e he).toMap ⟨e y, h⟩ = y :=
  he.isEmbedding.toHomeomorph.symm_apply_apply y

/-- Parametrisations that differ by an injective map homotopic to the identity give the same
class. -/
theorem localClass_coordChart_eq_of_homotopic [T1Space X] (e e' : C(ι → ℝ, X))
    (he : IsOpenEmbedding e) (he' : IsOpenEmbedding e') (h : C(X, X))
    (hh : h.Homotopic (ContinuousMap.id X)) (hinj : Function.Injective h)
    (hee' : ∀ y, h (e y) = e' y) (k : ℕ) :
    (coordChart e he).localClass R k = (coordChart e' he').localClass R k := by
  have hU : MapsTo h (range e) (range e') := fun x ⟨y, hy⟩ => ⟨y, (hy ▸ hee' y).symm⟩
  rw [← (coordChart e' he').localClass_comp_map R (coordChart e he) h hU,
    homologyMap_singularChainMap_eq_of_homotopic R hh, singularChainMap_id,
    HomologicalComplex.homologyMap_id, Category.id_comp]
  · rintro ⟨_, y, rfl⟩
    have e1 : (⟨h (e y), hU ⟨y, rfl⟩⟩ : range e') = ⟨e' y, mem_range_self y⟩ :=
      Subtype.ext (hee' y)
    exact ((coordChart_toMap_apply e he y _).trans (coordChart_toMap_apply e' he' y _).symm).trans
      (congrArg (coordChart e' he').toMap e1).symm
  · intro x hx
    rw [mem_preimage, zeroSet_coordChart, mem_singleton_iff, ← hee'] at hx
    exact ⟨0, (hinj hx).symm⟩

variable [Fintype ι] [DecidableEq ι]

/-- A diagonal matrix of signs acts on the local homology at zero by their product. -/
theorem map_diagonal_units (s : ι → ℤˣ) {g : C(ι → ℝ, ι → ℝ)}
    (hg : ∀ x j, g x j = ((s j : ℤ) : ℝ) * x j)
    (hg' : MapsTo g ({0}ᶜ : Set (ι → ℝ)) {0}ᶜ) :
    relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hg'
      (Fintype.card ι) = (((∏ j, s j : ℤˣ) : ℤ) : R) • 𝟙 _ := by
  let A : Matrix ι ι ℝ := Matrix.diagonal fun j => ((s j : ℤ) : ℝ)
  have hA : ∀ x, g x = A *ᵥ x := fun x => funext fun j => by
    rw [hg, Matrix.mulVec_diagonal]
  have hdet : A.det = (((∏ j, s j : ℤˣ) : ℤ) : ℝ) := by
    rw [Matrix.det_diagonal, Units.coe_prod, Int.cast_prod]
  rcases Int.units_eq_one_or (∏ j, s j) with h | h
  · rw [relativeHomology.map_mulVec_of_det_pos R (by rw [hdet, h]; simp) hA, h]
    simp
  · rw [relativeHomology.map_mulVec_of_det_neg R (by rw [hdet, h]; simp) hA, h]
    simp

/-- **The sum of local signs.** -/
theorem localClass_eq_sum_signs [T2Space X] (c : ZeroSetChart X (ι → ℝ)) {I : Type} [Fintype I]
    [DecidableEq I] (e : I → C(ι → ℝ, X)) (he : ∀ i, IsOpenEmbedding (e i))
    (hinj : Function.Injective fun i => e i 0) (hnhd : ∀ i, e i 0 ∈ c.nhd)
    (hZ : ∀ x ∈ c.zeroSet, ∃ i, e i 0 = x) (s : I → ι → ℤˣ)
    (hs : ∀ i, ∀ᶠ y in 𝓝 (0 : ι → ℝ), ∀ (hy : e i y ∈ c.nhd) (j : ι), y j ≠ 0 →
      0 < ((s i j : ℤ) : ℝ) * y j * c.toMap ⟨e i y, hy⟩ j) {k : ℕ} (hk : k = Fintype.card ι) :
    c.localClass R k = ∑ i, (((∏ j, s i j : ℤˣ) : ℤ) : R) •
      (coordChart (e i) (he i)).localClass R k := by
  subst hk
  obtain ⟨U, hU, hUd⟩ := (finite_range fun i => e i 0).t2_separation
  have hW : ∀ i, ∃ W : Set (ι → ℝ), IsOpen W ∧ 0 ∈ W ∧ ∀ y ∈ W, e i y ∈ U (e i 0) ∧
      ∃ hy : e i y ∈ c.nhd, ∀ j, y j ≠ 0 →
        0 < ((s i j : ℤ) : ℝ) * y j * c.toMap ⟨e i y, hy⟩ j := by
    intro i
    have h1 : ∀ᶠ y in 𝓝 (0 : ι → ℝ), e i y ∈ U (e i 0) ∧ e i y ∈ c.nhd :=
      (e i).continuous.continuousAt.preimage_mem_nhds
        (((hU (e i 0)).2.inter c.isOpen_nhd).mem_nhds ⟨(hU _).1, hnhd i⟩)
    obtain ⟨W, hWsub, hWo, hW0⟩ := eventually_nhds_iff.1 (h1.and (hs i))
    exact ⟨W, hWo, hW0, fun y hy => ⟨(hWsub y hy).1.1, (hWsub y hy).1.2,
      (hWsub y hy).2 (hWsub y hy).1.2⟩⟩
  choose W hWo hW0 hWp using hW
  let V : I → Set X := fun i => e i '' W i
  have hVo : ∀ i, IsOpen (V i) := fun i => (he i).isOpenMap _ (hWo i)
  have hVc : ∀ i, V i ⊆ c.nhd := by
    rintro i _ ⟨y, hy, rfl⟩
    exact (hWp i y hy).2.1
  have hVz : c.zeroSet ⊆ ⋃ i, V i := fun x hx => by
    obtain ⟨i, rfl⟩ := hZ x hx
    exact mem_iUnion.2 ⟨i, 0, hW0 i, rfl⟩
  have hfin : c.zeroSet.Finite := (finite_range fun i => e i 0).subset fun x hx => hZ x hx
  let c₀ := c.restrict (⋃ i, V i) (isOpen_iUnion hVo) (iUnion_subset hVc)
    (by rw [inter_eq_left.2 hVz]; exact c.isClosed_zeroSet)
  let d : I → ZeroSetChart X (ι → ℝ) := fun i =>
    c.restrict (V i) (hVo i) (hVc i) ((hfin.subset inter_subset_left).isClosed)
  have hdisj : Pairwise (Function.onFun Disjoint fun i => (d i).nhd) := by
    intro i l hil
    refine (hUd (mem_range_self i) (mem_range_self l) fun h => hil (hinj h)).mono ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (hWp i y hy).1
    · rintro _ ⟨y, hy, rfl⟩
      exact (hWp l y hy).1
  rw [← c.localClass_eq_of_subset R c₀ (iUnion_subset hVc) (fun y => rfl) hVz,
    c₀.localClass_eq_sum R d (fun i => subset_iUnion V i) (fun i y => rfl) hdisj subset_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- the piece `i` is compared with the signed parametrisation
  let g : C(ι → ℝ, ι → ℝ) := ⟨fun x j => ((s i j : ℤ) : ℝ) * x j, by fun_prop⟩
  have hg : MapsTo g ({0}ᶜ : Set (ι → ℝ)) {0}ᶜ := by
    intro x hx h0
    refine hx (funext fun j => ?_)
    have h1 : ((s i j : ℤ) : ℝ) * x j = 0 := congr_fun (h0 : g x = 0) j
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (s i j).ne_zero)
  have hVr : V i ⊆ (coordChart (e i) (he i)).nhd := image_subset_range _ _
  let p := (coordChart (e i) (he i)).restrict (V i) (hVo i) hVr
    ((((finite_singleton _).subset (zeroSet_coordChart (e i) (he i)).le).subset
      inter_subset_left).isClosed)
  have hgp : IsClosed (Subtype.val '' ((g.comp p.toMap) ⁻¹' {0})) := by
    convert p.isClosed_zeroSet using 2
    refine Set.ext fun y => ?_
    constructor
    · intro h
      by_contra h0
      exact hg h0 h
    · intro h
      show g (p.toMap y) = 0
      rw [(h : p.toMap y = 0)]
      exact funext fun j => mul_zero _
  let q : ZeroSetChart X (ι → ℝ) := ⟨V i, hVo i, g.comp p.toMap, hgp⟩
  have hseg : (d i).localClass R (Fintype.card ι) = q.localClass R (Fintype.card ι) := by
    refine localClass_eq_of_segment R (d i) q rfl (isClosed_singleton (x := e i 0))
      (singleton_subset_iff.2 ⟨0, hW0 i, rfl⟩) ?_ _
    rintro _ ⟨y, hy, rfl⟩ hne t ht h0
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra! hall
      exact hne (congrArg (e i) (funext hall : y = 0))
    obtain ⟨-, hyc, hp⟩ := hWp i y hy
    have h2 : (1 - t) * c.toMap ⟨e i y, hyc⟩ j + t * (((s i j : ℤ) : ℝ) *
        (coordChart (e i) (he i)).toMap ⟨e i y, mem_range_self y⟩ j) = 0 := congr_fun h0 j
    rw [coordChart_toMap_apply] at h2
    have hs2 : ((s i j : ℤ) : ℝ) * ((s i j : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have h3 : 0 < y j * y j := mul_self_pos.2 hj
    have h4 : (1 - t) * (((s i j : ℤ) : ℝ) * y j * c.toMap ⟨e i y, hyc⟩ j) +
        t * (y j * y j) = 0 := by
      linear_combination (((s i j : ℤ) : ℝ) * y j) * h2 - t * (y j * y j) * hs2
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · nlinarith [hp j hj]
    · nlinarith [hp j hj, mul_pos htpos h3, mul_nonneg (sub_nonneg.2 ht.2) (hp j hj).le]
  rw [hseg, p.localClass_postcomp R g hg q rfl (fun y => rfl) (funext fun j => mul_zero _),
    (coordChart (e i) (he i)).localClass_eq_of_subset R p hVr (fun y => rfl) (by
      rw [zeroSet_coordChart, singleton_subset_iff]
      exact ⟨0, hW0 i, rfl⟩), map_diagonal_units R (s i) (fun x j => rfl) hg]
  simp

/-- The sum of local signs after a functional on the local homology of the target, on a class
whose values at the parametrisations are all one. -/
theorem apply_localClass_eq_sum_signs [T2Space X] (c : ZeroSetChart X (ι → ℝ)) {I : Type}
    [Fintype I] [DecidableEq I] (e : I → C(ι → ℝ, X)) (he : ∀ i, IsOpenEmbedding (e i))
    (hinj : Function.Injective fun i => e i 0) (hnhd : ∀ i, e i 0 ∈ c.nhd)
    (hZ : ∀ x ∈ c.zeroSet, ∃ i, e i 0 = x) (s : I → ι → ℤˣ)
    (hs : ∀ i, ∀ᶠ y in 𝓝 (0 : ι → ℝ), ∀ (hy : e i y ∈ c.nhd) (j : ι), y j ≠ 0 →
      0 < ((s i j : ℤ) : ℝ) * y j * c.toMap ⟨e i y, hy⟩ j) {k : ℕ} (hk : k = Fintype.card ι)
    (ε : relativeHomology R (univ : Set (ι → ℝ)) ({0}ᶜ : Set (ι → ℝ)) (subset_univ _) k →ₗ[R] R)
    (w : (singularChainComplexB R X).homology k)
    (hw : ∀ i, ε (((coordChart (e i) (he i)).localClass R k).hom w) = 1) :
    ε ((c.localClass R k).hom w) = ∑ i, (((∏ j, s i j : ℤˣ) : ℤ) : R) := by
  rw [c.localClass_eq_sum_signs R e he hinj hnhd hZ s hs hk, ModuleCat.hom_sum,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, map_smul, hw i, smul_eq_mul, mul_one]

end ZeroSetChart

end AlgebraicTopology
