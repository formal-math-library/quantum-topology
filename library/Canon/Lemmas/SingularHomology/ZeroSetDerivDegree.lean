/-
Classes of finite zero sets with invertible derivatives.
-/
import Canon.Lemmas.SingularHomology.ZeroSetLocalDegree
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The class of a finite zero set with invertible derivatives

The class of a chart whose finitely many zeros are regular is the sum of the classes of
parametrisations about them, with the signs of the determinants of the derivatives.  A translation
of a parametrisation does not change its class, and the class of a parametrisation is bijective
when the complement of its centre is contractible.

## Main results

* `AlgebraicTopology.ZeroSetChart.localClass_eq_sum_det`: the sum.
* `AlgebraicTopology.ZeroSetChart.localClass_coordChart_translate`: translations.
* `AlgebraicTopology.ZeroSetChart.bijective_localClass_coordChart`: generators.
-/

open CategoryTheory Set Topology Filter
open scoped Manifold

universe v

namespace AlgebraicTopology.ZeroSetChart

variable {X : Type} [TopologicalSpace X] {ι : Type}

/-- Homology goes isomorphically to homology relative to a contractible subset, above degree
one. -/
theorem bijective_toRelative_of_contractible (B : Set X) [ContractibleSpace B] (k : ℕ) :
    Function.Bijective (toRelative ℤ B (k + 2)).hom := by
  have h1 : Subsingleton ((singularChainComplexB ℤ B).homology (k + 1)) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      k.succ_ne_zero B
  have h2 : Subsingleton ((singularChainComplexB ℤ B).homology (k + 2)) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (k + 1).succ_ne_zero B
  have hS := pairShortComplex_shortExact ℤ (univ : Set X) B (subset_univ B)
  have e : IsIso (TopCat.ofHom (toUniv X)) :=
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of ↥(univ : Set X))
      (Homeomorph.Set.univ X).symm).isIso_hom
  have : IsIso (singularChainMap ℤ (toUniv X)) := Functor.map_isIso _ _
  have hmono : Mono (relativeHomology.fromAbsolute ℤ (univ : Set X) B (subset_univ B) (k + 2)) :=
    (hS.homology_exact₂ (k + 2)).mono_g
      ((ModuleCat.isZero_iff_subsingleton.2 h2).eq_of_src _ _)
  have hepi : Epi (relativeHomology.fromAbsolute ℤ (univ : Set X) B (subset_univ B) (k + 2)) :=
    (hS.homology_exact₃ (k + 2) (k + 1) rfl).epi_f
      ((ModuleCat.isZero_iff_subsingleton.2 h1).eq_of_tgt _ _)
  have : IsIso (relativeHomology.fromAbsolute ℤ (univ : Set X) B (subset_univ B) (k + 2)) :=
    isIso_of_mono_of_epi _
  have : IsIso (toRelative ℤ B (k + 2)) := by unfold toRelative; infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- **The class of a parametrisation is bijective** when the complement of its centre is
contractible. -/
theorem bijective_localClass_coordChart [T1Space X] (e : C(ι → ℝ, X)) (he : IsOpenEmbedding e)
    [ContractibleSpace ↥({e 0}ᶜ : Set X)] (k : ℕ) :
    Function.Bijective ((coordChart e he).localClass ℤ (k + 2)).hom := by
  let c := coordChart e he
  have hc : c.zeroSetᶜ = ({e 0}ᶜ : Set X) := by rw [zeroSet_coordChart]
  have hi := c.isIso_map_incl ℤ (k + 2)
  have : ContractibleSpace ↥c.zeroSetᶜ := by rw [hc]; infer_instance
  have : IsIso (toRelative ℤ c.zeroSetᶜ (k + 2)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_toRelative_of_contractible _ k)
  have hj : IsIso (relativeHomology.map ℤ c.toMap (subset_univ c.puncturedNhd)
      (subset_univ ({0}ᶜ : Set (ι → ℝ))) (mapsTo_univ c.toMap univ) c.mapsTo_toMap (k + 2)) := by
    refine relativeHomology.isIso_map_of_isOpenEmbedding ℤ c.toMap
      he.isEmbedding.toHomeomorph.symm.isOpenEmbedding isClosed_singleton
      (fun y _ => ⟨⟨e y, mem_range_self y⟩, coordChart_toMap_apply e he y _⟩) ?_ c.mapsTo_toMap _
    ext y
    simp only [puncturedNhd, mem_compl_iff, mem_preimage, mem_singleton_iff]
    exact not_congr ⟨fun h => (c.mem_zeroSet_iff y.2).1 h, fun h => (c.mem_zeroSet_iff y.2).2 h⟩
  have : IsIso (c.localClass ℤ (k + 2)) := by unfold localClass; infer_instance
  exact ConcreteCategory.bijective_of_isIso (c.localClass ℤ (k + 2))

/-- **Translations** of a parametrisation do not change its class. -/
theorem localClass_coordChart_translate (R : Type v) [CommRing R] [T2Space X] (e : C(ι → ℝ, X))
    (he : IsOpenEmbedding e) (z : ι → ℝ) (k : ℕ) :
    (coordChart (e.comp ⟨fun y => y + z, by fun_prop⟩)
        (he.comp (Homeomorph.addRight z).isOpenEmbedding)).localClass R k =
      (coordChart e he).localClass R k := by
  let N : Set (X × ULift.{0} unitInterval) := Prod.fst ⁻¹' range e
  let G : C(N, ι → ℝ) :=
    ⟨fun q => he.isEmbedding.toHomeomorph.symm ⟨q.1.1, q.2⟩ - (q.1.2.down : ℝ) • z, by fun_prop⟩
  have hG : ∀ (y : ι → ℝ) (s : ULift.{0} unitInterval),
      G ⟨(e y, s), mem_range_self y⟩ = y - (s.down : ℝ) • z := fun y s => by
    show he.isEmbedding.toHomeomorph.symm ⟨e y, _⟩ - (s.down : ℝ) • z = _
    rw [show he.isEmbedding.toHomeomorph.symm ⟨e y, mem_range_self y⟩ = y from
      he.isEmbedding.toHomeomorph.symm_apply_apply y]
  have hZ : Subtype.val '' (G ⁻¹' {0}) =
      range fun s : ULift.{0} unitInterval => (e ((s.down : ℝ) • z), s) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨x, s⟩, hxs⟩, h0, rfl⟩
      obtain ⟨y, hy⟩ := hxs
      change e y = x at hy
      subst hy
      exact ⟨s, Prod.ext (congrArg e (sub_eq_zero.1 ((hG y s).symm.trans h0)).symm) rfl⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨⟨_, mem_range_self _⟩, (hG _ s).trans (sub_self _), rfl⟩
  have hcl : IsClosed (Subtype.val '' (G ⁻¹' {0})) := by
    rw [hZ]
    exact (isCompact_range (by fun_prop)).isClosed
  have hsub : range (e.comp ⟨fun y => y + z, by fun_prop⟩) = range e :=
    Function.Surjective.range_comp (Homeomorph.addRight z).surjective e
  refine (localClass_eq_of_chart_prod_interval R _ _ ⟨N, he.isOpen_range.preimage continuous_fst,
    G, hcl⟩ (fun x hx => hx) (fun x hx => hsub.subset hx) (fun y => ?_) (fun y => ?_)
    (fun x hx => ?_) (fun x hx => ?_) k).symm
  · obtain ⟨_, w, rfl⟩ := y
    exact ((coordChart_toMap_apply e he w _).trans (by simp)).trans (hG w ⟨0⟩).symm
  · obtain ⟨_, w, rfl⟩ := y
    exact ((coordChart_toMap_apply (e.comp ⟨fun y => y + z, by fun_prop⟩) _ w _).trans
      (by simp)).trans (hG (w + z) ⟨1⟩).symm
  all_goals
    obtain ⟨⟨⟨x, s⟩, hxs⟩, -, he'⟩ := hx
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 he'
  · exact hxs
  · exact hsub.symm.subset hxs

variable [Fintype ι] [DecidableEq ι]

/-- An invertible matrix acts on the local homology at zero by the sign of its determinant. -/
theorem map_sign_det (R : Type v) [CommRing R] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    {g : C(ι → ℝ, ι → ℝ)} (hg : ∀ x, g x = A.mulVec x)
    (hg' : MapsTo g ({0}ᶜ : Set (ι → ℝ)) {0}ᶜ) :
    relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hg'
      (Fintype.card ι) = ((if 0 < A.det then 1 else -1 : ℤ) : R) • 𝟙 _ := by
  split_ifs with h
  · rw [relativeHomology.map_mulVec_of_det_pos R h hg]
    simp
  · rw [relativeHomology.map_mulVec_of_det_neg R (lt_of_le_of_ne (not_lt.1 h) hA) hg]
    simp

/-- **The sum over regular zeros.** -/
theorem localClass_eq_sum_det (R : Type v) [CommRing R] [T2Space X]
    (c : ZeroSetChart X (ι → ℝ)) {I : Type} [Fintype I] [DecidableEq I]
    (e : I → C(ι → ℝ, X)) (he : ∀ i, IsOpenEmbedding (e i))
    (hinj : Function.Injective fun i => e i 0) (hzero : ∀ i, e i 0 ∈ c.zeroSet)
    (hZ : ∀ x ∈ c.zeroSet, ∃ i, e i 0 = x) (f : I → (ι → ℝ) → ι → ℝ)
    (hf : ∀ i, ∀ᶠ y in 𝓝 (0 : ι → ℝ), ∀ hy : e i y ∈ c.nhd, c.toMap ⟨e i y, hy⟩ = f i y)
    (A : I → (ι → ℝ) →L[ℝ] ι → ℝ) (hd : ∀ i, HasFDerivAt (f i) (A i) 0)
    (hdet : ∀ i, (A i).det ≠ 0) {k : ℕ} (hk : k = Fintype.card ι) :
    c.localClass R k = ∑ i, ((if 0 < (A i).det then 1 else -1 : ℤ) : R) •
      (coordChart (e i) (he i)).localClass R k := by
  subst hk
  obtain ⟨U, hU, hUd⟩ := (finite_range fun i => e i 0).t2_separation
  have hf0 : ∀ i, f i 0 = 0 := fun i =>
    ((hf i).self_of_nhds (c.zeroSet_subset (hzero i))).symm.trans
      ((c.mem_zeroSet_iff _).1 (hzero i))
  have hA : ∀ i, Function.Injective (A i) := fun i =>
    ((A i : (ι → ℝ) →ₗ[ℝ] ι → ℝ).equivOfDetNeZero (hdet i)).injective
  -- near each zero the segment to the derivative avoids zero
  have hW : ∀ i, ∃ W : Set (ι → ℝ), IsOpen W ∧ 0 ∈ W ∧ ∀ y ∈ W, e i y ∈ U (e i 0) ∧
      ∃ hy : e i y ∈ c.nhd, y ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • c.toMap ⟨e i y, hy⟩ + t • A i y ≠ 0 := by
    intro i
    obtain ⟨K, hK0, hK⟩ := (A i : (ι → ℝ) →ₗ[ℝ] ι → ℝ).injective_iff_antilipschitz.1 (hA i)
    have hK0' : (0 : ℝ) < K := NNReal.coe_pos.2 hK0
    have h1 : ∀ᶠ y in 𝓝 (0 : ι → ℝ), e i y ∈ U (e i 0) ∧ e i y ∈ c.nhd :=
      (e i).continuous.continuousAt.preimage_mem_nhds
        (((hU (e i 0)).2.inter c.isOpen_nhd).mem_nhds ⟨(hU _).1, c.zeroSet_subset (hzero i)⟩)
    have h2 := (hd i).isLittleO.def (show (0 : ℝ) < (2 * (K : ℝ))⁻¹ by positivity)
    obtain ⟨W, hWsub, hWo, hW0⟩ := eventually_nhds_iff.1 ((h1.and (hf i)).and h2)
    refine ⟨W, hWo, hW0, fun y hy => ⟨(hWsub y hy).1.1.1, (hWsub y hy).1.1.2, ?_⟩⟩
    intro hy0 t ht h0
    obtain ⟨⟨⟨-, hyc⟩, hfy⟩, hsmall⟩ := hWsub y hy
    rw [hfy hyc] at h0
    simp only [sub_zero, hf0] at hsmall
    have h3 : ‖y‖ ≤ K * ‖A i y‖ := by simpa using hK.le_mul_norm_sub y 0
    have h4 : A i y = -((1 - t) • (f i y - A i y)) := by
      linear_combination (norm := module) h0
    have h5 : ‖A i y‖ ≤ (2 * (K : ℝ))⁻¹ * ‖y‖ := by
      refine le_trans ?_ hsmall
      conv_lhs => rw [h4]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
      exact mul_le_of_le_one_left (norm_nonneg (f i y - A i y)) (sub_le_self _ ht.1)
    have h6 : (K : ℝ) * ((2 * (K : ℝ))⁻¹ * ‖y‖) = ‖y‖ / 2 := by field_simp
    nlinarith [norm_pos_iff.2 hy0, mul_le_mul_of_nonneg_left h5 hK0'.le]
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
  -- the piece `i` is compared with its linearisation
  let g : C(ι → ℝ, ι → ℝ) := ⟨A i, (A i).continuous⟩
  have hg : MapsTo g ({0}ᶜ : Set (ι → ℝ)) {0}ᶜ := fun x hx h0 =>
    hx (hA i ((show A i x = 0 from h0).trans (map_zero (A i)).symm))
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
      exact map_zero (A i)
  let q : ZeroSetChart X (ι → ℝ) := ⟨V i, hVo i, g.comp p.toMap, hgp⟩
  have hseg : (d i).localClass R (Fintype.card ι) = q.localClass R (Fintype.card ι) := by
    refine localClass_eq_of_segment R (d i) q rfl (isClosed_singleton (x := e i 0))
      (singleton_subset_iff.2 ⟨0, hW0 i, rfl⟩) ?_ _
    rintro _ ⟨y, hy, rfl⟩ hne t ht h0
    obtain ⟨-, hyc, hp⟩ := hWp i y hy
    refine hp (fun h => hne (congrArg (e i) h)) t ht ?_
    have h2 : (1 - t) • c.toMap ⟨e i y, hyc⟩ +
        t • A i ((coordChart (e i) (he i)).toMap ⟨e i y, mem_range_self y⟩) = 0 := h0
    rwa [coordChart_toMap_apply] at h2
  rw [hseg, p.localClass_postcomp R g hg q rfl (fun y => rfl) (map_zero (A i)),
    (coordChart (e i) (he i)).localClass_eq_of_subset R p hVr (fun y => rfl) (by
      rw [zeroSet_coordChart, singleton_subset_iff]
      exact ⟨0, hW0 i, rfl⟩),
    map_sign_det R (A := LinearMap.toMatrix' (A i : (ι → ℝ) →ₗ[ℝ] ι → ℝ))
      (by rw [LinearMap.det_toMatrix']; exact hdet i)
      (fun x => (LinearMap.toMatrix'_mulVec _ x).symm) hg, LinearMap.det_toMatrix']
  simp only [ContinuousLinearMap.det]
  split_ifs <;> simp

end AlgebraicTopology.ZeroSetChart
