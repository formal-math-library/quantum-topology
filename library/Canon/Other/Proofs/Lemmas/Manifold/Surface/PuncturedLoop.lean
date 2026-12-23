import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TopHomology
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.Chart
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.HurewiczReduced
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldModTop

/-!
# A small loop round a puncture of a closed surface is homologically trivial

A closed connected oriented surface is covered by the complement of a point and a plane round it.
The connecting map of this cover does not vanish, as the second homology of both parts is zero, so
a multiple of the loop round the point bounds off the point. The first homology of an open surface
has no torsion, so the loop itself bounds there: maps to the circle do not turn round it, and
leaving out the point does not change the first homology.

## Main results

* `Canon.ClosedOrientedManifold.map_round_puncture_eq_zero`;
* `Canon.ClosedOrientedManifold.exists_lift_round_puncture`;
* `Canon.ClosedOrientedManifold.injective_map_compl_point`.
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff Real

namespace Canon

/-- The turns of a map to the circle are those of the identity on the classes of the image
loops. -/
theorem circleTurns_eq_circleTurns_map {X : Type} [TopologicalSpace X] (f : C(X, Circle)) (x : X)
    (a : ℝ) (ha : Circle.exp a = f x) (c : AbelianizedFundamentalGroup X x) :
    circleTurns f x a ha c =
      circleTurns (ContinuousMap.id Circle) (f x) a ha (AbelianizedFundamentalGroup.map f x c) := by
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective c.toMul
  obtain rfl : abelianizedClass γ = c := congrArg Additive.ofMul hγ
  obtain ⟨q, rfl⟩ := Quotient.exists_rep γ
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp q.toContinuousMap) a
    (by simp [ha])
  exact (circleTurns_abelianizedClass f x a ha q L hL0 fun t => congrFun hL t).trans
    (circleTurns_abelianizedClass (ContinuousMap.id Circle) (f x) a ha (q.map f.continuous) L hL0
      fun t => congrFun hL t).symm

/-- The classes of loops in the punctured plane are the multiples of one of them. -/
theorem exists_forall_exists_zsmul_compl_zero (x : ({0}ᶜ : Set ℂ)) :
    ∃ t : AbelianizedFundamentalGroup ({0}ᶜ : Set ℂ) x, ∀ a, ∃ k : ℤ, k • t = a := by
  let f : C(({0}ᶜ : Set ℂ), Circle) := ⟨fun z => ⟨(z : ℂ) / ‖(z : ℂ)‖,
      mem_sphere_zero_iff_norm.2 (by rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (show (z : ℂ) ≠ 0 from z.2))])⟩,
    Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop) fun z =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)) _⟩
  let s : C(Circle, ({0}ᶜ : Set ℂ)) := ⟨fun z => ⟨(z : ℂ), z.coe_ne_zero⟩, by fun_prop⟩
  have hfs : (f.comp s).Homotopic (ContinuousMap.id _) := by
    rw [show f.comp s = ContinuousMap.id _ from ContinuousMap.ext fun z =>
      Circle.ext (show (z : ℂ) / ‖(z : ℂ)‖ = z by rw [Circle.norm_coe]; simp)]
  have hsf : (s.comp f).Homotopic (ContinuousMap.id _) := by
    let c : unitInterval × ({0}ᶜ : Set ℂ) → ℝ := fun p =>
      (1 - (p.1 : ℝ)) / ‖(p.2 : ℂ)‖ + p.1
    have hc : ∀ p, 0 < c p := fun p => by
      have hn : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.2 p.2.2
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · simp [c, ← h, hn]
      · have := div_nonneg (sub_nonneg.2 p.1.2.2) hn.le
        simp only [c]
        linarith
    refine ⟨{ toFun := fun p => ⟨(c p : ℂ) * p.2, mul_ne_zero
                (Complex.ofReal_ne_zero.2 (hc p).ne') p.2.2⟩
              continuous_toFun := Continuous.subtype_mk ((Complex.continuous_ofReal.comp
                ((Continuous.div (by fun_prop) (by fun_prop) fun p =>
                  norm_ne_zero_iff.2 p.2.2).add (by fun_prop))).mul (by fun_prop)) _
              map_zero_left := fun z => Subtype.ext ?_
              map_one_left := fun z => Subtype.ext ?_ }⟩
    · show ((c (0, z) : ℝ) : ℂ) * z = (z : ℂ) / ‖(z : ℂ)‖
      simp [c]
      ring
    · simp [c]
  obtain ⟨hinj, hsurj⟩ := bijective_circleDegreeHom hfs hsf x
  obtain ⟨γ, hγ⟩ := hsurj (Multiplicative.ofAdd 1)
  refine ⟨abelianizedClass γ, fun a => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  refine ⟨(circleDegreeHom f x g).toAdd, ?_⟩
  have h : γ ^ (circleDegreeHom f x g).toAdd = g := hinj (by
    rw [map_zpow, hγ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
  conv_rhs => rw [← h]
  exact congrArg Additive.ofMul (map_zpow Abelianization.of γ _).symm

namespace ClosedOrientedManifold

variable (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]

/-- The complement of a point of a closed connected surface is path connected. -/
theorem pathConnectedSpace_compl_point (q : S.carrier) :
    PathConnectedSpace ↥({q}ᶜ : Set S.carrier) := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : IsPreconnected ({q}ᶜ : Set S.carrier) := by
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_singleton (E := EuclideanSpace ℝ (Fin 2)) (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast one_lt_two) isOpen_univ isPreconnected_univ _
  obtain ⟨e, he, -⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) q
    BoundarylessManifold.isInteriorPoint Filter.univ_mem
  obtain ⟨z, hz⟩ : ∃ z : S.carrier, z ≠ q :=
    ⟨e 1, fun h => one_ne_zero (he.isOpenEmbedding.injective (h.trans he.apply_zero.symm))⟩
  exact isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_compl_singleton.isConnected_iff_isPathConnected).1 ⟨⟨z, hz⟩, this⟩)

/-- The complement of a point of a closed connected surface is not compact. -/
theorem noncompactSpace_compl_point (q : S.carrier) :
    NoncompactSpace ↥({q}ᶜ : Set S.carrier) := by
  obtain ⟨e, he, -⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) q
    BoundarylessManifold.isInteriorPoint Filter.univ_mem
  by_contra hn
  have : IsCompact ({q}ᶜ : Set S.carrier) := isCompact_iff_compactSpace.2 ⟨by_contra fun h =>
    hn ⟨fun hc => h hc⟩⟩
  have hcl : IsClopen ({q} : Set S.carrier) :=
    ⟨isClosed_singleton, by simpa using this.isClosed.isOpen_compl⟩
  exact one_ne_zero (he.isOpenEmbedding.injective
    ((hcl.eq_univ (singleton_nonempty q) ▸ mem_univ (e 1) : e 1 ∈ ({q} : Set S.carrier)).trans
      he.apply_zero.symm))

/-- A loop round a point of a closed connected oriented surface is zero in the first homology of
the complement of the point. -/
theorem map_round_puncture_eq_zero {e : ℂ → S.carrier} (he : IsOpenEmbedding e)
    (h : C(({0}ᶜ : Set ℂ), ({e 0}ᶜ : Set S.carrier))) (hh : ∀ z, (h z : S.carrier) = e z)
    (x₀ : ({0}ᶜ : Set ℂ)) (c : AbelianizedFundamentalGroup ({0}ᶜ : Set ℂ) x₀) :
    AbelianizedFundamentalGroup.map h x₀ c = 0 := by
  have hU : IsOpen ({e 0}ᶜ : Set S.carrier) := isOpen_compl_singleton
  have hV : IsOpen (range e) := he.isOpen_range
  have hcover : ({e 0}ᶜ : Set S.carrier) ∪ range e = univ := eq_univ_of_forall fun x => by
    rcases eq_or_ne x (e 0) with rfl | hx
    exacts [Or.inr ⟨0, rfl⟩, Or.inl hx]
  let k' : C(↥(({e 0}ᶜ : Set S.carrier) ∩ range e), ({0}ᶜ : Set ℂ)) :=
    ⟨fun y => ⟨he.isEmbedding.toHomeomorph.symm ⟨y.1, y.2.2⟩, fun h0 => y.2.1 (by
      have h1 := congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, y.2.2⟩)
      rw [mem_singleton_iff.1 h0] at h1
      exact h1.symm)⟩, (he.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let i : C(↥(({e 0}ᶜ : Set S.carrier) ∩ range e), ({e 0}ᶜ : Set S.carrier)) :=
    ContinuousMap.inclusion inter_subset_left
  have hk : h.comp k' = i := ContinuousMap.ext fun y => Subtype.ext ((hh _).trans
    (congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, y.2.2⟩)))
  have := (isPathConnected_compl_singleton_of_one_lt_rank (by
    simp [Complex.rank_real_complex] : 1 < Module.rank ℝ ℂ) (0 : ℂ))
  have : PathConnectedSpace ({0}ᶜ : Set ℂ) := isPathConnected_iff_pathConnectedSpace.1 this
  have hUp := S.pathConnectedSpace_compl_point (e 0)
  have := S.noncompactSpace_compl_point (e 0)
  let : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) ↥({e 0}ᶜ : Set S.carrier) :=
    inferInstanceAs (ChartedSpace _ (⟨_, hU⟩ : TopologicalSpace.Opens S.carrier))
  obtain ⟨t, ht⟩ := exists_forall_exists_zsmul_compl_zero x₀
  suffices AbelianizedFundamentalGroup.map h x₀ t = 0 by
    obtain ⟨k, rfl⟩ := ht c
    rw [map_zsmul, this, smul_zero]
  -- neither part has second homology, so the connecting map does not vanish
  have hVs : Subsingleton (ReducedHomology ↥(range e) 2) := by
    have : ContractibleSpace (range e) := he.isEmbedding.toHomeomorph.symm.contractibleSpace
    exact subsingleton_reducedHomology_of_contractible
  have hUs : Subsingleton (ReducedHomology ↥({e 0}ᶜ : Set S.carrier) 2) := by
    have := subsingleton_singularHomology_of_noncompact (m := 1)
      (M := ↥({e 0}ᶜ : Set S.carrier)) (i := 1) le_rfl
    exact (reducedHomologyEquiv _ 1).injective.subsingleton
  obtain ⟨z, hz⟩ := S.exists_bijective_zsmul_top
  set δz := connectingMap hU hV hcover 1 ((reducedHomologyEquiv S.carrier 1).symm z) with hδz
  obtain ⟨d, hd⟩ := (bijective_toReducedHomology x₀).2 (reducedMap k' 1 δz)
  obtain ⟨k, rfl⟩ := ht d
  have hk0 : k ≠ 0 := fun h0 => by
    have h1 : δz = 0 := by
      let k : C(({0}ᶜ : Set ℂ), ↥(({e 0}ᶜ : Set S.carrier) ∩ range e)) :=
        ⟨fun z => ⟨e z, fun h' => z.2 (he.injective h'), mem_range_self _⟩,
          (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hkk : k.comp k' = ContinuousMap.id _ := ContinuousMap.ext fun y =>
        Subtype.ext (show e (he.isEmbedding.toHomeomorph.symm ⟨y.1, y.2.2⟩) = y.1 from
          congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, y.2.2⟩))
      rw [← reducedMap_id δz, ← hkk, reducedMap_comp, ← hd, h0, zero_smul, map_zero, map_zero]
    obtain ⟨u, v, huv⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcover h1
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero] at huv
    have hz0 : z = 0 := (AddEquiv.map_eq_zero_iff _).1 huv.symm
    exact one_ne_zero (hz.1 (show (1 : ℤ) • z = (0 : ℤ) • z by simp [hz0]))
  have hzero : k • reducedMap h 1 (toReducedHomology x₀ t) = 0 := by
    rw [← map_zsmul, ← map_zsmul, hd, ← reducedMap_comp, hk]
    exact (reducedMap_inclusion_connectingMap hU hV hcover _).1
  refine (bijective_toReducedHomology (h x₀)).1 ?_
  rw [← reducedMap_toReducedHomology, map_zero]
  refine (reducedHomologyEquiv ↥({e 0}ᶜ : Set S.carrier) 0).injective ?_
  rw [map_zero]
  refine eq_zero_of_zsmul_eq_zero_of_noncompact (m := 0) le_rfl hk0 ?_
  rw [← map_zsmul, hzero, map_zero]

/-- A map to the circle of the complement of a point of a closed connected oriented surface has a
real lift on each punctured plane round the point. -/
theorem exists_lift_round_puncture {e : ℂ → S.carrier} (he : IsOpenEmbedding e)
    (f : C(({e 0}ᶜ : Set S.carrier), Circle)) :
    ∃ θ : C(({0}ᶜ : Set ℂ), ℝ),
      ∀ z, Circle.exp (θ z) = f ⟨e z, fun h => z.2 (he.injective h)⟩ := by
  let h : C(({0}ᶜ : Set ℂ), ({e 0}ᶜ : Set S.carrier)) :=
    ⟨fun z => ⟨e z, fun h => z.2 (he.injective h)⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have := (isPathConnected_compl_singleton_of_one_lt_rank (by
    simp [Complex.rank_real_complex] : 1 < Module.rank ℝ ℂ) (0 : ℂ))
  have : PathConnectedSpace ({0}ᶜ : Set ℂ) := isPathConnected_iff_pathConnectedSpace.1 this
  have : LocallyPathConnectedSpace ({0}ᶜ : Set ℂ) :=
    (isOpen_compl_singleton (x := (0 : ℂ))).locallyPathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty ({0}ᶜ : Set ℂ) := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (f.comp h x₀)
  obtain ⟨θ, hθ⟩ := CircleMaps.exists_lift_of_circleTurns_eq_zero (f.comp h) x₀ a ha
    (AddMonoidHom.ext fun c => by
      have h0 : reducedMap (f.comp h) 1 (toReducedHomology x₀ c) = 0 := by
        rw [reducedMap_comp, reducedMap_toReducedHomology,
          S.map_round_puncture_eq_zero he h (fun _ => rfl), map_zero, map_zero]
      rw [reducedMap_toReducedHomology] at h0
      rw [circleTurns_eq_circleTurns_map,
        (bijective_toReducedHomology ((f.comp h) x₀)).1 (h0.trans (map_zero _).symm), map_zero,
        AddMonoidHom.zero_apply])
  exact ⟨θ, hθ⟩

/-- Leaving a point out of a closed connected oriented surface kills no class of first
homology. -/
theorem injective_map_compl_point {q : S.carrier} (x : ({q}ᶜ : Set S.carrier)) :
    Injective (AbelianizedFundamentalGroup.map (subtypeInclusion ({q}ᶜ : Set S.carrier)) x) := by
  obtain ⟨e, he, -⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) q
    BoundarylessManifold.isInteriorPoint Filter.univ_mem
  obtain rfl := he.apply_zero
  have he := he.isOpenEmbedding
  have := S.pathConnectedSpace_compl_point (e 0)
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have hcover : ({e 0}ᶜ : Set S.carrier) ∪ range e = univ := eq_univ_of_forall fun y => by
    rcases eq_or_ne y (e 0) with rfl | hy
    exacts [Or.inr ⟨0, rfl⟩, Or.inl hy]
  have h0 : reducedMap (subtypeInclusion ({e 0}ᶜ : Set S.carrier)) 1 (toReducedHomology x c) +
      reducedMap (subtypeInclusion (range e)) 1 0 = 0 := by
    rw [reducedMap_toReducedHomology, hc, map_zero, map_zero, add_zero]
  obtain ⟨y, hy, -⟩ := exists_inter_of_add_eq_zero isOpen_compl_singleton he.isOpen_range hcover h0
  let h : C(({0}ᶜ : Set ℂ), ({e 0}ᶜ : Set S.carrier)) :=
    ⟨fun z => ⟨e z, fun h => z.2 (he.injective h)⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let k' : C(↥(({e 0}ᶜ : Set S.carrier) ∩ range e), ({0}ᶜ : Set ℂ)) :=
    ⟨fun y => ⟨he.isEmbedding.toHomeomorph.symm ⟨y.1, y.2.2⟩, fun h0 => y.2.1 (by
      have h1 := congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, y.2.2⟩)
      rw [mem_singleton_iff.1 h0] at h1
      exact h1.symm)⟩, (he.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hk : h.comp k' = ContinuousMap.inclusion inter_subset_left := ContinuousMap.ext fun y =>
    Subtype.ext (show e (he.isEmbedding.toHomeomorph.symm ⟨y.1, y.2.2⟩) = y.1 from
      congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, y.2.2⟩))
  have := (isPathConnected_compl_singleton_of_one_lt_rank (by
    simp [Complex.rank_real_complex] : 1 < Module.rank ℝ ℂ) (0 : ℂ))
  have : PathConnectedSpace ({0}ᶜ : Set ℂ) := isPathConnected_iff_pathConnectedSpace.1 this
  obtain ⟨x₀⟩ : Nonempty ({0}ᶜ : Set ℂ) := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨d, hd⟩ := (bijective_toReducedHomology x₀).2 (reducedMap k' 1 y)
  refine (bijective_toReducedHomology x).1 ?_
  rw [map_zero, ← hy, ← hk, reducedMap_comp, ← hd, reducedMap_toReducedHomology,
    S.map_round_puncture_eq_zero he h (fun _ => rfl), map_zero]

end ClosedOrientedManifold

end Canon
