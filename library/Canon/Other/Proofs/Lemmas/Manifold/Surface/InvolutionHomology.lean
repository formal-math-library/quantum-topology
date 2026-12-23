import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Manifold.Surface.InvolutionDisc
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DoubleCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.HurewiczReduced
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldModTop
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Connected

/-!
# An involution with `2g + 2` fixed points negates first homology

Off the fixed points a smooth involution of the closed surface of genus `g` covers an open
surface, so the classes `a + σ a` span at most `2g + 1` ranks there. The classes that die in the
closed surface come from the punctured discs at the fixed points, so they are fixed by `σ`, and
they fill all these ranks. So `a + σ a` vanishes in the closed surface.

## Main results

* `Canon.reducedMap_eq_neg_of_involutive`
-/

noncomputable section

open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

/-- Rank and nullity over the integers. -/
private lemma finrank_range_add_finrank_ker {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (f : A →ₗ[ℤ] B) :
    finrank ℤ (LinearMap.range f) + finrank ℤ (LinearMap.ker f) = finrank ℤ A := by
  rw [← f.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]

/-- A linear map to a torsion-free module vanishes when it kills the image of an injective map
from a module of at least the rank of the source. -/
private lemma eq_zero_of_finrank_le {A B K : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup K] [Module.Finite ℤ A] [Module.IsTorsionFree ℤ B] (f : A →ₗ[ℤ] B)
    (k : K →ₗ[ℤ] A) (hk : Injective k) (hfk : ∀ x, f (k x) = 0)
    (hr : finrank ℤ A ≤ finrank ℤ K) : f = 0 := by
  have h1 : finrank ℤ K ≤ finrank ℤ (LinearMap.ker f) :=
    LinearMap.finrank_le_finrank_of_injective (f := k.codRestrict (LinearMap.ker f) hfk)
      fun x y hxy => hk (congrArg Subtype.val hxy)
  have h2 := finrank_range_add_finrank_ker f
  have : Subsingleton (LinearMap.range f) := (Module.finrank_zero_iff (R := ℤ)).1 (by omega)
  exact LinearMap.ext fun a =>
    congrArg Subtype.val (Subsingleton.elim (⟨f a, a, rfl⟩ : LinearMap.range f) 0)

variable {S : ClosedOrientedManifold 2} {g : ℕ}

/-- First homology of a closed surface of genus `g` is torsion-free of rank `2g`. -/
private lemma homology_closed (hg : IsSurfaceOfType g 0 S.carrier) :
    Module.Finite ℤ (ReducedHomology S.carrier 1) ∧
      Module.IsTorsionFree ℤ (ReducedHomology S.carrier 1) ∧
      finrank ℤ (ReducedHomology S.carrier 1) = 2 * g := by
  have := hg.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := hg.connectedSpace.toNonempty
  obtain ⟨b⟩ := hg.firstHomology x
  let e := (AddEquiv.ofBijective _ (bijective_toReducedHomology x)).symm.trans b
  refine ⟨Module.Finite.equiv e.toIntLinearEquiv.symm,
    Function.Injective.moduleIsTorsionFree _ e.toIntLinearEquiv.injective
      e.toIntLinearEquiv.map_smul, ?_⟩
  rw [e.toIntLinearEquiv.finrank_eq]
  simp

/-- A connected non-compact surface has torsion-free first homology. -/
private lemma isTorsionFree_open (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) M] [PreconnectedSpace M]
    [NoncompactSpace M] : Module.IsTorsionFree ℤ (ReducedHomology M 1) :=
  Module.IsTorsionFree.of_smul_eq_zero fun n a h => by
    refine or_iff_not_imp_left.2 fun hn => (reducedHomologyEquiv M 0).injective ?_
    rw [map_zero]
    refine eq_zero_of_zsmul_eq_zero_of_noncompact (m := 0) le_rfl hn ?_
    rw [← map_zsmul, h, map_zero]

/-- On a connected non-compact surface a chain of degree two with boundary divisible by two is a
boundary up to a multiple of two. -/
private lemma exists_eq_boundary_add_two (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) M] [PreconnectedSpace M]
    [NoncompactSpace M] (w : singularChains M 2) (u : singularChains M 1)
    (h : singularBoundary M 1 w = 2 • u) :
    ∃ a b, w = singularBoundary M 2 a + 2 • b := by
  obtain ⟨a, b, hab⟩ := exists_eq_boundary_add_zsmul_of_noncompact (m := 0) (p := 2) two_ne_zero
    (i := 1) le_rfl (z := w) (w := u) (by rw [h, ← natCast_zsmul]; rfl)
  exact ⟨a, b, by rw [hab, ← natCast_zsmul b 2]; rfl⟩

section Complement

variable {σ : C(S.carrier, S.carrier)} (hinv : Involutive σ)
  (hfin : (fixedPoints σ).Finite)

/-- The complement of the fixed points. -/
private def freePart : Opens S.carrier := ⟨(fixedPoints σ)ᶜ, hfin.isClosed.isOpen_compl⟩

include hinv in
private lemma mapsTo_free : MapsTo σ (freePart hfin) (freePart hfin) :=
  fun _ hy h => hy (hinv.injective h)

/-- The involution off its fixed points. -/
private def freeInvolution : C(freePart hfin, freePart hfin) :=
  ⟨(mapsTo_free hinv hfin).restrict, σ.continuous.restrict _⟩

/-- The group of order two acting by the involution. -/
private abbrev freeAction : MulAction (Multiplicative (ZMod 2)) (freePart hfin) where
  smul t y := if t = 1 then y else freeInvolution hinv hfin y
  one_smul _ := if_pos rfl
  mul_smul s t y := by
    have hcases : ∀ t : Multiplicative (ZMod 2), t = 1 ∨ t = Multiplicative.ofAdd 1 := by decide
    have hne : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    show (if s * t = 1 then y else freeInvolution hinv hfin y) = if s = 1 then
      (if t = 1 then y else freeInvolution hinv hfin y)
      else freeInvolution hinv hfin (if t = 1 then y else freeInvolution hinv hfin y)
    rcases hcases s with rfl | rfl <;> rcases hcases t with rfl | rfl <;> simp [hne]
    rw [if_pos (by decide)]
    exact Subtype.ext (hinv y.1).symm

include hinv in
/-- The involution off its fixed points is the deck involution of a double cover of a connected
non-compact surface. -/
private lemma exists_quotient [PathConnectedSpace (freePart hfin)]
    [NoncompactSpace (freePart hfin)] :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) Q) (_ : PreconnectedSpace Q)
      (_ : NoncompactSpace Q) (π : C(freePart hfin, Q)),
      IsDeckInvolution π (freeInvolution hinv hfin) := by
  let _ := freeAction hinv hfin
  have hsmul : ∀ (t : Multiplicative (ZMod 2)) (y : freePart hfin),
      t • y = if t = 1 then y else freeInvolution hinv hfin y := fun _ _ => rfl
  have hne : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hfree : ∀ y, freeInvolution hinv hfin y ≠ y := fun y h => y.2 (congrArg Subtype.val h)
  have : ContinuousConstSMul (Multiplicative (ZMod 2)) (freePart hfin) := ⟨fun t => by
    by_cases ht : t = 1
    · subst ht
      simpa [hsmul] using continuous_id'
    · simpa [hsmul, ht] using (freeInvolution hinv hfin).continuous⟩
  have : IsCancelSMul (Multiplicative (ZMod 2)) (freePart hfin) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun t y h => by
      by_contra ht
      rw [hsmul, if_neg ht] at h
      exact hfree y h
  have : LocallyCompactSpace (freePart hfin) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) _
  let Q := Quotient (MulAction.orbitRel (Multiplicative (ZMod 2)) (freePart hfin))
  let π : C(freePart hfin, Q) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hcov : IsQuotientCoveringMap π (Multiplicative (ZMod 2)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hT2 : T2Space Q := t2Space_of_properlyDiscontinuousSMul_of_t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) Q :=
    hcov.isCoveringMap.isLocalHomeomorph.chartedSpace hcov.surjective
  have hπ : ∀ y y', π y = π y' ↔ y' = y ∨ y' = freeInvolution hinv hfin y := fun y y' => by
    rw [hcov.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨t, ht⟩
      replace ht : t • y' = y := ht
      rw [hsmul] at ht
      split_ifs at ht with h1
      · exact .inl ht
      · exact .inr (by rw [← ht]; exact Subtype.ext (hinv y'.1).symm)
    · rintro (rfl | rfl)
      · exact MulAction.mem_orbit_self _
      · refine ⟨Multiplicative.ofAdd 1, ?_⟩
        show Multiplicative.ofAdd 1 • freeInvolution hinv hfin y = y
        rw [hsmul, if_neg hne]
        exact Subtype.ext (hinv y.1)
  have hnc : NoncompactSpace Q := ⟨fun hc => noncompact_univ (freePart hfin) ?_⟩
  · refine ⟨Q, inferInstance, hT2, inferInstance, ?_, hnc, π, hcov.isCoveringMap,
      hcov.surjective, hπ, hfree⟩
    exact (hcov.surjective.connectedSpace π.continuous).toPreconnectedSpace
  have hclosed : IsClosedMap π := fun C hC => by
    rw [← hcov.toIsQuotientMap.isClosed_preimage]
    have : π ⁻¹' (π '' C) = C ∪ freeInvolution hinv hfin ⁻¹' C := by
      ext y
      simp only [mem_preimage, mem_image, mem_union]
      constructor
      · rintro ⟨z, hz, he⟩
        rcases (hπ y z).1 he.symm with rfl | rfl
        · exact .inl hz
        · exact .inr hz
      · rintro (hy | hy)
        · exact ⟨y, hy, rfl⟩
        · exact ⟨_, hy, ((hπ y _).2 (.inr rfl)).symm⟩
    rw [this]
    exact hC.union (hC.preimage (freeInvolution hinv hfin).continuous)
  have hprop : IsProperMap π :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨π.continuous, hclosed, fun q => by
      obtain ⟨y, rfl⟩ := hcov.surjective q
      refine ((Set.toFinite {y, freeInvolution hinv hfin y}).subset fun z hz => ?_).isCompact
      exact (hπ y z).1 hz.symm⟩
  simpa using hprop.isCompact_preimage hc

end Complement

/-- A smooth involution of a closed surface of genus `g` with exactly `2g + 2` fixed points acts as
minus the identity on first homology. -/
theorem reducedMap_eq_neg_of_involutive (hg : IsSurfaceOfType g 0 S.carrier)
    {σ : C(S.carrier, S.carrier)} (hσ : ContMDiff (𝓡 2) (𝓡 2) ∞ σ) (hinv : Involutive σ)
    (hfix : (fixedPoints σ).ncard = 2 * g + 2) (a : ReducedHomology S.carrier 1) :
    reducedMap σ 1 a = -a := by
  classical
  have := hg.connectedSpace
  have hfin : (fixedPoints σ).Finite := Set.finite_of_ncard_ne_zero (by omega)
  let V : Finset S.carrier := hfin.toFinset
  set U := freePart (σ := σ) hfin with hUdef
  have hUV : (U : Set S.carrier) = ((V : Set S.carrier))ᶜ := by simp [hUdef, V, freePart]
  have hVne : V.Nonempty := Finset.card_pos.1 (by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; omega)
  have hcardV : V.card = 2 * g + 2 := by rw [← hfix, Set.ncard_eq_toFinset_card _ hfin]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  -- the free part is a connected open surface
  have hUne : (U : Set S.carrier).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, hUV, compl_empty_iff] at h
    have : Finite S.carrier := Set.finite_univ_iff.1 (h ▸ V.finite_toSet)
    have : Subsingleton S.carrier := PreconnectedSpace.trivial_of_discrete
    have := Finset.card_le_one_of_subsingleton V
    omega
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace U := by
    refine isPathConnected_iff_pathConnectedSpace.1 (U.2.isConnected_iff_isPathConnected.1
      ⟨hUne, ?_⟩)
    have h := isPreconnected_diff_finite (M := S.carrier) hrank isOpen_univ isPreconnected_univ
      V.finite_toSet
    rwa [← compl_eq_univ_sdiff, ← hUV] at h
  obtain ⟨⟨x₀, hx₀⟩⟩ := (inferInstance : PathConnectedSpace U).nonempty
  have : NoncompactSpace U := by
    have h := hg.noncompactSpace_compl hVne ⟨x₀, hUV ▸ hx₀⟩
    exact (Homeomorph.setCongr hUV).symm.isClosedEmbedding.noncompactSpace
  have hfinU : Module.Finite ℤ (ReducedHomology U 1) := by
    have hG := fundamentalGroup_fg_of_compl_finite (J := 𝓡 2) (S := S.carrier)
      (eq_univ_of_forall fun _ => BoundarylessManifold.isInteriorPoint) (U := U)
      (by rw [hUV, compl_compl]; exact V.finite_toSet) ⟨x₀, hx₀⟩
    have : Group.FG (Abelianization (FundamentalGroup U ⟨x₀, hx₀⟩)) :=
      Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
    have : AddGroup.FG (AbelianizedFundamentalGroup U ⟨x₀, hx₀⟩) :=
      GroupFG.iff_add_fg.1 this
    have := Module.Finite.iff_addGroup_fg.2 this
    exact Module.Finite.of_surjective (toReducedHomology (⟨x₀, hx₀⟩ : U)).toIntLinearMap
      (bijective_toReducedHomology _).2
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) U :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  have htfU := isTorsionFree_open U
  have hrankU : finrank ℤ (ReducedHomology U 1) = 4 * g + 1 := by
    let e := Homeomorph.setCongr hUV
    have : PathConnectedSpace ↥((V : Set S.carrier)ᶜ) :=
      e.surjective.pathConnectedSpace e.continuous
    have h := hg.rank_abelianizedFundamentalGroup_compl hVne (e ⟨x₀, hx₀⟩)
    let b := AddEquiv.ofBijective _ (bijective_toReducedHomology (e ⟨x₀, hx₀⟩))
    rw [b.toIntLinearEquiv.rank_eq,
      ← (reducedEquivOfHomotopyEquiv e.toHomotopyEquiv (0 + 1)).toIntLinearEquiv.rank_eq] at h
    exact (Module.finrank_eq_of_rank_eq h).trans (by rw [hcardV]; omega)
  -- the double cover bounds the rank of the classes `a + σ a`
  obtain ⟨Q, _, _, _, _, _, π, hπ⟩ := exists_quotient hinv hfin
  have := isTorsionFree_open Q
  have hR := hπ.two_mul_finrank_range_le (exists_eq_boundary_add_two Q)
  set τ := freeInvolution hinv hfin
  set j := reducedMap (subtypeInclusion (U : Set S.carrier)) 1 with hj
  have hjτ : ∀ u, j (reducedMap τ 1 u) = reducedMap σ 1 (j u) := fun u => by
    rw [hj, ← reducedMap_comp, ← reducedMap_comp]; rfl
  -- classes that die in the closed surface are fixed
  have hker : ∀ u, j u = 0 → reducedMap τ 1 u = u := by
    obtain ⟨O, hO, hOd⟩ := hfin.t2_separation
    have hiso : ∀ x ∈ fixedPoints σ, ∀ᶠ y in 𝓝 x, σ y = y → y = x := fun x _ => by
      filter_upwards [(hfin.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
        (by simp)] with y hy hfy
      exact not_not.1 fun hne => hy ⟨hfy, hne⟩
    choose c r hxc hcO hc0 hct hodd using fun x : fixedPoints σ =>
      exists_halfTurn_chart hσ hinv x.2 (hiso x x.2) ((hO x.1).2.mem_nhds (hO x.1).1)
    set D : Set S.carrier := ⋃ x, (c x).source
    have hDo : IsOpen D := isOpen_iUnion fun x => (c x).open_source
    have hcover : (U : Set S.carrier) ∪ D = univ := eq_univ_of_forall fun y => by
      by_cases hy : y ∈ fixedPoints σ
      · exact .inr (mem_iUnion.2 ⟨⟨y, hy⟩, hxc _⟩)
      · exact .inl hy
    set W := (U : Set S.carrier) ∩ D
    -- the rotation on the punctured discs
    let rot (x : fixedPoints σ) (p : unitInterval × W) : S.carrier :=
      (c x).symm (Circle.exp (Real.pi * p.1) * c x p.2)
    have hrot : ∀ x (p : unitInterval × W), (p.2 : S.carrier) ∈ (c x).source →
        Circle.exp (Real.pi * p.1) * c x p.2 ∈ (c x).target := fun x p hp => by
      have := (c x).map_source hp
      rw [hct, Metric.mem_ball, dist_zero_right] at this ⊢
      rwa [norm_mul, Circle.norm_coe, one_mul]
    have hmem : ∀ x (p : unitInterval × W), (p.2 : S.carrier) ∈ (c x).source →
        rot x p ∈ W := fun x p hp => by
      have hs := (c x).map_target (hrot x p hp)
      refine ⟨fun hfp => ?_, mem_iUnion.2 ⟨x, hs⟩⟩
      have hz : rot x p = x := not_not.1 fun hne =>
        Set.disjoint_left.1 (hOd hfp x.2 hne) (hO _).1 (hcO x hs)
      have h0 : (Circle.exp (Real.pi * p.1) : ℂ) * c x p.2 = 0 := by
        rw [← hc0 x, ← (c x).right_inv (hrot x p hp)]
        exact congrArg (c x) hz
      have h0' : c x p.2 = c x x := by
        rw [hc0]
        exact (mul_eq_zero.1 h0).resolve_left (Circle.coe_ne_zero _)
      have := (c x).injOn hp (hxc x) h0'
      exact p.2.2.1 (this ▸ x.2)
    let S' (x : fixedPoints σ) : Set (unitInterval × W) := {p | (p.2 : S.carrier) ∈ (c x).source}
    let F (x : fixedPoints σ) : C(S' x, W) := ⟨fun p => ⟨rot x p.1, hmem x p.1 p.2⟩, by
      refine Continuous.subtype_mk ?_ _
      refine (c x).continuousOn_symm.comp_continuous ?_ fun p => hrot x p.1 p.2
      exact ((Circle.exp.continuous.comp (continuous_const.mul (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)))).subtype_val).mul
        ((c x).continuousOn.comp_continuous (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)) fun p => p.2)⟩
    let H : C(unitInterval × W, W) := ContinuousMap.liftCover S' F
      (fun x x' p hx hx' => by
        obtain rfl : x = x' := Subtype.ext <| not_not.1 fun hne =>
          Set.disjoint_left.1 (hOd x.2 x'.2 hne) (hcO x hx) (hcO x' hx')
        rfl)
      fun p => by
        obtain ⟨x, hx⟩ := mem_iUnion.1 p.2.2.2
        exact ⟨x, ((c x).open_source.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds
          hx⟩
    have hWm : MapsTo σ W W := fun y hy => by
      obtain ⟨x, hx⟩ := mem_iUnion.1 hy.2
      exact ⟨mapsTo_free hinv hfin hy.1, mem_iUnion.2 ⟨x, (hodd x y hx).1⟩⟩
    let τW : C(W, W) := ⟨hWm.restrict, σ.continuous.restrict _⟩
    have hH : (ContinuousMap.id W).Homotopic τW := by
      refine ⟨⟨H, fun y => ?_, fun y => ?_⟩⟩ <;> obtain ⟨x, hx⟩ := mem_iUnion.1 y.2.2
      · refine (ContinuousMap.liftCover_coe (⟨(0, y), hx⟩ : S' x)).trans (Subtype.ext ?_)
        show (c x).symm ((Circle.exp (Real.pi * (0 : ℝ)) : ℂ) * c x y) = y
        simp [(c x).left_inv hx]
      · refine (ContinuousMap.liftCover_coe (⟨(1, y), hx⟩ : S' x)).trans (Subtype.ext ?_)
        show (c x).symm ((Circle.exp (Real.pi * (1 : ℝ)) : ℂ) * c x y) = σ y
        simp [Circle.coe_exp, ← (hodd x y hx).2, (c x).left_inv (hodd x y hx).1]
    intro u hu
    obtain ⟨w, hw, -⟩ : ∃ w, reducedMap (ContinuousMap.inclusion
        (inter_subset_left : W ⊆ (U : Set S.carrier))) 1 w = u ∧
        -reducedMap (ContinuousMap.inclusion (inter_subset_right : W ⊆ D)) 1 w = 0 := by
      obtain ⟨w, hw⟩ := (exact_coverInclusion_coverSum U.2 hDo hcover 1 (u, 0)).1 (by
        simp [coverSum, ← hj, hu])
      exact ⟨w, (Prod.ext_iff.1 hw).1, (Prod.ext_iff.1 hw).2⟩
    rw [← hw, ← reducedMap_comp, show τ.comp (ContinuousMap.inclusion
        (inter_subset_left : W ⊆ (U : Set S.carrier))) =
      (ContinuousMap.inclusion inter_subset_left).comp τW from rfl, reducedMap_comp,
      ← reducedMap_eq_of_homotopic hH, reducedMap_id]
  -- count the ranks
  obtain ⟨hfinX, htfX, hrankX⟩ := homology_closed hg
  let L : ReducedHomology U 1 →ₗ[ℤ] ReducedHomology U 1 :=
    LinearMap.id + (reducedMap τ 1).toIntLinearMap
  let K := LinearMap.ker j.toIntLinearMap
  have hL : ∀ k : K, L k = (2 : ℤ) • (k : ReducedHomology U 1) := fun k => by
    show (k : ReducedHomology U 1) + reducedMap τ 1 k = _
    rw [hker _ k.2, two_zsmul]
  have h1 := finrank_range_add_finrank_ker j.toIntLinearMap
  have h1' : finrank ℤ (LinearMap.range j.toIntLinearMap) + finrank ℤ K = 4 * g + 1 :=
    h1.trans hrankU
  have hR' : 2 * finrank ℤ (LinearMap.range L) ≤ 4 * g + 1 + 1 :=
    hR.trans_eq (congrArg (· + 1) hrankU)
  have h2 : finrank ℤ (LinearMap.range j.toIntLinearMap) ≤ 2 * g :=
    hrankX ▸ Submodule.finrank_le _
  have hinjK : Injective (L.rangeRestrict.comp K.subtype) := fun k k' h => by
    have e := congrArg Subtype.val h
    change L k.1 = L k'.1 at e
    rw [hL, hL] at e
    exact Subtype.ext (smul_right_injective _ (two_ne_zero (α := ℤ)) e)
  have hjL : j.toIntLinearMap.comp (LinearMap.range L).subtype = 0 := by
    refine eq_zero_of_finrank_le _ _ hinjK (fun k => ?_) ?_
    · show j (L k) = 0
      rw [hL, map_zsmul, show j k.1 = 0 from k.2, smul_zero]
    · show finrank ℤ (LinearMap.range L) ≤ finrank ℤ K
      omega
  let L' : ReducedHomology S.carrier 1 →ₗ[ℤ] ReducedHomology S.carrier 1 :=
    LinearMap.id + (reducedMap σ 1).toIntLinearMap
  have hzero : L' = 0 := by
    refine eq_zero_of_finrank_le _ (LinearMap.range j.toIntLinearMap).subtype
      Subtype.val_injective ?_ ?_
    · rintro ⟨_, u, rfl⟩
      show j u + reducedMap σ 1 (j u) = 0
      rw [← hjτ, ← map_add]
      exact LinearMap.congr_fun hjL ⟨L u, u, rfl⟩
    · have := LinearMap.finrank_le_finrank_of_injective hinjK
      omega
  exact eq_neg_of_add_eq_zero_right (LinearMap.congr_fun hzero a :)

end Canon

end
