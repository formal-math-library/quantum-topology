/-
Caps of models that are not simply connected on both sides of a sphere give an infinite group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.GroupTheory.CoprodFinite
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Punctured
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Caps on the two sides of a sphere

The space collapses onto the model of a cap in it, by a map which is the identity of the punctured
model; so an open set which contains the cap less its rim has a non-trivial fundamental group if
the model does.  A bicollared sphere with such sets on both sides makes the group of the manifold a
free product of non-trivial groups, which is infinite.

* `NecksCaps.IsPuncturedWith.exists_nontrivial`.
* `NecksCaps.infinite_fundamentalGroup_of_sides`.
-/

open Set Metric Topology

noncomputable section

namespace NecksCaps

variable {Q M : Type*} [TopologicalSpace Q] [TopologicalSpace M] [T2Space M]

/-- A set which contains a cap less its rim has a non-trivial fundamental group, if the model of
the cap does and the rest of the space meets the cap in the rim only. -/
theorem IsPuncturedWith.exists_nontrivial [T2Space Q] [CompactSpace Q] [PathConnectedSpace Q]
    [NormalSpace M] {K A R : Set M} (hK : IsPuncturedWith Q (EuclideanSpace ℝ (Fin 3)) K A)
    (hR : IsClosed R) (hu : K ∪ R = univ) (hi' : K ∩ R = A)
    (hQ : ∀ q : Q, Nontrivial (FundamentalGroup Q q)) {U : Set M} (hU : K \ A ⊆ U) :
    ∃ u : U, Nontrivial (FundamentalGroup U u) := by
  classical
  have hKc : IsClosed K := hK.isCompact.isClosed
  obtain ⟨i, f, hi, hf, hfK, hfA⟩ := hK
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  let W : Set Q := (i '' ball 0 1)ᶜ
  let fK : W ≃ₜ K := hf.toHomeomorph.trans (Homeomorph.setCongr hfK)
  have hAc : A ⊆ K := hfA ▸ hfK ▸ image_subset_range _ _
  let ei := hi.toOpenPartialHomeomorph i
  -- the rim is sent to the unit sphere of the chart
  let g : A → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun a =>
    ⟨ei.symm (fK.symm ⟨a, hAc a.2⟩ : Q), by
      obtain ⟨q, ⟨v, hv, hvq⟩, hqa⟩ := hfA.symm.subset a.2
      rw [show fK.symm ⟨a, hAc a.2⟩ = q from fK.symm_apply_eq.2 (Subtype.ext hqa.symm), ← hvq,
        show ei.symm (i v) = v from ei.left_inv (mem_univ v)]
      exact sphere_subset_closedBall hv⟩
  have hg : Continuous g := Continuous.subtype_mk (ei.continuousOn_symm.comp_continuous
    (continuous_subtype_val.comp (fK.symm.continuous.comp (continuous_inclusion hAc)))
    fun a => by
      obtain ⟨q, ⟨v, -, hvq⟩, hqa⟩ := hfA.symm.subset a.2
      show (fK.symm ⟨a, hAc a.2⟩ : Q) ∈ i '' univ
      rw [show fK.symm ⟨a, hAc a.2⟩ = q from fK.symm_apply_eq.2 (Subtype.ext hqa.symm)]
      exact ⟨v, trivial, hvq⟩) _
  have hAclosed : IsClosed A := hi' ▸ hKc.inter hR
  have hAR : A ⊆ R := fun a ha => (hi'.symm.subset ha).2
  have : NormalSpace R := hR.isClosedEmbedding_subtypeVal.normalSpace
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension (e := Set.inclusion hAR)
    ⟨IsEmbedding.inclusion hAR, by
      rw [range_inclusion hAR]; exact hAclosed.preimage continuous_subtype_val⟩ ⟨g, hg⟩
  let r₀ : M → Q := fun x => if h : x ∈ K then fK.symm ⟨x, h⟩ else
    if h' : x ∈ R then i (G ⟨x, h'⟩) else i 0
  have hr₀R : ∀ (x : M) (hx : x ∈ R), r₀ x = i (G ⟨x, hx⟩) := fun x hx => by
    by_cases h : x ∈ K
    · have ha : x ∈ A := hi'.subset ⟨h, hx⟩
      rw [show r₀ x = _ from dif_pos h,
        show G ⟨x, hx⟩ = g ⟨x, ha⟩ from DFunLike.congr_fun hG ⟨x, ha⟩]
      refine (ei.right_inv ?_).symm
      obtain ⟨q, ⟨v, -, hvq⟩, hqa⟩ := hfA.symm.subset ha
      show (fK.symm ⟨x, h⟩ : Q) ∈ i '' univ
      rw [show fK.symm ⟨x, h⟩ = q from fK.symm_apply_eq.2 (Subtype.ext hqa.symm)]
      exact ⟨v, trivial, hvq⟩
    · exact (dif_neg h).trans (dif_pos hx)
  let r : C(M, Q) := ⟨r₀, by
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hKc hR
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp fK.symm.continuous).congr fun z =>
        (dif_pos z.2 : r₀ z = _).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hi.continuous.comp (continuous_subtype_val.comp G.continuous)).congr fun z =>
        (hr₀R z z.2).symm⟩
  -- the model less the closed ball goes into the set
  let Y : Set Q := (i '' closedBall 0 1)ᶜ
  have hY : ∀ q ∈ Y, q ∈ W := fun q hq h => hq (image_mono ball_subset_closedBall h)
  let γ : C(Y, U) := ⟨fun q => ⟨f ⟨q, hY q q.2⟩, hU ⟨hfK ▸ mem_range_self _, fun h => by
    obtain ⟨p, hp, hpq⟩ := hfA.symm.subset h
    rw [hf.injective hpq] at hp
    exact q.2 (image_mono sphere_subset_closedBall hp)⟩⟩,
    (hf.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hrγ : ∀ q : Y, r₀ (γ q) = q := fun q => by
    have hm : f ⟨q, hY q q.2⟩ ∈ K := hfK ▸ mem_range_self _
    rw [show r₀ (γ q) = _ from dif_pos hm]
    exact congrArg Subtype.val (fK.symm_apply_eq.2 (Subtype.ext rfl))
  obtain ⟨y, hy⟩ : Y.Nonempty :=
    (hi.isPathConnected_compl_image_closedBall hrank zero_le_one).nonempty
  refine ⟨γ ⟨y, hy⟩, ?_⟩
  let ri : C(U, Q) := r.comp ⟨Subtype.val, continuous_subtype_val⟩
  have := hQ (ri (γ ⟨y, hy⟩))
  refine Function.Surjective.nontrivial (f := FundamentalGroup.map ri (γ ⟨y, hy⟩)) ?_
  have key : ∀ h : C(Y, Q), h = ⟨Subtype.val, continuous_subtype_val⟩ →
      Function.Surjective (FundamentalGroup.map h ⟨y, hy⟩) := by
    rintro h rfl p
    induction p using Quotient.inductionOn with
    | _ l =>
      obtain ⟨q, hq, hlq⟩ :=
        Path.exists_homotopic_forall_notMem_image_closedBall hrank hi zero_le_one hy hy l
      exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)),
        (Path.Homotopic.Quotient.eq.2 hlq).symm⟩
  intro p
  obtain ⟨z, hz⟩ := key (ri.comp γ) (ContinuousMap.ext hrγ) p
  exact ⟨FundamentalGroup.map γ _ z, ((FundamentalGroup.map_comp_apply ri γ _ z).symm.trans hz :)⟩

omit [T2Space M] in
/-- **A sphere with non-trivial groups on both sides gives an infinite fundamental group.** -/
theorem infinite_fundamentalGroup_of_sides [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) {P N : Set M}
    (hP : IsOpen P) (hN : IsOpen N) (hd : Disjoint P N)
    (hPN : P ∪ N = (range fun v => c (v, 0))ᶜ) (hPc : IsPreconnected P) (hNc : IsPreconnected N)
    (hp : ∀ v t, 0 < t → c (v, t) ∈ P) (hn : ∀ v t, t < 0 → c (v, t) ∈ N)
    (hU : ∃ u : ↥(P ∪ range c), Nontrivial (FundamentalGroup ↥(P ∪ range c) u))
    (hV : ∃ u : ↥(N ∪ range c), Nontrivial (FundamentalGroup ↥(N ∪ range c) u)) (m : M) :
    Infinite (FundamentalGroup M m) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    Manifold3.simplyConnectedSpace_sphere_prod_real
  have hsc : IsSimplyConnected (range c) := by
    have := hc.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    exact this
  have side : ∀ S : Set M, IsOpen S → IsPreconnected S → (∃ t, c (v₀, t) ∈ S) →
      IsPathConnected (S ∪ range c) := fun S hS hSc ⟨t, ht⟩ =>
    (hS.union hc.isOpen_range).isConnected_iff_isPathConnected.1
      ⟨⟨_, Or.inr (mem_range_self (v₀, t))⟩,
        hSc.union _ ht (mem_range_self _) hsc.isPathConnected.isConnected.isPreconnected⟩
  have hUp := side P hP hPc ⟨1, hp v₀ 1 one_pos⟩
  have hVp := side N hN hNc ⟨-1, hn v₀ (-1) (by norm_num)⟩
  have hint : (P ∪ range c) ∩ (N ∪ range c) = range c := by
    rw [← inter_union_distrib_right, hd.inter_eq, empty_union]
  have hcov : (P ∪ range c) ∪ (N ∪ range c) = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ range fun v => c (v, 0)
    · obtain ⟨v, rfl⟩ := hx
      exact Or.inl (Or.inr (mem_range_self _))
    · exact (hPN.symm.subset hx).imp Or.inl Or.inl
  rw [← hint] at hsc
  obtain ⟨x₀, hx₀⟩ := hsc.isPathConnected.nonempty
  have hsub : Subsingleton (FundamentalGroup ↥((P ∪ range c) ∩ (N ∪ range c)) ⟨x₀, hx₀⟩) := by
    have : SimplyConnectedSpace ↥((P ∪ range c) ∩ (N ∪ range c)) := hsc
    infer_instance
  obtain ⟨e, -, -⟩ := FundamentalGroup.exists_coprod_mulEquiv_of_isOpen_union
    (hP.union hc.isOpen_range) (hN.union hc.isOpen_range) hcov hUp hVp hsc.isPathConnected
    hx₀.1 hx₀.2 hsub
  have : PathConnectedSpace M := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact hUp.union hVp ⟨x₀, hx₀⟩
  have based : ∀ {S : Set M}, IsPathConnected S → (∃ u : S, Nontrivial (FundamentalGroup S u)) →
      ∀ x : S, Nontrivial (FundamentalGroup S x) := fun hS ⟨u, hu⟩ x => by
    have := isPathConnected_iff_pathConnectedSpace.1 hS
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x u).surjective.nontrivial
  have := based hUp hU ⟨x₀, hx₀.1⟩
  have := based hVp hV ⟨x₀, hx₀.2⟩
  refine not_finite_iff_infinite.1 fun hfin => ?_
  have : Finite (Monoid.Coprod (FundamentalGroup ↥(P ∪ range c) ⟨x₀, hx₀.1⟩)
      (FundamentalGroup ↥(N ∪ range c) ⟨x₀, hx₀.2⟩)) :=
    Finite.of_equiv _ (e.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ m)).toEquiv.symm
  rcases Monoid.Coprod.subsingleton_left_or_right
    (G := FundamentalGroup ↥(P ∪ range c) ⟨x₀, hx₀.1⟩)
    (H := FundamentalGroup ↥(N ∪ range c) ⟨x₀, hx₀.2⟩) with h | h <;>
    exact not_subsingleton _ h

end NecksCaps

end
