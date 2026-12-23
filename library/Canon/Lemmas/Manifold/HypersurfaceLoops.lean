/-
Numbers of points of closed curves on hypersurfaces without boundary.
-/
import Canon.Lemmas.Manifold.IntersectionLoops
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothedFamily

/-!
# Closed curves and hypersurfaces

The number of points of a closed curve on a proper map `g` of a manifold without boundary, over one
period, does not change when the curve moves.  Closed curves are maps of the line of period one.

## Main definitions

* `Manifold.loopCount`: the number of points, with signs and weights.

## Main results

* `Manifold.finsum_intersectionSign_smul_eq_of_boundaryless`: homotopy invariance with weights.
* `Manifold.loopCount_eq_of_homotopy`: the homotopy invariance for closed curves.
-/

open Module Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HB S] [IsManifold IB ∞ S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {g : S → N} {G : Type*} [AddCommGroup G] {κ : S → G}

section Weights

variable [T2Space A] [T2Space S] [T2Space N] [IA.Boundaryless] [IB.Boundaryless] [IN.Boundaryless]
  {H : ℝ × A → N} {K : Set (A × S)}

/-- **Homotopy invariance with weights**: a homotopy whose points on `g` form a compact set keeps
their number, counted with signs and locally constant weights. -/
theorem finsum_intersectionSign_smul_eq_of_boundaryless (oA : Orientation IA A)
    (oS : Orientation IB S) (oN : Orientation IN N)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) (hg : ContMDiff IB IN ∞ g)
    (hκ : IsLocallyConstant κ) (hK : IsCompact K)
    (hHK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, H (t, a) = g b → (a, b) ∈ K)
    (h₀ : Transverse IA IB IN (fun a => H (0, a)) g)
    (h₁ : Transverse IA IB IN (fun a => H (1, a)) g) :
    ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (0, a)) g p.1 p.2 • κ p.2 =
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (1, a)) g p.1 p.2 • κ p.2 := by
  classical
  have hV : ((fun p : A × S => κ p.2) '' K).Finite := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    rw [image_eq_range]
    exact (hκ.comp_continuous (continuous_snd.comp continuous_subtype_val)).range_finite
  let U (v : G) : TopologicalSpace.Opens S := ⟨κ ⁻¹' {v}, hκ {v}⟩
  have hj (v : G) : ContMDiff IB IB ∞ (Subtype.val : U v → S) := contMDiff_subtype_val
  have hHt (t : ℝ) : ContMDiff IA IN ∞ fun a => H (t, a) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have key (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (h : Transverse IA IB IN (fun a => H (t, a)) g) :
      ∑ᶠ p : A × S, intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 • κ p.2 =
        ∑ v ∈ hV.toFinset, intersectionNumber oA (oS.restrictOpens (U v)) oN
          (fun a => H (t, a)) (g ∘ (Subtype.val : U v → S)) • v := by
    have hfin := h.finite_inter_of_isCompact ((hHt t).of_le (by simp)) (hg.of_le (by simp)) hdim hK
    have hmem (p : A × S) (hp : intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 ≠ 0) :
        p ∈ hfin.toFinset := by
      have he := (intersectionSign_ne_zero_iff.1 hp).1
      exact hfin.mem_toFinset.2 ⟨hHK t ht _ _ he, he⟩
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun p hp =>
      hmem p fun h0 => hp (by simp only [h0, zero_smul])]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : A × S => κ p.2) (t := hV.toFinset)
      fun p hp => hV.mem_toFinset.2 ⟨p, (hfin.mem_toFinset.1 hp).1, rfl⟩]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hr : {p : A × S | κ p.2 = v} = range (Prod.map id (Subtype.val : U v → S)) := by
      rw [range_prodMap, range_id, Subtype.range_coe]
      ext p
      simp [U]
    have h1 : intersectionNumber oA (oS.restrictOpens (U v)) oN (fun a => H (t, a))
        (g ∘ (Subtype.val : U v → S)) = ∑ᶠ p ∈ {p : A × S | κ p.2 = v},
          intersectionSign oA oS oN (fun a => H (t, a)) g p.1 p.2 := by
      rw [hr, finsum_mem_range (injective_id.prodMap Subtype.val_injective)]
      exact finsum_congr fun p => DiscEmbedding.intersectionSign_comp (σ := id) oN
        (oA.preservesAt_id p.1) (oS.restrictOpens_preserves (U v) p.2)
        mdifferentiableAt_id ((hj v).mdifferentiableAt (by simp))
        ((hHt t).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    rw [h1, finsum_mem_eq_sum_of_subset (t := {p ∈ hfin.toFinset | κ p.2 = v}) _ ?_ ?_,
      Finset.sum_smul]
    · exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    · exact fun p hp => Finset.mem_filter.2 ⟨hmem p hp.2, hp.1⟩
    · exact fun p hp => (Finset.mem_filter.1 hp).2
  rw [key 0 (left_mem_Icc.2 zero_le_one) h₀, key 1 (right_mem_Icc.2 zero_le_one) h₁]
  refine Finset.sum_congr rfl fun v _ => congrArg (· • v) ?_
  have ht {f : A → N} (hf : ContMDiff IA IN ∞ f) (h : Transverse IA IB IN f g) :
      Transverse IA IB IN f (g ∘ (Subtype.val : U v → S)) :=
    h.comp_comp (ψ := id) mdifferentiable_id ((hj v).mdifferentiable (by simp))
      (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))
      (fun a => by rw [mfderiv_id]; exact surjective_id)
      fun b => by rw [mfderiv_opens_subtype_val]; exact surjective_id
  refine Published5.intersectionNumber_eq_of_homotopy
    (K := Prod.map id (Subtype.val : U v → S) ⁻¹' K) hdim hH (hg.comp (hj v))
    ?_ (fun t ht a b h => hHK t ht a b h) (ht (hHt 0) h₀) (ht (hHt 1) h₁)
  have hcl : Topology.IsClosedEmbedding (Subtype.val : U v → S) :=
    (hκ.isClosed_fiber v).isClosedEmbedding_subtypeVal
  exact (Topology.IsClosedEmbedding.id.prodMap hcl).isCompact_preimage hK

end Weights

section Loops

variable (g κ) in
/-- The number of points of the closed curve `c`, of period one, on the hypersurface `g`, over one
period, with signs and weights. -/
def loopCount (oS : Orientation IB S) (oN : Orientation IN N) (c : ℝ → N) : G :=
  ∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set S), intersectionSign lineOrientation oS oN c g q.1 q.2 • κ q.2

variable {c : ℝ → N} {H : ℝ × ℝ → N}

/-- The crossings of a closed curve over one period are those of its map of the circle. -/
theorem loopCount_eq_finsum (oS : Orientation IB S) (oN : Orientation IN N)
    (hc : MDifferentiable (𝓡 1) IN (unitDescent c)) (hper : ∀ θ, c (θ + 1) = c θ)
    (hg : MDifferentiable IB IN g) :
    loopCount g κ oS oN c = ∑ᶠ p : Circle × S,
      intersectionSign Surface.circleOrientation oS oN (unitDescent c) g p.1 p.2 • κ p.2 := by
  refine (finsum_mem_eq_of_bijOn (Prod.map unitExp id) ?_ fun q _ => ?_).trans (finsum_mem_univ _)
  · have := bijOn_unitExp.prodMap (bijOn_id (univ : Set S))
    rwa [univ_prod_univ] at this
  · have h := DiscEmbedding.intersectionSign_comp (σ := unitExp) (τ := id) (a := q.1) (b := q.2) oN
      (preservesAt_unitExp q.1) (oS.preservesAt_id q.2)
      (contMDiff_unitExp.mdifferentiableAt (by simp)) mdifferentiableAt_id (hc _) (hg _)
    rw [unitDescent_comp_unitExp hper, comp_id] at h
    exact congrArg (· • κ q.2) h

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ S] [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- A closed curve and its map of the circle are transverse to the same maps. -/
theorem transverse_unitDescent_iff (hc : MDifferentiable (𝓡 1) IN (unitDescent c))
    (hper : ∀ θ, c (θ + 1) = c θ) :
    Transverse (𝓡 1) IB IN (unitDescent c) g ↔ Transverse 𝓘(ℝ, ℝ) IB IN c g := by
  have hcθ (θ : ℝ) : unitDescent c (unitExp θ) = c θ := congrFun (unitDescent_comp_unitExp hper) θ
  have hd (θ : ℝ) : mfderiv 𝓘(ℝ, ℝ) IN c θ = (mfderiv (𝓡 1) IN (unitDescent c) (unitExp θ)).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitExp θ) := by
    have h := mfderiv_comp θ (hc (unitExp θ)) (contMDiff_unitExp.mdifferentiableAt (by simp))
    rwa [unitDescent_comp_unitExp hper] at h
  refine ⟨fun h θ b he y => ?_, fun h z b he y => ?_⟩
  · obtain ⟨⟨v, w⟩, hvw⟩ := h (unitExp θ) b ((hcθ θ).trans he) y
    obtain ⟨T, hT, -⟩ := preservesAt_unitExp θ
    refine ⟨(T.symm v, w), Eq.trans ?_ hvw⟩
    refine congrArg (· + (show EN from mfderiv IB IN g b w)) ?_
    exact (DFunLike.congr_fun (hd θ) _).trans (congrArg (mfderiv (𝓡 1) IN (unitDescent c)
      (unitExp θ)) ((hT _).symm.trans (T.apply_symm_apply v)))
  · obtain ⟨θ, -, rfl⟩ := bijOn_unitExp.surjOn (mem_univ z)
    obtain ⟨⟨v, w⟩, hvw⟩ := h θ b ((hcθ θ).symm.trans he) y
    refine ⟨(mfderiv 𝓘(ℝ, ℝ) (𝓡 1) unitExp θ v, w), Eq.trans ?_ hvw⟩
    exact congrArg (· + (show EN from mfderiv IB IN g b w)) (DFunLike.congr_fun (hd θ) v).symm

variable [T2Space S] [T2Space N] [IB.Boundaryless] [IN.Boundaryless]

/-- **Homotopy invariance for closed curves** on a hypersurface without boundary. -/
theorem loopCount_eq_of_homotopy (oS : Orientation IB S) (oN : Orientation IN N)
    (hdim : 1 + finrank ℝ EB = finrank ℝ EN) (hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ H)
    (hper : ∀ t θ, H (t, θ + 1) = H (t, θ)) (hg : ContMDiff IB IN ∞ g)
    (hgp : IsProperMap g) (hκ : IsLocallyConstant κ)
    (h₀ : Transverse 𝓘(ℝ, ℝ) IB IN (fun θ => H (0, θ)) g)
    (h₁ : Transverse 𝓘(ℝ, ℝ) IB IN (fun θ => H (1, θ)) g) :
    loopCount g κ oS oN (fun θ => H (0, θ)) = loopCount g κ oS oN fun θ => H (1, θ) := by
  have hs := contMDiff_unitDescent hH hper
  have hst (t : ℝ) : MDifferentiable (𝓡 1) IN (unitDescent fun θ => H (t, θ)) :=
    (hs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hgd := hg.mdifferentiable (by simp)
  rw [loopCount_eq_finsum oS oN (hst 0) (hper 0) hgd,
    loopCount_eq_finsum oS oN (hst 1) (hper 1) hgd]
  exact finsum_intersectionSign_smul_eq_of_boundaryless _ oS oN
    (by rw [finrank_euclideanSpace_fin, hdim]) hs hg hκ
    (isCompact_setOf_homotopy_eq hs.continuous hgp) (fun t ht a b h => ⟨t, ht, h⟩)
    ((transverse_unitDescent_iff (hst 0) (hper 0)).2 h₀)
    ((transverse_unitDescent_iff (hst 1) (hper 1)).2 h₁)

end Loops

end Manifold
