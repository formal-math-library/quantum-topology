import Canon.Lemmas.MainEquivalence.HighestParts.ExtremalFibre
import Canon.Lemmas.MainEquivalence.HighestParts.ProductCoordinates
import Canon.Lemmas.MainEquivalence.HighestParts.ScaledChart

/-!
# The orbit near an extremal translation

Let `l` be a dominant cocharacter of a reductive group `G` and `M` the subgroup that it fixes. In
the affine Grassmannian, the `G(O)`-orbit of a dominant `μ` contains the `M(O)`-orbit of `μ`. Near
the point `t^ν` for `ν` below `μ`, dominant for `M`, it is the product of an affine space and the
orbit of `M`: the fields of the root vectors `ξ t^s` with `0 < l α` and `s < ν α` give coordinates
that are free on the orbit, and the other coordinates that `l` moves vanish on it.

## Main results

* `MainEquivalence.mem_schubertCell_restrict_iff`: the orbits of `G` and `M`.
* `MainEquivalence.exists_orbitProduct`: the product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open LanglandsStatement.MatrixRealisation SatakeTheory.Parabolic
open Grassmannian (ProductVariables variableWeight)
open MvPolynomial hiding IsHomogeneous

namespace MainEquivalence

/-- The number of the pairs `(i, s)` with `s < f i`. -/
theorem ncard_setOf_natCast_lt {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p] {f : ι → ℤ}
    (hf : ∀ i, p i → 0 ≤ f i) :
    ({q : ι × ℕ | p q.1 ∧ (q.2 : ℤ) < f q.1}.ncard : ℤ) = ∑ i with p i, f i := by
  have h : {q : ι × ℕ | p q.1 ∧ (q.2 : ℤ) < f q.1} =
      ((Finset.univ.filter p).sigma fun i => Finset.range (f i).toNat).map
        (Equiv.sigmaEquivProd ι ℕ).toEmbedding := by
    ext ⟨i, s⟩
    simp [Int.lt_toNat]
  rw [h, Set.ncard_coe_finset, Finset.card_map, Finset.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi => by simp [hf i (by simpa using hi)]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  (hφ : Function.Surjective φ) (hker : RingHom.ker φ = fixedIdeal (innerAction T.torus) l)
  {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (σ : MatrixRealisation k H) {N : ℕ}
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ) (hN : σ.IsBounded N (T.loopPoint μ)) {a : ℕ}
  (ha : (a : ℤ) = μ T.twoRho - μ T'.twoRho)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [ConnectedSpace (PrimeSpectrum L)] in
include hT in
/-- Positions for a subgroup are positions for the group. -/
theorem comap_mem_arcOrbit {m : LoopGroup k L k} {κ : Λ →+ ℤ}
    (h : loopQuotientPoint k L (CommAlgCat.of k k) m ∈ T'.arcOrbit κ) :
    loopQuotientPoint k H (CommAlgCat.of k k) (Points.comap φ m) ∈ T.arcOrbit κ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hb
  refine ⟨Points.comap φ b, loopQuotientPoint_ground_eq_iff.2 ⟨Points.comap φ c, ?_⟩⟩
  have := congrArg (Points.comap φ) hc
  rwa [map_mul, map_inv, map_mul, comap_loopPoint hT] at this

include hH hl hM hT hpos hμ hN in
/-- **The cell of a centraliser** is the part of its Schubert variety in the cell of the group. -/
theorem mem_schubertCell_restrict_iff {z : (σ.latticeAmbient N k).left}
    (hz : z ∈ closedPoints (σ.latticeAmbient N k).left) :
    z ∈ (σ.restrict hφ).schubertCell T' N μ ↔
      z ∈ σ.schubertCell T N μ ∧ z ∈ (σ.restrict hφ).schubertVariety T' N μ := by
  have hμ' : T'.IsDominant μ := fun α hα => hμ α (hpos.subset hα).1
  refine ⟨fun h => ⟨?_, h.1⟩, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨m, ⟨hm, hmμ⟩, rfl⟩ :=
      ((σ.restrict hφ).schubertCell_inter_closedPoints hM T' hμ').subset ⟨h, hz⟩
    exact ((σ.schubertCell_inter_closedPoints hH T hμ).superset
      ⟨_, ⟨(isBounded_restrict_iff hφ).1 hm, comap_mem_arcOrbit hT hmμ⟩, rfl⟩).1
  · obtain ⟨m, ⟨hm, hmμ⟩, rfl⟩ := ((σ.restrict hφ).schubertVariety_inter_closedPoints hM T'
      (closure_nonempty_iff.1 ⟨_, h'⟩)).subset ⟨h', hz⟩
    obtain ⟨g, ⟨hg, hgμ⟩, hgm⟩ := (σ.schubertCell_inter_closedPoints hH T hμ).subset ⟨h, hz⟩
    rw [T'.closure_arcOrbit_eq hM hμ', Set.mem_iUnion₂] at hmμ
    obtain ⟨κ, ⟨hκ, hκμ⟩, hmκ⟩ := hmμ
    have hgm' := (σ.loopClosedPoint_eq_iff_class hH T hg ((isBounded_restrict_iff hφ).1 hm)).1 hgm
    have := hM.1
    obtain rfl := (T.existsUnique_mem_arcOrbit hH _).unique
      ⟨isDominant_of_levi hT hpos hH hl hμ hκ hκμ, comap_mem_arcOrbit hT hmκ⟩
      ⟨hμ, hgm' ▸ hgμ⟩
    exact (((σ.restrict hφ).schubertCell_inter_closedPoints hM T' hμ').superset
      ⟨m, ⟨hm, hmκ⟩, rfl⟩).1

section Weights

variable {ν : Λ →+ ℤ} (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j))

/-- The weights of the variables of the chart of `t^ν`, by slots. -/
def slotVariableWeight (N : ℕ) (ν l : Λ →+ ℤ)
    (i : Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) : ℤ :=
  l ((F i.1).weight i.2.2.1.down.1) - l ((F i.1).weight i.2.1.1.down.1)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The fields of root vectors lower the weights by the root. -/
theorem isWeightedHomogeneous_cellField {α : Λ} {ξ : PointDerivation k H}
    (hξ : ξ ∈ T.weightSpace α) (s : ℕ)
    {f : MvPolynomial (Σ j, LatticeSlot F ν N j × OtherSlot F ν N j) k} {n : ℤ}
    (hf : IsWeightedHomogeneous (slotVariableWeight σ F N ν l) f n) :
    IsWeightedHomogeneous (slotVariableWeight σ F N ν l)
      (GrassmannianChart.blockField (cellBlock F ν N ξ s) f) (n - l α) := by
  refine GrassmannianChart.isWeightedHomogeneous_blockField (A := cellBlock F ν N ξ s)
    (f := fun j p => l ((F j).weight (Equiv.sumCompl (InLatticeSlot ν (F j).weight N) p).down.1))
    (fun j p q hne => ?_) hf
  rcases (F j).lieMatrix_eq_zero_or (σ.isComatrix j) (T.mem_weightSpace_iff_forall_lie.1 hξ)
    (Equiv.sumCompl _ q).down.1 (Equiv.sumCompl _ p).down.1 with h | h
  · exact absurd (ite_eq_right_iff.2 fun _ => h) hne
  · exact (congrArg l h).trans (map_add l _ _)

end Weights

include hH hl hM hker hT hpos hμ hN ha

/-- **The orbit near an extremal translation** is an affine space times the orbit of the
centraliser. -/
theorem exists_orbitProduct {ν : Λ →+ ℤ} (hν : T'.IsDominant ν) (hνμ : T'.DominanceLE ν μ)
    (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j)) {d : σ.AmbientDim N}
    {J : ∀ j, Fin (d j) → σ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
    (hJν : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot ν (F j).weight N p) :
    ∃ (p : ℕ) (e : MvPolynomial (Fin a ⊕ Fin p) k ≃ₐ[k] MvPolynomial (ProductVariables J) k)
      (g : MvPolynomial (Fin p) k), (∀ i, constantCoeff (e (X i)) = 0) ∧ constantCoeff g ≠ 0 ∧
      ∀ (z : Fin a → k) (s : Fin p → k), eval s g ≠ 0 →
        (σ.frameChart N k hJ (weightSlotFrame F N)
              (pointToPoint fun i => eval (Sum.elim z s) (e.symm (X i))) ∈ σ.schubertCell T N μ ↔
          σ.frameChart N k hJ (weightSlotFrame F N)
              (pointToPoint fun i => eval (Sum.elim 0 s) (e.symm (X i))) ∈
            (σ.restrict hφ).schubertCell T' N μ) ∧
        (σ.frameChart N k hJ (weightSlotFrame F N)
            (pointToPoint fun i => eval (Sum.elim z s) (e.symm (X i))) ∈
          (σ.restrict hφ).schubertCell T' N μ → z = 0) := by
  have := hH.1
  have := hM.1
  obtain ⟨ι, _, D, b, R, -, -, -, -, hev, -, -, -, hR, hb⟩ := T.exists_cellDatum hH
  have := Fintype.ofFinite ι
  -- the affine roots
  obtain ⟨n, r, hr, hrQ, hbr⟩ := SatakeTheory.MainEquivalence.exists_orbitOrder ν R
    (Q := {q : ι × ℕ | 0 < l (D.P.root q.1) ∧ (q.2 : ℤ) < ν (D.P.root q.1)}) (fun q hq => hq.2)
    fun p hp q hq i hi => by
      obtain ⟨h1, h2⟩ := hp
      obtain ⟨h3, h4⟩ := hq
      refine ⟨?_, ?_⟩ <;> rw [hi, map_add] <;> push_cast <;> omega
  have hrQ' (a) : 0 < l (D.P.root (r a).1) ∧ ((r a).2 : ℤ) < ν (D.P.root (r a).1) :=
    hrQ.subset ⟨a, rfl⟩
  obtain rfl : n = a := by
    have h := ncard_setOf_natCast_lt (p := fun i => 0 < l (D.P.root i))
      (f := fun i => ν (D.P.root i)) fun i hi => isDominant_of_levi hT hpos hH hl hμ hν hνμ _
        (hb ▸ Set.mem_image_of_mem _ (isPos_of_apply_pos hb hl hi))
    rw [sum_apply_root_eq_of_levi hT hpos hl hR hb hνμ, ← ha, ← hrQ,
      Set.ncard_range_of_injective hr, Nat.card_fin] at h
    exact mod_cast h
  obtain ⟨p, e, h₀, hs, hz, h₁⟩ := SatakeTheory.MainEquivalence.exists_orbitSlice ν R F
    (isBounded_loopPoint_of_levi hM hφ hT hpos σ hμ hN hν hνμ) hr (fun a => (hrQ' a).2) hbr
  -- the fields
  have hξ (a) : R.rootVec (r a).1 ∈ T.weightSpace (D.P.root (r a).1) :=
    T.mem_weightSpace_iff_forall_lie.2 fun t => R.lie_torus t _
  have hD (C : Set (σ.latticeAmbient N k).left) (hC : C ⊆ σ.schubertVariety T N μ)
      (hCh : ∀ (h : ArcGroup k H k) (g : LoopGroup k H k), σ.IsBounded N g →
        σ.loopClosedPoint N g ∈ C → σ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * g) ∈ C)
      (a) (f) (hf : f ∈ vanishingIdeal k (slotTrace F hJ hJν C)) :=
    blockField_mem_vanishingIdeal F hJ hJν hH hC hCh (fun f =>
      exists_iterate_invariantDerivation_eq_zero two_ne_zero (R.lie_corootMap_self (r a).1) f)
        (hξ a) (hrQ' a).2.le hf
  have hV := hD _ subset_rfl fun h g hg => loopClosedPoint_arc_mul_mem_schubertVariety h hg
  have hscale (y) (hy : y ∈ slotTrace F hJ hJν (σ.schubertVariety T N μ)) (s : kˣ) :
      (fun i => ((s ^ slotVariableWeight σ F N ν l i : kˣ) : k) * y i) ∈
        slotTrace F hJ hJν (σ.schubertVariety T N μ) :=
    frameChart_scale_mem_schubertVariety hH σ F hJ (l := l) hy s
  have hneg (i) (hi : slotVariableWeight σ F N ν l i < 0) (y)
      (hy : y ∈ slotTrace F hJ hJν (σ.schubertVariety T N μ)) : y i = 0 := by
    have h := schubertVariety_inter_opensRange_subset hH hl hM hφ hT hpos σ hμ hN hν hνμ F hJ hJν
      ⟨hy, ⟨_, rfl⟩⟩
    obtain ⟨i, rfl⟩ := (slotVariables F hJ hJν).surjective i
    exact (σ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ _ _ _).1 h i hi
  have hdim := (ringKrullDim_quotient_slotTrace_le F hJ hJν
    (isClosed_closure (s := σ.schubertPoints T N μ)) {i | slotVariableWeight σ F N ν l i ≤ 0}).trans
      (topologicalKrullDim_frameZeroLocus_inter_schubertVariety_le hH hl hM hT hpos σ hμ hN
        hν hνμ F hJ hJν ha)
  obtain ⟨e', g, h₀', hg, key⟩ := exists_productCoordinates (slotVariableWeight σ F N ν l) hs hz h₁
    h₀ (δ := fun a => l (D.P.root (r a).1)) (fun a => (hrQ' a).1)
    (fun a f n hf => isWeightedHomogeneous_cellField σ F (hξ a) _ hf) hV hscale hneg hdim
  have hclosed : IsClosed (σ.schubertVariety T N μ \ σ.schubertCell T N μ) := by
    rw [schubertCell, Set.sdiff_sdiff_right_self]
    exact isClosed_closure.inter isClosed_closure
  have hB := hD (σ.schubertVariety T N μ \ σ.schubertCell T N μ) Set.sdiff_subset
    fun h g hg hgB => ⟨loopClosedPoint_arc_mul_mem_schubertVariety h hg hgB.1, fun h' => hgB.2 (by
      have := loopClosedPoint_arc_mul_mem_schubertCell h⁻¹ (σ.isBounded_toLoopGroup_mul hg h)
        hH hμ h'
      rwa [map_inv, inv_mul_cancel_left] at this)⟩
  refine ⟨p, e'.trans (renameEquiv k (slotVariables F hJ hJν).symm), g, fun i => ?_, hg,
    fun z s hgs => ?_⟩
  · rw [AlgEquiv.trans_apply, renameEquiv_apply, constantCoeff_rename, h₀']
  have hpt (z : Fin n → k) : (fun i => eval (Sum.elim z s)
      ((e'.trans (renameEquiv k (slotVariables F hJ hJν).symm)).symm (X i))) =
        (fun i => eval (Sum.elim z s) (e'.symm (X i))) ∘ slotVariables F hJ hJν :=
    funext fun i => by simp
  rw [hpt, hpt]
  obtain ⟨k1, k2, k3⟩ := key z s
  have hcell : σ.frameChart N k hJ (weightSlotFrame F N) (pointToPoint
      ((fun i => eval (Sum.elim z s) (e'.symm (X i))) ∘ slotVariables F hJ hJν)) ∈
        σ.schubertCell T N μ ↔ σ.frameChart N k hJ (weightSlotFrame F N) (pointToPoint
      ((fun i => eval (Sum.elim 0 s) (e'.symm (X i))) ∘ slotVariables F hJ hJν)) ∈
        σ.schubertCell T N μ := by
    have hsub : σ.schubertCell T N μ ⊆ σ.schubertVariety T N μ := Set.sdiff_subset
    rw [← Set.sdiff_sdiff_cancel_left hsub]
    exact and_congr (k3 _ (zeroLocus_vanishingIdeal_slotTrace_subset F hJ hJν isClosed_closure) hV)
      (not_congr (k3 _ (zeroLocus_vanishingIdeal_slotTrace_subset F hJ hJν hclosed) hB))
  have hfix := frameZeroLocus_inter_schubertVariety hH hl hM hφ hker hT hpos σ hμ hN hν hνμ F hJ hJν
  refine ⟨?_, fun h => k1 fun i hi => ?_⟩
  · rw [hcell, mem_schubertCell_restrict_iff hH hl hM hφ hT hpos σ hμ hN
      (frameChart_pointToPoint_mem_closedPoints F hJ _)]
    exact (and_iff_left_of_imp fun h => (hfix.subset
      ⟨(σ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ _ _ _).2 fun i hi =>
        k2 hgs h.1 (slotVariables F hJ hJν i) hi, h.1⟩).2).symm
  · obtain ⟨i, rfl⟩ := (slotVariables F hJ hJν).surjective i
    exact (σ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ _ _ _).1
      (hfix.superset ⟨⟨_, rfl⟩, h.1⟩).1 i hi

end MainEquivalence
