import Canon.Other.Proofs.Lemmas.Manifold.Disc.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.EqOn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SheetComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheet

/-!
# Swapping good sheets

A sheet swapped for one that is equal on the edge, has the same class and no smaller Euler
characteristic, every component meeting the edge, is good again. A disc stays a disc, as its
boundary is one circle. An annulus stays an annulus: two components would have a circle each, and
one of them would be a disc, against the essential boundary.

## Main results

* `Canon.Sutured.IsProductSheet.swap`
* `Canon.Sutured.IsGoodSheet.swap`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ φ' : N → ℂ}

/-- Sheets of one class are null together. -/
theorem IsNullSheet.of_class (h : IsNullSheet P φ')
    (hclass : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) : IsNullSheet P φ := by
  obtain ⟨α, hα, hα'⟩ := h
  obtain ⟨θ, hθ, hθ'⟩ := hclass
  refine ⟨fun x => α x - θ x, hα.sub hθ, fun x hx => ?_⟩
  push_cast
  rw [sub_mul, Complex.exp_sub, hα' x hx, ← hθ' x hx,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

private theorem iUnion_fin_one {α : Type*} (C : Fin 1 → Set α) : ⋃ i, C i = C 0 := by
  ext
  simp [Fin.exists_fin_one]

namespace Piece

theorem sheet_inter_edge : P.sheet φ ∩ P.edge = P.rim φ :=
  Set.ext fun _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨edge_subset_side h.1, h.2⟩, h.1⟩⟩

/-- All of a sheet whose components meet the edge is in the components at its rim. -/
theorem MeetsEdge.exists_mem_rim (hm : P.MeetsEdge φ) {y : N} (hy : y ∈ P.sheet φ) :
    ∃ z ∈ P.rim φ, y ∈ connectedComponentIn (P.sheet φ) z := by
  obtain ⟨z, hz, hz0⟩ := hm y hy
  refine ⟨z, sheet_inter_edge.subset ⟨connectedComponentIn_subset _ _ hz, hz0⟩, ?_⟩
  rw [← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hy

end Piece

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The type of a connected sheet with a rim. -/
private theorem exists_type_of_isConnected (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hc : IsConnected (P.sheet φ)) (hne : (P.rim φ).Nonempty) :
    ∃ g b : ℕ, 0 < b ∧ IsSurfaceOfType g b (P.sheet φ) ∧ (IsPreconnected (P.rim φ) → b = 1) ∧
      ∃ C : Fin b → Set N, (∀ i, IsConnected (C i)) ∧ P.rim φ = ⋃ i, C i := by
  obtain ⟨z, hz⟩ := hne
  have hzs := (Piece.sheet_inter_edge.superset hz).1
  have hK : connectedComponentIn (P.sheet φ) z = P.sheet φ :=
    hc.isPreconnected.connectedComponentIn hzs
  obtain ⟨g, b, hb, hT, -, hpre, C, hC, hU⟩ :=
    hφ.exists_isSurfaceOfType hN (x := z) ⟨z, hK.symm ▸ hzs, hz.1⟩
  rw [hK, Piece.sheet_inter_edge] at hU hpre
  exact ⟨g, b, hb, hT.of_homeomorph (Homeomorph.setCongr hK), hpre, C, hC, hU⟩

/-- A disc component of a sheet gives a disc in the piece on the circle of the rim at it. -/
private theorem exists_disc_of_component (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    {z : N} (hz : z ∈ P.rim φ)
    (hpre : IsPreconnected (connectedComponentIn (P.sheet φ) z ∩ P.edge))
    (hd : Nonempty (connectedComponentIn (P.sheet φ) z ≃ₜ closedBall (0 : ℂ) 1)) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
      InjOn f (sphere 0 1) ∧ f '' sphere 0 1 = connectedComponentIn (P.rim φ) z := by
  obtain ⟨d⟩ := hd
  have hzs := (Piece.sheet_inter_edge.superset hz).1
  obtain ⟨-, -, -, -, hB, -, -⟩ := hφ.exists_isSurfaceOfType hN (x := z)
    ⟨z, mem_connectedComponentIn hzs, hz.1⟩
  obtain ⟨f, hf, hi, himg, hrim⟩ := exists_map_of_homeomorph_disc d
  have hedge : f '' sphere 0 1 = connectedComponentIn (P.sheet φ) z ∩ P.edge := by
    rw [hrim, hB]
    exact Set.ext fun y =>
      ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩, fun hy => ⟨⟨y, hy.1⟩, hy.2, rfl⟩⟩
  refine ⟨f, hf,
    fun w hw => (connectedComponentIn_subset _ _ (himg.subset (mem_image_of_mem f hw))).1,
    hi.mono sphere_subset_closedBall, hedge.trans ?_⟩
  refine (hpre.subset_connectedComponentIn ⟨mem_connectedComponentIn hzs, hz.1⟩
    fun y hy => Piece.sheet_inter_edge.subset ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩).antisymm
    fun y hy => ⟨isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) (fun w hw => (Piece.sheet_inter_edge.superset
        (connectedComponentIn_subset _ _ hw)).1) hy, (connectedComponentIn_subset _ _ hy).1⟩

/-- An annulus with essential rims stays a connected annulus. -/
private theorem isConnected_annulus_of_le (hN : IsOrientableManifold 3 N)
    (hA : IsProductAnnulus P φ)
    (hφ' : P.IsSheet φ') (hm : P.MeetsEdge φ') (hrim : P.rim φ' = P.rim φ)
    (hle : eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ')) :
    IsConnected (P.sheet φ') ∧ Nonempty (P.sheet φ' ≃ₜ Circle × Icc (0 : ℝ) 1) := by
  obtain ⟨hφ, hc, -, ⟨e⟩, -, ⟨z, hz, -⟩, -, hess⟩ := hA
  obtain ⟨g, b, hb, hT, hpre, C, hC, hU⟩ := exists_type_of_isConnected hN hφ hc ⟨z, hz⟩
  obtain ⟨rfl, rfl⟩ := hT.unique (isSurfaceOfType_annulus.of_homeomorph e.symm)
  rw [(hT.hasEulerChar two_pos).eulerCharacteristic_eq,
    show surfaceEulerChar 0 2 = 0 from rfl] at hle
  choose w hw using fun i => (hC i).nonempty
  have hCr : ∀ i, C i ⊆ P.rim φ' := fun i => by rw [hrim, hU]; exact subset_iUnion C i
  have hws : ∀ i, w i ∈ P.sheet φ' := fun i =>
    (Piece.sheet_inter_edge.superset (hCr i (hw i))).1
  set K : Fin 2 → Set N := fun i => connectedComponentIn (P.sheet φ') (w i)
  have hsub : ∀ i, C i ⊆ K i := fun i => (hC i).isPreconnected.subset_connectedComponentIn (hw i)
    fun y hy => (Piece.sheet_inter_edge.superset (hCr i hy)).1
  have hcover : P.sheet φ' = K 0 ∪ K 1 := by
    refine subset_antisymm (fun y hy => ?_)
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
    obtain ⟨v, hv, hyv⟩ := hm.exists_mem_rim hy
    rw [hrim, hU] at hv
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    rw [← connectedComponentIn_eq (hsub i hi)] at hyv
    fin_cases i
    exacts [.inl hyv, .inr hyv]
  by_cases hK : K 0 = K 1
  · have hconn : IsConnected (P.sheet φ') := by
      rw [hcover, hK, union_self]
      exact isConnected_connectedComponentIn_iff.2 (hws 1)
    obtain ⟨g', b', hb', hT', -, C', hC', hU'⟩ :=
      exists_type_of_isConnected hN hφ' hconn ⟨z, hrim.symm ▸ hz⟩
    have hb1 : b' ≠ 1 := fun h => by
      subst h
      rw [iUnion_fin_one, hrim] at hU'
      exact absurd (hpre (hU' ▸ (hC' _).isPreconnected)) (by norm_num)
    rw [(hT'.hasEulerChar hb').eulerCharacteristic_eq] at hle
    obtain ⟨rfl, rfl⟩ : g' = 0 ∧ b' = 2 := by
      simp only [surfaceEulerChar] at hle
      omega
    exact ⟨hconn, hT'.nonempty_homeomorph_annulus.map Homeomorph.symm⟩
  exfalso
  have hne : ∀ i j, i ≠ j → K i ≠ K j := fun i j hij h => by
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact hK h | exact hK h.symm
  have htrace : ∀ i, K i ∩ P.edge = C i := fun i => by
    refine subset_antisymm (fun y hy => ?_) fun y hy => ⟨hsub i hy, (hCr i hy).1⟩
    have hyr : y ∈ P.rim φ' :=
      Piece.sheet_inter_edge.subset ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩
    rw [hrim, hU] at hyr
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyr
    by_contra hne'
    exact hne j i (fun h => hne' (h ▸ hj))
      ((connectedComponentIn_eq (hsub j hj)).trans (connectedComponentIn_eq hy.1).symm)
  have hshape : ∀ i, ∃ g', HasEulerChar (K i) (surfaceEulerChar g' 1) ∧
      (g' = 0 → Nonempty (K i ≃ₜ closedBall (0 : ℂ) 1)) := fun i => by
    obtain ⟨g', b', hb', hT', -, hp', -⟩ := hφ'.exists_isSurfaceOfType hN (x := w i)
      ⟨w i, mem_connectedComponentIn (hws i), (hCr i (hw i)).1⟩
    obtain rfl := hp' ((htrace i).symm ▸ (hC i).isPreconnected)
    refine ⟨g', hT'.hasEulerChar hb', ?_⟩
    rintro rfl
    exact hT'.nonempty_homeomorph_disc
  choose γ hγ hdisc using hshape
  have : LocallyPathConnectedSpace (P.sheet φ') :=
    hφ'.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
  let U : Fin 2 → Set (P.sheet φ') := fun i => connectedComponent ⟨w i, hws i⟩
  have hUK : ∀ i, K i = Subtype.val '' U i := fun i => connectedComponentIn_eq_image (hws i)
  have hχ : ∀ i, HasEulerChar (U i) (surfaceEulerChar (γ i) 1) := fun i =>
    (hγ i).of_homeomorph ((Homeomorph.setCongr (hUK i)).trans
      (IsEmbedding.subtypeVal.homeomorphImage (U i)).symm)
  have hsum := HasEulerChar.of_disjoint (U := U 0) (V := U 1) isOpen_connectedComponent
    isOpen_connectedComponent (eq_univ_of_forall fun y => by
      rcases hcover.subset y.2 with h | h
      · exact .inl (Subtype.val_injective.mem_set_image.1 (hUK 0 ▸ h))
      · exact .inr (Subtype.val_injective.mem_set_image.1 (hUK 1 ▸ h)))
    (disjoint_left.2 fun y h₀ h₁ => hK (by
      rw [hUK 0, hUK 1]
      exact congrArg _ ((connectedComponent_eq h₀).trans (connectedComponent_eq h₁).symm)))
    (hχ 0) (hχ 1)
  rw [hsum.eulerCharacteristic_eq] at hle
  obtain ⟨i, hi⟩ : ∃ i, γ i = 0 := by
    by_contra! hall
    have := hall 0
    have := hall 1
    simp only [surfaceEulerChar] at hle
    omega
  obtain ⟨f, hf, hfs, hfi, himg⟩ := exists_disc_of_component hN hφ' (hCr i (hw i))
    ((htrace i).symm ▸ (hC i).isPreconnected) (hdisc i hi)
  exact hess (w i) (hrim ▸ hCr i (hw i)) ⟨f, hf, hfs, hfi, hrim ▸ himg⟩

/-- A product sheet swapped for a sheet with the same edge, class and at least its Euler
characteristic is a product sheet. -/
theorem IsProductSheet.swap (hN : IsOrientableManifold 3 N) (h : IsProductSheet P φ)
    (hφ' : P.IsSheet φ') (hm : P.MeetsEdge φ') (hedge : EqOn φ' φ P.edge)
    (hclass : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x)
    (hle : eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ')) :
    IsProductSheet P φ' := by
  have hrim := Piece.rim_congr hedge
  refine ⟨h.1.of_eqOn_edge hedge, ?_⟩
  rcases h.2 with hA | ⟨hφ, hc, hnull, ⟨d⟩, hcard⟩
  · obtain ⟨hconn, he⟩ := isConnected_annulus_of_le hN hA hφ' hm hrim hle
    exact .inl ⟨hφ', hconn, fun h' => hA.2.2.1 (h'.of_class hclass), he, hrim.symm ▸ hA.2.2.2.2⟩
  have hne : (P.rim φ).Nonempty :=
    (nonempty_of_ncard_ne_zero (by rw [hcard]; norm_num)).mono inter_subset_left
  obtain ⟨g, b, hb, hT, -, C, hC, hU⟩ := exists_type_of_isConnected hN hφ hc hne
  obtain ⟨rfl, rfl⟩ := hT.unique (DiscSurface.isSurfaceOfType_of_homeomorph_closedDisc
    (d.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w => by simp)))
  have hpre : IsPreconnected (P.rim φ') := by
    rw [hrim, hU, iUnion_fin_one]
    exact (hC _).isPreconnected
  obtain ⟨z, hz⟩ : (P.rim φ').Nonempty := hrim.symm ▸ hne
  have hzs := (Piece.sheet_inter_edge.superset hz).1
  have hconn : IsConnected (P.sheet φ') := by
    refine ⟨⟨z, hzs⟩, isPreconnected_of_forall z fun y hy => ?_⟩
    obtain ⟨v, hv, hyv⟩ := hm.exists_mem_rim hy
    refine ⟨_, connectedComponentIn_subset _ z, mem_connectedComponentIn hzs, ?_,
      isPreconnected_connectedComponentIn⟩
    rwa [connectedComponentIn_eq (hpre.subset_connectedComponentIn hz
      (fun w hw => (Piece.sheet_inter_edge.superset hw).1) hv)]
  obtain ⟨g', b', hb', hT', hp', -⟩ := exists_type_of_isConnected hN hφ' hconn ⟨z, hz⟩
  obtain rfl := hp' hpre
  rw [(hT.hasEulerChar hb).eulerCharacteristic_eq,
    (hT'.hasEulerChar hb').eulerCharacteristic_eq] at hle
  obtain rfl : g' = 0 := by
    simp only [surfaceEulerChar] at hle
    omega
  exact .inr ⟨hφ', hconn, fun h' => hnull (h'.of_class hclass), hT'.nonempty_homeomorph_disc,
    hrim.symm ▸ hcard⟩

/-- A good sheet swapped in the interior is good. -/
theorem IsGoodSheet.swap (hN : IsOrientableManifold 3 N) (hE : IsPreconnected P.edge)
    (hφ : IsGoodSheet P φ) (hφ' : P.IsSheet φ') (hm : P.MeetsEdge φ') (hedge : EqOn φ' φ P.edge)
    (hclass : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x)
    (hfree : SphereFree (P.sheet φ'))
    (hle : eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ')) :
    IsGoodSheet P φ' := by
  obtain ⟨-, -, hn, hb, ⟨hs, hnorm, hne⟩ | hp⟩ := hφ
  · refine ⟨hφ', hm, hn.of_eqOn_edge hedge, hb.of_eqOn_edge hedge,
      .inl ⟨hs.swap hE hφ' hm hedge ?_ hfree hle, hnorm.of_eqOn_edge hedge, hne⟩⟩
    obtain ⟨θ, hθ, hθ'⟩ := hclass
    exact ⟨θ, hθ, fun x hx => by rw [← hθ' x hx, mul_comm, Circle.coe_exp]⟩
  · exact ⟨hφ', hm, hn.of_eqOn_edge hedge, hb.of_eqOn_edge hedge,
      .inr (hp.swap hN hφ' hm hedge hclass hle)⟩

end Canon.Sutured

end
