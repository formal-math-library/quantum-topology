import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.DiscSide

/-!
# An upper level lowers the parts above it

At an upper level of a function on a body, each component of the part of the body above the level
is lowered. Either a component of the level away from it is a disc, which alone does this, or
those components have no positive Euler characteristic, and neither have the other parts of the
edge above the level: then the faces of the component beat the edge of the body.

## Main results

* `Canon.Sutured.isLowered_of_isUpperLevel`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {k θ v : SphereThree → ℝ}

/-- The part `0 ≤ v` of the body has open and closed components. -/
private theorem exists_isOpen_component_upper (hk : Chartwise.IsCompactSide k)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ x, 0 ≤ k x → v x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x ≠ 0)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x))
    {x : SphereThree} (hx : 0 ≤ k x ∧ 0 ≤ v x) :
    ∃ U, IsOpen U ∧ connectedComponentIn {y | 0 ≤ k y ∧ 0 ≤ v y} x =
      {y | 0 ≤ k y ∧ 0 ≤ v y} ∩ U := by
  obtain ⟨h, H, hh, hsub, hH, hH0, hHW, hH1, -, -, -⟩ := exists_roundedCorner hk hv hreg htr
  set W := {y : SphereThree | 0 ≤ k y ∧ 0 ≤ v y}
  set Z := {y : SphereThree | 0 ≤ h y}
  have hxZ : H 1 x ∈ Z := hH1 x hx.1 hx.2
  have := hh.locallyPathConnectedSpace
  obtain ⟨O, hO, hOc⟩ :=
    isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨H 1 x, hxZ⟩ : Z)))
  have hY : connectedComponentIn Z (H 1 x) = Z ∩ O := by
    rw [connectedComponentIn_eq_image hxZ, ← hOc, Subtype.image_preimage_coe]
  have hline : Continuous (H 1) := hH.comp (continuous_const.prodMk continuous_id)
  have hpath : ∀ z ∈ W, IsPreconnected ((fun t => H t z) '' Icc (0 : ℝ) 1) ∧
      (fun t => H t z) '' Icc (0 : ℝ) 1 ⊆ W ∧ z ∈ (fun t => H t z) '' Icc (0 : ℝ) 1 ∧
      H 1 z ∈ (fun t => H t z) '' Icc (0 : ℝ) 1 := fun z hz =>
    ⟨isPreconnected_Icc.image _ (hH.comp (continuous_id.prodMk continuous_const)).continuousOn,
      image_subset_iff.2 fun t ht => hHW z hz.1 hz.2 t ht,
      ⟨0, left_mem_Icc.2 zero_le_one, hH0 z⟩, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩⟩
  refine ⟨H 1 ⁻¹' O, hO.preimage hline, Subset.antisymm (fun z hz => ?_) fun z hz => ?_⟩
  · have hzW := connectedComponentIn_subset _ _ hz
    refine ⟨hzW, (hY.subset ?_).2⟩
    have himg : H 1 '' connectedComponentIn W x ⊆ Z := image_subset_iff.2 fun y hy =>
      show 0 ≤ h (H 1 y) from hH1 y (connectedComponentIn_subset _ _ hy).1
        (connectedComponentIn_subset _ _ hy).2
    exact (isPreconnected_connectedComponentIn.image _ hline.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
      himg (mem_image_of_mem _ hz)
  · obtain ⟨hc, hcW, hcz, hcz1⟩ := hpath z hz.1
    obtain ⟨hd, hdW, hdx, hdx1⟩ := hpath x hx
    have hzY : H 1 z ∈ connectedComponentIn Z (H 1 x) :=
      hY.superset ⟨hH1 z hz.1.1 hz.1.2, hz.2⟩
    refine ((hd.union (H 1 x) hdx1 (mem_connectedComponentIn hxZ)
      isPreconnected_connectedComponentIn).union (H 1 z) (.inr hzY) hcz1 hc
      ).subset_connectedComponentIn (.inl (.inl hdx)) ?_ (.inr hcz)
    refine union_subset (union_subset hdW fun y hy => ?_) hcW
    exact ⟨(hsub (connectedComponentIn_subset _ _ hy)).1.le,
      (hsub (connectedComponentIn_subset _ _ hy)).2.le⟩

/-- A component of the body above the level `0` is lowered when the level beats the edge below
it. -/
private theorem isLowered_component (hk : Chartwise.IsCompactSide k)
    (hkc : IsConnected {x | 0 ≤ k x}) (hE : IsConnected {x | k x = 0})
    (hns : IsEmpty ({x | k x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hreg : ∀ x, 0 ≤ k x → v x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x ≠ 0)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x))
    (hmeet : ∀ x, 0 ≤ k x → v x = 0 →
      (connectedComponentIn ({y | 0 ≤ k y} ∩ {y | v y = 0}) x ∩ {y | k y = 0}).Nonempty)
    (hess : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {y | k y = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) {y | v y = 0})
    (hup : eulerCharacteristic ↥({x | k x = 0} ∩ {x | v x ≤ 0}) <
      eulerCharacteristic ↥({x | 0 ≤ k x} ∩ {x | v x = 0}))
    {x : SphereThree} (hx : 0 ≤ k x ∧ 0 ≤ v x) :
    IsLowered k (connectedComponentIn {y | 0 ≤ k y ∧ 0 ≤ v y} x) := by
  have hN : IsOrientableManifold 3 SphereThree := isOrientableManifold_sphere
  obtain ⟨U, hU, hXU⟩ := exists_isOpen_component_upper hk hv hreg htr hx
  set W := {y : SphereThree | 0 ≤ k y ∧ 0 ≤ v y}
  set X := connectedComponentIn W x with hXdef
  set E := {y : SphereThree | k y = 0}
  set L := {y : SphereThree | 0 ≤ k y} ∩ {y | v y = 0}
  have hkcont := hk.contMDiff.continuous
  have hW : IsClosed W :=
    (isClosed_le continuous_const hkcont).inter (isClosed_le continuous_const hv.continuous)
  have hXW : X ⊆ W := connectedComponentIn_subset _ _
  have hXc : IsClosed X := closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) (closure_minimal hXW hW))
  have hLW : L ⊆ W := fun y hy => ⟨hy.1, hy.2.ge⟩
  have hrest : ∀ {S : Set SphereThree}, S ⊆ W → S ∩ Xᶜ = S ∩ Uᶜ := fun {S} hS => Set.ext fun y =>
    and_congr_right fun hy => not_congr ⟨fun h => (hXU.subset h).2,
      fun h => hXU.superset ⟨hS hy, h⟩⟩
  have hL : IsLevelPart L univ k v :=
    { isCompactSide := hk
      contMDiff := hv
      isOpen := isOpen_univ
      eq := Set.ext fun y => ⟨fun hy => ⟨mem_univ _, hy.1, hy.2⟩, And.right⟩
      isCompact := hk.isCompact.inter_right (isClosed_eq hv.continuous continuous_const)
      regular := fun y hy => hreg y hy.1 hy.2
      transverse := fun y hy hy0 => surjective_mfderiv_swap_pair (hv.mdifferentiableAt (by simp))
        (hk.contMDiff.mdifferentiableAt (by simp)) (htr y hy0 hy.2) }
  have hLo := hL.restrict (S := L ∩ Xᶜ) (U := Xᶜ)
    (by rw [hrest hLW]; exact hL.isCompact.isClosed.inter hU.isClosed_compl) hXc.isOpen_compl rfl
  -- a component of the level stays on its side
  have hcomp : ∀ y ∈ L, ∀ z ∈ connectedComponentIn L y, z ∈ X → y ∈ X := fun y hy z hz hzX => by
    rw [hXdef, connectedComponentIn_eq hzX]
    exact connectedComponentIn_mono z hLW
      (connectedComponentIn_eq hz ▸ mem_connectedComponentIn hy)
  rcases hLo.eulerNonpos_or_exists_disc hN fun y hy hoff => by
      obtain ⟨z, hz, hz0⟩ := hmeet y (hL.eq.subset hy.1).2.1 (hL.eq.subset hy.1).2.2
      refine absurd hz0 (hoff z (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy.1) (fun t ht => ?_) hz))
      exact ⟨connectedComponentIn_subset _ _ ht, fun htX => hy.2 (hcomp y hy.1 t ht htX)⟩
    with hnon | hdisc
  swap
  · obtain ⟨D, V, hV, hDV, hDc, hD, hne, -, hχ⟩ := hdisc
    exact isLowered_of_levelDisc hk hkc hE hns hv hreg htr hess (hXc.isOpen_compl.inter hV)
      (hDV.trans (inter_assoc _ _ _)) hDc hD hne hχ isPreconnected_connectedComponentIn
      (fun y hy => (hXW hy).1) (disjoint_left.2 fun y hy hyD => (hDV.subset hyD).1.2 hy)
  -- the Euler characteristics
  obtain ⟨e, a, he, ha, hea⟩ := exists_hasEulerChar_edgeSplit hN hk hv htr
  obtain ⟨l₂, hl₂, hl₂0⟩ := hnon.exists_hasEulerChar hLo.isCompact.isClosed
  have hLi := hL.restrict (S := L ∩ X) (U := U) (hL.isCompact.isClosed.inter hXc) hU
    (Set.ext fun y => and_congr_right fun hy => ⟨fun h => (hXU.subset h).2,
      fun h => hXU.superset ⟨hLW hy, h⟩⟩)
  obtain ⟨-, l₁, hl₁, -⟩ := exists_hasEulerChar_levelPart hN hLi.isCompactSide hLi.contMDiff
    hLi.isOpen hLi.eq hLi.isCompact hLi.regular hLi.transverse
  have hl : HasEulerChar L (l₁ + l₂) :=
    (IsLevelSplit.hasEulerChar_of_disjoint hLi.isCompact hLo.isCompact
      (disjoint_left.2 fun y hy hy' => hy'.2 hy.2) hl₁ hl₂).of_homeomorph
      (Homeomorph.setCongr (inter_union_compl L X))
  set F := E ∩ {y | 0 ≤ v y}
  have hFW : F ⊆ W := fun y hy => ⟨hy.1.ge, hy.2⟩
  obtain ⟨g, hF, -⟩ := exists_isLevelPart_edgeSide hk hv htr
  have hFi := hF.restrict (S := F ∩ X) (U := U) (hF.isCompact.isClosed.inter hXc) hU
    (Set.ext fun y => and_congr_right fun hy => ⟨fun h => (hXU.subset h).2,
      fun h => hXU.superset ⟨hFW hy, h⟩⟩)
  obtain ⟨-, a₁, ha₁, -⟩ := exists_hasEulerChar_levelPart hN hFi.isCompactSide hFi.contMDiff
    hFi.isOpen hFi.eq hFi.isCompact hFi.regular hFi.transverse
  have hFo : IsClosed (F ∩ Xᶜ) := by
    rw [hrest hFW]
    exact hF.isCompact.isClosed.inter hU.isClosed_compl
  obtain ⟨a₂, ha₂, ha₂0⟩ := ((eulerNonpos_edgeSide hN hk hE hns hv htr hess).of_relOpen
    hXc.isOpen_compl (Y := F ∩ Xᶜ) rfl).exists_hasEulerChar hFo
  have haa : a = a₁ + a₂ := ha.unique
    ((IsLevelSplit.hasEulerChar_of_disjoint hFi.isCompact
      (hF.isCompact.of_isClosed_subset hFo inter_subset_left)
      (disjoint_left.2 fun y hy hy' => hy'.2 hy.2) ha₁ ha₂).of_homeomorph
      (Homeomorph.setCongr (inter_union_compl F X)))
  rw [he.eulerCharacteristic_eq, hl.eulerCharacteristic_eq] at hup
  -- a function whose part is the component
  obtain ⟨β, hβ0, hβ1, hβI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (s := W ∩ Uᶜ) (hW.inter hU.isClosed_compl) hXc
    (disjoint_left.2 fun y hy hyX => hy.2 (hXU.subset hyX).2)
  set w : SphereThree → ℝ := fun y => β y * v y + (β y - 1)
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w :=
    (β.contMDiff.mul hv).add (β.contMDiff.sub contMDiff_const)
  have hwX : ∀ y ∈ X, w =ᶠ[𝓝 y] v := fun y hy =>
    (hβ1.filter_mono (nhds_le_nhdsSet hy)).mono fun z hz => by
      show β z * v z + (β z - 1) = v z
      rw [hz]; ring
  have hwn : ∀ y, 0 ≤ k y → 0 ≤ w y → y ∈ X := fun y hy hy' => by
    have hyw : 0 ≤ β y * v y + (β y - 1) := hy'
    have hv0 : 0 ≤ v y := by
      by_contra! hneg
      rcases (hβI y).1.eq_or_lt with h0 | h0
      · rw [← h0] at hyw; linarith
      · nlinarith [(hβI y).2, mul_neg_of_pos_of_neg h0 hneg]
    by_contra hyX
    have h0 : β y = 0 :=
      hβ0.self_of_nhdsSet y ⟨⟨hy, hv0⟩, fun h => hyX (hXU.superset ⟨⟨hy, hv0⟩, h⟩)⟩
    rw [h0] at hyw
    linarith
  have hw0 : ∀ y, y ∈ X → w y = v y := fun y hy => (hwX y hy).eq_of_nhds
  have hXset : {y | 0 ≤ k y ∧ 0 ≤ w y} = X := Set.ext fun y =>
    ⟨fun h => hwn y h.1 h.2, fun h => ⟨(hXW h).1, (hw0 y h).symm ▸ (hXW h).2⟩⟩
  have hLset : {y | 0 ≤ k y ∧ w y = 0} = L ∩ X := Set.ext fun y =>
    ⟨fun h => have hy := hwn y h.1 h.2.ge; ⟨⟨h.1, (hw0 y hy).symm.trans h.2⟩, hy⟩,
      fun h => ⟨h.1.1, (hw0 y h.2).trans h.1.2⟩⟩
  have hFset : {y | k y = 0 ∧ 0 ≤ w y} = F ∩ X := Set.ext fun y =>
    ⟨fun h => have hy := hwn y h.1.ge h.2; ⟨⟨h.1, (hXW hy).2⟩, hy⟩,
      fun h => ⟨h.1.1, (hw0 y h.2).symm ▸ h.1.2⟩⟩
  have hlow := isLowered_of_euler_lt hk hkc hE hw
    (fun y hy hy' => by
      have hm := hLset.subset ⟨hy, hy'⟩
      rw [(hwX y hm.2).mfderiv_eq]
      exact hreg y hy hm.1.2)
    (fun y hy hy' => by
      have hm := hLset.subset ⟨hy.ge, hy'⟩
      have he' : (fun z => (k z, w z)) =ᶠ[𝓝 y] fun z => (k z, v z) :=
        (hwX y hm.2).mono fun z hz => Prod.ext rfl hz
      rw [he'.mfderiv_eq]
      exact htr y hy hm.1.2)
    (hXset.symm ▸ isConnected_connectedComponentIn_iff.2 hx)
    (fun y hy hy' => by
      have hm := hLset.subset ⟨hy, hy'⟩
      obtain ⟨z, hz, hz0⟩ := hmeet y hy hm.1.2
      refine ⟨z, isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hm.1) (fun t ht => ?_) hz, hz0⟩
      have htL := connectedComponentIn_subset _ _ ht
      have htX : t ∈ X := by
        rw [hXdef, connectedComponentIn_eq hm.2]
        exact connectedComponentIn_mono y hLW ht
      exact hLset.superset ⟨htL, htX⟩)
    hea (hFset.symm ▸ ha₁) (hLset.symm ▸ hl₁) (by omega)
  rwa [hXset] at hlow

/-- Each component of a body above an upper level is lowered. -/
theorem isLowered_of_isUpperLevel (hk : Chartwise.IsStage {x | 0 ≤ k x} k)
    (hE : IsConnected {x | k x = 0}) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    {s c : ℝ} (hs : |s| = 1)
    (hreg : ∀ x, 0 ≤ k x → θ x = c → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x ≠ 0)
    (htr : ∀ x, k x = 0 → θ x = c →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ y)) x))
    (hmeet : ∀ x, 0 ≤ k x → θ x = c →
      (connectedComponentIn ({y | 0 ≤ k y} ∩ {y | θ y = c}) x ∩ {y | k y = 0}).Nonempty)
    (hess : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {y | k y = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) {y | θ y = c})
    (hup : IsUpperLevel k θ s c) {x : SphereThree} (hx : 0 ≤ k x) (hxc : s * c ≤ s * θ x) :
    IsLowered k (connectedComponentIn ({y | 0 ≤ k y} ∩ {y | s * c ≤ s * θ y}) x) := by
  set v : SphereThree → ℝ := fun y => s * θ y - s * c
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v := (contMDiff_const.mul hθ).sub contMDiff_const
  have hiff : ∀ y, v y = 0 ↔ θ y = c := fun y =>
    sub_eq_zero.trans (mul_right_injective₀ hs0).eq_iff
  have hd : ∀ (y : SphereThree) (u : TangentSpace (𝓡 3) y),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v y u) =
        s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ y u) := fun y u => by
    obtain ⟨γ, hγ, -, hγd⟩ := exists_curve_hasDerivAt y u
    exact (hγd v (hv.mdifferentiableAt (by simp))).unique
      (((hγd θ (hθ.mdifferentiableAt (by simp))).const_mul s).sub_const (s * c))
  have hlev : {y | v y = 0} = {y | θ y = c} := Set.ext hiff
  obtain ⟨z, hz⟩ := hE.nonempty
  have hns : IsEmpty ({y | k y = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have h := hk.not_sphere z hz
    rwa [(connectedComponentIn_subset _ _).antisymm
      (hE.isPreconnected.subset_connectedComponentIn hz Subset.rfl)] at h
  have key := isLowered_component (x := x) hk.isCompactSide hk.isConnected hE hns hv
    (fun y hy hy' h0 => hreg y hy ((hiff y).1 hy') (ContinuousLinearMap.ext fun u => by
      have h1 := hd y u
      rw [h0] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hs0))
    (fun y hy hy' w => by
      obtain ⟨u, hu⟩ := htr y hy ((hiff y).1 hy')
        ((show ℝ × ℝ from w).1, (show ℝ × ℝ from w).2 / s)
      have h1 := (mfderiv_pair_apply (hk.isCompactSide.contMDiff.mdifferentiableAt (by simp))
        (hθ.mdifferentiableAt (by simp)) u).symm.trans hu
      refine ⟨u, (mfderiv_pair_apply (hk.isCompactSide.contMDiff.mdifferentiableAt (by simp))
        (hv.mdifferentiableAt (by simp)) u).trans (Prod.ext (congrArg Prod.fst h1 :) ?_)⟩
      refine (hd y u).trans ?_
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ y u) = (show ℝ × ℝ from w).2 / s from
        congrArg Prod.snd h1]
      exact mul_div_cancel₀ _ hs0)
    (fun y hy hy' => by rw [hlev]; exact hmeet y hy ((hiff y).1 hy'))
    (fun f hf hfE hfi => by rw [hlev]; exact hess f hf hfE hfi)
    (by
      rw [hlev, show {y | v y ≤ 0} = {y | s * θ y ≤ s * c} from
        Set.ext fun y => show v y ≤ 0 ↔ s * θ y ≤ s * c from sub_nonpos]
      exact hup)
    ⟨hx, sub_nonneg.2 hxc⟩
  rwa [show {y | 0 ≤ k y ∧ 0 ≤ v y} = {y | 0 ≤ k y} ∩ {y | s * c ≤ s * θ y} from
    Set.ext fun y => and_congr_right fun _ =>
      show 0 ≤ v y ↔ s * c ≤ s * θ y from sub_nonneg] at key

end Canon.Sutured

end
