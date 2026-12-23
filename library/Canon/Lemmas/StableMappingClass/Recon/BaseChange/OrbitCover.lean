/-
A cocycle null on a cover whose fibres are orbits off a small set is null near the set covered.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GermCover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Slicing

/-!
# Descent along a cover by orbits off a small set

Let a finite group act on a compact space over `X` so that off a closed set `S₁` the fibres over
the compact set `S` are orbits.  Off `S₁` the pull-back is bijective from germs to invariant
germs, so when the germs of one degree less above `S₁` vanish a cocycle null near `S₁` and near
the preimage of `S` is null near `S`.

Route: the Mayer–Vietoris argument of `exists_killsRelCycles_of_pullback_germ`, for invariant
cochains.

## Main results

* `StableMappingClass.Recon.isNullNear_of_pullback_of_orbits_off`.
-/

open AlgebraicTopology Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X] [T2Space X] {P : Type v} [TopologicalSpace P]
  [T2Space P] [CompactSpace P] {A : Type*} [Group A] [Fintype A] [MulAction A P]
  [ContinuousConstSMul A P]

/-- **Descent of nullity.**  A cocycle near `S`, null near `S ∩ S₁`, whose pull-back is null near
the preimage of `S`, is null near `S` when the fibres over `S` off `S₁` are orbits and the germs
above `S ∩ S₁` vanish in the degree below. -/
theorem isNullNear_of_pullback_of_orbits_off (π : C(P, X)) (hπA : ∀ (a : A) y, π (a • y) = π y)
    {S S₁ : Set X} (hS : IsCompact S) (hS₁ : IsClosed S₁) (hcov : S \ S₁ ⊆ range π)
    (hfib : ∀ y y', π y ∈ S \ S₁ → π y' = π y → ∃ a : A, a • y = y')
    (hX : ∀ x ∈ S, IsAcyclicAt x) (hP : ∀ y : P, IsAcyclicAt y) {i : ℕ}
    (h₁' : IsExactNear (π ⁻¹' (S ∩ S₁)) i) {c : singularCochain X ℂ (i + 1)}
    (hc : IsClosedNear S c) (hc₁ : IsNullNear (S ∩ S₁) c)
    (hfc : IsNullNear (π ⁻¹' S) (singularCochainTransport ℂ π (i + 1) c)) : IsNullNear S c := by
  obtain ⟨Nc, hNc, hSNc, hc⟩ := hc
  obtain ⟨N₁', hN₁', hSN₁', hk₁'⟩ := hc₁
  obtain ⟨U₀, hU₀, hSU₀, hfc⟩ := hfc
  obtain ⟨N₀', hN₀', hSN₀', hN₀U⟩ := GermTarget.exists_nhd_preimage_subset π hU₀ hSU₀
  set N₀ := N₀' ∩ Nc with hN₀def
  have hN₀ : IsOpen N₀ := hN₀'.inter hNc
  have hSN₀ : S ⊆ N₀ := subset_inter hSN₀' hSNc
  have hc : IsRelCocycleOn univ N₀ c := hc.mono inter_subset_right
  set D := GermTarget.ofGroup A π hπA univ isClosed_univ fun _ _ _ => mem_univ _
  have hone : IsRelCocycleOn univ (π ⁻¹' (univ : Set X))
      (fun _ => (1 : ℂ) : singularCochain P ℂ 0) :=
    isRelCocycleOn_univ_iff.2 fun σ _ => by
      rw [singularCoboundary_apply, Fin.sum_univ_two]
      simp
  have havg : ∀ k w, GermTarget.groupAverage A (0 + k)
      (cochainCupAux (LinearMap.mul ℂ ℂ) 0 k (0 + k) (fun _ => (1 : ℂ) : singularCochain P ℂ 0)
        (singularCochainTransport ℂ π k w)) =
      cochainCupAux (LinearMap.mul ℂ ℂ) 0 k (0 + k) (fun _ => (1 : ℂ) : singularCochain P ℂ 0)
        (singularCochainTransport ℂ π k w) := fun k w => by
    refine GermTarget.groupAverage_eq_self A fun b => ?_
    rw [singularCochainTransport_cochainCupAux, singularCochainTransport_comp,
      show π.comp (translateMap A b) = π from ContinuousMap.ext (hπA b)]
    rfl
  let Φ : GermMap D 0 univ := GermMap.cupPull D Even.zero _ hone havg
  have hbij : ∀ j K, IsCompact K → K ⊆ S \ S₁ →
      Φ.IsInjectiveAt K j ∧ Φ.IsSurjectiveAt K j := fun j =>
    Φ.isBijectiveAt_of_forall_singleton (T := S \ S₁) (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
      (j := j) fun x hx k _ =>
        GermMap.cupPull_isBijectiveAt_singleton Even.zero hone havg (hX x hx.1)
          (GermTarget.isPureAt_ofGroup_of_fibre A π hπA
            (fun y y' hy hy' => hfib y y' (show π y ∈ S \ S₁ by rw [hy]; exact hx)
              (hy'.trans hy.symm)) hP (hcov hx) fun U hU hxU => by
              obtain ⟨N, hN, hxN, hNU⟩ := GermTarget.exists_nhd_preimage_subset π hU hxU
              exact ⟨N, hN, hxN rfl, hNU⟩) k
  have hnull : D.IsNull N₀ (Φ.toFun (i + 1) c) :=
    killsRelCycles_cup_right Even.zero isClosed_univ (hone.mono (subset_univ _))
      (hfc.mono ((preimage_mono inter_subset_left).trans hN₀U))
  obtain ⟨γ, hγa, hγS, hγ⟩ :=
    GermTarget.IsNull.exists_primitive (m := 0 + i) hnull (Φ.avg_apply _ c)
  -- near the small set
  set N₁ := N₁' ∩ N₀
  have hN₁ : IsOpen N₁ := hN₁'.inter hN₀
  have hSN₁ : S ∩ S₁ ⊆ N₁ := subset_inter hSN₁' (inter_subset_left.trans hSN₀)
  obtain ⟨β₁, -, hβ₁⟩ := (hk₁'.mono (inter_subset_left : N₁ ⊆ N₁')).exists_primitive
  have hco₁ := Φ.isCocycle_sub_of_primitive (N := N₁) inter_subset_right (subset_univ N₀) hβ₁ hγa
    hγS hγ
  obtain ⟨U, hU, hSU, -, hkU⟩ := (show IsExactNear (π ⁻¹' (S ∩ S₁)) (0 + i) by
    rwa [Nat.zero_add]) (π ⁻¹' N₁) (hN₁.preimage π.continuous) (preimage_mono hSN₁) _ hco₁.2
  obtain ⟨N, hN, hSN, hNU⟩ := GermTarget.exists_nhd_preimage_subset π hU hSU
  have hn₁ : D.IsNull (N₁ ∩ N) (Φ.toFun i β₁ - γ) := hkU.mono fun p hp => hNU hp.2
  -- a compact neighbourhood of the small set in `S` and a compact set off it
  obtain ⟨O₁, O₂, hO₁, hO₂, hSO₁, hSO₂, hO⟩ := SeparatedNhds.of_isCompact_isCompact
    (hS.inter_right hS₁) (hS.diff (hN₁.inter hN))
    (disjoint_left.2 fun x hx hx' => hx'.2 ⟨hSN₁ hx, hSN hx⟩)
  have hA : IsCompact (S \ O₁) := hS.diff hO₁
  have hB : IsCompact (S \ O₂) := hS.diff hO₂
  have hAT : S \ O₁ ⊆ S \ S₁ := fun x hx => ⟨hx.1, fun h => hx.2 (hSO₁ ⟨hx.1, h⟩)⟩
  -- off the small set
  obtain ⟨N₂, hN₂, hAN₂, hN₂₀, hk₂⟩ :=
    (hbij (i + 1) _ hA hAT).1 N₀ hN₀ (sdiff_subset.trans hSN₀) (subset_univ _) c hc hnull
  obtain ⟨β₂, -, hβ₂⟩ := hk₂.exists_primitive
  obtain ⟨N₃, e, hN₃, hAN₃, hN₃N₂, he, hn₂⟩ := (hbij i _ hA hAT).2 N₂ hN₂ hAN₂ (subset_univ _) _
    (Φ.isCocycle_sub_of_primitive hN₂₀ (subset_univ N₀) hβ₂ hγa hγS hγ)
  have hβ₂' : IsVanishingOn (c - singularCoboundary ℂ X ℂ i (β₂ - e)) N₃ := by
    rw [map_sub]
    have := (hβ₂.mono hN₃N₂).add he.2
    rwa [sub_add] at this
  have hn₂' : D.IsNull N₃ (Φ.toFun i (β₂ - e) - γ) := by rwa [map_sub, sub_right_comm]
  -- the difference
  have hcoc : IsRelCocycleOn univ (N₃ ∩ (N₁ ∩ N)) (β₂ - e - β₁) := by
    refine isRelCocycleOn_univ_iff.2 ?_
    have := (hβ₁.mono (T := N₃ ∩ (N₁ ∩ N)) fun x hx => hx.2.1).sub
      (hβ₂'.mono (T := N₃ ∩ (N₁ ∩ N)) inter_subset_left)
    rw [sub_sub_sub_cancel_left, ← map_sub] at this
    exact this
  have hdiff : D.IsNull (N₃ ∩ (N₁ ∩ N)) (Φ.toFun i (β₂ - e - β₁)) := by
    rw [map_sub, ← sub_sub_sub_cancel_right _ _ γ]
    exact killsRelCycles_sub (hn₂'.mono inter_subset_left) (hn₁.mono inter_subset_right)
  have hBN : S \ O₂ ⊆ N₁ ∩ N := fun x hx => by_contra fun h => hx.2 (hSO₂ ⟨hx.1, h⟩)
  obtain ⟨M, hM, hABM, -, hkill⟩ := (hbij i _ (hA.inter hB) (inter_subset_left.trans hAT)).1 _
    (hN₃.inter (hN₁.inter hN)) (inter_subset_inter hAN₃ hBN) (subset_univ _) _ hcoc hdiff
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ :=
    exists_shrink hA hB hN₃ hAN₃ (hN₁.inter hN) hBN hM hABM
  refine ⟨W₁ ∪ W₂, hW₁.union hW₂, fun x hx => ?_,
    KillsRelCycles.union_of_primitives isClosed_univ hW₁ hW₂
      (hc.mono (union_subset (hW₁N.trans (hN₃N₂.trans hN₂₀))
        (hW₂N.trans (inter_subset_left.trans inter_subset_right))))
      (isVanishingOn_sdiff_univ (β₂ - e) W₁) (hβ₂'.mono hW₁N) (isVanishingOn_sdiff_univ β₁ _)
      (hβ₁.mono (hW₂N.trans inter_subset_left)) (hkill.mono hW)⟩
  by_cases h : x ∈ O₁
  · exact Or.inr (hBW ⟨hx, disjoint_left.1 hO h⟩)
  · exact Or.inl (hAW ⟨hx, h⟩)

end StableMappingClass.Recon
