/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.ClassifyingSpace.CofibredPoint
import Canon.Lemmas.Checks.ClassifyingSpace.UniversalBundle
import Canon.Lemmas.Checks.FrameBundle.ClassifyingPair
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Along

/-!
# Self-maps of a CW complex of type `K(G, 1)`

A pointed self-map of a CW complex of type `K(G, 1)` that conjugates the fundamental group by an
element pushes the base point along a loop, and is unique up to homotopy.

## Main results

* `Supplements.GraphHQFT.exists_conjugationMap_eq_of_cwComplex`: there is exactly one class of
  self-maps that conjugate the fundamental group by a given element.
* `Supplements.GraphHQFT.hasPushes_of_cwComplex`: they push the base point along a loop.
-/

open Set Topology unitInterval FundamentalGroup FurtherTheory.GraphHQFT

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- Points of CW complexes have neighbourhoods that can be collapsed. -/
theorem isCollapsible_of_cwComplex (x : X) : IsCollapsible x := by
  obtain ⟨V, h, hV, hx, h₀, hhx, -, h₁⟩ := CWComplex.exists_deformation_to_point x
  obtain ⟨u, hu, hu₁⟩ := Checks.ClassifyingSpace.exists_function x hV hx
  refine ⟨⟨fun y => 2 * (u y : ℝ), by fun_prop⟩, ⟨fun y => h (1, y), by fun_prop⟩,
    by simp [(hu x).2 rfl], fun y => mul_nonneg zero_le_two (u y).2.1, fun y hy => h₁ y ?_,
    ⟨⟨h, h₀, fun _ => rfl⟩, fun t y hy => ?_⟩⟩
  · by_contra hyV
    have : 2 * (u y : ℝ) ≤ 1 := hy
    rw [hu₁ y hyV] at this
    norm_num at this
  · obtain rfl := hy
    exact (hhx t)

variable {G : Type*} [Group G]

/-- A pointed self-map of a CW complex of type `K(G, 1)` that acts trivially on the fundamental
group is homotopic to the identity. -/
theorem homotopicAlong_one (hX : IsEilenbergMacLaneOneB G X) {x : X} {f : C(X, X)} (hf : f x = x)
    (h : ∀ α, Concat.map f hf α = α) : HomotopicAlong (.id X) f x (1 : Concat X x) := by
  have := hX.1
  have := CWComplex.locallyPathConnectedSpace X
  have hG : IsEilenbergMacLaneOneB (FundamentalGroup X x) X :=
    ⟨inferInstance, fun y => ⟨⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _⟩,
      (hX.2 y).2⟩⟩
  obtain ⟨P, _, _, π, hπ, _, hP⟩ := Checks.ClassifyingSpace.exists_universalBundle hG
  obtain ⟨p, hp⟩ := hπ.surjective x
  have hc := hπ.isCoveringMap
  have := hc.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := hc.existsUnique_continuousMap_lifts (f.comp ⟨π, hπ.continuous⟩) p p
    (hp.trans (hf.symm.trans (congrArg f hp.symm)))
  have hFp : ∀ g : FundamentalGroup X x, F (g • p) = g • p := fun g => by
    let δ := PathConnectedSpace.somePath p (g • p)
    let γ : Path x x := (δ.map hπ.continuous).cast hp.symm ((hπ.map_smul g).trans hp).symm
    have key : ((γ.map f.continuous).cast hf.symm hf.symm).Homotopic γ := by
      have h₁ := (Concat.map_mk hf γ).symm.trans (h (.mk γ))
      exact Path.Homotopic.Quotient.eq.1 (congrArg (fun c => FundamentalGroup.toPath c.unop) h₁)
    have h₀ : x = π p := hp.symm
    have h₁ : γ 0 = π p := γ.source.trans h₀
    have h₂ : ((γ.map f.continuous).cast hf.symm hf.symm) 0 = π p := (Path.source _).trans h₀
    have h₃ := (hc.eq_liftPath_iff' (Γ := δ) h₁).2 ⟨rfl, δ.source⟩
    have h₄ := (hc.eq_liftPath_iff' (Γ := F.comp δ) h₂).2 ⟨funext fun t => congrFun hF' (δ t),
      (congrArg F δ.source).trans hF⟩
    have h₅ := hc.liftPath_apply_one_eq_of_homotopicRel key p h₂ h₁
    rw [← h₃, ← h₄] at h₅
    exact (congrArg F δ.target).symm.trans (h₅.trans δ.target)
  have hFg : ∀ (g : FundamentalGroup X x) q, F (g • q) = g • F q := fun g => congrFun
    (hc.eq_of_comp_eq (F.continuous.comp (hπ.continuous_const_smul g))
      ((hπ.continuous_const_smul g).comp F.continuous) (funext fun q => (congrFun hF' _).trans
        ((congrArg f (hπ.map_smul g)).trans ((congrFun hF' q).symm.trans (hπ.map_smul g).symm))) p
          ((hFp g).trans (congrArg (g • ·) hF.symm)))
  let _ : TopologicalSpace (FundamentalGroup X x) := ⊥
  have : DiscreteTopology (FundamentalGroup X x) := ⟨rfl⟩
  have hb := hπ.isPrincipalBundle
  have := hb.continuousSMul
  obtain ⟨H, H₀, H₁, HG⟩ := Checks.FrameBundle.exists_equivariantHomotopy hb hP (.id P) F
    (fun _ _ => rfl) hFg
  obtain ⟨A, hA⟩ := hb.exists_continuousMap_prod_apply_proj hb H HG
  let δ : Path p p := ⟨⟨fun t => H (p, t), by fun_prop⟩, H₀ p, (H₁ p).trans hF⟩
  refine ⟨⟨A.comp ContinuousMap.prodSwap, fun y => ?_, fun y => ?_⟩,
    (δ.map hπ.continuous).cast hp.symm hp.symm, fun t => ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := hπ.surjective y
    exact (hA q 0).trans (congrArg π (H₀ q))
  · obtain ⟨q, rfl⟩ := hπ.surjective y
    exact (hA q 1).trans ((congrArg π (H₁ q)).trans (congrFun hF' q))
  · exact (congrArg (fun y => A (y, t)) hp.symm).trans (hA p t)
  · subst hp
    obtain ⟨D⟩ := SimplyConnectedSpace.paths_homotopic δ (.refl p)
    exact congrArg (fun c => MulOpposite.op (fromPath c))
      (Path.Homotopic.Quotient.eq.2 ⟨D.map ⟨π, hπ.continuous⟩⟩)

/-- A pointed self-map that conjugates the fundamental group pushes the base point along a loop. -/
theorem homotopicAlong_of_map_eq_conj (hX : IsEilenbergMacLaneOneB G X) {x : X} {κ : Concat X x}
    {f : C(X, X)} (hf : f x = x) (h : ∀ α, Concat.map f hf α = κ⁻¹ * α * κ) :
    HomotopicAlong (.id X) f x κ := by
  obtain ⟨g, hg, hκ⟩ := exists_homotopicAlong (isCollapsible_of_cwComplex x) κ⁻¹
  have hgf := homotopicAlong_one hX (f := g.comp f) ((congrArg g hf).trans hg) fun α => by
    obtain ⟨H, δ, hδ, hδκ⟩ := hκ
    have h₁ : Concat.map (g.comp f) ((congrArg g hf).trans hg) α =
        Concat.map g hg (Concat.map f hf α) := by
      obtain ⟨p, rfl⟩ := α.exists_mk_eq
      rw [Concat.map_mk, Concat.map_mk, Concat.map_mk]
      rfl
    have h₂ : Concat.map (y := x) (.id X) rfl (κ⁻¹ * α * κ) = κ⁻¹ * α * κ := by
      obtain ⟨p, hp⟩ := (κ⁻¹ * α * κ).exists_mk_eq
      rw [← hp]
      exact Concat.map_mk rfl p
    rw [h₁, h, Concat.map_of_homotopy (y := x) (f := .id X) rfl hg H hδ, hδκ, h₂]
    group
  rw [← one_mul κ, ← inv_inv κ]
  exact hgf.trans (hκ.comp f hf).symm

variable {x : X} {φ : Concat X x ≃* G}

/-- For a CW complex of type `K(G, 1)` there is exactly one class of self-maps that conjugate the
fundamental group by a given element. -/
theorem exists_conjugationMap_eq_of_cwComplex (hX : IsEilenbergMacLaneOneB G X) (κ : G) :
    ∃ h : InnerMap φ κ⁻¹, conjugationMap φ κ = ⟨κ⁻¹, h⟩ ∧
      ∀ h' : InnerMap φ κ⁻¹, h'.1.1.HomotopicRel h.1.1 {x} := by
  have hp (h : InnerMap φ κ⁻¹) : HomotopicAlong (.id X) h.1.1 x (φ.symm κ) :=
    homotopicAlong_of_map_eq_conj hX (h.1.2 x rfl) fun α => φ.injective (by simp [h.2 α])
  have hu (h h' : InnerMap φ κ⁻¹) : h'.1.1.HomotopicRel h.1.1 {x} :=
    ((inv_mul_cancel (φ.symm κ)).subst ((hp h').symm.trans (hp h))).homotopicRel
      (isCollapsible_of_cwComplex x)
  obtain ⟨h, hx, H⟩ := (isCollapsible_of_cwComplex x).exists_map_eq_conj (φ.symm κ)
  have he : ∃ a : InnerMap φ κ⁻¹, ∀ b : InnerMap φ κ⁻¹, b.1.1.HomotopicRel a.1.1 {x} :=
    ⟨⟨⟨h, by rintro _ rfl; exact hx⟩, fun α => by simp [H α]⟩, hu _⟩
  exact ⟨_, dif_pos he, hu _⟩

/-- The self-maps of a CW complex of type `K(G, 1)` push the base point along a loop. -/
theorem hasPushes_of_cwComplex (hX : IsEilenbergMacLaneOneB G X) : HasPushes φ := fun κ => by
  obtain ⟨h, e, -⟩ := exists_conjugationMap_eq_of_cwComplex (φ := φ) hX κ
  rw [e]
  exact ⟨rfl, homotopicAlong_of_map_eq_conj hX (h.1.2 x rfl) fun α => φ.injective
    (by simp [h.2 α])⟩

end Supplements.GraphHQFT
