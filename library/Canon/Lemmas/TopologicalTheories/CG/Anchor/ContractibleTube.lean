/-
The infinite cyclic covering of the complement of a flat surface is contractible near each point.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Meridian

/-!
# Contractible preimages of flat tubes

An infinite cyclic covering of the complement of a flat surface joins some point to its translate
near a point of the surface.  Then the part of the covering over a small tube is contractible: the
logarithmic coordinates of the punctured tube form a convex set, which also covers the punctured
tube with group `ℤ`, and the lift of one covering to the other is a homeomorphism.

## Main results

* `FarTopology.CG.contractibleSpace_preimage_of_periods`: comparison of the coverings.
* `FarTopology.CG.exists_isOpen_contractibleSpace_preimage`: flat surfaces.

This file contains lemmas only.
-/

open Function Metric Set TopManifold Topology unitInterval

noncomputable section

namespace FarTopology.CG

/-- A continuous map is open if its composite with a local homeomorphism is open. -/
theorem isOpenMap_of_comp_isLocalHomeomorph {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} (hg : IsLocalHomeomorph g)
    (hf : Continuous f) (hgf : IsOpenMap (g ∘ f)) : IsOpenMap f := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  obtain ⟨e, he, rfl⟩ := hg (f x)
  refine (Filter.map_le_map_iff_of_injOn (e.open_source.mem_nhds he)
    (hf.continuousAt (e.open_source.mem_nhds he)) e.injOn).1 ?_
  rw [hg.map_nhds_eq]
  exact hgf.nhds_le x

section Periods

variable {D E X : Type} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace X]
  [AddAction ℤ E] {p : E → X}

/-- **Comparison of two infinite cyclic coverings.**  Let a contractible space `D` cover a set with
periods `τ n`.  If an infinite cyclic covering is connected over this set, it is contractible
there: the lift of `D` is injective, as surjective endomorphisms of `ℤ` are. -/
theorem contractibleSpace_preimage_of_periods [ContractibleSpace D] [LocallyPathConnectedSpace D]
    (hp : IsAddQuotientCoveringMap p ℤ) (κ : C(D, X)) (hκ : IsOpenMap κ) (τ : ℤ → C(D, D))
    (hτ : ∀ m n d, τ m (τ n d) = τ (m + n) d) (hκτ : ∀ d d', κ d = κ d' ↔ ∃ n, τ n d = d')
    (hpath : ∀ γ : C(I, X), (∀ t, γ t ∈ range κ) → ∃ δ : C(I, D), ∀ t, κ (δ t) = γ t)
    (hconn : IsPathConnected (p ⁻¹' range κ)) : ContractibleSpace ↥(p ⁻¹' range κ) := by
  have := hp.toContinuousConstVAdd
  have := hp.isCancelVAdd
  have hvadd : ∀ (g : ℤ) (a : E), p (g +ᵥ a) = p a := fun g a =>
    hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  obtain ⟨d₀⟩ : Nonempty D := inferInstance
  obtain ⟨e₀, he₀⟩ := hp.surjective (κ d₀)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts κ d₀ e₀ he₀
  have hFκ : ∀ d, p (F d) = κ d := congrFun hF
  -- the periods act through a homomorphism
  have hshift : ∀ n, ∃ m : ℤ, ∀ d, F (τ n d) = m +ᵥ F d := fun n => by
    have h1 : ∀ d, κ (τ n d) = κ d := fun d => ((hκτ _ _).2 ⟨n, rfl⟩).symm
    obtain ⟨m, hm⟩ := hp.apply_eq_iff_mem_orbit.1 (show p (F (τ n d₀)) = p (F d₀) by
      rw [hFκ, hFκ, h1])
    exact ⟨m, congrFun (hp.isCoveringMap.eq_of_comp_eq (F.continuous.comp (τ n).continuous)
      ((hp.continuous_const_vadd m).comp F.continuous) (funext fun d => by
        show p (F (τ n d)) = p (m +ᵥ F d)
        rw [hFκ, h1, hvadd, hFκ]) d₀ hm.symm)⟩
  choose m hm using hshift
  let μ : ℤ →+ ℤ := AddMonoidHom.mk' m fun a b => IsCancelVAdd.right_cancel _ _ (F d₀) <| by
    rw [← hm, ← hτ, hm, hm, vadd_vadd]
  -- every point over the set is met
  have hsurj : ∀ e, p e ∈ range κ → ∃ d, F d = e := fun e he => by
    obtain ⟨γ, hγ⟩ := hconn.joinedIn (F d₀) ⟨d₀, (hFκ d₀).symm⟩ e he
    obtain ⟨δ, hδ⟩ := hpath ⟨fun t => p (γ t), hp.continuous.comp γ.continuous⟩ hγ
    obtain ⟨n, hn⟩ := (hκτ (δ 0) d₀).1 <| (hδ 0).trans <| by
      show p (γ 0) = _
      rw [γ.source, hFκ]
    have h1 := congrFun (hp.isCoveringMap.eq_of_comp_eq
      (F.continuous.comp ((τ n).continuous.comp δ.continuous)) γ.continuous (funext fun t => by
        show p (F (τ n (δ t))) = p (γ t)
        rw [hFκ, ← (hκτ (δ t) _).2 ⟨n, rfl⟩]
        exact hδ t) 0 (by
          show F (τ n (δ 0)) = γ 0
          rw [hn, γ.source])) 1
    exact ⟨τ n (δ 1), h1.trans γ.target⟩
  have hμs : Surjective μ := fun a => by
    obtain ⟨d, hd⟩ := hsurj (a +ᵥ F d₀) ⟨d₀, by rw [hvadd, hFκ]⟩
    obtain ⟨n, rfl⟩ := (hκτ d₀ d).1 (by rw [← hFκ, ← hFκ, hd, hvadd])
    exact ⟨n, IsCancelVAdd.right_cancel _ _ (F d₀) ((hm n d₀).symm.trans hd)⟩
  have hμi : Injective μ :=
    OrzechProperty.injective_of_surjective_endomorphism μ.toIntLinearMap hμs
  have hFi : Injective F := fun d d' h => by
    obtain ⟨n, rfl⟩ := (hκτ d d').1 (by rw [← hFκ, ← hFκ, h])
    have h0 : τ 0 d = d := by
      obtain ⟨l, hl⟩ := (hκτ d d).1 rfl
      have := hτ 0 l d
      rwa [hl, zero_add, hl] at this
    have h1 : μ n = 0 := IsCancelVAdd.right_cancel _ _ (F d) <| by
      rw [zero_vadd]
      exact ((hm n d).symm.trans h.symm)
    rw [(map_eq_zero_iff μ hμi).1 h1, h0]
  have hFo : IsOpenEmbedding F := .of_continuous_injective_isOpenMap F.continuous hFi
    (isOpenMap_of_comp_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph F.continuous
      (by rwa [show p ∘ F = κ from hF]))
  have hr : range F = p ⁻¹' range κ := Subset.antisymm
    (by rintro _ ⟨d, rfl⟩; exact ⟨d, (hFκ d).symm⟩) fun e he => hsurj e he
  rw [← hr]
  exact hFo.toIsEmbedding.toHomeomorph.symm.contractibleSpace

end Periods

variable {M E : Type} [TopologicalSpace M] [TopologicalSpace E] [AddAction ℤ E] {S : Set M}
  {p : E → ↥Sᶜ}

/-- **The infinite cyclic covering is contractible near a flat surface.**  If an infinite cyclic
covering of the complement of a surface joins points to their translates near a flat point of it,
this point has arbitrarily small open neighbourhoods with contractible preimage. -/
theorem exists_isOpen_contractibleSpace_preimage (hp : IsAddQuotientCoveringMap p ℤ) {x : M}
    (hx : x ∈ S) (hflat : HasFlatChartAt 4 2 S x)
    (hjoin : ∀ U ∈ 𝓝 x, ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' U)) e ((1 : ℤ) +ᵥ e))
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ B ⊆ U, IsOpen B ∧ x ∈ B ∧ ContractibleSpace ↥((fun y => (p y : M)) ⁻¹' B) := by
  have := hp.toContinuousConstVAdd
  obtain ⟨Φ, hxs, hΦ⟩ := hflat
  obtain ⟨b, r, hr, ι, -, hι, hιU, hι0, hιS, -⟩ := exists_tube planeTubeCoordinates
    planeTubeCoordinates_mem_coordPlane Φ hxs hΦ hx (hU.mem_nhds hxU)
  refine ⟨range ι, hιU, hι.isOpen_range, ⟨_, hι0⟩, ?_⟩
  -- logarithmic coordinates of the punctured tube
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℂ) := ball b r ×ˢ {w : ℂ | w.re < Real.log r}
  have hDc : Convex ℝ D := (convex_ball b r).prod (convex_halfSpace_lt Complex.reLm.isLinear _)
  have hDo : IsOpen D := isOpen_ball.prod (isOpen_lt Complex.continuous_re continuous_const)
  have : ContractibleSpace ↥D := hDc.contractibleSpace
    ⟨(b, (Real.log r - 1 : ℝ)), mem_ball_self hr, by simp⟩
  have : LocallyPathConnectedSpace ↥D := hDo.locallyPathConnectedSpace
  have hexp : ∀ w : ℂ, w.re < Real.log r ↔ Complex.exp w ∈ ball (0 : ℂ) r := fun w => by
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_lt_exp, Real.exp_log hr]
  let g : ↥D → ↥(ball b r) × ↥(ball (0 : ℂ) r) := fun d =>
    (⟨d.1.1, d.2.1⟩, ⟨Complex.exp d.1.2, (hexp _).1 d.2.2⟩)
  have hgo : IsOpenMap g :=
    (isOpen_ball.isOpenEmbedding_subtypeVal.prodMap
      isOpen_ball.isOpenEmbedding_subtypeVal).isOpenMap_iff.2
        ((IsOpenMap.id.prodMap Complex.isOpenMap_exp).comp hDo.isOpenEmbedding_subtypeVal.isOpenMap)
  let κ : C(↥D, ↥Sᶜ) := ⟨fun d => ⟨ι (g d), fun h => Complex.exp_ne_zero _ ((hιS _).1 h)⟩,
    (hι.continuous.comp (by fun_prop)).subtype_mk _⟩
  let τ : ℤ → C(↥D, ↥D) := fun n =>
    ⟨fun d => ⟨(d.1.1, d.1.2 + (n : ℂ) * (2 * Real.pi * Complex.I)), d.2.1, by
      show (d.1.2 + (n : ℂ) * (2 * Real.pi * Complex.I)).re < Real.log r
      simpa using d.2.2⟩, by fun_prop⟩
  have hr : (fun y => (p y : M)) ⁻¹' range ι = p ⁻¹' range κ := by
    ext y
    constructor
    · rintro ⟨w, hw⟩
      have hw0 : (w.2 : ℂ) ≠ 0 := fun h => (p y).2 (mem_of_eq_of_mem hw.symm ((hιS w).2 h))
      refine ⟨⟨(w.1, Complex.log w.2), w.1.2, (hexp _).2 ?_⟩, Subtype.ext (Eq.trans ?_ hw)⟩
      · rw [Complex.exp_log hw0]
        exact w.2.2
      · exact congrArg ι (Prod.ext rfl (Subtype.ext (Complex.exp_log hw0)))
    · rintro ⟨d, hd⟩
      exact ⟨g d, congrArg Subtype.val hd⟩
  rw [hr]
  refine contractibleSpace_preimage_of_periods hp κ (fun O hO => ?_) τ (fun m n d => ?_)
    (fun d d' => ⟨fun h => ?_, ?_⟩) (fun γ hγ => ?_) ?_
  · rw [show κ '' O = Subtype.val ⁻¹' (ι '' (g '' O)) from Set.ext fun z => ⟨?_, ?_⟩]
    · exact (hι.isOpenMap _ (hgo _ hO)).preimage continuous_subtype_val
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, h⟩
      exact ⟨d, hd, Subtype.ext h⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    show d.1.2 + (n : ℂ) * (2 * Real.pi * Complex.I) + (m : ℂ) * (2 * Real.pi * Complex.I) =
      d.1.2 + ((m + n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    push_cast
    ring
  · have h1 := Prod.ext_iff.1 (hι.injective (congrArg Subtype.val h))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Subtype.val h1.2).symm
    exact ⟨n, Subtype.ext (Prod.ext (congrArg Subtype.val h1.1) hn.symm)⟩
  · rintro ⟨n, rfl⟩
    refine Subtype.ext (congrArg ι (Prod.ext rfl (Subtype.ext ?_)))
    show Complex.exp d.1.2 = Complex.exp (d.1.2 + (n : ℂ) * (2 * Real.pi * Complex.I))
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · -- a path in the punctured tube has a continuous logarithm
    let e := hι.toIsEmbedding.toHomeomorph
    have hγι : ∀ t, (γ t : M) ∈ range ι := fun t => by
      obtain ⟨d, hd⟩ := hγ t
      exact ⟨g d, congrArg Subtype.val hd⟩
    let w : I → ↥(ball b r) × ↥(ball (0 : ℂ) r) := fun t => e.symm ⟨γ t, hγι t⟩
    have hwc : Continuous w := e.symm.continuous.comp (by fun_prop)
    have hw : ∀ t, ι (w t) = γ t := fun t => congrArg Subtype.val (e.apply_symm_apply ⟨γ t, hγι t⟩)
    obtain ⟨L, hL, hLw⟩ := Complex.exists_continuous_log_of_ne_zero
      (γ := fun t => ((w t).2 : ℂ)) (by fun_prop) fun t h => (γ t).2 (hw t ▸ (hιS _).2 h)
    refine ⟨⟨fun t => ⟨((w t).1, L t), (w t).1.2, (hexp _).2 (hLw t ▸ (w t).2.2)⟩, by fun_prop⟩,
      fun t => Subtype.ext (Eq.trans ?_ (hw t))⟩
    exact congrArg ι (Prod.ext rfl (Subtype.ext (hLw t)))
  · obtain ⟨e, he⟩ := hjoin _ (hι.isOpen_range.mem_nhds ⟨_, hι0⟩)
    refine isPathConnected_preimage_of_joinedIn (T := Homeomorph.vadd (1 : ℤ)) hp.isCoveringMap
      (fun a => hp.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩) (fun a a' h => ?_)
      (isPathConnected_range κ.continuous) (e := e) ?_
    · obtain ⟨m, hm⟩ := hp.apply_eq_iff_mem_orbit.1 h.symm
      exact ⟨m, (Anchor.zpow_vadd_apply m a).trans hm⟩
    · rw [← hr]
      exact he

end FarTopology.CG
