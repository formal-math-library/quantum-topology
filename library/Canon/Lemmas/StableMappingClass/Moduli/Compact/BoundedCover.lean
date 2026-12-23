/-
Covers of bounded degree of smooth curves, over the plane less their critical values.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DivisorDegree
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.HolomorphicForms
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Moduli.Compact.RingCover
import Canon.Lemmas.StableMappingClass.Moduli.Covers.GenericExistence
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Count

/-!
# Covers of bounded degree

A function on a compact Riemann surface with simple poles at `N` points is, off these and over
the plane less its critical values, a covering with `N` sheets.  A smooth stable curve of genus
`g` with `n` marked points has such a function with `2 g + n + 3` poles and simple critical
points only, none of them, and no pole, at a marked point; their number is fixed by `g` and `n`.

## Main results

* `StableMappingClass.Moduli.isCoveringMapOn_of_simple_poles`: the covering.
* `StableMappingClass.Moduli.exists_bounded_cover`: the function on a smooth stable curve.
-/

open Set Function Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f : X → ℂ}

/-- A holomorphic function is a local biholomorphism where its increment has order one. -/
theorem isLocalDiffeomorphAt_of_order_sub_eq_one {x : X}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (h : RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x := by
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have ha : AnalyticAt ℂ (f ∘ φ.symm) (φ x) := analyticAt_chart hx hf
  have hd : deriv (f ∘ φ.symm) (φ x) ≠ 0 := by
    rw [order_sub_eq_analyticOrderAt hx ha, ← ha.analyticOrderAt_deriv_add_one] at h
    refine (ha.deriv.analyticOrderAt_eq_zero).1 ?_
    generalize analyticOrderAt (deriv (f ∘ φ.symm)) (φ x) = r at h ⊢
    cases r with
    | top => simp at h
    | coe r =>
      rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ENat.map_natCast, WithTop.coe_inj] at h
      exact_mod_cast (by omega : r = 0)
  have hφ : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x :=
    ⟨{ toPartialEquiv := φ.toPartialEquiv
       open_source := φ.open_source
       open_target := φ.open_target
       contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
       contMDiffOn_invFun :=
         contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) },
      hx, fun _ _ => rfl⟩
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ hφ
    (isLocalDiffeomorphAt_of_deriv_ne_zero
      (ha.eventually_analyticAt.mono fun v hv => hv.contDiffAt) hd)) ?_
  filter_upwards [φ.open_source.mem_nhds hx] with y hy
  simp [φ.left_inv hy]

variable [CompactSpace X] {P Q : Finset X}

/-- Off the poles the preimage of a compact set of the plane is compact. -/
theorem isCompact_compl_inter_preimage (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0) {K : Set ℂ} (hK : IsCompact K) :
    IsCompact ((P : Set X)ᶜ ∩ f ⁻¹' K) := by
  refine (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)).isCompact
  by_cases hP : x ∈ P
  · set φ := chartAt ℂ x
    have hx' : x ∈ φ.source := mem_chart_source ℂ x
    have hev : ∀ᶠ w in 𝓝[≠] φ x, (f ∘ φ.symm) w ∈ Kᶜ :=
      (tendsto_cobounded_of_meromorphicOrderAt_neg (hneg x hP)).eventually hK.isBounded.compl
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [(φ.continuousAt hx').eventually hev, φ.open_source.mem_nhds hx']
      with y hy hys ⟨hyP, hyK⟩
    have hne : φ y ≠ φ x := fun h => hyP (φ.injOn hys hx' h ▸ hP)
    have hyK' := hy hne
    rw [comp_apply, φ.left_inv hys] at hyK'
    exact hyK' hyK
  · filter_upwards [(hhol x hP).continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds fun h => hx ⟨hP, h⟩)] with y hy h using hy h.2

/-- **The covering of a function with simple poles.**  Off its poles, and over the values that
are not critical, it is a local biholomorphism and a covering with as many sheets as poles. -/
theorem isCoveringMapOn_of_simple_poles (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hpole : ∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ))
    (hreg : ∀ x ∉ P, x ∉ Q →
      RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ))
    {O : TopologicalSpace.Opens X} (hO : (O : Set X) = (P : Set X)ᶜ) :
    (∀ x : O, f x ∉ f '' Q → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y : O => f y) x) ∧
      IsCoveringMapOn (fun x : O => f x) (f '' Q)ᶜ ∧
      ∀ w ∈ (f '' Q)ᶜ, ((fun x : O => f x) ⁻¹' {w}).encard = P.card := by
  classical
  set W : Set ℂ := (f '' Q)ᶜ
  have hW : IsOpen W := (Q.finite_toSet.image f).isClosed.isOpen_compl
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    rw [hpole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hP : IsOpen (P : Set X)ᶜ := P.finite_toSet.isClosed.isOpen_compl
  have hmem : ∀ x : O, (x : X) ∉ P := fun x => hO.subset x.2
  have hQ : ∀ x, f x ∈ W → x ∉ Q := fun x hx h => hx (mem_image_of_mem f h)
  have hF : ∀ x ∈ (P : Set X)ᶜ, f x ∈ W → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x :=
    fun x hx hxW => isLocalDiffeomorphAt_of_order_sub_eq_one
      (eventually_of_mem (hP.mem_nhds hx) hhol) (hreg x hx (hQ x hxW))
  have hFc : Continuous fun x : O => f x := continuous_iff_continuousAt.2 fun x =>
    (hhol x (hmem x)).continuousAt.comp continuous_subtype_val.continuousAt
  let O' : TopologicalSpace.Opens X := ⟨(P : Set X)ᶜ ∩ f ⁻¹' W, by
    rw [← hO, ← Subtype.image_preimage_coe]
    exact O.2.isOpenMap_subtype_val _ (hW.preimage hFc)⟩
  obtain ⟨-, hcov, hfin⟩ := isCoveringMapOn_of_isCompact_preimage hW hF
    (fun K _ hK => isCompact_compl_inter_preimage hhol hneg hK) (O := O') rfl
  refine ⟨fun x hx => IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (isLocalDiffeomorph_subtype_val O x)
    (hF x (hmem x) hx), ?_, fun w hw => ?_⟩
  · let e : (fun x : O => f x) ⁻¹' W ≃ₜ (fun x : O' => f x) ⁻¹' W :=
      { toFun := fun x => ⟨⟨x.1.1, hmem x.1, x.2⟩, x.2⟩
        invFun := fun x => ⟨⟨x.1.1, hO.symm.subset x.1.2.1⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage W hW (hW.preimage hFc)
      (hcov.isCoveringMap_restrictPreimage.comp_homeomorph e)
  · -- the zeros of `f - w` are simple and as many as its poles
    set Z : Set X := {x | x ∉ P ∧ f x = w}
    have hfib : Subtype.val '' ((fun x : O => f x) ⁻¹' {w}) = Z := by
      ext x
      exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨hmem y, hy⟩,
        fun h => ⟨⟨x, hO.symm.subset h.1⟩, h.2, rfl⟩⟩
    have hZ : Z.Finite := by
      refine ((hfin w hw).image Subtype.val).subset fun x hx => ?_
      exact ⟨⟨x, hx.1, show f x ∈ W by rw [hx.2]; exact hw⟩, hx.2, rfl⟩
    have hhol' : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f y - w) x := fun x hx =>
      (hhol x hx).sub mdifferentiableAt_const
    have hord : ∀ x, RiemannSurface.order (fun y => f y - w) x =
        (((if x ∈ hZ.toFinset then (1 : ℤ) else 0) - if x ∈ P then 1 else 0 : ℤ) : WithTop ℤ) := by
      intro x
      by_cases hx : x ∈ P
      · have hxZ : x ∉ hZ.toFinset := fun h => (hZ.mem_toFinset.1 h).1 hx
        rw [if_neg hxZ, if_pos hx, zero_sub, ← hpole x hx]
        change meromorphicOrderAt ((f ∘ (chartAt ℂ x).symm) + fun _ => -w) _ = _
        exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
          (lt_of_lt_of_le (hneg x hx) analyticAt_const.meromorphicOrderAt_nonneg)
      · rw [if_neg hx, sub_zero]
        by_cases hxw : f x = w
        · rw [if_pos (hZ.mem_toFinset.2 ⟨hx, hxw⟩), ← hreg x hx (hQ x (hxw.symm ▸ hw)), hxw]
        · rw [if_neg fun h => hxw (hZ.mem_toFinset.1 h).2, WithTop.coe_zero]
          have ha := analyticAt_chart (mem_chart_source ℂ x)
            (eventually_of_mem (hP.mem_nhds hx) hhol')
          change meromorphicOrderAt ((fun y => f y - w) ∘ (chartAt ℂ x).symm) _ = 0
          rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2
            (by simpa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using sub_ne_zero.2 hxw)]
          rfl
    have hneg' : ∀ p ∈ P, RiemannSurface.order (fun y => f y - w) p < 0 := fun p hp => by
      have hpZ : p ∉ hZ.toFinset := fun h => (hZ.mem_toFinset.1 h).1 hp
      rw [hord, if_neg hpZ, if_pos hp]
      exact_mod_cast (by norm_num : ((0 : ℤ) - 1) < 0)
    have hsum := finsum_order_eq_zero (meromorphicOn_of_finset hhol' hneg')
      fun x => by rw [hord]; exact WithTop.coe_ne_top
    simp only [hord, WithTop.untop₀_coe] at hsum
    rw [finsum_eq_sum_of_support_subset _ (s := hZ.toFinset ∪ P) fun x hx => by
        by_contra h
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at h
        exact hx (by simp only [if_neg h.1, if_neg h.2, sub_zero]),
      Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right, sub_eq_zero] at hsum
    rw [← Subtype.val_injective.encard_image, hfib, hZ.encard_eq_coe_toFinset_card]
    exact_mod_cast hsum

/-- **Covers of bounded degree.**  A smooth stable curve of genus `g` with `n` marked points has
a generic cover with `2 g + n + 3` poles; its critical points are simple and their number is
fixed by `g` and `n`. -/
theorem exists_bounded_cover {g n : ℕ} (D : StableNodalCurve g n) (hD : D.nodes = 0) :
    ∃ (P Q : Finset D.carrier) (f : D.carrier → ℂ),
      IsGenericCover (toNodalCurve D) f P ∧ P.card = 2 * g + n + 3 ∧
      (∀ i, D.mark i ∉ P ∧ D.mark i ∉ Q) ∧ Disjoint Q P ∧
      (∀ x ∈ Q, RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ)) ∧
      (∀ x ∉ P, x ∉ Q →
        RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)) ∧
      (Q.card : ℤ) = 2 * P.card + 2 * ((g : ℤ) - 1) := by
  classical
  have := D.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero D hD
  have hdim : finrank ℂ (RiemannSurface.holomorphicOneForms D.carrier) = g := by
    have h := D.genus_eq
    rw [← finrank_holomorphicOneForms_eq_finsum_genus, hD] at h
    have h1 : Nat.card (ConnectedComponents D.carrier) = 1 := Nat.card_unique
    omega
  set A : Finset D.carrier := Finset.univ.image D.mark
  have hA : (toNodalCurve D).specialSet ⊆ (A : Set D.carrier) := by
    rintro x (⟨⟨k, b⟩, rfl⟩ | ⟨i, rfl⟩)
    · exact (Fin.cast hD k).elim0
    · exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ D.injective_mark, Finset.card_univ, Fintype.card_fin]
  obtain ⟨P₀, hP₀A, hP₀⟩ := exists_finset_ncard_component A (2 * g + n + 3)
  obtain ⟨x₀⟩ := ‹ConnectedSpace D.carrier›.toNonempty
  obtain ⟨P, hPP₀, hPcard⟩ := Finset.exists_subset_card_eq
    (show 2 * g + n + 3 ≤ P₀.card from (hP₀ x₀).trans
      ((Set.ncard_le_ncard inter_subset_left P₀.finite_toSet).trans
        (Set.ncard_coe_finset P₀).le))
  have hPA : Disjoint P A := Finset.disjoint_of_subset_left hPP₀ hP₀A
  have hser := hasSharpSeries (X := D.carrier)
  obtain ⟨f, hf, -⟩ := exists_isGenericCover_of_hasSharpSeries (toNodalCurve D) hser P A hPA hA
    fun x => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, Set.ncard_coe_finset]
      simp only [toNodalCurve] at *
      rw [hdim]
      omega
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    rw [hf.order_pole p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hle : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≤ ((2 : ℤ) : WithTop ℤ) := fun x => by
    by_cases hx : x ∈ P
    · exact (order_sub_apply_of_neg (hneg x hx)).le.trans ((hneg x hx).le.trans
        (by exact_mod_cast (by norm_num : (0 : ℤ) ≤ 2)))
    · exact hf.order_le x hx
  have hcases : ∀ x ∉ P,
      RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ) ∨
      RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ) := fun x hx => by
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (fun y => f y - f x) x := by
      have ha := analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem
        (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hf.mdifferentiableAt y hy)
      rw [order_sub_eq_analyticOrderAt (mem_chart_source ℂ x) ha,
        ← ha.analyticOrderAt_deriv_add_one]
      generalize analyticOrderAt (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) = r
      cases r with
      | top => simp
      | coe r =>
        rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ENat.map_natCast]
        exact WithTop.coe_le_coe.2 (by omega)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hle x))
    have h2 := hle x
    rw [← hm, WithTop.coe_le_coe] at h1 h2
    rw [← hm, WithTop.coe_inj, WithTop.coe_inj]
    omega
  set S : Set D.carrier :=
    {x | RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ)}
  have hS : S.Finite :=
    (finite_setOf_order_sub_ne_one hf.mdifferentiableAt hneg
      fun x => ne_top_of_le_ne_top WithTop.coe_ne_top (hle x)).subset fun x hx h1 => by
        have h := hx.out.symm.trans h1
        rw [← WithTop.coe_one, WithTop.coe_inj] at h
        omega
  set Q := hS.toFinset
  have hQP : Disjoint Q P := Finset.disjoint_left.2 fun x hx hxP => by
    have h := (hS.mem_toFinset.1 hx).out
    rw [order_sub_apply_of_neg (hneg x hxP), hf.order_pole x hxP, WithTop.coe_inj] at h
    omega
  have hcrit : ∀ x ∈ Q,
      RiemannSurface.order (fun y => f y - f x) x = ((2 : ℤ) : WithTop ℤ) :=
    fun x hx => hS.mem_toFinset.1 hx
  have hreg : ∀ x ∉ P, x ∉ Q →
      RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ) :=
    fun x hx hxQ => (hcases x hx).resolve_right fun h => hxQ (hS.mem_toFinset.2 h)
  refine ⟨P, Q, f, hf, hPcard, fun i => ?_, hQP, hcrit, hreg, ?_⟩
  · obtain ⟨h1, h2⟩ := hf.special (D.mark i) (Or.inr ⟨i, rfl⟩)
    refine ⟨h1, fun h => ?_⟩
    have h3 := h2.symm.trans (hcrit _ h)
    rw [WithTop.coe_inj] at h3
    omega
  · have h := card_critical_of_stableNodalCurve D hf.mdifferentiableAt hf.order_pole
      hQP hcrit hreg
    rwa [hD, Nat.cast_zero, sub_zero] at h

end StableMappingClass.Moduli
