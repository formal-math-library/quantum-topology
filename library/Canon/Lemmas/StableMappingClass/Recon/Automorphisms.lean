/-
Automorphisms of a compact Riemann surface have few fixed points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Components
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Infinitesimal
import Canon.Lemmas.StableMappingClass.Moduli.Family.MatchedCharts
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# Automorphisms fixing many points

On a compact surface of genus `g` some function has poles at `g + 1` given points only, all
simple.  Choose these points so that an automorphism `σ ≠ id` carries none of them to one of
them; then `f - f ∘ σ` has at most `2g + 2` poles, so at most as many zeros, and it vanishes at
the fixed points of `σ`.  So a smooth curve with more than `2g + 2` marks has no automorphism
except the identity.

## Main results

* `ncard_fixedPoints_le`.
* `automorphisms_eq_bot_of_two_mul_add_two_lt`.
-/

open Function Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A meromorphic function composed with an automorphism is meromorphic. -/
theorem meromorphicOn_comp_biholomorph (e : RiemannSurface.Biholomorph X X) {f : X → ℂ}
    (hf : RiemannSurface.MeromorphicOn f univ) :
    RiemannSurface.MeromorphicOn (fun x => f (e.toEquiv x)) univ := fun x _ => by
  set ψ := chartAt ℂ (e.toEquiv x)
  set φ := chartAt ℂ x
  have hψ : ∀ᶠ y in 𝓝 x, e.toEquiv y ∈ ψ.source :=
    (e.mdifferentiable_toFun x).continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds (mem_chart_source ℂ _))
  have hev : ∀ᶠ y in 𝓝 (φ.symm (φ x)),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => ψ (e.toEquiv y)) y := by
    rw [φ.left_inv (mem_chart_source ℂ x)]
    filter_upwards [hψ] with y hy
    exact (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hy).comp y (e.mdifferentiable_toFun y)
  have hT : AnalyticAt ℂ ((fun y => ψ (e.toEquiv y)) ∘ φ.symm) (φ x) :=
    analyticAt_comp_symm ⟨φ, chart_mem_atlas ℂ x⟩ (mem_chart_target ℂ x) hev
  have h := (show MeromorphicAt (f ∘ ψ.symm) (((fun y => ψ (e.toEquiv y)) ∘ φ.symm) (φ x)) by
    rw [comp_apply, φ.left_inv (mem_chart_source ℂ x)]
    exact hf (e.toEquiv x) trivial).comp_analyticAt hT
  refine h.congr (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
  filter_upwards [(φ.continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds
    (show {y | e.toEquiv y ∈ ψ.source} ∈ 𝓝 (φ.symm (φ x)) by
      rw [φ.left_inv (mem_chart_source ℂ x)]; exact hψ)] with w hw
  exact congrArg f (ψ.left_inv hw)

/-- Any finite number of points can be chosen so that an automorphism other than the identity
carries none of them to one of them. -/
theorem exists_injective_apply_ne [PreconnectedSpace X] (e : RiemannSurface.Biholomorph X X)
    (he : e.toEquiv ≠ Equiv.refl X) (m : ℕ) :
    ∃ p : Fin m → X, Injective p ∧ ∀ i j, e.toEquiv (p i) ≠ p j := by
  obtain ⟨q, hq⟩ : ∃ q, e.toEquiv q ≠ q := not_forall.1 fun h => he (Equiv.ext h)
  obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation hq.symm
  set W := U ∩ e.toEquiv ⁻¹' V
  have hW : W ∈ 𝓝 q := inter_mem (hU.mem_nhds hqU)
    ((e.mdifferentiable_toFun q).continuousAt.preimage_mem_nhds (hV.mem_nhds hqV))
  have hWi : W.Infinite := fun hfin => by
    have hsing : {q} ∈ 𝓝 q := by
      filter_upwards [hW, (hfin.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds
        (show q ∉ W \ {q} from fun h => h.2 rfl)] with y hy hy'
      by_contra hne
      exact hy' ⟨hy, hne⟩
    have hφ := (chartAt ℂ q).image_mem_nhds (mem_chart_source ℂ q) hsing
    rw [image_singleton] at hφ
    exact not_isOpen_singleton (chartAt ℂ q q)
      (isOpen_iff_mem_nhds.2 fun y hy => mem_singleton_iff.1 hy ▸ hφ)
  obtain ⟨p, hp⟩ := hWi.exists_subset_card_eq m |>.imp fun s hs => hs
  let P : Fin m → X := fun i => (p.equivFinOfCardEq hp.2).symm i
  refine ⟨P, Subtype.val_injective.comp (Equiv.injective _), fun i j h => ?_⟩
  have h2 : e.toEquiv (P i) ∈ V := (hp.1 ((p.equivFinOfCardEq hp.2).symm i).2).2
  exact disjoint_left.1 hUV (hp.1 ((p.equivFinOfCardEq hp.2).symm j).2).1 (by rwa [h] at h2)

variable [CompactSpace X] [ConnectedSpace X]

/-- At `g + 1` points some function has simple poles only, not all removable. -/
theorem exists_simplePoles {ι : Type*} [Fintype ι] {p : ι → X} (hp : Injective p)
    (hι : Surface.genus X < Fintype.card ι) :
    ∃ f : X → ℂ, RiemannSurface.MeromorphicOn f univ ∧
      (∀ x ∉ range p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
      (∀ i, ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order f (p i)) ∧
      ∃ i, RiemannSurface.order f (p i) = ((-1 : ℤ) : WithTop ℤ) := by
  classical
  obtain ⟨a, ha, ha0⟩ : ∃ a : ι → ℂ, (∀ θ : RiemannSurface.holomorphicOneForms X,
      ∑ j, a j * formValues p θ j = 0) ∧ a ≠ 0 := by
    set B := RiemannSurface.holomorphicOneForms X
    let Φ : (ι → ℂ) →ₗ[ℂ] Module.Dual ℂ B :=
      { toFun := fun a => ∑ j, a j • (LinearMap.proj j ∘ₗ formValues p)
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [Finset.smul_sum, smul_smul] }
    have : Φ.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Subspace.dual_finrank_eq, finrank_holomorphicOneForms, Module.finrank_pi]; exact hι)
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
    refine ⟨a, fun θ => ?_, ha0⟩
    simpa [Φ] using LinearMap.congr_fun (LinearMap.mem_ker.1 ha) θ
  obtain ⟨f, hf, hfd, hfp⟩ := (exists_principalParts_iff hp
    (p := fun j w => a j / (w - chartAt ℂ (p j) (p j))) fun j => by fun_prop).2 fun θ hθ =>
      (eventually_sum_circleIntegral_eq p hθ a).mono fun r hr =>
        hr.trans (mul_eq_zero_of_right _ (ha ⟨θ, hθ⟩))
  have hord : ∀ i, ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order f (p i) ∧
      (a i ≠ 0 → RiemannSurface.order f (p i) = ((-1 : ℤ) : WithTop ℤ)) := fun i => by
    set c := chartAt ℂ (p i) (p i)
    obtain ⟨k, hk, hev⟩ := hfp i
    have hG : AnalyticAt ℂ (fun w => a i + (w - c) * k w) c :=
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hk)
    have he : f ∘ (chartAt ℂ (p i)).symm =ᶠ[𝓝[≠] c]
        (fun w => w - c) ^ (-1 : ℤ) * fun w => a i + (w - c) * k w := by
      filter_upwards [hev, self_mem_nhdsWithin] with w hw hne
      rw [hw, Pi.mul_apply, Pi.pow_apply, zpow_neg_one, mul_add,
        inv_mul_cancel_left₀ (sub_ne_zero.2 hne), div_eq_inv_mul]
    have h1 : meromorphicOrderAt (fun w => w - c) c = ((1 : ℤ) : WithTop ℤ) := by
      refine (meromorphicOrderAt_eq_int_iff (by fun_prop)).2
        ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => by simp⟩
    have hval : RiemannSurface.order f (p i) =
        ((-1 : ℤ) : WithTop ℤ) + meromorphicOrderAt (fun w => a i + (w - c) * k w) c := by
      show meromorphicOrderAt (f ∘ (chartAt ℂ (p i)).symm) c = _
      rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul (MeromorphicAt.zpow (by fun_prop) _)
        hG.meromorphicAt, meromorphicOrderAt_zpow (by fun_prop), h1]
      norm_cast
    refine ⟨?_, fun hai => ?_⟩
    · rw [hval]
      calc ((-1 : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) + 0 := (add_zero _).symm
        _ ≤ _ := by gcongr; exact hG.meromorphicOrderAt_nonneg
    · rw [hval, hG.meromorphicOrderAt_eq,
        hG.analyticOrderAt_eq_zero.2 (by simpa using hai)]
      simp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
  exact ⟨f, hf, hfd, fun i => (hord i).1, i, (hord i).2 hi⟩

/-- **An automorphism other than the identity fixes at most `2g + 2` points.** -/
theorem ncard_fixedPoints_le (e : RiemannSurface.Biholomorph X X)
    (he : e.toEquiv ≠ Equiv.refl X) :
    {x | e.toEquiv x = x}.Finite ∧ {x | e.toEquiv x = x}.ncard ≤ 2 * Surface.genus X + 2 := by
  classical
  obtain ⟨p, hp, hpe⟩ := exists_injective_apply_ne e he (Surface.genus X + 1)
  obtain ⟨f, hf, hfd, hfo, i₀, hi₀⟩ := exists_simplePoles hp (by simp)
  set u : X → ℂ := fun x => f x + -(f (e.toEquiv x))
  have hg : RiemannSurface.MeromorphicOn (fun x => f (e.toEquiv x)) univ :=
    meromorphicOn_comp_biholomorph e hf
  have hu : RiemannSurface.MeromorphicOn u univ := fun x hx => (hf x hx).add (hg x hx).neg
  have hnn : ∀ x ∉ range p, 0 ≤ RiemannSurface.order f x := fun x hx =>
    (analyticAt_comp_symm ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (mem_chart_target ℂ x) (by
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact eventually_of_mem ((finite_range p).isClosed.isOpen_compl.mem_nhds hx) hfd)
      ).meromorphicOrderAt_nonneg
  have hneg : ∀ x, meromorphicOrderAt (fun w => -(f (e.toEquiv ((chartAt ℂ x).symm w))))
      (chartAt ℂ x x) = RiemannSurface.order f (e.toEquiv x) := fun x =>
    (meromorphicOrderAt_neg (f := fun w => f (e.toEquiv ((chartAt ℂ x).symm w)))).symm.trans
      (order_comp_biholomorph e f x)
  have hge : ∀ x, min (RiemannSurface.order f x) (RiemannSurface.order f (e.toEquiv x)) ≤
      RiemannSurface.order u x := fun x => by
    rw [← hneg]
    exact meromorphicOrderAt_add (hf x trivial) (hg x trivial).neg
  have htop : ∀ x, RiemannSurface.order u x ≠ ⊤ := fun x hx => by
    have hu₀ : RiemannSurface.order u (p i₀) = ((-1 : ℤ) : WithTop ℤ) := by
      refine (meromorphicOrderAt_add_eq_left_of_lt (hg _ trivial).neg ?_).trans hi₀
      change RiemannSurface.order f (p i₀) < _
      rw [hi₀]
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by norm_num : (-1 : ℤ) < 0)) ?_
      exact (hnn _ fun ⟨j, hj⟩ => hpe i₀ j hj.symm).trans (hneg _).ge
    have := (isClopen_setOf_order_eq_top hu).eq_univ ⟨x, hx⟩
    exact WithTop.coe_ne_top (hu₀.symm.trans (this.ge (mem_univ (p i₀))))
  set Q := Finset.univ.image p ∪ Finset.univ.image (e.toEquiv.symm ∘ p) with hQ
  have hQc : Q.card ≤ 2 * Surface.genus X + 2 :=
    (Finset.card_union_le _ _).trans (by
      refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)
  have hlow : ∀ x, (if x ∈ Q then (-1 : ℤ) else 0) ≤
      (RiemannSurface.order u x).untop₀ := fun x => by
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (htop x)
    have h := hge x
    rw [← hk] at h ⊢
    rw [WithTop.untop₀_coe]
    have hb : ∀ y : X, ((-1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order f y := fun y => by
      by_cases hy : y ∈ range p
      · obtain ⟨j, rfl⟩ := hy
        exact hfo j
      · exact le_trans (by exact_mod_cast (show (-1 : ℤ) ≤ 0 by norm_num)) (hnn y hy)
    split_ifs with hxQ
    · exact WithTop.coe_le_coe.1 ((le_min (hb _) (hb _)).trans h)
    · simp only [hQ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists, comp_apply] at hxQ
      have h1 : x ∉ range p := fun ⟨j, hj⟩ => hxQ.1 j hj
      have h2 : e.toEquiv x ∉ range p := fun ⟨j, hj⟩ =>
        hxQ.2 j (by rw [hj, Equiv.symm_apply_apply])
      exact WithTop.coe_le_coe.1 ((le_min (hnn _ h1) (hnn _ h2)).trans h)
  have hfix : ∀ x, e.toEquiv x = x → x ∉ Q ∧ 1 ≤ (RiemannSurface.order u x).untop₀ := fun x hx => by
    have h1 : x ∉ range p := fun ⟨j, hj⟩ => hpe j j (by rw [hj, hx])
    have hxQ : x ∉ Q := by
      simp only [hQ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists, comp_apply]
      refine ⟨fun j hj => h1 ⟨j, hj⟩, fun j hj => h1 ⟨j, ?_⟩⟩
      rw [← hx, ← hj, Equiv.apply_symm_apply]
    refine ⟨hxQ, ?_⟩
    have han : ∀ {y : X} {F : X → ℂ}, (∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z) →
        AnalyticAt ℂ (F ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) := fun {y F} hF =>
      analyticAt_comp_symm ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (mem_chart_target ℂ y)
        (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])
    have hopen := (finite_range p).isClosed.isOpen_compl
    have hu' : AnalyticAt ℂ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
      refine han ?_
      filter_upwards [hopen.mem_nhds h1, (e.mdifferentiable_toFun x).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (show e.toEquiv x ∈ (range p)ᶜ by rw [hx]; exact h1))] with z hz hz'
      exact (hfd z hz).add ((hfd _ hz').comp z (e.mdifferentiable_toFun z)).neg
    have hz : (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0 := by
      simp [u, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), hx]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (htop x)
    rw [← hk, WithTop.untop₀_coe]
    have heq : meromorphicOrderAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = (k : WithTop ℤ) :=
      hk.symm
    rw [hu'.meromorphicOrderAt_eq] at heq
    have hpos := hu'.analyticOrderAt_ne_zero.2 hz
    generalize analyticOrderAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = o at heq hpos
    cases o with
    | top => simp at heq
    | coe a =>
      rw [ENat.map_natCast, WithTop.coe_eq_coe] at heq
      have : a ≠ 0 := fun h => hpos (by simp [h])
      omega
  have hfin := finite_setOf_order_ne_zero hu htop
  set S := hfin.toFinset with hS
  have hfixS : {x | e.toEquiv x = x} ⊆ (S \ Q : Finset X) := fun x hx => by
    obtain ⟨h1, h2⟩ := hfix x hx
    simp only [hS, Finset.coe_sdiff, Set.mem_sdiff, Finite.coe_toFinset, Finset.mem_coe]
    exact ⟨fun h => by simp [h] at h2, h1⟩
  refine ⟨(S \ Q).finite_toSet.subset hfixS, ?_⟩
  set R := (S \ Q).filter fun x => e.toEquiv x = x
  have hR : {x | e.toEquiv x = x} = (R : Set X) := by
    ext x
    simpa [R] using fun hx => Finset.mem_sdiff.1 (hfixS hx)
  rw [hR, ncard_coe_finset]
  have hsum := finsum_order_eq_zero hu htop
  rw [finsum_eq_sum_of_support_subset _ (s := S ∪ Q) fun x hx => by
    simp only [Finset.coe_union, hS, Finite.coe_toFinset, mem_union, mem_ofPred_eq]
    exact Or.inl fun h => hx (by simp [h])] at hsum
  have hle : ∀ x ∈ S ∪ Q, (if x ∈ Q then (-1 : ℤ) else if x ∈ R then 1 else 0) ≤
      (RiemannSurface.order u x).untop₀ := fun x _ => by
    by_cases hxQ : x ∈ Q
    · simpa [hxQ] using hlow x
    · by_cases hxR : x ∈ R
      · simpa [hxQ, hxR] using (hfix x (Finset.mem_filter.1 hxR).2).2
      · simpa [hxQ, hxR] using hlow x
  have hbound := Finset.sum_le_sum hle
  rw [hsum] at hbound
  have hQS : (S ∪ Q).filter (· ∈ Q) = Q := Finset.ext fun x => by simp
  have hRS : ((S ∪ Q).filter (¬ · ∈ Q)).filter (· ∈ R) = R := Finset.ext fun x => by
    simp only [R, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [Finset.sum_ite, hQS, Finset.sum_ite, hRS] at hbound
  simp at hbound
  omega

variable {g n : ℕ}

/-- **A smooth curve with more than `2g + 2` marks has no automorphism but the identity.** -/
theorem automorphisms_eq_bot_of_two_mul_add_two_lt (C : StableNodalCurve g n) (hC : C.nodes = 0)
    (hn : 2 * g + 2 < n) : automorphisms C = ⊥ ∧ C.automorphismCount = 1 := by
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have hbot : automorphisms C = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => by
    obtain ⟨e, he, rfl⟩ := mem_automorphisms.1 hσ
    by_contra hne
    obtain ⟨hfin, hle⟩ := ncard_fixedPoints_le e hne
    have hg : Surface.genus C.carrier = g := by
      obtain ⟨hu, hg⟩ := genus_connectedComponent_eq hC (C.mark ⟨0, by omega⟩)
      rw [hu] at hg
      rwa [genus_eq_of_homeomorph (Homeomorph.Set.univ C.carrier).symm]
    have := ncard_le_ncard (show range C.mark ⊆ {x | e.toEquiv x = x} from
      range_subset_iff.2 fun i => (he.2 i).symm) hfin
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective C.injective_mark, Nat.card_fin] at this
    omega
  refine ⟨hbot, ?_⟩
  rw [automorphismCount_eq_card hC, hbot, Subgroup.card_bot]

end StableMappingClass.Moduli
