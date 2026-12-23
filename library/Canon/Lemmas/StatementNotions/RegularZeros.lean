/-
The number of regular zeros in a family.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card

/-!
# Regular zeros in a family

If a family of maps between spaces of the same dimension has on a compact set only zeros that are
regular and lie in its interior, the number of these zeros does not change.

## Main results

* `StatementNotions.finite_zeros`, `StatementNotions.ncard_zeros_eq`.
-/

open Filter Set
open scoped Topology ContDiff

namespace StatementNotions

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : ℝ × X → E} {C : Set X}

/-- Near a regular zero there is one zero for every near parameter. -/
theorem eventually_existsUnique_zero (hG : ContDiff ℝ 1 G)
    (hd : Module.finrank ℝ X = Module.finrank ℝ E) {s₀ : ℝ} {x₀ : X} (h0 : G (s₀, x₀) = 0)
    (hi : Function.Injective (fderiv ℝ (fun x => G (s₀, x)) x₀)) {U : Set X} (hU : U ∈ 𝓝 x₀) :
    ∃ V ⊆ U, IsOpen V ∧ x₀ ∈ V ∧ ∀ᶠ s in 𝓝 s₀, ∃! x, x ∈ V ∧ G (s, x) = 0 := by
  have hs := hG.contDiffAt.hasStrictFDerivAt (x := (s₀, x₀)) (by simp)
  set L := (ContinuousLinearMap.fst ℝ ℝ X).prod (fderiv ℝ G (s₀, x₀)) with hL
  have hΦ : HasStrictFDerivAt (fun p : ℝ × X => (p.1, G p)) L (s₀, x₀) :=
    hasStrictFDerivAt_fst.prodMk hs
  have hpart : fderiv ℝ (fun x => G (s₀, x)) x₀ =
      (fderiv ℝ G (s₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ X) :=
    (hs.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right s₀ x₀)).fderiv
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨σ, ξ⟩ e
    obtain ⟨rfl, e⟩ : σ = 0 ∧ fderiv ℝ G (s₀, x₀) (σ, ξ) = 0 := by simpa [hL] using e
    have : fderiv ℝ (fun x => G (s₀, x)) x₀ ξ = fderiv ℝ (fun x => G (s₀, x)) x₀ 0 := by
      rw [hpart, map_zero]
      exact e
    rw [hi this]
    rfl
  let e := (LinearMap.linearEquivOfInjective (L : ℝ × X →ₗ[ℝ] ℝ × E) hinj
    (by simp [hd])).toContinuousLinearEquiv
  have he : HasStrictFDerivAt (fun p : ℝ × X => (p.1, G p)) (e : ℝ × X →L[ℝ] ℝ × E) (s₀, x₀) := hΦ
  obtain ⟨I, hI, V₀, hV₀, hIV⟩ := mem_nhds_prod_iff.1
    ((he.toOpenPartialHomeomorph _).open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source)
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hV₀ hU)
  refine ⟨V, fun x hx => (hV hx).2, hVo, hxV, ?_⟩
  have himg := he.map_nhds_eq_of_equiv ▸ image_mem_map (m := fun p : ℝ × X => (p.1, G p))
    (prod_mem_nhds hI (hVo.mem_nhds hxV))
  have hc : Tendsto (fun s : ℝ => (s, (0 : E))) (𝓝 s₀) (𝓝 (s₀, G (s₀, x₀))) := by
    rw [h0]
    exact (continuous_id.prodMk continuous_const).tendsto s₀
  filter_upwards [hc himg, hI] with s hs hsI
  obtain ⟨⟨s', x⟩, ⟨hs', hx⟩, e'⟩ := hs
  obtain ⟨rfl, hx0⟩ := Prod.mk.inj e'
  refine ⟨x, ⟨hx, hx0⟩, fun y hy => ?_⟩
  have := (he.toOpenPartialHomeomorph _).injOn (@hIV (s', y) ⟨hsI, (hV hy.1).1⟩)
    (@hIV (s', x) ⟨hsI, (hV hx).1⟩) (Prod.ext rfl (hy.2.trans hx0.symm))
  exact (Prod.mk.inj this).2

/-- Regular zeros on a compact set are finite in number. -/
theorem finite_zeros (hG : ContDiff ℝ 1 G) (hd : Module.finrank ℝ X = Module.finrank ℝ E)
    (hC : IsCompact C) {s : ℝ} (h : ∀ x ∈ C, G (s, x) = 0 →
      Function.Injective (fderiv ℝ (fun x => G (s, x)) x)) : {x ∈ C | G (s, x) = 0}.Finite := by
  have hV : ∀ x ∈ {x ∈ C | G (s, x) = 0}, ∃ V ∈ 𝓝 x, ∀ y ∈ {x ∈ C | G (s, x) = 0}, y ∈ V → y = x :=
    fun x hx => by
      obtain ⟨V, -, hVo, hxV, hev⟩ := eventually_existsUnique_zero hG hd hx.2 (h x hx.1 hx.2)
        univ_mem
      exact ⟨V, hVo.mem_nhds hxV, fun y hy hyV =>
        hev.self_of_nhds.unique ⟨hyV, hy.2⟩ ⟨hxV, hx.2⟩⟩
  choose! V hVn hVu using hV
  have hZ : IsCompact {x ∈ C | G (s, x) = 0} :=
    hC.inter_right (isClosed_eq (hG.continuous.comp (by fun_prop)) continuous_const)
  obtain ⟨t, ht, hcover⟩ := hZ.elim_nhds_subcover V hVn
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy)
  rw [hVu x (ht x hxt) y hy hyx]
  exact hxt

/-- **The number of regular zeros is constant in a family.** -/
theorem ncard_zeros_eq (hG : ContDiff ℝ 1 G) (hd : Module.finrank ℝ X = Module.finrank ℝ E)
    (hC : IsCompact C) (h : ∀ s, ∀ x ∈ C, G (s, x) = 0 → C ∈ 𝓝 x ∧
      Function.Injective (fderiv ℝ (fun x => G (s, x)) x)) (s s' : ℝ) :
    {x ∈ C | G (s, x) = 0}.ncard = {x ∈ C | G (s', x) = 0}.ncard := by
  refine ((IsLocallyConstant.iff_eventually_eq fun s => {x ∈ C | G (s, x) = 0}.ncard).2
    fun s₀ => ?_).apply_eq_of_preconnectedSpace s s'
  set Z := {x ∈ C | G (s₀, x) = 0}
  have hc := hG.continuous
  have hfin : Z.Finite := finite_zeros hG hd hC fun x hx h0 => (h s₀ x hx h0).2
  obtain ⟨D, hD, hDd⟩ := hfin.t2_separation
  have hV : ∀ x ∈ Z, ∃ V ⊆ D x ∩ C, IsOpen V ∧ x ∈ V ∧ ∀ᶠ s in 𝓝 s₀, ∃! y, y ∈ V ∧ G (s, y) = 0 :=
    fun x hx => eventually_existsUnique_zero hG hd hx.2 (h s₀ x hx.1 hx.2).2
      (inter_mem ((hD x).2.mem_nhds (hD x).1) (h s₀ x hx.1 hx.2).1)
  choose! V hVD hVo hxV hVu using hV
  -- near `s₀` there are no other zeros
  have hfar : ∀ᶠ s in 𝓝 s₀, ∀ y ∈ C \ ⋃ x ∈ Z, V x, G (s, y) ≠ 0 := by
    have hK : IsCompact (C \ ⋃ x ∈ Z, V x) := hC.diff (isOpen_biUnion hVo)
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have hy0 : G (s₀, y) ≠ 0 := fun e => hy.2 (mem_biUnion (x := y) ⟨hy.1, e⟩ (hxV y ⟨hy.1, e⟩))
    exact (hc.tendsto (s₀, y)).eventually_ne hy0
  filter_upwards [hfar, (eventually_all_finite hfin).2 hVu] with s hs hu
  choose! y hy hyu using hu
  have himg : {x ∈ C | G (s, x) = 0} = y '' Z := by
    refine Subset.antisymm (fun x hx => ?_) (image_subset_iff.2 fun x hx =>
      ⟨(hVD x hx (hy x hx).1).2, (hy x hx).2⟩)
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (not_not.1 fun hn => hs x ⟨hx.1, hn⟩ hx.2)
    exact ⟨z, hz, (hyu z hz x ⟨hxz, hx.2⟩).symm⟩
  rw [himg]
  refine InjOn.ncard_image fun x hx x' hx' e => ?_
  by_contra hne
  exact (hDd hx hx' hne).le_bot ⟨(hVD x hx (hy x hx).1).1, e ▸ (hVD x' hx' (hy x' hx').1).1⟩

end StatementNotions
