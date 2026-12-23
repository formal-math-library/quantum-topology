/-
The critical points of a Lefschetz family are the nodes of its fibres.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology.LefschetzFamily
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Glued
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Critical points of Lefschetz families

At a critical point of a Lefschetz family the fibre is given by `xy = 0` in a chart of the total
space.  So it has two branches there, the two coordinate axes, and the point is a node of the stable
curve that parametrises the fibre.  Near a point where the family is a submersion the fibre is a
disc, so the point is no node.

## Main results

* `StableMappingClass.Moduli.surjective_mfderiv_iff_of_nodeChart`: the critical points in a chart.
* `StableMappingClass.Moduli.exists_axisCharts`: the two branches at a critical point.
* `StableMappingClass.Moduli.surjective_mfderiv_iff_notMem_branchSet`: the critical points on a
  fibre are its nodes.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- The derivative of the standard projection is onto away from the points where both of the two
multiplied coordinates vanish. -/
theorem surjective_fderiv_node_iff (k : Fin d) (u : Fin (d + 1) → ℂ) :
    Surjective (fderiv ℂ (fun (v : Fin (d + 1) → ℂ) (j : Fin d) =>
      if j = k then v k.castSucc * v (Fin.last d) else v j.castSucc) u) ↔
      ¬ (u k.castSucc = 0 ∧ u (Fin.last d) = 0) := by
  have key : ∀ v j, fderiv ℂ (fun (v : Fin (d + 1) → ℂ) (j : Fin d) =>
      if j = k then v k.castSucc * v (Fin.last d) else v j.castSucc) u v j =
      if j = k then u k.castSucc * v (Fin.last d) + u (Fin.last d) * v k.castSucc
        else v j.castSucc := fun v j => by
    rw [fderiv_pi fun j => by split_ifs <;> fun_prop]
    have h : ∀ l : Fin (d + 1), HasFDerivAt (fun v : Fin (d + 1) → ℂ => v l)
      (ContinuousLinearMap.proj l : (Fin (d + 1) → ℂ) →L[ℂ] ℂ) u := fun l => hasFDerivAt_apply l u
    rw [ContinuousLinearMap.pi_apply]
    split_ifs with hj
    · rw [((h k.castSucc).fun_mul (h (Fin.last d))).fderiv]
      simp
    · rw [(h j.castSucc).fderiv]
      simp
  constructor
  · rintro h ⟨h₁, h₂⟩
    obtain ⟨v, hv⟩ := h (Pi.single k 1)
    simpa [h₁, h₂] using (key v k).symm.trans (congrFun hv k)
  · intro h w
    by_cases h₁ : u k.castSucc = 0
    · have h₂ : u (Fin.last d) ≠ 0 := fun h₂ => h ⟨h₁, h₂⟩
      refine ⟨Fin.snoc (fun j => if j = k then w k / u (Fin.last d) else w j) 0, funext fun j => ?_⟩
      rw [key]
      split_ifs with hj
      · subst hj
        simp [Fin.snoc_castSucc, mul_div_cancel₀ _ h₂]
      · simp [hj]
    · refine ⟨Fin.snoc (fun j => if j = k then 0 else w j) (w k / u k.castSucc), funext fun j => ?_⟩
      rw [key]
      split_ifs with hj
      · subst hj
        simp [mul_div_cancel₀ _ h₁]
      · simp [hj]

/-- A holomorphic chart is differentiable with its inverse. -/
theorem mdifferentiable_of_mem_maximalAtlas {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace V M] {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, V) ω M) : e.MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, V) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩

variable {E : Type*} [TopologicalSpace E] [ChartedSpace (Fin (d + 1) → ℂ) E] {π : E → Fin d → ℂ}
  {e : OpenPartialHomeomorph E (Fin (d + 1) → ℂ)}
  {c : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)} {k : Fin d}

/-- In coordinates at a node the critical points of the projection are the points where both of
the two multiplied coordinates vanish. -/
theorem surjective_mfderiv_iff_of_nodeChart [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (Fin d → ℂ))
    (hmaps : MapsTo π e.source c.source)
    (h : ∀ y ∈ e.source, ∀ j, c (π y) j =
      if j = k then e y k.castSucc * e y (Fin.last d) else e y j.castSucc)
    {y : E} (hy : y ∈ e.source)
    (hπ : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π y) :
    Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π y) ↔
      ¬ (e y k.castSucc = 0 ∧ e y (Fin.last d) = 0) := by
  have hem := mdifferentiable_of_mem_maximalAtlas he
  have hcm := mdifferentiable_of_mem_maximalAtlas hc
  set P : (Fin (d + 1) → ℂ) → Fin d → ℂ := fun v j =>
    if j = k then v k.castSucc * v (Fin.last d) else v j.castSucc with hP
  have hPd : Differentiable ℂ P := differentiable_pi.2 fun j => by
    simp only [hP]
    split_ifs <;> fun_prop
  have heq : c ∘ π =ᶠ[𝓝 y] P ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz using funext fun j => h z hz j
  have h₁ := mfderiv_comp y (hcm.mdifferentiableAt (hmaps hy)) hπ
  rw [heq.mfderiv_eq, mfderiv_comp y (hPd.mdifferentiable _) (hem.mdifferentiableAt hy)] at h₁
  rw [← surjective_fderiv_node_iff k (e y), ← mfderiv_eq_fderiv,
    ← Surjective.of_comp_iff' (hcm.mfderiv_bijective (hmaps hy))]
  exact (iff_of_eq (congrArg (fun L => Surjective (DFunLike.coe L)) h₁.symm)).trans
    (Surjective.of_comp_iff _ (hem.mfderiv_surjective hy))

/-- A closed continuous map onto a fibre that contains a coordinate axis at the point `x` is not
constant in this coordinate near all points over `x`. -/
theorem exists_not_eventually_coordinate_eq {ι X Y : Type*} [DecidableEq ι] [TopologicalSpace X]
    [TopologicalSpace Y] {i : X → Y} (hi : IsClosedMap i) {e : OpenPartialHomeomorph Y (ι → ℂ)}
    {x : Y} (hx : x ∈ e.source) {l : ι}
    (haxis : ∀ t, update (e x) l t ∈ e.target → e.symm (update (e x) l t) ∈ range i) :
    ∃ y, i y = x ∧ ¬ ∀ᶠ z in 𝓝 y, e (i z) l = e x l := by
  by_contra! h
  set O := interior {z | e (i z) l = e x l}
  have hxO : x ∉ i '' Oᶜ := by
    rintro ⟨y, hy, hyx⟩
    exact hy (mem_interior_iff_mem_nhds.2 (h y hyx))
  have hupd : Tendsto (update (e x) l) (𝓝 (e x l)) (𝓝 (e x)) := by
    simpa using (show ContinuousAt (fun t => update (e x) l t) (e x l) by fun_prop).tendsto
  have hsymm : Tendsto (e.symm ∘ update (e x) l) (𝓝 (e x l)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.continuousAt_symm (e.map_source hx)).tendsto.comp hupd
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ := ((hsymm.eventually
    ((hi _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hxO) |>.and
      (hupd.eventually (e.open_target.mem_nhds (e.map_source hx)))).filter_mono
        nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := {e x l}ᶜ))).exists
  obtain ⟨z, hz⟩ := haxis t ht₂
  have hzO : z ∈ {z | e (i z) l = e x l} := interior_subset (not_not.1 fun h => ht₁ ⟨z, h, hz⟩)
  have hzt : e (i z) l = e x l := hzO
  rw [hz, e.right_inv ht₂, update_self] at hzt
  exact ht hzt

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {u v : X → ℂ}
  {x : X}

/-- If the product of two holomorphic functions on a Riemann surface vanishes near a point, one of
them vanishes near this point. -/
theorem eventually_eq_zero_or_of_mul (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y)
    (hv : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v y) (h : ∀ᶠ y in 𝓝 x, u y * v y = 0) :
    (∀ᶠ y in 𝓝 x, u y = 0) ∨ ∀ᶠ y in 𝓝 x, v y = 0 := by
  have hx := mem_chart_source ℂ x
  have hm := (analyticOrderAt_mul (analyticAt_chart hx hu) (analyticAt_chart hx hv)).symm.trans
    (analyticOrderAt_eq_top.2 (((chartAt ℂ x).eventually_nhds' _ hx).2 h))
  rw [ENat.add_eq_top, analyticOrderAt_eq_top, analyticOrderAt_eq_top] at hm
  exact hm.imp ((chartAt ℂ x).eventually_nhds' _ hx).1 ((chartAt ℂ x).eventually_nhds' _ hx).1

/-- **The open mapping theorem** at a point of a Riemann surface. -/
theorem eventually_eq_or_nhds_le_map (hu : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y) :
    (∀ᶠ y in 𝓝 x, u y = u x) ∨ 𝓝 (u x) ≤ map u (𝓝 x) := by
  have hx := mem_chart_source ℂ x
  have h := (analyticAt_chart hx hu).eventually_constant_or_nhds_le_map_nhds
  rw [← map_map, (chartAt ℂ x).symm_map_nhds_eq hx, comp_apply, (chartAt ℂ x).left_inv hx] at h
  exact h.imp_left ((chartAt ℂ x).eventually_nhds' _ hx).1

end Surface

variable [T2Space E] {g n : ℕ} {C : StableNodalCurve g n} {i : C.carrier → E} {b : Fin d → ℂ}

/-- Near the points over a critical point of the node chart one of the two multiplied coordinates
vanishes; both happen. -/
theorem exists_branches_of_nodeChart
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω E)
    (hmaps : MapsTo π e.source c.source)
    (h : ∀ y ∈ e.source, ∀ j, c (π y) j =
      if j = k then e y k.castSucc * e y (Fin.last d) else e y j.castSucc)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) i) (hrange : range i = π ⁻¹' {b})
    {x : C.carrier} (hx : i x ∈ e.source) (hk : e (i x) k.castSucc = 0)
    (hd : e (i x) (Fin.last d) = 0) :
    ∃ p q, p ≠ q ∧ i p = i x ∧ i q = i x ∧ (∀ᶠ z in 𝓝 p, e (i z) (Fin.last d) = 0) ∧
      ∀ᶠ z in 𝓝 q, e (i z) k.castSucc = 0 := by
  have := C.compactSpace
  have hem := mdifferentiable_of_mem_maximalAtlas he
  have hπi : ∀ z, π (i z) = b := fun z => hrange.subset (mem_range_self z)
  -- the two coordinate axes lie in the fibre
  have haxis : ∀ l, l = k.castSucc ∨ l = Fin.last d → ∀ t, update (e (i x)) l t ∈ e.target →
      e.symm (update (e (i x)) l t) ∈ range i := by
    intro l hl t ht
    rw [hrange]
    refine c.injOn (hmaps (e.map_target ht)) (by rw [← hπi x]; exact hmaps hx) (funext fun j => ?_)
    rw [h _ (e.map_target ht), e.right_inv ht, ← hπi x, h _ hx, hk, hd]
    rcases hl with rfl | rfl
    · split_ifs with hj
      · rw [update_of_ne (Fin.castSucc_lt_last k).ne', hd, mul_zero, mul_zero]
      · rw [update_of_ne (by simpa using hj)]
    · split_ifs with hj
      · simp [hk]
      · rw [update_of_ne (Fin.castSucc_lt_last j).ne]
  -- near every point one of the coordinates vanishes
  have hor : ∀ y, i y = i x → (∀ᶠ z in 𝓝 y, e (i z) k.castSucc = 0) ∨
      ∀ᶠ z in 𝓝 y, e (i z) (Fin.last d) = 0 := by
    intro y hy
    have hmem : ∀ᶠ z in 𝓝 y, i z ∈ e.source :=
      hi.continuous.continuousAt.eventually (e.open_source.mem_nhds (hy ▸ hx))
    have hdiff : ∀ l, ∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => e (i z) l) z := by
      intro l
      filter_upwards [hmem] with z hz
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) l).mdifferentiableAt
        |>.comp z ((hem.mdifferentiableAt hz).comp z (hi z))
    refine eventually_eq_zero_or_of_mul (hdiff _) (hdiff _) ?_
    filter_upwards [hmem] with z hz
    have h₁ := h _ hz k
    rw [hπi, ← hπi x, h _ hx, if_pos rfl, if_pos rfl, hk, zero_mul] at h₁
    exact h₁.symm
  obtain ⟨p, hp, hp'⟩ := exists_not_eventually_coordinate_eq (hi.continuous.isClosedMap) hx
    (haxis _ (.inl rfl))
  obtain ⟨q, hq, hq'⟩ := exists_not_eventually_coordinate_eq (hi.continuous.isClosedMap) hx
    (haxis _ (.inr rfl))
  rw [hk] at hp'
  rw [hd] at hq'
  have hq₀ := (hor q hq).resolve_right hq'
  exact ⟨p, q, fun hpq => hp' (hpq ▸ hq₀), hp, hq, (hor p hp).resolve_left hp', hq₀⟩

/-- **The two branches at a node.** At a critical point of the node chart the fibre has two
branches, the two coordinate axes, and the coordinates along them are coordinates of the
normalisation. -/
theorem exists_axisCharts
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω E)
    (hmaps : MapsTo π e.source c.source)
    (h : ∀ y ∈ e.source, ∀ j, c (π y) j =
      if j = k then e y k.castSucc * e y (Fin.last d) else e y j.castSucc)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) i)
    (hglue : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y) (hrange : range i = π ⁻¹' {b})
    {x : C.carrier} (hx : i x ∈ e.source) (hk : e (i x) k.castSucc = 0)
    (hd : e (i x) (Fin.last d) = 0) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier,
      ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, ∃ p ∈ φ.source, ∃ q ∈ ψ.source,
        p ≠ q ∧ i p = i x ∧ i q = i x ∧
        (∀ z ∈ φ.source, i z ∈ e.source ∧ e (i z) = update (e (i x)) k.castSucc (φ z)) ∧
        ∀ z ∈ ψ.source, i z ∈ e.source ∧ e (i z) = update (e (i x)) (Fin.last d) (ψ z) := by
  have hem := mdifferentiable_of_mem_maximalAtlas he
  obtain ⟨p, q, hpq, hp, hq, hp', hq'⟩ := exists_branches_of_nodeChart he hmaps h hi hrange hx hk hd
  have hπi : ∀ z, π (i z) = b := fun z => hrange.subset (mem_range_self z)
  have key : ∀ l : Fin (d + 1), ∀ p, i p = i x → (∀ᶠ z in 𝓝 p, ∀ l' ≠ l, e (i z) l' = e (i x) l') →
      ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, p ∈ φ.source ∧
        ∀ z ∈ φ.source, i z ∈ e.source ∧ e (i z) = update (e (i x)) l (φ z) := by
    intro l p hp hl
    have hb : ∀ᶠ z in 𝓝 p, z ∉ C.branchSet \ {p} :=
      ((finite_branchSet C).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨S, hS, hSo, hpS⟩ := _root_.eventually_nhds_iff.1 ((hi.continuous.continuousAt.eventually
      (e.open_source.mem_nhds (hp ▸ hx))).and (hl.and hb))
    have hinj : InjOn (fun z => e (i z) l) S := fun y hy z hz hyz => by
      have hiyz : i y = i z := e.injOn (hS y hy).1 (hS z hz).1 (funext fun l' => by
        by_cases hl' : l' = l
        · exact hl' ▸ hyz
        · rw [(hS y hy).2.1 l' hl', (hS z hz).2.1 l' hl'])
      by_cases hyb : y ∈ C.branchSet
      · by_cases hzb : z ∈ C.branchSet
        · exact (not_not.1 fun h => (hS y hy).2.2 ⟨hyb, h⟩ : y = p).trans
            (not_not.1 fun h => (hS z hz).2.2 ⟨hzb, h⟩ : z = p).symm
        · exact (eq_of_toGlued_eq hzb ((hglue _ _).1 hiyz.symm)).symm
      · exact eq_of_toGlued_eq hyb ((hglue _ _).1 hiyz)
    obtain ⟨φ, hφ, rfl, -, hφe⟩ := Necks.exists_chart_of_injOn hSo (fun z hz =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) l).mdifferentiableAt
        |>.comp z ((hem.mdifferentiableAt (hS z hz).1).comp z (hi z)) |>.mdifferentiableWithinAt)
      hinj ⟨p, hpS⟩
    refine ⟨φ, hφ, hpS, fun z hz => ⟨(hS z hz).1, funext fun l' => ?_⟩⟩
    by_cases hl' : l' = l
    · rw [hl', update_self]
      exact (hφe z).symm
    · rw [update_of_ne hl', (hS z hz).2.1 l' hl']
  have hother : ∀ z, i z ∈ e.source → ∀ j ≠ k, e (i z) j.castSucc = e (i x) j.castSucc :=
    fun z hz j hj => by
      have h₁ := h _ hz j
      rw [hπi, ← hπi x, h _ hx, if_neg hj, if_neg hj] at h₁
      exact h₁.symm
  have hmem : ∀ {p}, i p = i x → ∀ᶠ z in 𝓝 p, i z ∈ e.source := fun hp =>
    hi.continuous.continuousAt.eventually (e.open_source.mem_nhds (hp ▸ hx))
  obtain ⟨φ, hφ, hpφ, hφ'⟩ := key k.castSucc p hp (by
    filter_upwards [hp', hmem hp] with z hz hze l'
    refine Fin.lastCases (fun _ => by rw [hz, hd]) (fun j hj => hother z hze j ?_) l'
    simpa using hj)
  obtain ⟨ψ, hψ, hqψ, hψ'⟩ := key (Fin.last d) q hq (by
    filter_upwards [hq', hmem hq] with z hz hze l'
    refine Fin.lastCases (fun h => absurd rfl h) (fun j _ => ?_) l'
    by_cases hj : j = k
    · rw [hj, hz, hk]
    · exact hother z hze j hj)
  exact ⟨φ, hφ, ψ, hψ, p, hpφ, q, hqψ, hpq, hp, hq, hφ', hψ'⟩

/-- **The critical points on a fibre are its nodes.** -/
theorem surjective_mfderiv_iff_notMem_branchSet [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E]
    (hπ : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π)
    (hnode : ∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x) ∨
      StableNodalCurve.IsNodeProjection π x)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) i)
    (hglue : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y) (hrange : range i = π ⁻¹' {b})
    (x : C.carrier) :
    Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π (i x)) ↔ x ∉ C.branchSet := by
  have hπi : ∀ z, π (i z) = b := fun z => hrange.subset (mem_range_self z)
  have hfin : ∀ y, C.branchSet ∉ 𝓝 y := fun y hy => infinite_of_mem_nhds (chartAt ℂ y y)
    ((chartAt ℂ y).map_nhds_eq (mem_chart_source ℂ y) ▸ image_mem_map hy)
    ((finite_branchSet C).image _)
  constructor
  · intro hs hx
    obtain ⟨z, hz, q, rfl⟩ := mem_branchSet_iff.1 hx
    have hqx : q ≠ x := fun h => not_isDiag_of_mem_nodePairs hz h.symm
    have hiq : i x = i q := (hglue x q).2 (toGlued_eq_of_mem_nodePairs hz)
    obtain ⟨Ψ, hxΨ, -, -, hsnd, hΨ, -, -⟩ := exists_discChart isOpen_univ hπ.mdifferentiableOn
      (mem_univ (i x)) hs (by simp)
    set f : C.carrier → ℂ := fun z => (Ψ (i z)).1
    have heq : ∀ {y z}, i y ∈ Ψ.source → i z ∈ Ψ.source → f y = f z → C.toGlued y = C.toGlued z :=
      fun hy hz h => (hglue _ _).1 (Ψ.injOn hy hz (Prod.ext h (by
        simp only [hsnd _ hy, hsnd _ hz, hπi])))
    have hsrc : ∀ {y}, i y = i x → ∀ᶠ z in 𝓝 y, i z ∈ Ψ.source := fun hy =>
      hi.continuous.continuousAt.eventually (Ψ.open_source.mem_nhds (hy ▸ hxΨ))
    have hf : ∀ z, i z ∈ Ψ.source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := fun z hz =>
      (ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).mdifferentiableAt.comp z
        (((hΨ _ hz).mdifferentiableAt (Ψ.open_source.mem_nhds hz)).comp z (hi z))
    rcases eventually_eq_or_nhds_le_map ((hsrc hiq.symm).mono hf) with hconst | hopen
    · refine hfin q ?_
      filter_upwards [hconst, hsrc hiq.symm] with y hy hyΨ
      by_contra hyb
      have := eq_of_toGlued_eq hyb (heq hyΨ (hiq ▸ hxΨ) hy)
      exact hyb (this ▸ mem_branchSet_iff.2 ⟨_, hz, Sym2.mem_mk_right _ _⟩)
    · obtain ⟨U, V, hU, hV, hqU, hxV, hUV⟩ := t2_separation hqx
      have hfx : f x = f q := by simp only [f, hiq]
      have himage : f '' {y | y ∈ U ∧ i y ∈ Ψ.source} ∈ 𝓝 (f x) :=
        hfx ▸ hopen (image_mem_map (inter_mem (hU.mem_nhds hqU) (hsrc hiq.symm)))
      refine hfin x ?_
      filter_upwards [(hf x hxΨ).continuousAt.eventually himage, hV.mem_nhds hxV, hsrc rfl]
        with y hy hyV hyΨ
      obtain ⟨y', ⟨hy'U, hy'Ψ⟩, hy'⟩ := hy
      by_contra hyb
      exact disjoint_left.1 hUV hy'U (eq_of_toGlued_eq hyb (heq hyΨ hy'Ψ hy'.symm) ▸ hyV)
  · intro hx
    refine (hnode (i x)).elim id ?_
    rintro ⟨e, he, c, hc, k, hxe, hmaps, h⟩
    rw [surjective_mfderiv_iff_of_nodeChart he hc hmaps h hxe (hπ _)]
    rintro ⟨hk, hd⟩
    obtain ⟨p, q, hpq, hp, hq, -⟩ := exists_branches_of_nodeChart he hmaps h hi hrange hxe hk hd
    exact hpq ((eq_of_toGlued_eq hx ((hglue _ _).1 hp.symm)).symm.trans
      (eq_of_toGlued_eq hx ((hglue _ _).1 hq.symm)))

end StableMappingClass.Moduli
