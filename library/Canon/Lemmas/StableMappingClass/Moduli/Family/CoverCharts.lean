/-
Coordinates adapted to a function on a family of curves at regular points, simple critical points
and simple poles.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Liftable
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreSlice
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibredChart
import Canon.Lemmas.StableMappingClass.Moduli.Family.NormalForm

/-!
# Coordinates adapted to a function on a family

Where a function on a family of curves is unramified on the fibre it is a coordinate; where it has
a simple pole its inverse is one; where it has a simple critical point the critical points of the
nearby fibres form a holomorphic section `s` and the function is `F (s b) + z²`.

## Main definitions

* `StableMappingClass.Moduli.IsFibreMap`
* `StableMappingClass.Moduli.IsFibredChart`

## Main results

* `StableMappingClass.Moduli.exists_localSection`
* `StableMappingClass.Moduli.exists_regularChart`, `StableMappingClass.Moduli.exists_poleChart`
* `StableMappingClass.Moduli.exists_criticalChart`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The order of `u - u z` is one more than that of the derivative. -/
theorem meromorphicOrderAt_sub_eq {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) (k : ℕ) :
    meromorphicOrderAt (fun w => u w - u z) z = (((k + 1 : ℕ) : ℤ) : WithTop ℤ) ↔
      analyticOrderAt (deriv u) z = k := by
  have hb : AnalyticAt ℂ (fun w => u w - u z) z := hu.sub analyticAt_const
  rw [hb.meromorphicOrderAt_eq, ← hu.analyticOrderAt_deriv_add_one]
  generalize analyticOrderAt (deriv u) z = m
  cases m with
  | top =>
    rw [top_add, ENat.map_top]
    exact iff_of_false WithTop.top_ne_coe (ENat.top_ne_natCast k)
  | coe m =>
    rw [show ((m : ℕ∞) + 1 : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) by push_cast; rfl, ENat.map_natCast]
    exact (WithTop.coe_inj.trans (Nat.cast_inj (R := ℤ))).trans
      ((add_left_inj 1).trans (Nat.cast_inj (R := ℕ∞)).symm)

/-- Order one means the derivative does not vanish. -/
theorem meromorphicOrderAt_sub_eq_one_iff {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) :
    meromorphicOrderAt (fun w => u w - u z) z = ((1 : ℤ) : WithTop ℤ) ↔ deriv u z ≠ 0 :=
  (meromorphicOrderAt_sub_eq hu 0).trans
    ((iff_of_eq (by rw [Nat.cast_zero])).trans hu.deriv.analyticOrderAt_eq_zero)

/-- Order two means a simple zero of the derivative. -/
theorem deriv_of_meromorphicOrderAt_sub_eq_two {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z)
    (h : meromorphicOrderAt (fun w => u w - u z) z = ((2 : ℤ) : WithTop ℤ)) :
    deriv u z = 0 ∧ deriv (deriv u) z ≠ 0 := by
  have h1 : analyticOrderAt (deriv u) z = (1 : ℕ) := (meromorphicOrderAt_sub_eq hu 1).1 h
  have h0 : deriv u z = 0 := by
    by_contra hne
    rw [hu.deriv.analyticOrderAt_eq_zero.2 hne] at h1
    simp at h1
  refine ⟨h0, (meromorphicOrderAt_sub_eq_one_iff hu.deriv).1 ?_⟩
  have hb : AnalyticAt ℂ (fun w => deriv u w - deriv u z) z := hu.deriv.sub analyticAt_const
  rw [hb.meromorphicOrderAt_eq]
  simp [h0, h1]

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type} [TopologicalSpace E] [T2Space E] [ChartedSpace V E]
  {π : E → P} {b₀ : P}

/-- The surface is mapped biholomorphically onto the fibre over `b`. -/
structure IsFibreMap (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace V E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (π : E → P) (b : P) (i : X → E) :
    Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) i
  injective : Injective i
  immersive : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) i x)
  range_eq : range i = π ⁻¹' {b}

/-- A chart whose second entry is the projection, holomorphic both ways. -/
structure IsFibredChart (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace V E]
    (π : E → P) (b₀ : P) (Φ : OpenPartialHomeomorph E (ℂ × P)) : Prop where
  snd : ∀ y ∈ Φ.source, (Φ y).2 = π y - b₀
  mdifferentiableOn : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Φ Φ.source
  mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Φ.symm Φ.target

omit [T2Space E] [FiniteDimensional ℂ V] in
/-- A new first coordinate. -/
theorem IsFibredChart.exists_changed {Ψ : OpenPartialHomeomorph E (ℂ × P)}
    (hΨ : IsFibredChart V π b₀ Ψ) {T : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O)
    (hT : DifferentiableOn ℂ T O) {y₀ : E} (hy₀ : y₀ ∈ Ψ.source) (hO₀ : Ψ y₀ ∈ O)
    (hd : deriv (fun z => T (z, (Ψ y₀).2)) (Ψ y₀).1 ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph E (ℂ × P), IsFibredChart V π b₀ Φ ∧ y₀ ∈ Φ.source ∧
      ∀ y ∈ Φ.source, y ∈ Ψ.source ∧ Ψ y ∈ O ∧ Φ y = (T (Ψ y), (Ψ y).2) := by
  obtain ⟨e, hpe, heO, he, he'⟩ := exists_sliceHomeomorph hO hT hO₀ hd
  have hmem : ∀ y ∈ (Ψ.trans e).source, y ∈ Ψ.source ∧ Ψ y ∈ e.source := fun y hy => by
    rwa [OpenPartialHomeomorph.trans_source] at hy
  refine ⟨Ψ.trans e, ⟨fun y hy => ?_, ?_, ?_⟩, ?_, fun y hy => ⟨(hmem y hy).1,
    heO (hmem y hy).2, he _⟩⟩
  · change (e (Ψ y)).2 = _
    rw [he]
    exact hΨ.snd y (hmem y hy).1
  · have hed : DifferentiableOn ℂ e e.source := by
      rw [show (e : ℂ × P → ℂ × P) = fun q => (T q, q.2) from funext he]
      exact (hT.mono heO).prodMk differentiableOn_snd
    exact (mdifferentiableOn_iff_differentiableOn.2 hed).comp
      (hΨ.mdifferentiableOn.mono fun y hy => (hmem y hy).1) fun y hy => (hmem y hy).2
  · exact hΨ.mdifferentiableOn_symm.comp
      ((mdifferentiableOn_iff_differentiableOn.2 he').mono fun q hq => hq.1) fun q hq => hq.2
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hy₀, hpe⟩

variable [IsManifold 𝓘(ℂ, V) ω E] {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [CompactSpace X] [Nonempty X] {i : X → E}

omit [IsManifold 𝓘(ℂ, V) ω E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ P] in
/-- In a fibred chart the function on a fibre is the slice of the function in the chart. -/
theorem IsFibredChart.order_eq {Ψ : OpenPartialHomeomorph E (ℂ × P)}
    (hΨ : IsFibredChart V π b₀ Ψ) {b : P} (hi : IsFibreMap V π b i) (F : E → ℂ) (c : ℂ) {x : X}
    (hx : i x ∈ Ψ.source) :
    RiemannSurface.order (fun y => F (i y) - c) x =
      meromorphicOrderAt (fun w => F (Ψ.symm (w, b - b₀)) - c) (Ψ (i x)).1 := by
  obtain ⟨ψ, hψ, hψs, hψc, hψt, hψi⟩ := exists_sliceChart hΨ.mdifferentiableOn
    hΨ.mdifferentiableOn_symm hΨ.snd hi.mdifferentiable hi.injective hi.immersive hi.range_eq
  have hxψ : x ∈ ψ.source := hψs.symm ▸ hx
  rw [order_eq_meromorphicOrderAt_of_mem_atlas _ hψ hxψ, hψc]
  refine meromorphicOrderAt_congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ψ.open_target.mem_nhds
    (hψc x ▸ ψ.map_source hxψ))] with w hw
  change F (i (ψ.symm w)) - c = _
  rw [hψi w hw]

omit [IsManifold 𝓘(ℂ, V) ω E] [T2Space E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ P] in
/-- A function holomorphic on an open set, in a fibred chart. -/
theorem IsFibredChart.differentiableOn_read {Ψ : OpenPartialHomeomorph E (ℂ × P)}
    (hΨ : IsFibredChart V π b₀ Ψ) {F : E → ℂ} {W : Set E}
    (hF : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) F W) :
    DifferentiableOn ℂ (F ∘ Ψ.symm) (Ψ.target ∩ Ψ.symm ⁻¹' W) :=
  mdifferentiableOn_iff_differentiableOn.1
    (hF.comp (hΨ.mdifferentiableOn_symm.mono inter_subset_left) fun _ hq => hq.2)

omit [T2Space E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ P] [IsManifold 𝓘(ℂ, V) ω E] in
/-- The slices of a read function are analytic. -/
theorem analyticAt_slice {f : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O)
    (hf : DifferentiableOn ℂ f O) {p : ℂ × P} (hp : p ∈ O) :
    AnalyticAt ℂ (fun w => f (w, p.2)) p.1 := by
  have h : DifferentiableOn ℂ (fun w => f (w, p.2)) ((fun w : ℂ => (w, p.2)) ⁻¹' O) :=
    hf.comp (differentiableOn_id.prodMk (differentiableOn_const _)) fun _ hw => hw
  exact h.analyticAt ((hO.preimage (by fun_prop)).mem_nhds hp)

omit [T2Space E] in
/-- A holomorphic section through a point. -/
theorem exists_localSection (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) {y₀ : E}
    (hsurj : Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π y₀)) :
    ∃ δ > (0 : ℝ), ∃ s : P → E, MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) s (ball (π y₀) δ) ∧
      (∀ b ∈ ball (π y₀) δ, π (s b) = b) ∧ s (π y₀) = y₀ := by
  obtain ⟨Ψ, hy, -, hy0, hsnd, -, hsymm, δ, hδ, htgt⟩ := exists_discChart isOpen_univ
    hπ.mdifferentiableOn (mem_univ y₀) hsurj hdim
  have hmem : ∀ b ∈ ball (π y₀) δ, ((0 : ℂ), b - π y₀) ∈ Ψ.target := fun b hb =>
    htgt ⟨mem_ball_self one_pos, by simpa [dist_eq_norm] using hb⟩
  refine ⟨δ, hδ, fun b => Ψ.symm (0, b - π y₀), ?_, fun b hb => ?_, ?_⟩
  · exact hsymm.comp (mdifferentiableOn_iff_differentiableOn.2 (by fun_prop)) hmem
  · have h := hsnd _ (Ψ.map_target (hmem b hb))
    rw [Ψ.right_inv (hmem b hb)] at h
    exact (sub_left_inj.1 h).symm
  · change Ψ.symm (0, π y₀ - π y₀) = y₀
    rw [sub_self, ← hy0, Ψ.left_inv hy]

/-- **Where a function is unramified on the fibre it is a coordinate.** -/
theorem exists_regularChart (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) (hi : IsFibreMap V π b₀ i) {F : E → ℂ}
    {W : Set E} (hW : IsOpen W) (hF : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) F W) {x : X} (hxW : i x ∈ W)
    (hsurj : Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π (i x)))
    (hord : RiemannSurface.order (fun y => F (i y) - F (i x)) x = ((1 : ℤ) : WithTop ℤ)) :
    ∃ Φ : OpenPartialHomeomorph E (ℂ × P), IsFibredChart V π b₀ Φ ∧ i x ∈ Φ.source ∧
      Φ.source ⊆ W ∧ (∀ y ∈ Φ.source, (Φ y).1 = F y) ∧
      InjOn (fun y => (F y, π y)) Φ.source := by
  have hπx : π (i x) = b₀ := hi.range_eq.subset (mem_range_self x)
  obtain ⟨Ψ, hy, hΨW, hy0, hsnd, hd, hd', -⟩ := exists_discChart hW hπ.mdifferentiableOn hxW hsurj
    hdim
  have hΨ : IsFibredChart V π b₀ Ψ := ⟨fun y h => hπx ▸ hsnd y h, hd, hd'⟩
  have hf := hΨ.differentiableOn_read hF
  set O := Ψ.target ∩ Ψ.symm ⁻¹' W
  have hO : IsOpen O := Ψ.isOpen_inter_preimage_symm hW
  have hO₀ : Ψ (i x) ∈ O := ⟨Ψ.map_source hy, by rw [mem_preimage, Ψ.left_inv hy]; exact hxW⟩
  rw [hΨ.order_eq hi F _ hy, hy0, sub_self] at hord
  have ha := analyticAt_slice hO hf (hy0 ▸ hO₀ : ((0 : ℂ), (0 : P)) ∈ O)
  have hval : F (Ψ.symm (0, 0)) = F (i x) := by rw [← hy0, Ψ.left_inv hy]
  have hd0 : deriv (fun w => (F ∘ Ψ.symm) (w, (0 : P))) 0 ≠ 0 :=
    (meromorphicOrderAt_sub_eq_one_iff ha).1 (by simpa [hval] using hord)
  obtain ⟨Φ, hΦ, hxΦ, hΦe⟩ := hΨ.exists_changed hO hf hy hO₀ (by rw [hy0]; exact hd0)
  have hfst : ∀ y ∈ Φ.source, (Φ y).1 = F y := fun y hy' => by
    rw [(hΦe y hy').2.2]
    change F (Ψ.symm (Ψ y)) = _
    rw [Ψ.left_inv (hΦe y hy').1]
  refine ⟨Φ, hΦ, hxΦ, fun y h => hΨW (hΦe y h).1, hfst, fun y hy' y' hy'' he => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  exact Φ.injOn hy' hy'' (Prod.ext (by rw [hfst y hy', hfst y' hy'']; exact h1)
    (by rw [hΦ.snd y hy', hΦ.snd y' hy'', h2]))

omit [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ, V) ω E] in
/-- **At a simple pole along a section the inverse of the function is a coordinate.** -/
theorem exists_poleChart (hi : IsFibreMap V π b₀ i) {F : E → ℂ}
    {Ψ : OpenPartialHomeomorph E (ℂ × P)} (hΨ : IsFibredChart V π b₀ Ψ) {W : Set E} {N : E → ℂ}
    {s : P → E} (hW : IsOpen W) (hWs : W ⊆ Ψ.source) {x : X} (hxW : i x ∈ W)
    (hzero : ∀ y ∈ W, (Ψ y).1 = 0 ↔ y = s (π y)) (hx0 : (Ψ (i x)).1 = 0)
    (hN : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) N W)
    (hdiv : ∀ y ∈ W, y ≠ s (π y) → F y = N y / (Ψ y).1)
    (hval : ∀ y ∈ W, y = s (π y) → F y = 0)
    (hord : RiemannSurface.order (fun y => F (i y)) x = ((-1 : ℤ) : WithTop ℤ)) :
    ∃ Φ : OpenPartialHomeomorph E (ℂ × P), IsFibredChart V π b₀ Φ ∧ i x ∈ Φ.source ∧
      Φ.source ⊆ W ∧ (∀ y ∈ Φ.source, F y = ((Φ y).1)⁻¹) ∧
      InjOn (fun y => (F y, π y)) Φ.source := by
  have hn := hΨ.differentiableOn_read hN
  set O := Ψ.target ∩ Ψ.symm ⁻¹' W
  have hO : IsOpen O := Ψ.isOpen_inter_preimage_symm hW
  have hpt : Ψ (i x) = ((0 : ℂ), (0 : P)) := Prod.ext hx0 (by
    rw [hΨ.snd _ (hWs hxW), hi.range_eq.subset (mem_range_self x), sub_self])
  have hO₀ : Ψ (i x) ∈ O :=
    ⟨Ψ.map_source (hWs hxW), by rw [mem_preimage, Ψ.left_inv (hWs hxW)]; exact hxW⟩
  have hread : ∀ p ∈ O, F (Ψ.symm p) = (N ∘ Ψ.symm) p / p.1 := fun p hp => by
    by_cases h0 : p.1 = 0
    · rw [h0, div_zero, hval _ hp.2]
      exact (hzero _ hp.2).1 (by rw [Ψ.right_inv hp.1]; exact h0)
    · rw [comp_apply, hdiv _ hp.2, Ψ.right_inv hp.1]
      exact fun he => h0 (by rw [← Ψ.right_inv hp.1]; exact (hzero _ hp.2).2 he)
  have ha := analyticAt_slice hO hn (hpt ▸ hO₀ : ((0 : ℂ), (0 : P)) ∈ O)
  have hne : (N ∘ Ψ.symm) (0, 0) ≠ 0 := fun h0 => by
    have h := hΨ.order_eq hi F 0 (hWs hxW)
    simp only [sub_zero, sub_self, hpt] at h
    rw [hord] at h
    set u : ℂ → ℂ := fun w => (N ∘ Ψ.symm) (w, (0 : P))
    have hev : (fun w : ℂ => F (Ψ.symm (w, (0 : P)))) =ᶠ[𝓝[≠] 0] dslope u 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hO.preimage (f := fun w : ℂ => (w, (0 : P)))
        (by fun_prop)).mem_nhds (show ((0 : ℂ), (0 : P)) ∈ O from hpt ▸ hO₀)), self_mem_nhdsWithin]
        with w hw hw0
      rw [dslope_of_ne _ hw0, hread _ hw, slope_def_field]
      change u w / w = (u w - u 0) / (w - 0)
      rw [show u 0 = 0 from h0, sub_zero, sub_zero]
    have hds : AnalyticAt ℂ (dslope u 0) 0 := by
      obtain ⟨s, hs, hsd⟩ := ha.exists_mem_nhds_analyticOnNhd
      exact ((Complex.differentiableOn_dslope hs).2 hsd.differentiableOn).analyticAt hs
    rw [meromorphicOrderAt_congr hev] at h
    have hnn := hds.meromorphicOrderAt_nonneg
    rw [← h] at hnn
    exact absurd hnn (not_le.2 (by exact_mod_cast (by norm_num : (-1 : ℤ) < 0)))
  set O' := O ∩ (N ∘ Ψ.symm) ⁻¹' {0}ᶜ
  have hO' : IsOpen O' := hn.continuousOn.isOpen_inter_preimage hO isClosed_singleton.isOpen_compl
  have hO₀' : Ψ (i x) ∈ O' := ⟨hO₀, by rw [mem_preimage, hpt]; exact hne⟩
  have hT : DifferentiableOn ℂ (fun p : ℂ × P => p.1 * ((N ∘ Ψ.symm) p)⁻¹) O' :=
    differentiableOn_fst.mul ((hn.mono inter_subset_left).inv fun p hp => hp.2)
  have hd0 : deriv (fun z : ℂ => z * ((N ∘ Ψ.symm) (z, (0 : P)))⁻¹) 0 ≠ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).fun_mul
      (ha.differentiableAt.hasDerivAt.fun_inv hne)).deriv
    simp only [id_eq, one_mul, zero_mul, add_zero] at h
    rw [h]
    exact inv_ne_zero hne
  obtain ⟨Φ, hΦ, hxΦ, hΦe⟩ := hΨ.exists_changed hO' hT (hWs hxW) hO₀' (by rw [hpt]; exact hd0)
  have hF : ∀ y ∈ Φ.source, F y = ((Φ y).1)⁻¹ := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hΦe y hy
    rw [h3, ← Ψ.left_inv h1, hread _ h2.1, Ψ.left_inv h1]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨Φ, hΦ, hxΦ, fun y hy => ?_, hF, fun y hy y' hy' he => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hΦe y hy
    exact Ψ.left_inv h1 ▸ h2.1.2
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    rw [hF y hy, hF y' hy', inv_inj] at h1
    exact Φ.injOn hy hy' (Prod.ext h1 (by rw [hΦ.snd y hy, hΦ.snd y' hy', h2]))

/-- **At a simple critical point the critical points form a section and the function is its value
there plus a square.** -/
theorem exists_criticalChart (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) (hi : IsFibreMap V π b₀ i) {F : E → ℂ}
    {W : Set E} (hW : IsOpen W) (hF : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) F W) {x : X} (hxW : i x ∈ W)
    (hsurj : Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π (i x)))
    (hord : RiemannSurface.order (fun y => F (i y) - F (i x)) x = ((2 : ℤ) : WithTop ℤ)) :
    ∃ (U : Set P) (s : P → E) (Φ : OpenPartialHomeomorph E (ℂ × P)), IsOpen U ∧ b₀ ∈ U ∧
      s b₀ = i x ∧ MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) s U ∧ (∀ b ∈ U, π (s b) = b ∧ s b ∈ W) ∧
      IsFibredChart V π b₀ Φ ∧ i x ∈ Φ.source ∧ Φ.source ⊆ W ∧
      (∀ y ∈ Φ.source, π y ∈ U ∧ F y = F (s (π y)) + (Φ y).1 ^ 2) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
        [Nonempty Y] (j : Y → E) (b : P), IsFibreMap V π b j → ∀ y, j y ∈ Φ.source →
          RiemannSurface.order (fun z => F (j z) - F (j y)) y ≠ ((1 : ℤ) : WithTop ℤ) →
            j y = s b := by
  have hπx : π (i x) = b₀ := hi.range_eq.subset (mem_range_self x)
  obtain ⟨Ψ, hy, hΨW, hy0, hsnd, hd, hd', -⟩ := exists_discChart hW hπ.mdifferentiableOn hxW hsurj
    hdim
  have hΨ : IsFibredChart V π b₀ Ψ := ⟨fun y h => hπx ▸ hsnd y h, hd, hd'⟩
  have hf := hΨ.differentiableOn_read hF
  set O := Ψ.target ∩ Ψ.symm ⁻¹' W
  have hO : IsOpen O := Ψ.isOpen_inter_preimage_symm hW
  have hO₀ : Ψ (i x) ∈ O := ⟨Ψ.map_source hy, by rw [mem_preimage, Ψ.left_inv hy]; exact hxW⟩
  rw [hΨ.order_eq hi F _ hy, hy0, sub_self] at hord
  have ha := analyticAt_slice hO hf (hy0 ▸ hO₀ : ((0 : ℂ), (0 : P)) ∈ O)
  have hval : F (Ψ.symm (0, 0)) = F (i x) := by rw [← hy0, Ψ.left_inv hy]
  obtain ⟨h1, h2⟩ := deriv_of_meromorphicOrderAt_sub_eq_two ha (by simpa [hval] using hord)
  obtain ⟨U, a, O', T, hU, hU0, had, ha0, hO', hO'O, hcrit, hTd, hT0, hnf⟩ :=
    exists_critical_normalForm hO hf (hy0 ▸ hO₀ : ((0 : ℂ), (0 : P)) ∈ O) h1 h2
  have hmem0 : Ψ (i x) ∈ O' := by
    rw [hy0]
    have := (hcrit 0 hU0).1
    rwa [ha0] at this
  obtain ⟨Φ, hΦ, hxΦ, hΦe⟩ := hΨ.exists_changed hO' hTd hy hmem0 (by rw [hy0]; exact hT0)
  set U' : Set P := (fun b => b - b₀) ⁻¹' U
  have hmemU : ∀ b ∈ U', (a (b - b₀), b - b₀) ∈ O := fun b hb => hO'O (hcrit _ hb).1
  have hs : ∀ y ∈ Φ.source, π y ∈ U' ∧
      F y = F (Ψ.symm (a (π y - b₀), π y - b₀)) + (Φ y).1 ^ 2 := fun y hy' => by
    obtain ⟨h1', h2', h3'⟩ := hΦe y hy'
    obtain ⟨hu, heq, -⟩ := hnf _ h2'
    rw [hΨ.snd y h1'] at hu heq
    refine ⟨hu, ?_⟩
    rw [h3']
    simpa [Ψ.left_inv h1'] using heq
  refine ⟨U', fun b => Ψ.symm (a (b - b₀), b - b₀), Φ, hU.preimage (by fun_prop),
    by rw [mem_preimage, sub_self]; exact hU0, ?_, ?_, fun b hb => ⟨?_, (hmemU b hb).2⟩, hΦ, hxΦ,
    fun y hy' => hΨW (hΦe y hy').1, hs, ?_⟩
  · change Ψ.symm (a (b₀ - b₀), b₀ - b₀) = i x
    rw [sub_self, ha0, ← hy0, Ψ.left_inv hy]
  · refine hΨ.mdifferentiableOn_symm.comp (mdifferentiableOn_iff_differentiableOn.2 ?_)
      fun b hb => (hmemU b hb).1
    exact (had.comp (differentiableOn_id.sub_const b₀) fun b hb => hb).prodMk
      (differentiableOn_id.sub_const b₀)
  · have h := hΨ.snd _ (Ψ.map_target (hmemU b hb).1)
    rw [Ψ.right_inv (hmemU b hb).1] at h
    exact (sub_left_inj.1 h).symm
  · intro Y _ _ _ _ _ j b hj y hjy hord'
    obtain ⟨h1', h2', -⟩ := hΦe (j y) hjy
    have hb : π (j y) = b := hj.range_eq.subset (mem_range_self y)
    have hp : Ψ (j y) = ((Ψ (j y)).1, b - b₀) := Prod.ext rfl (by rw [hΨ.snd _ h1', hb])
    obtain ⟨-, -, huniq⟩ := hnf _ h2'
    rw [hΨ.order_eq hj F _ h1'] at hord'
    have ha' := analyticAt_slice hO hf (hp ▸ hO'O h2' : ((Ψ (j y)).1, b - b₀) ∈ O)
    have hval' : F (Ψ.symm ((Ψ (j y)).1, b - b₀)) = F (j y) := by
      rw [← hp, Ψ.left_inv h1']
    have hd0 : deriv (fun w => (F ∘ Ψ.symm) (w, b - b₀)) (Ψ (j y)).1 = 0 := by
      by_contra hne
      exact hord' (by simpa [hval'] using (meromorphicOrderAt_sub_eq_one_iff ha').2 hne)
    have hz := huniq (by rwa [hΨ.snd _ h1', hb])
    rw [hΨ.snd _ h1', hb] at hz
    change j y = Ψ.symm (a (b - b₀), b - b₀)
    rw [← hz, ← hp, Ψ.left_inv h1']

end StableMappingClass.Moduli
