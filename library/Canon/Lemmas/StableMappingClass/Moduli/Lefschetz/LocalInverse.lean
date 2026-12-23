/-
Local inverses of a retraction to a fibre on the nearby fibres.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Slices
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Local inverses on the nearby fibres

Let `i` map an open part of a Riemann surface into a fibre of a holomorphic map `π` at points where
`π` is a submersion with fibres of dimension one, and let `ρ` be a smooth map back to the surface
with `ρ ∘ i = id`.  Near a point the pair `(ρ, π)` is a diffeomorphism, so `ρ` has an inverse on
each nearby fibre, whose dilatation is small.

## Main definitions

* `StableMappingClass.Moduli.IsFibreEmbedding`: a surface mapped biholomorphically onto a fibre.

## Main results

* `StableMappingClass.Moduli.exists_local_inverse`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- The surface `Y` is mapped by `j` holomorphically, injectively and immersively onto the fibre
of `π` at `b`. -/
structure IsFibreEmbedding (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] {P E Y : Type*}
    [TopologicalSpace E] [ChartedSpace V E] [TopologicalSpace Y] [ChartedSpace ℂ Y] (π : E → P)
    (b : P) (j : Y → E) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) j
  injective : Injective j
  immersive : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, V) j x)
  range_eq : range j = π ⁻¹' {b}

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E]
  {π : E → P} {b₀ : P} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {i : X → E} {S : Set X} {W : Set E} {ρ : E → X}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ P] [T2Space E] [IsManifold 𝓘(ℂ, V) ω E] in
/-- A fibred chart gives a coordinate on a surface mapped injectively into the fibre. -/
theorem exists_sliceCoordinate {Φ : OpenPartialHomeomorph E (ℂ × P)}
    (hΦ : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Φ Φ.source)
    (hΦs : ∀ y ∈ Φ.source, (Φ y).2 = π y - b₀) (hS : IsOpen S)
    (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, V) i S) (hiS : InjOn i S) (hπi : ∀ x ∈ S, π (i x) = b₀)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hΦx : i x₀ ∈ Φ.source) :
    ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ψ.source = S ∩ i ⁻¹' Φ.source ∧
      (∀ x, ψ x = (Φ (i x)).1) ∧ ∀ z ∈ ψ.target, Φ.symm (z, 0) = i (ψ.symm z) := by
  have hS₁ : IsOpen (S ∩ i ⁻¹' Φ.source) :=
    hi.continuousOn.isOpen_inter_preimage hS Φ.open_source
  have hpair : ∀ x ∈ S ∩ i ⁻¹' Φ.source, Φ (i x) = ((Φ (i x)).1, 0) := fun x hx =>
    Prod.ext rfl (by rw [hΦs _ hx.2, hπi x hx.1, sub_self])
  obtain ⟨ψ, hψ, hψs, -, hψe⟩ := Necks.exists_chart_of_injOn (u := fun x => (Φ (i x)).1) hS₁
    (differentiable_fst.mdifferentiable.comp_mdifferentiableOn
      (hΦ.comp (hi.mono inter_subset_left) fun x hx => hx.2))
    (fun x hx x' hx' h => hiS hx.1 hx'.1 (Φ.injOn hx.2 hx'.2 (by
      rw [hpair x hx, hpair x' hx']
      exact congrArg (·, (0 : P)) h))) ⟨x₀, hx₀, hΦx⟩
  refine ⟨ψ, hψ, hψs, hψe, fun z hz => ?_⟩
  have hx : ψ.symm z ∈ S ∩ i ⁻¹' Φ.source := hψs ▸ ψ.map_target hz
  have h : ((z, 0) : ℂ × P) = Φ (i (ψ.symm z)) := by rw [hpair _ hx, ← hψe, ψ.right_inv hz]
  rw [h, Φ.left_inv hx.2]

/-- **Local inverses** of a retraction on the nearby fibres. -/
theorem exists_local_inverse (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) (hW : IsOpen W)
    (hρ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ ρ W) (hS : IsOpen S)
    (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, V) i S) (hiS : InjOn i S) (hπi : ∀ x ∈ S, π (i x) = b₀)
    (hρi : ∀ x ∈ S, i x ∈ W ∧ ρ (i x) = x) {x₀ : X} (hx₀ : x₀ ∈ S)
    (hsurj : Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π (i x₀))) {O' : Set E} (hO' : O' ∈ 𝓝 (i x₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O ⊆ O', IsOpen O ∧ i x₀ ∈ O ∧ O ⊆ W ∧
      (∀ y ∈ O, ∀ y' ∈ O, π y = π y' → ρ y = ρ y' → y = y') ∧
      ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ∃ δ > (0 : ℝ),
        (∀ b ∈ ball b₀ δ, ∀ x ∈ N, ∃ y ∈ O, π y = b ∧ ρ y = x) ∧
        ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
          [Nonempty Y] {b : P} {j : Y → E} {h : X → Y}, b ∈ ball b₀ δ → IsFibreEmbedding V π b j →
          (∀ x ∈ N, j (h x) ∈ O ∧ ρ (j (h x)) = x) →
            ∀ x ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x ∧ HasDilatationLE h {x} ε := by
  have hi₀ : i x₀ ∈ W ∩ interior O' := ⟨(hρi x₀ hx₀).1, mem_interior_iff_mem_nhds.2 hO'⟩
  obtain ⟨Φ, hΦx, hΦW, hΦ0, hΦs, hΦd, hΦd', -⟩ := exists_discChart (hW.inter isOpen_interior)
    (hπ.mdifferentiableOn (s := W ∩ interior O')) hi₀ hsurj hdim
  rw [hπi x₀ hx₀] at hΦs
  -- the coordinate on the surface
  obtain ⟨ψ, hψ, hψs, hψe, hslice⟩ :=
    exists_sliceCoordinate hΦd hΦs hS hi hiS hπi hx₀ hΦx
  have hx₀ψ : x₀ ∈ ψ.source := hψs ▸ ⟨hx₀, hΦx⟩
  have hψ₀ : ψ x₀ = 0 := by rw [hψe, hΦ0]
  -- the retraction in these coordinates
  let T : ℂ × P → ℂ := fun p => ψ (ρ (Φ.symm p))
  set O₁ : Set (ℂ × P) := (Φ.target ∩ (fun p => ρ (Φ.symm p)) ⁻¹' ψ.source) ∩ Prod.fst ⁻¹' ψ.target
  have hρΦ : ContMDiffOn 𝓘(ℝ, ℂ × P) 𝓘(ℝ, ℂ) ∞ (fun p => ρ (Φ.symm p)) Φ.target :=
    hρ.comp (contMDiffOn_real_of_mdifferentiableOn Φ.open_target hΦd')
      fun p hp => (hΦW (Φ.map_target hp)).1
  have hO₁ : IsOpen O₁ := (hρΦ.continuousOn.isOpen_inter_preimage Φ.open_target
    ψ.open_source).inter (ψ.open_target.preimage continuous_fst)
  have hT : ContDiffOn ℝ 1 T O₁ :=
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_real_of_mdifferentiableOn ψ.open_source
      ((contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp))).comp
      (hρΦ.mono fun p hp => hp.1.1) fun p hp => hp.1.2)).of_le (by exact_mod_cast le_top)
  have hT0 : ∀ z, (z, (0 : P)) ∈ O₁ → T (z, 0) = z := fun z hz => by
    have hx : ψ.symm z ∈ S ∩ i ⁻¹' Φ.source := hψs ▸ ψ.map_target hz.2
    change ψ (ρ (Φ.symm (z, 0))) = z
    rw [hslice z hz.2, (hρi _ hx.1).2, ψ.right_inv hz.2]
  have h0t : (0 : ℂ) ∈ ψ.target := hψ₀ ▸ ψ.map_source hx₀ψ
  have h0O : ((0 : ℂ), (0 : P)) ∈ O₁ := by
    have hx : ψ.symm 0 = x₀ := by rw [← hψ₀, ψ.left_inv hx₀ψ]
    refine ⟨⟨hΦ0 ▸ Φ.map_source hΦx, ?_⟩, h0t⟩
    rw [mem_preimage, hslice 0 h0t, hx, (hρi _ hx₀).2]
    exact hx₀ψ
  have := FiniteDimensional.complete ℂ P
  obtain ⟨e, he0, heO, he, heS⟩ := exists_sliceInverse hO₁ hT h0O hT0 hε
  set O : Set E := Φ.source ∩ Φ ⁻¹' e.source
  have hO : IsOpen O := Φ.continuousOn.isOpen_inter_preimage Φ.open_source e.open_source
  -- the retraction and the projection in the coordinates
  have heΦ : ∀ y ∈ O, e (Φ y) = (ψ (ρ y), π y - b₀) ∧ ρ y ∈ ψ.source := fun y hy => by
    have h := (heO hy.2).1.2
    rw [mem_preimage, Φ.left_inv hy.1] at h
    refine ⟨?_, h⟩
    rw [he, ← hΦs y hy.1]
    exact Prod.ext (congrArg (fun y => ψ (ρ y)) (Φ.left_inv hy.1)) rfl
  have h00 : ((0 : ℂ), (0 : P)) ∈ e.target := by
    have h := e.map_source he0
    rwa [he, hT0 0 h0O] at h
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (e.open_target.mem_nhds h00)
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 hB
  set N : Set X := ψ.source ∩ ψ ⁻¹' interior A
  have hN : IsOpen N := ψ.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_interior
  have hmem : ∀ b ∈ ball b₀ δ, ∀ x ∈ N, (ψ x, b - b₀) ∈ e.target := fun b hb x hx =>
    hAB ⟨interior_subset hx.2, hδB (by simpa [dist_eq_norm] using hb)⟩
  refine ⟨O, fun y hy => interior_subset (hΦW hy.1).2, hO,
    ⟨hΦx, by rw [mem_preimage, hΦ0]; exact he0⟩, fun y hy => (hΦW hy.1).1,
    fun y hy y' hy' h1 h2 => ?_, N, hN,
    ⟨hx₀ψ, by rw [mem_preimage, hψ₀]; exact mem_interior_iff_mem_nhds.2 hA⟩, δ, hδ,
    fun b hb x hx => ?_, ?_⟩
  · refine Φ.injOn hy.1 hy'.1 (e.injOn hy.2 hy'.2 ?_)
    rw [(heΦ y hy).1, (heΦ y' hy').1, h1, h2]
  · have hp := e.map_target (hmem b hb x hx)
    set p := e.symm (ψ x, b - b₀)
    have hep : e p = (ψ x, b - b₀) := e.right_inv (hmem b hb x hx)
    have hpt : p ∈ Φ.target := (heO hp).1.1
    have hyO : Φ.symm p ∈ O := ⟨Φ.map_target hpt, by rwa [mem_preimage, Φ.right_inv hpt]⟩
    obtain ⟨h1, h2⟩ := heΦ _ hyO
    rw [Φ.right_inv hpt, hep, Prod.ext_iff] at h1
    exact ⟨Φ.symm p, hyO, (sub_left_inj.1 h1.2).symm, ψ.injOn h2 hx.1 h1.1.symm⟩
  · intro Y _ _ _ _ _ b j h hb hj hh x hx
    obtain ⟨φ, hφ, hφs, hφe, -, -⟩ := exists_sliceChart hΦd hΦd' hΦs hj.mdifferentiable hj.injective
      hj.immersive hj.range_eq
    have hπj : ∀ y, π (j y) = b := fun y => hj.range_eq.subset (mem_range_self y)
    set s : ℂ → ℂ := fun w => (e.symm (w, b - b₀)).1
    have hhx : ∀ x ∈ N, h x ∈ φ.source ∧ φ (h x) = s (ψ x) := fun x hx => by
      obtain ⟨h1, h2⟩ := hh x hx
      refine ⟨hφs ▸ h1.1, ?_⟩
      have h3 := (heΦ _ h1).1
      rw [h2, hπj] at h3
      rw [hφe]
      change _ = (e.symm (ψ x, b - b₀)).1
      rw [← h3, e.left_inv h1.2]
    have heq : (fun x => φ.symm (s (ψ x))) =ᶠ[𝓝 x] h := by
      filter_upwards [hN.mem_nhds hx] with x' hx'
      obtain ⟨h1, h2⟩ := hhx x' hx'
      rw [← h2, φ.left_inv h1]
    obtain ⟨hs, hsd⟩ := heS _ (hmem b hb x hx)
    obtain ⟨hxφ, hxs⟩ := hhx x hx
    have hst : s (ψ x) ∈ φ.target := hxs ▸ φ.map_source hxφ
    have hψm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ ψ.source :=
      (contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)
    have hψm' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ.symm ψ.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)
    have hφm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ φ.source :=
      (contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)
    have hφm' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ.symm φ.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)
    have hψC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ x :=
      ((contMDiffOn_real_of_mdifferentiableOn ψ.open_source hψm).contMDiffAt
        (ψ.open_source.mem_nhds hx.1)).of_le (by exact_mod_cast le_top)
    have hφC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ.symm (s (ψ x)) :=
      ((contMDiffOn_real_of_mdifferentiableOn φ.open_target hφm').contMDiffAt
        (φ.open_target.mem_nhds hst)).of_le (by exact_mod_cast le_top)
    have hsψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (s ∘ ψ) x := hs.contMDiffAt.comp x hψC
    refine ⟨(ContMDiffAt.comp (f := s ∘ ψ) x hφC hsψ).congr_of_eventuallyEq heq.symm, ?_⟩
    have d1 : HasDilatationLE ψ {x} 0 := hasDilatationLE_of_leftInverse le_rfl
      (fun y hy => hy ▸ hψm.mdifferentiableAt (ψ.open_source.mem_nhds hx.1))
      (fun y hy => hy ▸ hψm'.mdifferentiableAt (ψ.open_target.mem_nhds (ψ.map_source hx.1)))
      (fun y hy => hy ▸ eventuallyEq_of_mem (ψ.open_source.mem_nhds hx.1)
        fun y hy => ψ.left_inv hy)
    have d2 : HasDilatationLE s (ψ '' {x}) ε := by
      rw [image_singleton]
      exact hsd
    have d3 : HasDilatationLE φ.symm ((s ∘ ψ) '' {x}) 0 := by
      rw [image_singleton, comp_apply]
      exact hasDilatationLE_of_leftInverse le_rfl
        (fun y hy => hy ▸ hφm'.mdifferentiableAt (φ.open_target.mem_nhds hst))
        (fun y hy => hy ▸ hφm.mdifferentiableAt (φ.open_source.mem_nhds (φ.map_target hst)))
        (fun y hy => hy ▸ eventuallyEq_of_mem (φ.open_target.mem_nhds hst)
          fun y hy => φ.right_inv hy)
    have d12 := d2.comp d1 (fun y hy => hy ▸ hψC.mdifferentiableAt one_ne_zero)
      (fun y hy => hy ▸ hs.contMDiffAt.mdifferentiableAt one_ne_zero) (by simp)
    simp only [zero_add, zero_mul, sub_zero, div_one] at d12
    have d := d3.comp d12 (fun y hy => hy ▸ hsψ.mdifferentiableAt one_ne_zero)
      (fun y hy => hy ▸ hφC.mdifferentiableAt one_ne_zero) (by simp)
    simp only [add_zero, mul_zero, sub_zero, div_one] at d
    intro y hy L hL
    obtain rfl : y = x := hy
    exact d _ rfl L (hL.trans heq.symm.mfderiv_eq)

end StableMappingClass.Moduli
