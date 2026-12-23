/-
Discs, arcs and curves on surfaces.
-/
import Canon.Lemmas.Jordan.ArcFamilyTransport
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.MarkedSurface.DiskTangle.AddRay
import Canon.Lemmas.MarkedSurface.DiskTangle.LogChart
import Canon.Lemmas.MarkedSurface.WindingParity
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.DiscCone

/-!
# Discs, arcs and curves on surfaces

Elementary facts for the examples of boundary patterns.

## Main results

* `Published5.exists_star_biUnion`: on a surface, arcs that leave a point form a star.
* `Published5.not_forall_mem_star`: a star contains no simple closed curve.
* `Published5.subset_disk_of_isPreconnected`, `Published5.not_subset_of_transverse`: on which side
  of the boundary circle of a disc a connected set lies, and a set that crosses the circle.
* `Published5.exists_isDisk_sphere`: on the sphere a curve bounds a disc off any given point.
-/

open Metric Set Topology MarkedSurface

namespace Published5

/-! ### Stars -/

/-- A star in the plane contains no simple closed curve. -/
theorem not_forall_mem_star {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1) {ψ : Circle → ℂ}
    (hψ : Continuous ψ) (hi : Function.Injective ψ) : ¬ ∀ z, ψ z ∈ MarkedSurface.star dirs := by
  intro h
  have hdir : ∀ z, ψ z ≠ 0 → ψ z / ‖ψ z‖ ∈ dirs ∧ ψ z = ‖ψ z‖ * (ψ z / ‖ψ z‖) := by
    intro z hz
    obtain ⟨u, hu, t, ht, hzt⟩ := h z
    have ht0 : (t : ℂ) ≠ 0 := fun h0 => hz (by rw [hzt, h0, zero_mul])
    have hn : ‖ψ z‖ = t := by
      rw [hzt, norm_mul, hdirs u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
    rw [hn, hzt, mul_div_cancel_left₀ u ht0]
    exact ⟨hu, rfl⟩
  -- off at most one point the curve runs in one direction
  have hs : IsPreconnected {z | ψ z ≠ 0} := by
    by_cases h0 : ∃ z, ψ z = 0
    · obtain ⟨z, hz⟩ := h0
      have : {z | ψ z ≠ 0} = {z}ᶜ := by
        ext w
        exact not_congr ⟨fun hw => hi (hw.trans hz.symm), fun hw => hw ▸ hz⟩
      rw [this]
      exact (Circle.isPathConnected_compl_singleton z).isConnected.isPreconnected
    · push Not at h0
      have := Circle.connectedSpace
      rw [eq_univ_of_forall (s := {z | ψ z ≠ 0}) h0]
      exact isPreconnected_univ
  have himg := hs.image (fun z => ψ z / ‖ψ z‖) (hψ.continuousOn.div
    (Complex.continuous_ofReal.comp hψ.norm).continuousOn fun z hz => by simpa using hz)
  have hsub : ((fun z => ψ z / ‖ψ z‖) '' {z | ψ z ≠ 0}).Subsingleton := by
    by_contra hne
    refine himg.infinite_of_nontrivial (not_subsingleton_iff.1 hne) (dirs.finite_toSet.subset ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact (hdir z hz).1
  refine Circle.not_injective_of_continuous_real hψ.norm fun z w hzw => hi ?_
  have hzw' : ‖ψ z‖ = ‖ψ w‖ := hzw
  by_cases hz : ψ z = 0
  · rw [hz, norm_zero] at hzw'
    rw [hz, norm_eq_zero.1 hzw'.symm]
  · have hw : ψ w ≠ 0 := fun hw => hz (by rwa [hw, norm_zero, norm_eq_zero] at hzw')
    have hu : ψ z / ‖ψ z‖ = ψ w / ‖ψ w‖ := hsub ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact (hdir z hz).2.trans
      ((congrArg₂ (fun (r : ℝ) v => (r : ℂ) * v) hzw' hu).trans (hdir w hw).2.symm)

section Surface

variable {S : Type*} [TopologicalSpace S] {P B C T : Set S}

/-- On a surface the inside of an embedded disc is open. -/
theorem isOpen_diff_of_isDisk (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source)
    (hB : IsDisk B C) : IsOpen (B \ C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  rw [range_diff_image_sphere hf.injective]
  exact Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ) (F := ℂ) rfl continuous_id
    Function.injective_id hS hf.continuous hf.injective

variable [T2Space S]

/-- Finitely many arcs that leave a point of a surface and meet in this point only form a star with
one ray for each arc. -/
theorem exists_star_biUnion {ι : Type*} {v : S} {y : ι → S} {ρ : ι → Set S}
    (hv : ∃ e : OpenPartialHomeomorph S ℂ, v ∈ e.source ∧ e v = 0) (t : Finset ι)
    (hρ : ∀ i ∈ t, Jordan.IsArc (ρ i) v (y i)) (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ρ i ∩ ρ j ⊆ {v}) :
    ∃ D : Finset ℂ, D.card = t.card ∧ (∀ u ∈ D, ‖u‖ = 1) ∧
      PlanarAt (⋃ i ∈ t, ρ i) v (MarkedSurface.star D) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨e, he, he0⟩ := hv
    exact ⟨∅, rfl, by simp, e, he, he0, by simp [MarkedSurface.star]⟩
  | insert j t hj ih =>
    obtain ⟨D, hDc, hDn, hD⟩ := ih (fun i hi => hρ i (Finset.mem_insert_of_mem hi))
      fun i hi k hk => hd i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)
    obtain ⟨e, u, hve, he0, -, -, hu, huD, heD, heu⟩ := hD.exists_star_insert hDn
      (hρ j (Finset.mem_insert_self j t)) Filter.univ_mem (by
        rintro x ⟨⟨hxj, hx⟩, -⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact hd j (Finset.mem_insert_self j t) i (Finset.mem_insert_of_mem hi)
          (fun h => hj (h ▸ hi)) ⟨hxj, hxi⟩)
    refine ⟨insert u D,
      by rw [Finset.card_insert_of_notMem huD, hDc, Finset.card_insert_of_notMem hj],
      fun w hw => (Finset.mem_insert.1 hw).elim (fun h => h ▸ hu) (hDn w), e, hve, he0, ?_⟩
    rw [image_inter_source_eq_iff]
    intro x hx
    rw [Finset.set_biUnion_insert, mem_union, heu x hx, heD x hx]
    simp [MarkedSurface.star]

/-- A connected set that misses the boundary circle of a disc lies in the disc or outside it. -/
theorem subset_disk_of_isPreconnected (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hT : IsPreconnected T) (hTC : Disjoint T C) (h : (T ∩ B).Nonempty) : T ⊆ B := by
  obtain ⟨x, hxT, hxB⟩ := h
  refine fun y hy => (hT.subset_left_of_subset_union hBo hB.isClosed_disc.isOpen_compl
    (disjoint_left.2 fun z hz hz' => hz' hz.1) (fun z hz => ?_)
    ⟨x, hxT, hxB, disjoint_left.1 hTC hxT⟩ hy).1
  by_cases hzB : z ∈ B
  exacts [Or.inl ⟨hzB, disjoint_left.1 hTC hz⟩, Or.inr hzB]

/-- A set that crosses the boundary circle of a disc leaves the disc. -/
theorem not_subset_of_transverse (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hPC : Transverse ∅ P C) (h : (P ∩ C).Nonempty) : ¬ P ⊆ B := by
  intro hPB
  obtain ⟨x, hx⟩ := h
  obtain ⟨e, r, hr, hxe, hx0, hball, hP, -, hside⟩ :=
    CrossesAt.exists_chart_left (hPC.1 x hx (notMem_empty x)) hB hBo
  have hz : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hy := e.map_target (hball hz)
  have hr' := e.right_inv (hball hz)
  have h1 := (hside _ hy (hr'.symm ▸ hz)).1 (hPB ((hP _ hy).2 (by rw [hr', Complex.ofReal_im])))
  rw [hr', Complex.ofReal_re] at h1
  linarith

/-- A simple closed curve on a simple closed curve is the whole curve. -/
theorem eq_of_isJordanCurve_subset {J : Set S} (hP : Jordan.IsJordanCurve P)
    (hJ : Jordan.IsJordanCurve J) (h : J ⊆ P) : J = P := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hP
  obtain ⟨δ, hδ, hδi, rfl⟩ := hJ
  have he : IsEmbedding γ := (hγ.isClosedEmbedding hγi).isEmbedding
  choose g hg using fun u => h (mem_range_self u)
  have hgc : Continuous g := he.isInducing.continuous_iff.2 ((funext hg : γ ∘ g = δ) ▸ hδ)
  have hgi : Function.Injective g := fun u v huv => hδi (by rw [← hg u, ← hg v, huv])
  refine h.antisymm ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨v, rfl⟩ := Circle.surjective_of_continuous_of_injective hgc hgi u
  exact ⟨v, (hg v).symm⟩

end Surface

/-! ### The sphere and the ball -/

/-- On the sphere a simple closed curve bounds a disc that misses a given point off the curve. -/
theorem exists_isDisk_sphere {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hC : Jordan.IsJordanCurve C) {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∉ C) :
    ∃ B, IsDisk B C ∧ p ∉ B := by
  obtain ⟨e, rfl⟩ := Jordan.exists_homeomorph_onePoint_sphere p
  obtain ⟨γ, hγ, hγi, rfl⟩ := hC
  have hne : ∀ u, e.symm (γ u) ≠ OnePoint.infty := fun u h =>
    hp ⟨u, by rw [← h, e.apply_symm_apply]⟩
  choose g hg using fun u => OnePoint.ne_infty_iff_exists.1 (hne u)
  have hgc : Continuous g := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
    ((funext hg : (fun z : ℂ => (z : OnePoint ℂ)) ∘ g = e.symm ∘ γ) ▸ e.symm.continuous.comp hγ)
  have hgi : Function.Injective g := fun u v huv => hγi (e.symm.injective (by
    rw [← hg u, ← hg v, huv]))
  have hgγ : ∀ u, e (g u) = γ u := fun u => by rw [hg u, e.apply_symm_apply]
  obtain ⟨f, hf, hfC, -⟩ := Jordan.exists_isEmbedding_closedBall hgc hgi
  refine ⟨range (e ∘ (fun z : ℂ => (z : OnePoint ℂ)) ∘ f), ⟨_, e.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp hf), rfl, ?_⟩, ?_⟩
  · rw [image_comp, image_comp, hfC, ← range_comp, ← range_comp]
    exact congrArg range (funext hgγ)
  · rintro ⟨z, hz⟩
    exact OnePoint.coe_ne_infty _ (e.injective hz)

theorem exists_chart_sphere (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ, x ∈ e.source := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
    Complex.orthonormalBasisOneI.repr.toHomeomorph.symm,
    mem_chart_source (EuclideanSpace ℝ (Fin 2)) x⟩

/-- An open hemisphere is connected. -/
theorem isPreconnected_hemisphere (s : ℝ) :
    IsPreconnected {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      0 < s * (x : EuclideanSpace ℝ (Fin 3)) 2} := by
  have hc : IsPreconnected {z : EuclideanSpace ℝ (Fin 3) | 0 < s * z 2} :=
    (convex_halfSpace_gt (s • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isLinear 0).isPreconnected
  have hne : ∀ z : EuclideanSpace ℝ (Fin 3), 0 < s * z 2 → z ≠ 0 := by
    rintro _ hz rfl
    simp at hz
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert hc.image (fun z => ‖z‖⁻¹ • z) ((continuousOn_id.norm.inv₀ fun z hz =>
    norm_ne_zero_iff.2 (hne z hz)).smul continuousOn_id) using 1
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨‖z‖⁻¹ • z, by simp [norm_smul, hne z hz]⟩, ?_, rfl⟩
    have : 0 < ‖z‖⁻¹ * (s * z 2) := mul_pos (inv_pos.2 (norm_pos_iff.2 (hne z hz))) hz
    simpa [mul_left_comm] using this

/-- The parallels of the sphere are simple closed curves. -/
theorem isSimpleClosedCurve_parallel {r s : ℝ} (hr : 0 < r) (hs : r ^ 2 + s ^ 2 = 1) :
    Surface.IsSimpleClosedCurve {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (x : EuclideanSpace ℝ (Fin 3)) 2 = s} := by
  have hn : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      !₂[r * x, r * y, s] ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x y h => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      Manifold3.UnitBall.norm_sq_vec]
    linear_combination r ^ 2 * h + hs
  have hu : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  let γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u =>
    ⟨!₂[r * (u : ℂ).re, r * (u : ℂ).im, s], hn _ _ (hu u)⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  have hi : Function.Injective γ := fun u v h => by
    have h0 := congrArg (fun x => x.1 0) h
    have h1 := congrArg (fun x => x.1 1) h
    exact Circle.ext (Complex.ext (mul_left_cancel₀ hr.ne' h0) (mul_left_cancel₀ hr.ne' h1))
  refine ⟨γ, (hγ.isClosedEmbedding hi).isEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro hx
    have hx2 : x.1 2 = s := hx
    have hx1 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq x.1
      rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_three] at this
      simpa using this.symm
    have hz : ‖(⟨x.1 0 / r, x.1 1 / r⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Manifold3.UnitBall.norm_sq_complex]
      field_simp
      rw [hx2] at hx1
      linarith
    refine ⟨Circle.ofNormOne _ hz, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · exact mul_div_cancel₀ _ hr.ne'
    · exact mul_div_cancel₀ _ hr.ne'
    · exact hx2.symm

/-- The sphere as the boundary of the ball. -/
def ballBoundary : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun y := ⟨⟨y, sphere_subset_closedBall y.2⟩, TopManifold.boundary_closedBall.ge
    (mem_sphere_zero_iff_norm.1 y.2)⟩
  invFun x := ⟨x.1.1, mem_sphere_zero_iff_norm.2 (TopManifold.boundary_closedBall.le x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isProperDisc_equator : Manifold3.IsProperDisc
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0} := by
  refine (Manifold3.isProperDisc_iff_of_boundary_eq TopManifold.boundary_closedBall).2
    ⟨Manifold3.UnitBall.equatorMap, Manifold3.UnitBall.isEmbedding_equatorMap,
      Manifold3.UnitBall.range_equatorMap, ?_⟩
  ext z
  exact Eq.congr_left (Manifold3.UnitBall.norm_equatorMap z)

end Published5
