/-
The data of the regularised propagators of all small widths.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularProperties

/-!
# The data of regularised propagators

A collar of a seam with a frame, two cut-offs, a rest with a base form and a differential of the
charge determine the regularised propagators of all small widths.  With the closed form as
differential of the image they are smooth on the blown-up pairs, normalised on small spheres,
vanishing on the parts of the boundary and with the kernel of the squashed families as
differential.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsRegularisation`: the conditions on the data.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsRegularisation.regularPropagator_properties`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S]

/-- **The data of the regularised propagators**: the collar with its frame, the cut-offs `χ` and
`ψ` with the neighbourhood `U` of the boundary, the rest `R` with its base form `Ψ` below the
height `δ'` and the differential `T` of the charge. -/
structure IsRegularisation (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N)
    (es : P.M → EuclideanSpace ℝ (Fin N)) (t : P.M → ℝ) (ν : EuclideanSpace ℝ (Fin N))
    (seam : S → P.M) (V : Set P.M) (B : S × ℝ → P.M) (p : P.M → S) (δ δ' : ℝ)
    (χ ψ : P.M × P.M → ℝ) (η : P.PairForm (n + 1)) (U : Set P.M) (R : P.PairForm (n + 1))
    (Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z
        [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (C T : P.PairForm (n + 2)) : Prop where
  /-- The collar. -/
  collar : IsSeamCollar (k := n + 1) seam V B p t δ
  /-- The frame on the collar. -/
  frame : IsSeamFrame A es t ν V
  /-- The height of the base form. -/
  height_mem : δ' ∈ Ioc 0 δ
  /-- The first cut-off is smooth. -/
  contMDiff_cutOff : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ
  /-- Its support lies in the collar. -/
  cutOff_support : tsupport χ ⊆ V ×ˢ V
  /-- It is one at the diagonal of the seam. -/
  cutOff_one : ∀ s, ∀ᶠ y in 𝓝 (seam s, seam s), χ y = 1
  /-- Seam points in its support are separated. -/
  separated : ∀ s s', s ≠ s' → (seam s, seam s') ∈ tsupport χ →
    A.proj (seam s') (es (seam s) - es (seam s')) ≠ 0 ∧
      A.proj (seam s) (es (seam s') - es (seam s)) ≠ 0
  /-- The neighbourhood of the boundary is open. -/
  isOpen_boundaryNhd : IsOpen U
  /-- It holds the boundary. -/
  boundary_mem : ∀ y, (𝓡∂ (n + 2)).IsBoundaryPoint y → y ∈ U
  /-- It misses the collar. -/
  notMem_collar : ∀ y ∈ U, y ∉ V
  /-- The differential of the charge is smooth. -/
  isSmoothForm_chargeDifferential : IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T
  /-- It is closed. -/
  extDeriv_chargeDifferential :
    Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T = 0
  /-- It does not couple the boundary with the collar. -/
  chargeDifferential_eq_zero : ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0
  /-- The charge is smooth on the blown-up pairs. -/
  isSmoothOnTwoPoints_charge : IsSmoothOnTwoPoints P (chargePart A χ ψ η)
  /-- Its differential off the diagonal. -/
  extDeriv_charge : ∀ x, x.1 ≠ x.2 →
    Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (chargePart A χ ψ η) x = T x
  /-- It is normalised on small spheres. -/
  sphere_charge : ∀ y, (𝓡∂ (n + 2)).IsInteriorPoint y → Tendsto (fun r => chartSign P y *
    Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
      (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r)
        (chargePart A χ ψ η))) (𝓝[>] 0) (𝓝 1)
  /-- It vanishes on the parts of the boundary. -/
  parts_charge : VanishesOnParts P univ (chargePart A χ ψ η)
  /-- The rest is regular along the seam. -/
  isSeamRegular : IsSeamRegular seam t R (restDifferential t C T (imageDifferential A es ν χ))
  /-- It vanishes on the parts of the boundary. -/
  parts_rest : VanishesOnParts P univ R
  /-- Its base form. -/
  isRestBase : IsRestBase B δ' R (restDifferential t C T (imageDifferential A es ν χ)) Ψ

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {seam : S → P.M} {V U : Set P.M}
  {B : S × ℝ → P.M} {p : P.M → S} {δ δ' ε : ℝ} {χ ψ : P.M × P.M → ℝ} {η R : P.PairForm (n + 1)}
  {Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {C T : P.PairForm (n + 2)} {ι : Type*} [Fintype ι] {deg : ι → ℕ}

/-- **The regularised propagator of a small width**: smooth on the blown-up pairs, with the kernel
of the squashed families as differential, normalised on small spheres and vanishing on the parts
of the boundary. -/
theorem IsRegularisation.regularPropagator_properties
    (h : IsRegularisation A es t ν seam V B p δ δ' χ ψ η U R Ψ C T) (hε : ε ∈ Ioo 0 (δ' / 32))
    (hdeg : ∀ r, deg r ≤ n + 2)
    {chi : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
    {chi' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - deg r)]→L[ℝ] ℝ}
    (hCk : C = leafKernel deg hdeg chi chi') :
    IsSmoothOnTwoPoints P
        (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε) ∧
      (∀ x, x.1 ≠ x.2 → Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε) x =
        leafKernel deg hdeg
          (fun r => Manifold.pullback (𝓡∂ (n + 2)) _ (seamSquash V B p t ε) (chi r))
          (fun r => Manifold.pullback (𝓡∂ (n + 2)) _ (seamSquash V B p t ε) (chi' r)) x) ∧
      (∀ y, (𝓡∂ (n + 2)).IsInteriorPoint y → Tendsto (fun r => chartSign P y *
        Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
          (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r)
            (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε)))
        (𝓝[>] 0) (𝓝 1)) ∧
      VanishesOnParts P univ
        (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε) := by
  obtain ⟨-, hGs, hGc, hG0, himage, -⟩ :=
    h.frame.imageDifferential_properties h.contMDiff_cutOff h.cutOff_support
  have hε8 : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, by linarith [hε.1, hε.2, h.height_mem.2]⟩
  have hpath : ∀ z, imagePairPath V B p t ε z ∈ imageDomain A es ν χ :=
    imagePairPath_mem_imageDomain h.frame h.cutOff_support h.collar (fun _ hx _ => hx) h.cutOff_one
      h.separated hε8
  have hGV : ∀ z, z.1.1 ∉ V ∨ z.1.2 ∉ V → imageDifferential A es ν χ z = 0 := fun z hz =>
    hG0 z fun hs =>
      hz.elim (fun h' => h' (h.cutOff_support hs).1) fun h' => h' (h.cutOff_support hs).2
  have hGU : ∀ z, z.1.1 ∈ U ∨ z.1.2 ∈ U → imageDifferential A es ν χ z = 0 := fun z hz =>
    hGV z (hz.imp (h.notMem_collar _) (h.notMem_collar _))
  obtain ⟨himg, himgd⟩ := himage ε hε.1
  exact ⟨(h.collar.regularPropagator_properties h.height_mem h.isSeamRegular h.isRestBase hε himg
      h.isOpen_boundaryNhd h.boundary_mem h.isSmoothForm_chargeDifferential
      h.extDeriv_chargeDifferential h.chargeDifferential_eq_zero hGs hGc hpath hGU
      h.isSmoothOnTwoPoints_charge h.extDeriv_charge himgd hGV).1,
    fun x hx => h.collar.extDeriv_regularPropagator_leafKernel h.height_mem h.isSeamRegular
      h.isRestBase hε himg h.isOpen_boundaryNhd h.boundary_mem h.isSmoothForm_chargeDifferential
      h.extDeriv_chargeDifferential h.chargeDifferential_eq_zero hGs hGc hpath hGU
      h.isSmoothOnTwoPoints_charge h.extDeriv_charge himgd hGV hdeg hCk hx,
    fun y hy => h.collar.tendsto_integral_regularPropagator h.height_mem h.isSeamRegular
      h.isRestBase hε himg h.isOpen_boundaryNhd h.boundary_mem h.isSmoothForm_chargeDifferential
      h.extDeriv_chargeDifferential h.chargeDifferential_eq_zero hGs hGc hpath hGU
      h.isSmoothOnTwoPoints_charge hy (h.sphere_charge y hy),
    h.collar.vanishesOnParts_regularPropagator h.height_mem hε h.isOpen_boundaryNhd h.boundary_mem
      h.chargeDifferential_eq_zero hGU h.frame.isInteriorPoint h.cutOff_support h.parts_rest
      h.parts_charge⟩

end QuantisationTheory.BVBFV.SeamRegularisation

end
