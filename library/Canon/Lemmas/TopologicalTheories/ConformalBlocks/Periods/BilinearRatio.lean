/-
Bases of Lagrangian subgroups with dual loops, and their period matrices.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Lemmas.Manifold.CompactCohomologyFinite
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Period matrices

A Lagrangian subgroup has a basis of classes each living in one component, so with dual loops.
Holomorphic forms have arbitrary periods on such a basis, as many as their dimension, so two
Lagrangian subgroups have a matrix of periods.

## Main results

* `FarTopology.ConformalBlocks.exists_basis_componentClasses`: the bases.
* `FarTopology.ConformalBlocks.finrank_eq_and_exists_periods_eq`: forms with given periods.
* `FarTopology.ConformalBlocks.exists_isPeriodRatio`: matrices of periods exist.
-/

open Set Filter AlgebraicTopology BordismB StableMappingClass.Moduli Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)

include C in
/-- The cup pairing of a complex curve is nondegenerate. -/
theorem eq_zero_of_forall_cupPairing_eq_zero
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) {x : singularCohomologyB ℤ S.carrier ℤ 1}
    (hx : ∀ b, β b x = 0) : x = 0 := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  obtain ⟨Θ, hspan, hinj, hβΘ, -⟩ := exists_holomorphicPeriods C
  refine hinj x ?_
  have h : ∀ u : V, (inner ℂ u (Θ x)).im = 0 := fun u =>
    im_inner_eq_zero_of_apply_eq_zero (c := -4) (by norm_num) (hβΘ β hβ) (A := univ) (B := {x})
      (fun b _ y hy => hy ▸ hx b) u (by rw [image_univ, hspan]; trivial) _
      (Submodule.subset_span (mem_image_of_mem Θ rfl))
  have h1 := h (Complex.I • Θ x)
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_I] at h1
  simpa [← Complex.ofReal_pow] using h1

include C in
/-- **A Lagrangian subgroup has a basis each member of which vanishes off one component.** -/
theorem exists_basis_componentClasses {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) :
    ∃ (n : ℕ) (a : Fin n → singularCohomologyB ℤ S.carrier ℤ 1) (p : Fin n → S.carrier),
      LinearIndependent ℤ a ∧ Submodule.span ℤ (range a) = L ∧
        ∀ i, a i ∈ S.componentClasses (p i) := by
  classical
  let := C.chartedSpace
  have := C.isRiemannSurface
  obtain ⟨β, hβ, hsup, -⟩ := hL
  have := S.finite_connectedComponents
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.carrier
  obtain ⟨Θ, -, hinj, -, -⟩ := exists_holomorphicPeriods C
  have : IsAddTorsionFree (RiemannSurface.holomorphicOneForms S.carrier) :=
    .of_isTorsionFree ℂ _
  have hΘ : Function.Injective Θ.toIntLinearMap := (injective_iff_map_eq_zero Θ).2 hinj
  have : Module.IsTorsionFree ℤ (singularCohomologyB ℤ S.carrier ℤ 1) :=
    hΘ.moduleIsTorsionFree _ fun r x => Θ.toIntLinearMap.map_smul r x
  let P : ConnectedComponents S.carrier → Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1) :=
    fun c => L ⊓ S.componentClasses (Quotient.out c)
  let f : (∀ c, P c) →ₗ[ℤ] singularCohomologyB ℤ S.carrier ℤ 1 :=
    ∑ c, (P c).subtype ∘ₗ LinearMap.proj c
  have hf : ∀ x, f x = ∑ c, (x c : singularCohomologyB ℤ S.carrier ℤ 1) := fun x => by simp [f]
  have horth : ∀ c d, c ≠ d → ∀ a ∈ S.componentClasses (Quotient.out c),
      ∀ b ∈ S.componentClasses (Quotient.out d), β a b = 0 := fun c d hcd a ha b hb =>
    hβ.apply_eq_zero_of_connectedComponent_ne (fun h => hcd <| (Quotient.out_eq c).symm.trans
      ((ConnectedComponents.coe_eq_coe.2 h).trans (Quotient.out_eq d)))
      (LinearMap.mem_ker.1 ha) (LinearMap.mem_ker.1 hb)
  have hfinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => funext fun c => Subtype.ext ?_
    refine eq_zero_of_forall_cupPairing_eq_zero C hβ fun b => ?_
    obtain ⟨y, hy, rfl⟩ := S.exists_sum_eq_of_componentClasses Quotient.out Quotient.out_eq b
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single c
      (fun d _ hd => horth d c hd _ (hy d) _ (x c).2.2) (by simp)]
    have e : ∑ d, β (y c) (x d : singularCohomologyB ℤ S.carrier ℤ 1) = 0 := by
      rw [← map_sum, ← hf, hx, map_zero]
    rwa [Finset.sum_eq_single c (fun d _ hd => horth c d (Ne.symm hd) _ (hy c) _ (x d).2.2)
      (by simp)] at e
  have hfs : ∀ c (x : P c), f (Pi.single c x) = x := fun c x => by
    rw [hf, Fintype.sum_eq_single c fun d hd => by rw [Pi.single_eq_of_ne hd, ZeroMemClass.coe_zero],
      Pi.single_eq_same]
  have key : ∀ {U V : Set S.carrier}, U = V → ∀ {a : singularCohomologyB ℤ S.carrier ℤ 1},
      singularCohomologyB.map ℤ ℤ 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, S.carrier)) a = 0 →
        singularCohomologyB.map ℤ ℤ 1
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Vᶜ, S.carrier)) a = 0 := by
    rintro U _ rfl a h
    exact h
  have hrange : LinearMap.range f = L := by
    refine le_antisymm ?_ ?_
    · rintro - ⟨x, rfl⟩
      rw [hf]
      exact Submodule.sum_mem _ fun c _ => (x c).2.1
    · rw [hsup]
      refine iSup_le fun q a ha => ?_
      have ha' : a ∈ P (ConnectedComponents.mk q) := ⟨ha.1, LinearMap.mem_ker.2 (key
        (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)).symm (LinearMap.mem_ker.1 ha.2))⟩
      exact ⟨Pi.single _ ⟨a, ha'⟩, hfs _ _⟩
  let B := Pi.basis fun c => Module.Free.chooseBasis ℤ (P c)
  let e := Fintype.equivFin (Σ c, Module.Free.ChooseBasisIndex ℤ (P c))
  let a : Fin _ → singularCohomologyB ℤ S.carrier ℤ 1 := fun i => f (B.reindex e i)
  refine ⟨_, a, fun i => Quotient.out (e.symm i).1,
    (B.reindex e).linearIndependent.map' f (LinearMap.ker_eq_bot.2 hfinj), ?_, fun i => ?_⟩
  · rw [show range a = f '' range (B.reindex e) from range_comp f _, ← Submodule.map_span,
      Basis.span_eq, Submodule.map_top, hrange]
  · have hB : ∀ s, f (B s) ∈ S.componentClasses (Quotient.out s.1) := fun s => by
      rw [show B s = Pi.single s.1 (Module.Free.chooseBasis ℤ (P s.1) s.2) from Pi.basis_apply _ _,
        hfs]
      exact (Module.Free.chooseBasis ℤ (P s.1) s.2).2.2
    simpa [a] using hB (e.symm i)

/-- **Periods on a basis of a Lagrangian subgroup**: there are as many as the dimension of the
holomorphic forms, and they are arbitrary. -/
theorem finrank_eq_and_exists_periods_eq
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L) {n : ℕ}
    {a : Fin n → singularCohomologyB ℤ S.carrier ℤ 1} (ha : LinearIndependent ℤ a)
    (hsa : Submodule.span ℤ (range a) = L) :
    letI := C.chartedSpace
    n = finrank ℂ (RiemannSurface.holomorphicOneForms S.carrier) ∧
      ∀ φ : Fin n → ℂ, ∃ η ∈ holomorphicForms S.carrier, ∃ hc : IsClosedField η,
        ∀ i, hc.periodMap (a i) = φ i := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  let V := RiemannSurface.holomorphicOneForms S.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  have hC := C.hasRegularCharts
  obtain ⟨Θ, hspan, -, hβΘ, hper⟩ := exists_holomorphicPeriods C
  have hL' := hL
  obtain ⟨β, hβ, -, -⟩ := hL
  have hW : Submodule.span ℝ (Θ '' (L : Set _)) = Submodule.span ℝ (range fun i => Θ (a i)) :=
    span_image_eq_span_range hsa
  have hmax : ∀ x : V, (∀ w ∈ Submodule.span ℝ (Θ '' (L : Set _)),
      (inner ℂ w x).im = 0) → x ∈ Submodule.span ℝ (Θ '' (L : Set _)) := fun x hx =>
    mem_span_image_of_forall_im_inner_eq_zero (hβΘ β hβ) hspan
      (fun y hy => hL'.mem_of_forall_apply_eq_zero hβ fun b hb =>
        (ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply (S := S) hβ y b).trans
          (neg_eq_zero.2 (hy b hb))) hx
  have hiso := im_inner_eq_zero_of_apply_eq_zero (Θ := Θ) (c := -4) (by norm_num) (hβΘ β hβ)
    (hL'.apply_eq_zero hβ)
  have hli : LinearIndependent ℝ fun i => Θ (a i) := linearIndependent_real_of_nondegenerate
    (hβΘ β hβ) (fun x hx => eq_zero_of_forall_cupPairing_eq_zero C hβ hx) ha
  have hmem : ∀ i, Θ (a i) ∈ Submodule.span ℝ (Θ '' (L : Set _)) := fun i =>
    Submodule.subset_span (mem_image_of_mem Θ (hsa ▸ Submodule.subset_span (mem_range_self i)))
  refine ⟨?_, fun φ => ?_⟩
  · exact ((finrank_eq_card_basis (Basis.mk (linearIndependent_complex_of_isotropic hiso hmem hli)
      (span_complex_eq_top_of_maximal hmax hW).ge)).trans (Fintype.card_fin n)).symm
  · obtain ⟨f₀, hf₀, -⟩ := existsUnique_inner_eq hiso hmax hli hW fun i => Complex.I / 2 * φ i
    have hc := isClosedField_of_mem_holomorphicForms hC C.contMDiffOn_chart
      (covectorOfForm_mem hC f₀.2)
    refine ⟨_, covectorOfForm_mem hC f₀.2, hc, fun i => ?_⟩
    rw [hper (a i) f₀.1 f₀.2 hc,
      show formPairing (fun e z => conj ((Θ (a i)).1 e z)) f₀.1 = inner ℂ (Θ (a i)) f₀ from rfl,
      hf₀ i]
    linear_combination -φ i * Complex.I_mul_I

/-- **Two Lagrangian subgroups have a matrix of periods.** -/
theorem exists_isPeriodRatio {L L' : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) (hL' : S.IsCupLagrangian L') :
    letI := C.chartedSpace
    ∃ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℂ), IsPeriodRatio S L L' R := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  obtain ⟨n, a, p, ha, hsa, hpa⟩ := exists_basis_componentClasses C hL
  obtain ⟨n', b, q, hb, hsb, hqb⟩ := exists_basis_componentClasses C hL'
  obtain ⟨hn, hex⟩ := finrank_eq_and_exists_periods_eq C hL ha hsa
  obtain rfl : n' = n := (finrank_eq_and_exists_periods_eq C hL' hb hsb).1.trans hn.symm
  choose γ hγ using fun i => exists_isDualLoop (p i) (hpa i)
  choose δ hδ using fun i => exists_isDualLoop (q i) (hqb i)
  choose f₀ hf₀ hc hper using fun j => hex fun i => if i = j then 1 else 0
  exact ⟨_, Matrix.of fun i j => pathIntegral (f₀ j) (δ i), a, b, γ, δ, f₀, ha, hsa, hb, hsb,
    fun i => ⟨hγ i, hδ i⟩, hf₀, fun i j =>
      ⟨((hc j).pathIntegral_eq_periodMap (hγ i)).trans (hper j i), rfl⟩⟩

end FarTopology.ConformalBlocks

end
