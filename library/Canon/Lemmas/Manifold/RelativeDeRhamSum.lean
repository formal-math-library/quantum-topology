/-
Relative de Rham cohomology of a disjoint union.
-/
import Canon.Lemmas.Manifold.SumForm
import Canon.Manifold.RelativeDeRham

/-!
# Relative de Rham cohomology of a disjoint union

A form on a disjoint union satisfies Dirichlet conditions exactly when its restrictions to the
summands do, so the relative classes of a disjoint union are the pairs of classes of the summands.

## Main results

* `Manifold.mem_relativeForms_sum_iff`
* `Manifold.exists_sum_relativeClass`
-/

open Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G N']
  {j : N → M} {j' : N' → M'} (s : Set (N ⊕ N')) {q : ℕ}

/-- A form on a disjoint union satisfies the Dirichlet conditions exactly when its restrictions
do. -/
theorem mem_relativeForms_sum_iff (hj : ContMDiff J I ∞ j) (hj' : ContMDiff J I ∞ j')
    {θ : (p : M ⊕ M') → TangentSpace I p [⋀^Fin q]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ) :
    θ ∈ relativeForms I (M ⊕ M') J (Sum.map j j') s q ↔
      pullback I I Sum.inl θ ∈ relativeForms I M J j (Sum.inl ⁻¹' s) q ∧
        pullback I I Sum.inr θ ∈ relativeForms I M' J j' (Sum.inr ⁻¹' s) q := by
  have hjs : MDifferentiable J I (Sum.map j j') := (hj.sumMap hj').mdifferentiable (by simp)
  have hl : pullback J J Sum.inl (pullback J I (Sum.map j j') θ) =
      pullback J I j (pullback I I Sum.inl θ) := by
    rw [← pullback_comp hjs (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)),
      ← pullback_comp (ContMDiff.inl.mdifferentiable (n := ∞) (by simp))
        (hj.mdifferentiable (by simp))]
    rfl
  have hr : pullback J J Sum.inr (pullback J I (Sum.map j j') θ) =
      pullback J I j' (pullback I I Sum.inr θ) := by
    rw [← pullback_comp hjs (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)),
      ← pullback_comp (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))
        (hj'.mdifferentiable (by simp))]
    rfl
  have el (y : N) : pullback J I (Sum.map j j') θ (Sum.inl y) = 0 ↔
      pullback J I j (pullback I I Sum.inl θ) y = 0 := by
    rw [← hl]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · ext v
      exact (pullback_inl_apply _ y v).trans (DFunLike.congr_fun h v)
    · ext v
      exact (pullback_inl_apply _ y v).symm.trans (DFunLike.congr_fun h v)
  have er (y : N') : pullback J I (Sum.map j j') θ (Sum.inr y) = 0 ↔
      pullback J I j' (pullback I I Sum.inr θ) y = 0 := by
    rw [← hr]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · ext v
      exact (pullback_inr_apply _ y v).trans (DFunLike.congr_fun h v)
    · ext v
      exact (pullback_inr_apply _ y v).symm.trans (DFunLike.congr_fun h v)
  refine ⟨fun h => ⟨⟨hθ.pullback ContMDiff.inl, fun y hy => (el y).1 (h.2 _ hy)⟩,
    ⟨hθ.pullback ContMDiff.inr, fun y hy => (er y).1 (h.2 _ hy)⟩⟩, fun h => ⟨hθ, ?_⟩⟩
  rintro (y | y) hy
  exacts [(el y).2 (h.1.2 y hy), (er y).2 (h.2.2 y hy)]

/-- **The relative classes of a disjoint union** are the pairs of classes of the summands. -/
theorem exists_sum_relativeClass (hj : ContMDiff J I ∞ j) (hj' : ContMDiff J I ∞ j')
    (hs : IsOpen s) :
    ∃ e : relativeDeRhamCohomology I (M ⊕ M') J (hj.sumMap hj').toContMDiffMap ⟨s, hs⟩ q ≃ₗ[ℝ]
        relativeDeRhamCohomology I M J hj.toContMDiffMap
            ⟨Sum.inl ⁻¹' s, hs.preimage continuous_inl⟩ q ×
          relativeDeRhamCohomology I M' J hj'.toContMDiffMap
            ⟨Sum.inr ⁻¹' s, hs.preimage continuous_inr⟩ q,
      ∀ α, ∃ α₁ α₂, α₁.1.1 = pullback I I Sum.inl α.1.1 ∧ α₂.1.1 = pullback I I Sum.inr α.1.1 ∧
        e (relativeClass I (M ⊕ M') J (hj.sumMap hj').toContMDiffMap ⟨s, hs⟩ q α) =
          (relativeClass I M J hj.toContMDiffMap _ q α₁,
            relativeClass I M' J hj'.toContMDiffMap _ q α₂) := by
  have hc (α : LinearMap.ker (relativeExtDerivLinear I (M ⊕ M') J (Sum.map j j') s q)) :
      extDeriv I α.1.1 = 0 := α.2
  let f₁ : LinearMap.ker (relativeExtDerivLinear I (M ⊕ M') J (Sum.map j j') s q) →ₗ[ℝ]
      LinearMap.ker (relativeExtDerivLinear I M J j (Sum.inl ⁻¹' s) q) :=
    { toFun := fun α => ⟨⟨pullback I I Sum.inl α.1.1,
          ((mem_relativeForms_sum_iff s hj hj' α.1.2.1).1 α.1.2).1⟩, LinearMap.mem_ker.2 <|
        show extDeriv I (pullback I I Sum.inl α.1.1) = 0 by
          rw [extDeriv_pullback α.1.2.1 ContMDiff.inl, hc, pullback_zero]⟩
      map_add' := fun α β => Subtype.ext (Subtype.ext (pullback_add _ _ _))
      map_smul' := fun c α => Subtype.ext (Subtype.ext (pullback_smul _ _ _)) }
  let f₂ : LinearMap.ker (relativeExtDerivLinear I (M ⊕ M') J (Sum.map j j') s q) →ₗ[ℝ]
      LinearMap.ker (relativeExtDerivLinear I M' J j' (Sum.inr ⁻¹' s) q) :=
    { toFun := fun α => ⟨⟨pullback I I Sum.inr α.1.1,
          ((mem_relativeForms_sum_iff s hj hj' α.1.2.1).1 α.1.2).2⟩, LinearMap.mem_ker.2 <|
        show extDeriv I (pullback I I Sum.inr α.1.1) = 0 by
          rw [extDeriv_pullback α.1.2.1 ContMDiff.inr, hc, pullback_zero]⟩
      map_add' := fun α β => Subtype.ext (Subtype.ext (pullback_add _ _ _))
      map_smul' := fun c α => Subtype.ext (Subtype.ext (pullback_smul _ _ _)) }
  let c₁ := relativeClass I M J hj.toContMDiffMap ⟨Sum.inl ⁻¹' s, hs.preimage continuous_inl⟩ q
  let c₂ := relativeClass I M' J hj'.toContMDiffMap ⟨Sum.inr ⁻¹' s, hs.preimage continuous_inr⟩ q
  let L := (c₁ ∘ₗ f₁).prod (c₂ ∘ₗ f₂)
  have hL : Surjective L := by
    rintro ⟨x, y⟩
    obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨θ, hθ, hα, hβ⟩ := exists_sum_form α.1.2.1 β.1.2.1
    have hd : extDeriv I θ = 0 := by
      refine sum_form_ext ?_ ?_
      · rw [← extDeriv_pullback hθ ContMDiff.inl, hα, pullback_zero]
        exact α.2
      · rw [← extDeriv_pullback hθ ContMDiff.inr, hβ, pullback_zero]
        exact β.2
    refine ⟨⟨⟨θ, (mem_relativeForms_sum_iff s hj hj' hθ).2 ⟨hα ▸ α.1.2, hβ ▸ β.1.2⟩⟩,
      LinearMap.mem_ker.2 hd⟩, Prod.ext ?_ ?_⟩
    · exact congrArg c₁ (Subtype.ext (Subtype.ext hα))
    · exact congrArg c₂ (Subtype.ext (Subtype.ext hβ))
  have hk : LinearMap.ker (relativeClass I (M ⊕ M') J (hj.sumMap hj').toContMDiffMap ⟨s, hs⟩ q) =
      LinearMap.ker L := by
    ext α
    have h0 : relativeClass I (M ⊕ M') J (hj.sumMap hj').toContMDiffMap ⟨s, hs⟩ q α = 0 ↔
        α.1.1 ∈ relativeExactForms I (M ⊕ M') J (Sum.map j j') s q :=
      Submodule.Quotient.mk_eq_zero _
    have h1 : c₁ (f₁ α) = 0 ↔
        pullback I I Sum.inl α.1.1 ∈ relativeExactForms I M J j (Sum.inl ⁻¹' s) q :=
      Submodule.Quotient.mk_eq_zero _
    have h2 : c₂ (f₂ α) = 0 ↔
        pullback I I Sum.inr α.1.1 ∈ relativeExactForms I M' J j' (Sum.inr ⁻¹' s) q :=
      Submodule.Quotient.mk_eq_zero _
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h0]
    refine Iff.trans ?_ (Prod.mk_eq_zero.trans (and_congr h1 h2)).symm
    cases q with
    | zero =>
      change α.1.1 = 0 ↔ pullback I I Sum.inl α.1.1 = 0 ∧ pullback I I Sum.inr α.1.1 = 0
      refine ⟨fun h => by simp [h, pullback_zero], fun h => sum_form_ext ?_ ?_⟩
      · rw [h.1, pullback_zero]
      · rw [h.2, pullback_zero]
    | succ q =>
      refine ⟨fun ⟨η, hη⟩ => ?_, fun ⟨⟨η, hη⟩, ⟨ζ, hζ⟩⟩ => ?_⟩
      · have hη' : extDeriv I η.1 = α.1.1 := hη
        have hm := (mem_relativeForms_sum_iff s hj hj' η.2.1).1 η.2
        exact ⟨⟨⟨_, hm.1⟩, (extDeriv_pullback η.2.1 ContMDiff.inl).trans (congrArg _ hη')⟩,
          ⟨⟨_, hm.2⟩, (extDeriv_pullback η.2.1 ContMDiff.inr).trans (congrArg _ hη')⟩⟩
      · have hη' : extDeriv I η.1 = pullback I I Sum.inl α.1.1 := hη
        have hζ' : extDeriv I ζ.1 = pullback I I Sum.inr α.1.1 := hζ
        obtain ⟨θ, hθ, h₁, h₂⟩ := exists_sum_form η.2.1 ζ.2.1
        refine ⟨⟨θ, (mem_relativeForms_sum_iff s hj hj' hθ).2 ⟨h₁ ▸ η.2, h₂ ▸ ζ.2⟩⟩, ?_⟩
        change extDeriv I θ = α.1.1
        refine sum_form_ext ?_ ?_
        · rw [← extDeriv_pullback hθ ContMDiff.inl, h₁, hη']
        · rw [← extDeriv_pullback hθ ContMDiff.inr, h₂, hζ']
  refine ⟨(Submodule.quotEquivOfEq _ _ ((Submodule.ker_mkQ _).symm.trans hk)).trans
    (L.quotKerEquivOfSurjective hL), fun α => ⟨f₁ α, f₂ α, rfl, rfl, rfl⟩⟩

end Manifold
