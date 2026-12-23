/-
The classes of the generators for the fields that follow a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros

/-!
# The classes of the generators for guided fields

A field without zeros has the class of a generator of the diagram if its direction is carried to
that of a guided field, off the lines of the generator. For the guided field is nowhere opposite to
the aligned field, and this one is nowhere opposite to the field of the plug.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isOpen_homologous`
-/

open Filter HeegaardFloer Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

variable (F) in
/-- The zeros are the ends of the lines of a generator. -/
theorem PlugField.mem_closedLine {x : Fin g → S} {σ τ : Equiv.Perm (Fin g)}
    (hxα : ∀ k, x k ∈ range (a (σ k))) (hxβ : ∀ k, x k ∈ range (b (τ k))) (i : Fin g) :
    (∃ k, F.lower i 0 ∈ F.closedLine (x k)) ∧ ∃ k, F.upper i 0 ∈ F.closedLine (x k) := by
  refine ⟨⟨σ.symm i, ?_⟩, τ.symm i, ?_⟩
  · have h := hxα (σ.symm i)
    rw [σ.apply_symm_apply] at h
    refine mem_closure_of_tendsto (F.tendsto_lower i _ h) ?_
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with t ht using
      mem_image_of_mem _ (mk_mem_prod (mem_singleton _) ht)
  · have h := hxβ (τ.symm i)
    rw [τ.apply_symm_apply] at h
    refine mem_closure_of_tendsto (F.tendsto_upper i _ h) ?_
    filter_upwards [Ioo_mem_nhdsLT one_lt_two] with t ht using
      mem_image_of_mem _ (mk_mem_prod (mem_singleton _) ht)

/-- **The class of a generator** from a section for a guided field, off its lines. -/
theorem AlignedField.IsGuided.exists_isOpen_homologous (hB : H.core < B) {H₁ H₂ : Set M}
    (hF : F.HasClasses H₁ H₂) {x : Fin g → S} {σ τ : Equiv.Perm (Fin g)}
    (hxα : ∀ k, x k ∈ range (a (σ k))) (hxβ : ∀ k, x k ∈ range (b (τ k))) {K κ ℓ η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K κ ℓ η q (fun _ => G) ξ V')
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0)
    (hux : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ x)
      (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))) :
    ∃ V : Set M, IsOpen V ∧ (∀ k, F.closedLine (x k) ⊆ V) ∧ F.rims ⊆ V ∧
      ∀ u₁ : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) M)) →
          (∀ x, u₁ x ≠ 0) → ∀ U s₁, Vᶜ ⊆ U → IsSectionOn N.isFrame u₁ G.field U s₁ →
            SmoothEulerStructure.Homologous (𝓡 3) u₁ u := by
  obtain ⟨V, hV, hVx, hVr, h⟩ := hF.exists_isOpen hxα hxβ
  refine ⟨V, hV, hVx, hVr, fun u₁ hu₁ hu₁0 U s₁ hU hs₁ => ?_⟩
  have hz : ∀ y ∉ V, N.field y ≠ 0 ∧ F.field y ≠ 0 := fun y hy => by
    have h1 (i : Fin g) : F.lower i 0 ≠ y ∧ F.upper i 0 ≠ y := by
      obtain ⟨⟨k, hk⟩, k', hk'⟩ := F.mem_closedLine hxα hxβ i
      exact ⟨fun h => hy (hVx k (h ▸ hk)), fun h => hy (hVx k' (h ▸ hk'))⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨i | i, rfl⟩ := AlignedField.exists_handle_eq hB h0
      exacts [(h1 i).1 (N.handle_zero (.inl i)).symm, (h1 i).2 (N.handle_zero (.inr i)).symm]
    · obtain ⟨i, rfl | rfl⟩ := F.eq_of_field_eq_zero y h0
      exacts [(h1 i).1 rfl, (h1 i).2 rfl]
  -- the field of the plug in the frame of the aligned field
  set v : M → Fin 3 → ℝ := fun y k => N.isFrame.coeff k y (∑ k, F.field y k • F.frame k y)
  have hv (y : M) : ∑ k, v y k • N.frame k y = ∑ k, F.field y k • F.frame k y :=
    (N.isFrame.coeff_sum_eq (fun y => ∑ k, F.field y k • F.frame k y) (mem_univ y)).symm
  have hvs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := fun y =>
    contMDiff_frame_coeff N.isFrame (ContMDiff.sum_section fun k _ =>
      (contMDiff_pi_space.1 F.contMDiff k).smul_section
        (contMDiff_totalSpace_of_isLocalFrameOn F.isFrame k)) y
  set U' : Set M := U ∩ ({y | N.field y ≠ 0} ∩ {y | F.field y ≠ 0})
  have hU' : IsOpen U' := hs₁.isOpen.inter
    ((isOpen_ne_fun N.contMDiff.continuous continuous_const).inter
      (isOpen_ne_fun F.contMDiff.continuous continuous_const))
  obtain ⟨s₂, hs₂⟩ := hs₁.exists_of_ne hU' inter_subset_left G.contMDiff.contMDiffOn
    N.contMDiff.contMDiffOn (fun y hy h0 => by
      have h1 := hG.dotProduct_pos 0 hy.2.1
      rw [h0, zero_dotProduct] at h1
      exact h1.false) fun y hy k hk h0 => by
      have h1 := hG.dotProduct_pos 0 hy.2.1
      rw [h0, dotProduct_smul, smul_eq_mul] at h1
      have h2 : 0 ≤ G.field y ⬝ᵥ G.field y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      nlinarith
  have hvF (y : M) : N.vector (v y) y = F.vector (F.field y) y := hv y
  obtain ⟨s₃, hs₃⟩ := hs₂.exists_of_ne hU' Subset.rfl N.contMDiff.contMDiffOn hvs.contMDiffOn
    (fun y hy => hy.2.1) fun y hy k hk h0 => by
      have h1 : F.vector (F.field y) y = -k • N.vector (N.field y) y := by
        rw [← hvF, h0, ← N.coord_symm_apply, map_smul, N.coord_symm_apply]
      obtain h2 | h2 := hk.eq_or_lt
      · rw [← h2, neg_zero, zero_smul, ← F.coord_symm_apply] at h1
        exact hy.2.2 ((F.coord y).symm.map_eq_zero_iff.1 h1)
      · refine N.vector_ne y hy.2.1 k⁻¹ (by positivity) ?_
        rw [h1, smul_smul, neg_mul_neg, inv_mul_cancel₀ h2.ne', one_smul]
  exact Quotient.exact (hF.eq_of_isGeneratorSpinClass hxα hxβ (h N.isFrame hv u₁ hu₁ hu₁0 U' s₃
    (fun y hy => ⟨hU hy.1, hz y hy.1⟩) hs₃) hux)

end SeibergWitten.HeegaardPlug
