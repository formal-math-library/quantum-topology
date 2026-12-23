import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso

/-!
# Fillings completed by a deformation family

The deformation family of a horoball truncation completes every filling whose coefficients avoid
finitely many pairs, with parameters as near zero as wanted; the holonomy group then uniformizes
the interior of the filling and, when the group of the truncation preserves orientation, the
filling is orientable.

## Main results

* `Canon.IsHoroballTruncationBy.exists_deformationFamily_fillings`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups OnePoint

namespace Canon

open UpperHalfSpace3 DeformedEnd CoefficientMap CoreCover

variable {ι : Type} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {a b : ι → ℂ} {M : Type} [TopologicalSpace M]
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

namespace IsHoroballTruncationBy

/-- A truncation of an orientable manifold has a deformation family completing, with parameters as
near zero as wanted, every filling whose coefficients avoid finitely many pairs. -/
theorem exists_deformationFamily_fillings [Finite ι] (H : IsHoroballTruncationBy Γ g h a b j e)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) :
    ∃ (H₀ : ι → ℝ) (U : Set (ι → ℂ)) (F : (ι → ℂ) → HyperbolicDevelopingPair Γ)
      (k : (ι → ℂ) → ι → SL(2, ℂ)) (T : (ι → ℂ) → ι → ℂ),
      IsDeformationFamily H.meridianFrame (fun i => a i / b i) H₀ U F k T ∧
      ∀ V ∈ 𝓝 (0 : ι → ℂ), ∃ E : ι → Finset (ℤ × ℤ), ∀ d : ι → PrimitiveSurgeryCoefficient,
        (∀ i pq, d i = some pq → pq.1 ∉ E i) →
        ∀ (N : Type) [TopologicalSpace N], IsDehnFillingWithPrimitiveCoefficients e d N →
          ∃ u ∈ V, IsDevelopedEnds H.meridianFrame (fun i => a i / b i) H₀ (F u) (k u) (T u) u ∧
            IsUniformizingGroup (F u).holonomy.range (manifoldInterior 3 N) ∧
            IsOrientableManifold 3 (manifoldInterior 3 N) := by
  have := Fintype.ofFinite ι
  obtain ⟨φ, hφ⟩ := H.exists_interior_homeomorph
  have hD := H.isCuspData (h' := fun i => h i / ‖b i‖)
    fun i => (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  obtain ⟨K, ρ, U₀, ε₁, F, k, T, -, -, hε₁, -, -, hρ, -, hF, hhol, hT, -, -, -, -⟩ :=
    hD.exists_deformedStructures H.isUniformizingGroup (𝕜 := ℝ) actsLinearly_real
  obtain ⟨ε₂, hε₂, hchart⟩ := exists_coefficientChart (τ := fun i u => T u i)
    (fun i => hT i 0 (mem_ball_self hε₁))
    (fun i => hF.modulus_im_ne_zero 0 (mem_ball_self hε₁) i)
  refine ⟨_, ball 0 ε₁, F, k, T, hF, fun V hV => ?_⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
  set ε := min (min ε₁ ε₂) δ
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hδ
  have hεε : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨-, hemb, -⟩ := hchart ε hε ((min_le_left _ _).trans (min_le_right _ _))
  have hW : range (fun u : ball (0 : ι → ℂ) ε => fun i => coefficient (T u i) (u.1 i)) ∈
      𝓝 (fun _ : ι => (∞ : OnePoint (ℝ × ℝ))) :=
    hemb.isOpen_range.mem_nhds ⟨⟨0, mem_ball_self hε⟩, funext fun i => coefficient_zero _⟩
  obtain ⟨E, hE⟩ := exists_finset_forall_toReal_mem hW
  refine ⟨E, fun d hd N _ hN => ?_⟩
  obtain ⟨⟨u, hu⟩, hud⟩ := hE d hd
  have hu₁ : u ∈ ball (0 : ι → ℂ) ε₁ := ball_subset_ball hεε hu
  obtain ⟨hdev, hnone, hsome⟩ := hF.isDevelopedEnds_of_toReal hu₁ fun i => congrFun hud i
  have hunif := hdev.isUniformizingGroup_filling H φ hφ hnone hsome hN
  have hrange : (F u).holonomy.range ≤ (toIsometryEquiv :
      SL(2, ℂ) →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)).range := by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨A, hA⟩ := hlift γ
    refine ⟨K (traceParameter u) γ * A, IsometryEquiv.ext fun p => ?_⟩
    rw [(hhol u hu₁).2, hρ _ (hhol u hu₁).1]
    show (K (traceParameter u) γ * A) • p = _
    rw [mul_smul]
    congr 1
    exact congrArg (fun f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 => f p) hA
  refine ⟨u, hδV (ball_subset_ball (min_le_right _ _) hu), hdev, hunif, ?_⟩
  rw [← Subgroup.map_comap_eq_self hrange] at hunif
  exact hunif.isOrientableManifold

end IsHoroballTruncationBy

end Canon

end
