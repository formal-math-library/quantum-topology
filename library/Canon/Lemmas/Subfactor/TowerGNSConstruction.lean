import Canon.Lemmas.Subfactor.TowerGNSUnique
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The GNS representation of a tower is the GNS construction

Let `φ` be a positive form on a C*-algebra `B`.  The GNS construction separates and completes `B`
for the inner product `⟪a, b⟫ = φ (a* b)`, and `B` acts by multiplication from the left; the class
of the unit is a cyclic vector.  A tower of `*`-algebras `A n` with compatible `*`-maps to `B`
whose images are dense together acts through `B`.

## Main results

* `Subfactor.isTowerGNS_iff_exists_gns`: the GNS representations of the tower for the restrictions
  of `φ` are, up to a unitary, the GNS construction of `φ`.
-/

open scoped InnerProductSpace ComplexOrder CStarAlgebra

namespace Subfactor

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (φ : B →ₚ[ℂ] ℂ)

/-- An element acts on the class of the unit by its own class. -/
theorem gnsStarAlgHom_apply_one (a : B) :
    φ.gnsStarAlgHom a ((φ.toPreGNS 1 : φ.PreGNS) : φ.GNS) =
      ((φ.toPreGNS a : φ.PreGNS) : φ.GNS) := by
  change φ.gnsNonUnitalStarAlgHom a _ = _
  simp

/-- The class of an element depends continuously on the element. -/
theorem continuous_coe_toPreGNS : Continuous fun a : B => ((φ.toPreGNS a : φ.PreGNS) : φ.GNS) := by
  rw [← funext (gnsStarAlgHom_apply_one φ)]
  exact (ContinuousLinearMap.apply ℂ φ.GNS _).continuous.comp (map_continuous φ.gnsStarAlgHom)

variable {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, StarRing (A n)] [∀ n, Algebra ℂ (A n)]
  [∀ n, StarModule ℂ (A n)] {j : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)} {ι : ∀ n, A n →⋆ₐ[ℂ] B}

/-- The GNS construction of a positive form on a C*-algebra is a GNS representation of every
tower whose images in the algebra are dense together. -/
theorem isTowerGNS_gnsStarAlgHom (hι : ∀ n a, ι (n + 1) (j n a) = ι n a)
    (hd : Dense (⋃ n, Set.range (ι n))) :
    IsTowerGNS (fun n => (j n).toAlgHom) (fun _ => star)
      (fun n => φ.toLinearMap ∘ₗ (ι n).toAlgHom.toLinearMap)
      (fun n => (φ.gnsStarAlgHom.comp (ι n)).toAlgHom)
      ((φ.toPreGNS 1 : φ.PreGNS) : φ.GNS) where
  st_add_smul _ c a b := by rw [star_add, star_smul, starRingEnd_apply]
  st_mul _ := star_mul
  st_st _ := star_star
  j_st n a := map_star (j n) a
  compat n a := congrArg φ.gnsStarAlgHom (hι n a)
  map_adjoint n a := map_star (φ.gnsStarAlgHom.comp (ι n)) a
  inner_eq n a := by
    change ⟪_, φ.gnsStarAlgHom (ι n a) _⟫_ℂ = φ (ι n a)
    rw [gnsStarAlgHom_apply_one, UniformSpace.Completion.inner_coe,
      PositiveLinearMap.preGNS_inner_def]
    simp
  cyclic := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    refine Dense.mono Submodule.subset_span ?_
    have hr : DenseRange fun a : B => ((φ.toPreGNS a : φ.PreGNS) : φ.GNS) :=
      UniformSpace.Completion.denseRange_coe (α := φ.PreGNS)
    refine (hr.dense_image (continuous_coe_toPreGNS φ) hd).mono ?_
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, a, rfl⟩, rfl⟩
    exact ⟨n, a, (gnsStarAlgHom_apply_one φ (ι n a)).symm⟩

/-- **The GNS representations of a tower are the GNS construction.**  Let `φ` be a positive form
on a C*-algebra `B`, and let the `*`-algebras `A n` of a tower have compatible `*`-maps `ι n` to
`B` whose images are dense together.  Then `π` with the vector `Ω` is a GNS representation of the
tower for the forms `φ ∘ ι n` if and only if a unitary takes the Hilbert space that the GNS
construction of `φ` makes from `B` to the space of `π`, the class of the unit to `Ω`, and the
multiplication by `ι n a` to `π n a`.  For a single algebra, `ι n` is the identity of `B`. -/
theorem isTowerGNS_iff_exists_gns {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hι : ∀ n a, ι (n + 1) (j n a) = ι n a)
    (hd : Dense (⋃ n, Set.range (ι n))) (π : ∀ n, A n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) :
    IsTowerGNS (fun n => (j n).toAlgHom) (fun _ => star)
        (fun n => φ.toLinearMap ∘ₗ (ι n).toAlgHom.toLinearMap) π Ω ↔
      ∃ U : φ.GNS ≃ₗᵢ[ℂ] H, U ((φ.toPreGNS 1 : φ.PreGNS) : φ.GNS) = Ω ∧
        ∀ n a v, U (φ.gnsStarAlgHom (ι n a) v) = π n a (U v) := by
  have h := isTowerGNS_gnsStarAlgHom φ hι hd
  refine ⟨fun h' => ?_, ?_⟩
  · obtain ⟨U, hU, hUπ⟩ := h.exists_intertwiner h'
    refine ⟨U, hU, fun n a v => ?_⟩
    rw [← hUπ, U.conjStarAlgEquiv_apply_apply, U.symm_apply_apply]
    rfl
  · rintro ⟨U, rfl, hU⟩
    have hπ : ∀ n a, π n a = U.conjStarAlgEquiv (φ.gnsStarAlgHom (ι n a)) := fun n a => by
      ext v
      rw [U.conjStarAlgEquiv_apply_apply, hU, U.apply_symm_apply]
    refine ⟨h.st_add_smul, h.st_mul, h.st_st, h.j_st, fun n a => ?_, fun n a => ?_, fun n a => ?_,
      ?_⟩
    · rw [hπ, hπ]
      exact congrArg _ (h.compat n a)
    · rw [hπ, hπ, ← map_star U.conjStarAlgEquiv]
      exact congrArg _ (h.map_adjoint n a)
    · rw [← hU, U.inner_map_map]
      exact h.inner_eq n a
    · rw [← Submodule.dense_iff_topologicalClosure_eq_top]
      refine (U.surjective.denseRange.dense_image U.continuous
        (Submodule.dense_iff_topologicalClosure_eq_top.2 h.cyclic)).mono ?_
      rintro _ ⟨v, hv, rfl⟩
      refine Submodule.span_induction (p := fun v _ => U v ∈ Submodule.span ℂ _) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨n, a, rfl⟩
        exact Submodule.subset_span ⟨n, a, hU n a _⟩
      · simp
      · intro v w _ _ hv hw
        rw [map_add]
        exact add_mem hv hw
      · intro c v _ hv
        rw [map_smul]
        exact Submodule.smul_mem _ c hv

end Subfactor
