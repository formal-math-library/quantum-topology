import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.TorusBundle.Classification
import Canon.Lemmas.TorusBundle.Series
import Canon.Lemmas.TorusBundle.TorusProj
import Canon.Manifold3.TorusBundle

/-!
# Homeomorphic torus bundles and the series of pairs

The torus `Circle × Circle` is the quotient of the plane by `(s, t) ↦ (exp (2πis), exp (2πit))`,
under which a matrix of `SL(2, ℤ)` covers its automorphism.  So homeomorphic torus bundles
`Manifold3.TorusBundle` of monodromies with traces other than two have monodromies that are
conjugate in `GL(2, ℤ)` up to inversion, and the pairs of powers of the series give pairwise
different pairs of non-homeomorphic torus bundles.
-/

open Matrix Real Topology
open scoped MatrixGroups

noncomputable section

namespace TorusBundle

/-- The automorphism of a matrix is covered by its linear map. -/
theorem torusAutomorphism_torusProj (A : SL(2, ℤ)) (x : Fin 2 → ℝ) :
    (Manifold3.torusAutomorphism A).toHomeomorph (torusProj x) =
      torusProj (((realMatrix A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) := by
  have h : ∀ (n : ℤ) (r : ℝ), Circle.exp r ^ n = Circle.exp (n * r) := fun n r => by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  change Torus.linMap _ _ _ _ _ = _
  simp only [torusProj, Torus.linMap, h, ← Circle.exp_add, Prod.mk.injEq,
    SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, mulVec, dotProduct, Matrix.map_apply,
    Fin.sum_univ_two, Int.coe_castRingHom]
  constructor <;> congr 1 <;> ring

/-- A matrix with trace larger than two in absolute value, and its inverse, have trace other
than two. -/
theorem trace_ne_two_of_hyperbolic {A : SL(2, ℤ)}
    (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|) :
    Matrix.trace ((A⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2 := by
  rw [trace_fin_two] at hA
  simp only [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  intro h
  rw [add_comm, h] at hA
  norm_num at hA

/-- **Homeomorphic torus bundles of hyperbolic monodromies have monodromies that are conjugate in
`GL(2, ℤ)` up to inversion.** -/
theorem exists_conj_of_homeomorph_torusBundle {A B : SL(2, ℤ)}
    (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|)
    (hB : 2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)|)
    (e : Manifold3.TorusBundle A ≃ₜ Manifold3.TorusBundle B) :
    ∃ P : GL (Fin 2) ℤ,
      P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B ∨
        P * SpecialLinearGroup.toGL A * P⁻¹ = (SpecialLinearGroup.toGL B)⁻¹ := by
  obtain ⟨P, hP⟩ := exists_conj_of_homeomorph isOpenQuotientMap_torusProj torusProj_eq_iff
    (torusAutomorphism_torusProj A⁻¹) (MappingTorusB.isPresentation_mk _)
    isOpenQuotientMap_torusProj torusProj_eq_iff (torusAutomorphism_torusProj B⁻¹)
    (MappingTorusB.isPresentation_mk _) (trace_ne_two_of_hyperbolic hA)
    (trace_ne_two_of_hyperbolic hB) e
  refine ⟨P, ?_⟩
  rw [map_inv, map_inv, ← conj_inv] at hP
  exact hP.imp (fun h => inv_injective h) fun h => inv_injective h

/-- The two bundles of a pair of the series are not homeomorphic. -/
theorem not_homeomorph_series (k : ℕ) :
    ¬ Nonempty (Manifold3.TorusBundle (seriesA ^ (k + 1)) ≃ₜ
      Manifold3.TorusBundle (seriesB ^ (k + 1))) := by
  rintro ⟨e⟩
  have h := two_lt_trace_series_pow k
  obtain ⟨P, hP | hP⟩ :=
    exists_conj_of_homeomorph_torusBundle (lt_abs.2 (Or.inl h.1)) (lt_abs.2 (Or.inl h.2)) e
  exacts [(series_pow_not_conj k P).1 hP, (series_pow_not_conj k P).2 hP]

/-- Different pairs of the series give different unordered pairs of homeomorphism classes: the
first bundle of one is homeomorphic to neither bundle of the other. -/
theorem not_homeomorph_series_of_ne {k l : ℕ} (hkl : k ≠ l) :
    ¬ Nonempty (Manifold3.TorusBundle (seriesA ^ (k + 1)) ≃ₜ
        Manifold3.TorusBundle (seriesA ^ (l + 1))) ∧
      ¬ Nonempty (Manifold3.TorusBundle (seriesA ^ (k + 1)) ≃ₜ
        Manifold3.TorusBundle (seriesB ^ (l + 1))) := by
  have hk := two_lt_trace_series_pow k
  have hl := two_lt_trace_series_pow l
  have hne : Matrix.trace ((seriesA ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≠
      Matrix.trace ((seriesA ^ (l + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    fun h => hkl (strictMono_trace_pow.injective h)
  constructor <;> rintro ⟨e⟩
  · obtain ⟨P, hP⟩ :=
      exists_conj_of_homeomorph_torusBundle (lt_abs.2 (Or.inl hk.1)) (lt_abs.2 (Or.inl hl.1)) e
    exact hne (trace_eq_of_conj_or_conj_inv hP)
  · obtain ⟨P, hP⟩ :=
      exists_conj_of_homeomorph_torusBundle (lt_abs.2 (Or.inl hk.1)) (lt_abs.2 (Or.inl hl.2)) e
    refine hne ((trace_eq_of_conj_or_conj_inv hP).trans ?_)
    rw [trace_pow_succ trace_seriesA, trace_pow_succ trace_seriesB]

/-- **The series satisfies every clause of the theorem of the infinitely many pairs that does
not mention invariants.** -/
theorem series_pairs :
    (∀ k : ℕ,
      2 < |Matrix.trace ((seriesA ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)| ∧
      2 < |Matrix.trace ((seriesB ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)| ∧
      (∀ n : ℕ, 2 ≤ n →
        IsConj (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (seriesA ^ (k + 1)))
          (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (seriesB ^ (k + 1)))) ∧
      ¬ IsConj (seriesA ^ (k + 1)) (seriesB ^ (k + 1)) ∧
      ¬ Nonempty (Manifold3.TorusBundle (seriesA ^ (k + 1)) ≃ₜ
        Manifold3.TorusBundle (seriesB ^ (k + 1)))) ∧
    ∀ k l : ℕ, k ≠ l →
      ¬ ((Nonempty (Manifold3.TorusBundle (seriesA ^ (k + 1)) ≃ₜ
              Manifold3.TorusBundle (seriesA ^ (l + 1))) ∧
            Nonempty (Manifold3.TorusBundle (seriesB ^ (k + 1)) ≃ₜ
              Manifold3.TorusBundle (seriesB ^ (l + 1)))) ∨
          (Nonempty (Manifold3.TorusBundle (seriesA ^ (k + 1)) ≃ₜ
              Manifold3.TorusBundle (seriesB ^ (l + 1))) ∧
            Nonempty (Manifold3.TorusBundle (seriesB ^ (k + 1)) ≃ₜ
              Manifold3.TorusBundle (seriesA ^ (l + 1))))) :=
  ⟨fun k => ⟨lt_abs.2 (Or.inl (two_lt_trace_series_pow k).1),
      lt_abs.2 (Or.inl (two_lt_trace_series_pow k).2),
      fun _ hn => isConj_map_series_pow (by omega) (k + 1), series_pow_not_isConj k,
      not_homeomorph_series k⟩,
    fun _ _ hkl h => h.elim (fun h => (not_homeomorph_series_of_ne hkl).1 h.1)
      fun h => (not_homeomorph_series_of_ne hkl).2 h.1⟩

end TorusBundle
