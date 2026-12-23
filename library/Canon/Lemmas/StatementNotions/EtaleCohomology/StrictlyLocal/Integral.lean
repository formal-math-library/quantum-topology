import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Finite

/-!
# Integral algebras over strictly local rings

An integral algebra over a local ring with étale sections has étale sections.
-/

universe u v

open IsLocalRing TensorProduct

namespace StatementNotions.HasEtaleSections

variable (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C]

/-- A finite algebra over a local ring with étale sections has étale sections. -/
theorem of_finite (D : Type v) [CommRing D] [Algebra C D] [Module.Finite C D] :
    HasEtaleSections D where
  nonempty_algHom F _ _ _ _ := by
    obtain ⟨n, e, he, h⟩ := exists_completeOrthogonalIdempotents C D
    have key (i : Fin n) : Nonempty (F →ₐ[D] D ⧸ Ideal.span {1 - e i}) := by
      by_cases hi : e i = 0
      · have : Subsingleton (D ⧸ Ideal.span {1 - e i}) := by
          rw [hi, sub_zero, Ideal.span_singleton_one]
          infer_instance
        exact ⟨⟨⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩,
          Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩
      · obtain ⟨q, hq, hiq⟩ : ∃ q : Ideal D, q.IsMaximal ∧ e i ∉ q := by
          by_contra! hall
          refine hi ?_
          have hu : IsUnit (1 - e i) := by
            by_contra hu
            obtain ⟨q, hq, hiq⟩ := exists_max_ideal_of_mem_nonunits hu
            exact hq.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem hiq (hall q hq)))
          rw [← hu.mul_left_eq_zero, mul_sub, mul_one, (he.idem i).eq, sub_self]
        have := IsIdempotentElem.isLocalRing_quotient (he.idem i) hq hiq
          fun Q hQ hiQ => h i Q q hQ hq hiQ hiq
        have := strictlyHenselianLocalRing_of_finite C (D ⧸ Ideal.span {1 - e i})
        have := StrictlyHenselianLocalRing.hasEtaleSections (D ⧸ Ideal.span {1 - e i})
        obtain ⟨s⟩ := nonempty_algHom (C := D ⧸ Ideal.span {1 - e i})
          ((D ⧸ Ideal.span {1 - e i}) ⊗[D] F)
        exact ⟨(s.restrictScalars D).comp Algebra.TensorProduct.includeRight⟩
    let g : D ≃ₐ[D] ((i : Fin n) → D ⧸ Ideal.span {1 - e i}) :=
      .ofBijective (Algebra.ofId D _) he.bijective_pi
    exact ⟨g.symm.toAlgHom.comp (AlgHom.pi fun i => (key i).some)⟩

/-- An integral algebra over a local ring with étale sections has étale sections. -/
theorem of_isIntegral (D : Type v) [CommRing D] [Algebra C D] [Algebra.IsIntegral C D] :
    HasEtaleSections D where
  nonempty_algHom F _ _ _ _ := by
    obtain ⟨A, B, _, _, hA, _, ⟨g⟩⟩ := Algebra.Etale.exists_subalgebra_fg C D F
    have : Algebra.FiniteType C A := A.fg_iff_finiteType.1 hA
    have : Algebra.IsIntegral C A := .of_injective A.val Subtype.val_injective
    have : Module.Finite C A := Algebra.IsIntegral.finite
    have := of_finite C A
    have : Algebra.IsIntegral A D := .tower_top C
    have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) := by
      let j : B →ₐ[A] F := (g.symm.toAlgHom.restrictScalars A).comp
        Algebra.TensorProduct.includeRight
      have h : (algebraMap D F).comp (algebraMap A D) = j.toRingHom.comp (algebraMap A B) := by
        rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, ← IsScalarTower.algebraMap_eq]
      have h' := (Algebra.IsIntegral.comap_surjective A D).comp
        (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := D) (B := F))
      rw [← PrimeSpectrum.comap_comp, h, PrimeSpectrum.comap_comp] at h'
      exact .of_comp h'
    have : Module.FaithfullyFlat A B := .of_comap_surjective hsurj
    obtain ⟨s⟩ := nonempty_algHom (C := A) B
    let s' : D ⊗[A] B →ₐ[D] D := Algebra.TensorProduct.lift (AlgHom.id D D)
      ((IsScalarTower.toAlgHom A A D).comp s) fun _ _ => .all _ _
    exact ⟨s'.comp g.toAlgHom⟩

end StatementNotions.HasEtaleSections
