import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Basic
import Canon.RingTheory.Henselian.Strict

/-!
# Étale sections and strictly Henselian local rings

A local ring has étale sections if and only if it is strictly Henselian.
-/

universe u

open IsLocalRing Polynomial

namespace StatementNotions

namespace HasEtaleSections

variable (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C]

/-- Over a local ring with étale sections, a simple root of a monic polynomial in an extension of
the residue field is the image of a root in the ring. -/
theorem exists_isRoot_of_aeval_eq_zero {L : Type u} [Field L] [Algebra C L]
    (hL : RingHom.ker (algebraMap C L) = maximalIdeal C) {f : C[X]} (hf : f.Monic) {x : L}
    (hx : aeval x f = 0) (hx' : aeval x (derivative f) ≠ 0) :
    ∃ a : C, f.IsRoot a ∧ algebraMap C L a = x := by
  let P : StandardEtalePair C := ⟨f, hf, derivative f, 1, 0, 1, by simp⟩
  have hP : P.HasMap x := ⟨hx, isUnit_iff_ne_zero.2 hx'⟩
  let Q : Ideal P.Ring := RingHom.ker (P.lift x hP)
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Q.LiesOver (maximalIdeal C) := ⟨by
    rw [← hL]
    ext c
    simp [Q, RingHom.mem_ker]⟩
  obtain ⟨s, hs⟩ := exists_algHom_comap_eq C P.Ring Q
  refine ⟨s P.X, ?_, ?_⟩
  · rw [IsRoot, ← coe_aeval_eq_eval, aeval_algHom_apply, P.hasMap_X.1, map_zero]
  · have h : P.X - algebraMap C P.Ring (s P.X) ∈ Q := by
      rw [← hs, Ideal.mem_comap, map_sub, AlgHom.commutes]
      simp
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes] at h
    exact (sub_eq_zero.1 (by simpa using h)).symm

/-- A local ring with étale sections is strictly Henselian. -/
theorem strictlyHenselianLocalRing : StrictlyHenselianLocalRing C where
  is_henselian f hf a₀ h₁ h₂ := by
    have h₁' : aeval (residue C a₀) f = 0 := by
      rw [← ResidueField.algebraMap_eq, aeval_algebraMap_apply_eq_algebraMap_eval]
      exact (residue_eq_zero_iff _).2 h₁
    have h₂' : aeval (residue C a₀) (derivative f) ≠ 0 := by
      rw [← ResidueField.algebraMap_eq, aeval_algebraMap_apply_eq_algebraMap_eval]
      exact (residue_ne_zero_iff_isUnit _).2 h₂
    obtain ⟨a, ha, ha'⟩ := exists_isRoot_of_aeval_eq_zero C ker_residue hf h₁' h₂'
    exact ⟨a, ha, (residue_eq_zero_iff _).1 (by rw [map_sub]; exact sub_eq_zero.2 ha')⟩
  isSepClosed_residueField := by
    refine IsSepClosed.of_exists_root _ fun p hp hirr hsep => ?_
    obtain ⟨f, hfp, -, hf⟩ := lifts_and_natDegree_eq_and_monic
      ((mem_lifts _).2 (map_surjective _ residue_surjective p)) hp
    have : Fact (Irreducible p) := ⟨hirr⟩
    have hker : RingHom.ker (algebraMap C (AdjoinRoot p)) = maximalIdeal C := by
      rw [IsScalarTower.algebraMap_eq C (ResidueField C), RingHom.ker_comp_of_injective _
        (algebraMap (ResidueField C) (AdjoinRoot p)).injective]
      exact ker_residue
    have hmap (q : C[X]) : aeval (AdjoinRoot.root p) q =
        aeval (AdjoinRoot.root p) (q.map (residue C)) :=
      (aeval_map_algebraMap (ResidueField C) (AdjoinRoot.root p) q).symm
    obtain ⟨a, ha, -⟩ := exists_isRoot_of_aeval_eq_zero C hker hf (x := AdjoinRoot.root p)
      (by rw [hmap, hfp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      (by
        rw [hmap, ← derivative_map, hfp]
        exact hsep.aeval_derivative_ne_zero (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]))
    exact ⟨residue C a, by rw [← hfp, eval_map_apply, ha.eq_zero, map_zero]⟩

end HasEtaleSections

/-- In an extension of a separably closed field, a root of a polynomial at which the derivative does
not vanish lies in the field. -/
theorem IsSepClosed.mem_range_of_aeval_eq_zero {k : Type*} {L : Type*} [Field k] [Field L]
    [Algebra k L] [IsSepClosed k] {f : k[X]} {x : L} (hx : aeval x f = 0)
    (hx' : aeval x (derivative f) ≠ 0) : x ∈ (algebraMap k L).range := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hx'
  have hint : IsIntegral k x := (isAlgebraic_iff_isIntegral (K := k)).1 ⟨f, hf, hx⟩
  have hirr := minpoly.irreducible hint
  have hsep : (minpoly k x).Separable := by
    refine (separable_iff_derivative_ne_zero hirr).2 fun h => hx' ?_
    obtain ⟨g, rfl⟩ := minpoly.dvd k x hx
    simp [derivative_mul, h]
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsSepClosed.degree_eq_one_of_irreducible k hirr hsep)

/-- A strictly Henselian local ring has étale sections. -/
theorem StrictlyHenselianLocalRing.hasEtaleSections (C : Type u) [CommRing C]
    [StrictlyHenselianLocalRing C] : HasEtaleSections C where
  nonempty_algHom E _ _ _ _ := by
    obtain ⟨Q, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := E) (maximalIdeal C)
    obtain ⟨r, hr, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := C) Q
    obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
    have hker : RingHom.ker (algebraMap C Q.ResidueField) = maximalIdeal C := by
      rw [IsScalarTower.algebraMap_eq C E, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
      exact (Q.over_def _).symm
    have hloc : IsLocalHom (algebraMap C Q.ResidueField) := ⟨fun a ha => by
      by_contra h
      have : a ∈ RingHom.ker (algebraMap C Q.ResidueField) := hker ▸ h
      exact ha.ne_zero this⟩
    let _ : Algebra (ResidueField C) Q.ResidueField :=
      (ResidueField.lift (algebraMap C Q.ResidueField)).toAlgebra
    have : IsScalarTower C (ResidueField C) Q.ResidueField := .of_algebraMap_eq fun _ => rfl
    let ψ : Localization.Away r →ₐ[C] Q.ResidueField :=
      IsLocalization.liftAlgHom (M := .powers r) (f := IsScalarTower.toAlgHom C E Q.ResidueField)
        fun y => by
          obtain ⟨n, hn⟩ := y.2
          rw [← hn, map_pow]
          refine (isUnit_iff_ne_zero.2 fun h => hr ?_).pow n
          exact Ideal.algebraMap_residueField_eq_zero.1 h
    have hP := P.hasMap.map ψ
    have hmap (q : C[X]) (a : C) (ha : algebraMap C Q.ResidueField a = ψ P.x) :
        algebraMap C Q.ResidueField (q.eval a) = aeval (ψ P.x) q := by
      rw [← ha, aeval_algebraMap_apply_eq_algebraMap_eval]
    have hmem (a : C) : a ∈ maximalIdeal C ↔ algebraMap C Q.ResidueField a = 0 := by
      rw [← hker, RingHom.mem_ker]
    have hunit (a : C) : IsUnit a ↔ algebraMap C Q.ResidueField a ≠ 0 := by
      rw [ne_eq, ← hmem, notMem_maximalIdeal]
    have hder := hP.isUnit_derivative_f.ne_zero
    obtain ⟨a₀, ha₀⟩ := IsSepClosed.mem_range_of_aeval_eq_zero (k := ResidueField C)
      (f := P.f.map (residue C)) (x := ψ P.x)
      (by rw [← ResidueField.algebraMap_eq, aeval_map_algebraMap]; exact hP.1)
      (by rw [derivative_map, ← ResidueField.algebraMap_eq, aeval_map_algebraMap]; exact hder)
    obtain ⟨a₁, rfl⟩ := residue_surjective a₀
    obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian P.f P.monic_f a₁
      ((hmem _).2 (by rw [hmap _ _ ha₀]; exact hP.1)) ((hunit _).2 (by rwa [hmap _ _ ha₀]))
    have hax : algebraMap C Q.ResidueField a = ψ P.x := by
      rw [hmem, map_sub, sub_eq_zero] at ha'
      rw [ha']
      exact ha₀
    have hPa : P.HasMap a := ⟨ha, (hunit _).2 (by
      rw [coe_aeval_eq_eval, hmap _ _ hax]
      exact hP.2.ne_zero)⟩
    exact ⟨((P.lift a hPa).comp P.equivRing.toAlgHom).comp
      (IsScalarTower.toAlgHom C E (Localization.Away r))⟩

end StatementNotions
