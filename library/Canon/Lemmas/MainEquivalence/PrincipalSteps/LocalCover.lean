import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement
import Canon.MainEquivalence.Jets

/-!
# Covers of a curve with one point outside the first chart

A smooth projective curve is covered by the complement of a closed point and a neighbourhood of this
point. The functions on the zeros of the coordinate at the point form a local ring.

## Main results

* `ClassicalLanglands.Picard.exists_twoChartCover_isLocalRing`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet CurveField ClassicalLanglands
open ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)

/-- **A curve has a cover by two charts with one point outside the first.** -/
theorem ClassicalLanglands.Picard.exists_twoChartCover_isLocalRing {k : Type u} [Field k]
    [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    ∃ C : TwoChartCover X.hom, IsLocalRing (C.toTwoChartCurve.Jets 1) := by
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  obtain ⟨x, hx⟩ := exists_isClosed_singleton X.hom
  obtain ⟨t, htx, ht⟩ := LanglandsSpectral.RankOne.exists_poleOnlyAt (toPlace X.hom ⟨x, hx⟩)
  obtain ⟨C, hC, -⟩ := exists_twoChartCover_regular_iff X.hom
    (IsAffineSet.transcendental_of_notMem htx)
  have hx₀ : x ∉ C.U₀ := fun h ↦ htx ((hC ⟨x, hx⟩).1 h)
  have hx₁ : x ∈ C.U₁ := (TopologicalSpace.Opens.mem_sup.1
    (C.sup_eq_top.ge (TopologicalSpace.Opens.mem_top x))).resolve_left hx₀
  have hU := C.isAffineOpen₁
  -- the point is the only zero of the coordinate
  have key (p : PrimeSpectrum Γ(X.left, C.U₁)) : C.s ∈ p.asIdeal ↔ hU.fromSpec p = x := by
    have hp : hU.fromSpec p ∈ C.U₁ := hU.range_fromSpec.le ⟨p, rfl⟩
    have h : hU.fromSpec p ∈ X.left.basicOpen C.s ↔ C.s ∉ p.asIdeal := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen]
      rfl
    rw [← not_iff_not, ← h, C.basicOpen_s]
    refine ⟨fun h e ↦ hx₀ (e ▸ h.1), fun h ↦ ⟨?_, hp⟩⟩
    rcases eq_genericPoint_or_isClosed X.hom (hU.fromSpec p) with e | hcl
    · rw [e]
      exact ((genericPoint_spec X.left).mem_open_set_iff C.U₀.2).2
        (by simpa using C.nonempty_inf.elim fun w ↦ ⟨w.1, w.2.1⟩)
    · exact (hC ⟨_, hcl⟩).2 (ht _ fun e ↦ h (congrArg Subtype.val (toPlace_injective X.hom e)))
  let I : Ideal C.toTwoChartCurve.A₁ := .span {C.toTwoChartCurve.s ^ 1}
  let p₀ := hU.primeIdealOf ⟨x, hx₁⟩
  have h₀ : I ≠ ⊤ := ne_top_of_le_ne_top p₀.2.ne_top ((Ideal.span_singleton_le_iff_mem _).2
    (Ideal.pow_mem_of_mem _ ((key p₀).2 (hU.fromSpec_primeIdealOf _)) 1 one_pos))
  have hJ (J : Ideal (C.toTwoChartCurve.Jets 1)) (h : J.IsMaximal) :
      J.comap (Ideal.Quotient.mk I) = p₀.asIdeal := by
    have hp := h.isPrime.comap (Ideal.Quotient.mk I)
    refine congrArg PrimeSpectrum.asIdeal (a₁ := ⟨J.comap (Ideal.Quotient.mk I), hp⟩)
      (hU.fromSpec.isOpenEmbedding.injective (((key _).1 ?_).trans
        (hU.fromSpec_primeIdealOf ⟨x, hx₁⟩).symm))
    have hs := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _ : _ ∈ I)
    exact hp.mem_of_pow_mem 1 (hs.symm.subst (zero_mem J))
  have := Ideal.Quotient.nontrivial_iff.2 h₀
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (C.toTwoChartCurve.Jets 1)
  exact ⟨C, .of_unique_max_ideal ⟨M, hM, fun J h ↦ Ideal.comap_injective_of_surjective _
    Ideal.Quotient.mk_surjective ((hJ J h).trans (hJ M hM).symm)⟩⟩
