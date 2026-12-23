/-
The conditional expectations of the tower of the levels of boxes.
-/
import Canon.Lemmas.SharedLemmas.Switch.JonesTower.Identify
import Canon.Subfactor.TraceExpectation

/-!
# The conditional expectations of the tower

Under the identification of the relative commutants of level `0` with the levels of the planar
algebra, the trace-preserving conditional expectation of level `i + 1` of the tower onto level
`i` exists and, on the relative commutant of level `0`, is given by closing the last string
around the right and dividing by `δ`.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace SharedLemmas

open PlanarAlgebraB PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

variable {R : IsRep Φ vec π} {h : Std Φ δ}
  {Ω : ∀ i, Subfactor.relativeCommutant (tow R h 0) (tow R h i) ≃ₐ[ℂ] P i}

/-- **The conditional expectations of the tower.** -/
theorem IsIdent.closeRight_eq (hΩ : IsIdent R h Ω) (hδ : 1 < δ) :
    ∀ i : ℕ,
      (∃ E : ((R.data h).Space →L[ℂ] (R.data h).Space) →
          ((R.data h).Space →L[ℂ] (R.data h).Space),
        Subfactor.IsTraceExpectation (R.data h).vecTr (tow R h i) (tow R h (i + 1)) E) ∧
      ∀ E : ((R.data h).Space →L[ℂ] (R.data h).Space) →
          ((R.data h).Space →L[ℂ] (R.data h).Space),
        Subfactor.IsTraceExpectation (R.data h).vecTr (tow R h i) (tow R h (i + 1)) E →
          ∀ (x : Subfactor.relativeCommutant (tow R h 0) (tow R h (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : Subfactor.relativeCommutant (tow R h 0) (tow R h i),
              (x' : (R.data h).Space →L[ℂ] (R.data h).Space) = E x ∧
              Ω i x' = (δ : ℂ)⁻¹ • Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
  intro i
  refine ⟨TracialData.exists_isTraceExpectation_subAlg (R.lev_mono h) i, ?_⟩
  intro E hE x y hy
  obtain ⟨a, ha, hxa⟩ := exists_eq_rep R h hδ x
  have hΩx : Ω (i + 1) x = evL Φ (i + 1) a := hΩ (i + 1) a ha x hxa
  have hc : (WordCalc.wd [Slice.cap i] * a * WordCalc.wd [Slice.cup i] : V L) ∈ Hom i i :=
    mul_mem_hom (mul_mem_hom (wd_mem_hom (valid_cap_last i)) (hom_le_succ (i + 1) (i + 1) ha))
      (wd_mem_hom (valid_cup_last i))
  have hsm := Submodule.smul_mem _ (δ : ℂ)⁻¹ hc
  have hEx : E (x : (R.data h).Space →L[ℂ] (R.data h).Space) = (R.data h).rep (R.elt h
      ((δ : ℂ)⁻¹ • (WordCalc.wd [Slice.cap i] * a * WordCalc.wd [Slice.cup i]))) := by
    rw [hxa, R.elt_smul h _ (hom_le_boxes le_rfl hc)]
    exact TracialData.isTraceExpectation_subAlg_apply_rep hE
      ((R.mem_lev_iff h).2 ⟨a, hom_le_boxes (Nat.le_refl _) ha, rfl⟩)
      (SMulMemClass.smul_mem _ ((R.mem_lev_iff h).2 ⟨_, hom_le_boxes le_rfl hc, rfl⟩))
      (R.tr_closeRight_mul h ha)
  refine ⟨⟨_, rep_elt_mem R h hδ hsm⟩, hEx.symm, ?_⟩
  rw [hΩ i _ hsm ⟨_, rep_elt_mem R h hδ hsm⟩ rfl, map_smul,
    toFun_mapDomain_closeRight Φ y ha (hy.trans hΩx)]

end SharedLemmas
