import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.CentralCorner.Extension

/-!
# Expectations and quasi-bases from the corners at common central projections

If finitely many orthogonal projections of sum one are central both in `M` and in a subalgebra
`N`, then expectations of the corners of `M` onto those of `N` add up to an expectation of `M`
onto `N`, and quasi-bases for them, extended by zero, form a quasi-basis for the sum.  So a
finite sum of inclusions of finite index has finite index.

## Main results

* `VonNeumannAlgebra.centralCorner_commutant`: corners and commutants.
* `Subfactor.exists_quasiBasis_of_corners`: the expectation and the quasi-basis of the sum.
-/

universe u

open VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace VonNeumannAlgebra

variable {M : VonNeumannAlgebra H} {z : H →L[ℂ] H}

/-- The inclusion of the range intertwines the restriction. -/
theorem subtypeL_comp_cornerHom (hz : z ∈ centreAlgebra M) (x : M.toStarSubalgebra) :
    (fixedSpace z).subtypeL ∘L cornerHom hz x = (x : H →L[ℂ] H) ∘L (fixedSpace z).subtypeL :=
  ContinuousLinearMap.ext fun _ => rfl

/-- The projection onto the range intertwines the restriction. -/
theorem cornerHom_comp_adjoint (hz : z ∈ centreAlgebra M) (x : M.toStarSubalgebra) :
    cornerHom hz x ∘L (fixedSpace z).subtypeL.adjoint =
      (fixedSpace z).subtypeL.adjoint ∘L (x : H →L[ℂ] H) := by
  have h := congrArg ContinuousLinearMap.adjoint (subtypeL_comp_cornerHom hz (star x))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    StarHomClass.map_star (cornerHom hz), StarMemClass.coe_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h
  exact h

/-- The inclusion of the range times its adjoint is the projection. -/
theorem subtypeL_comp_adjoint (hp : IsStarProjection z) :
    (fixedSpace z).subtypeL ∘L (fixedSpace z).subtypeL.adjoint = z := by
  rw [Submodule.adjoint_subtypeL]
  exact starProjection_fixedSpace hp

/-- The corner of the commutant is the commutant of the corner. -/
theorem centralCorner_commutant (hz : z ∈ centreAlgebra M) (hz' : z ∈ centreAlgebra M.commutant)
    (hp : IsStarProjection z) : centralCorner hz' = (centralCorner hz).commutant := by
  refine SetLike.ext fun y => ?_
  rw [mem_centralCorner, mem_commutant_iff]
  refine ⟨fun h g hg => ?_, fun h g => ?_⟩
  · obtain ⟨x, rfl⟩ := (mem_centralCorner_iff hz hp).1 hg
    exact h ⟨x.1, by rw [M.commutant_commutant]; exact x.2⟩
  · exact h (cornerHom hz ⟨g.1, by
      have h2 : g.1 ∈ M.commutant.commutant := g.2
      exact (SetLike.ext_iff.1 M.commutant_commutant g.1).1 h2⟩) (cornerHom_mem hz _)

end VonNeumannAlgebra

namespace Subfactor

/-- **Finite sums of finite index.**  Expectations of the corners at common central projections,
with finite quasi-bases, give an expectation of the whole with a finite quasi-basis. -/
theorem exists_quasiBasis_of_corners {N M : VonNeumannAlgebra H} (hNM : N ≤ M) {ι : Type*}
    [Fintype ι] {z : ι → H →L[ℂ] H} (hp : ∀ i, IsStarProjection (z i))
    (ho : ∀ i j, i ≠ j → z i * z j = 0) (hsum : ∑ i, z i = 1)
    (hN : ∀ i, z i ∈ centreAlgebra N) (hM : ∀ i, z i ∈ centreAlgebra M)
    (h : ∀ i, ∃ (n : ℕ) (E : (fixedSpace (z i) →L[ℂ] fixedSpace (z i)) →
        (fixedSpace (z i) →L[ℂ] fixedSpace (z i)))
      (b : Fin n → fixedSpace (z i) →L[ℂ] fixedSpace (z i)),
      IsExpectation (centralCorner (hN i)) (centralCorner (hM i)) E ∧
        IsQuasiBasis (centralCorner (hM i)) E b) :
    ∃ (n : ℕ) (F : (H →L[ℂ] H) → (H →L[ℂ] H)) (c : Fin n → H →L[ℂ] H),
      IsExpectation N M F ∧ IsQuasiBasis M F c := by
  classical
  choose k E b hE hb using h
  set V : ∀ i, fixedSpace (z i) →L[ℂ] H := fun i => (fixedSpace (z i)).subtypeL
  -- compression and extension by zero
  have hVV : ∀ i, V i ∘L (V i).adjoint = z i := fun i => subtypeL_comp_adjoint (hp i)
  have hVone : ∀ i, (V i).adjoint ∘L V i = 1 := fun i => by
    refine ContinuousLinearMap.ext fun v => ?_
    show ((fixedSpace (z i)).subtypeL.adjoint) (v : H) = v
    rw [Submodule.adjoint_subtypeL, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hVzero : ∀ i j, i ≠ j → (V j).adjoint ∘L V i = 0 := fun i j hij => by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    show (((fixedSpace (z j)).subtypeL.adjoint) (v : H) : H) = 0
    rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply,
      starProjection_fixedSpace (hp j), ← (mem_fixedSpace (z i)).1 v.2, ← mul_apply_eq_comp,
      ho j i (Ne.symm hij)]
    rfl
  have hc : ∀ i (x : H →L[ℂ] H) (hx : x ∈ M),
      (V i).adjoint ∘L x ∘L V i = cornerHom (hM i) ⟨x, hx⟩ := fun i x hx =>
    (cornerHom_eq (hM i) ⟨x, hx⟩).symm
  have hmem : ∀ i x, x ∈ M → (V i).adjoint ∘L x ∘L V i ∈ centralCorner (hM i) :=
    fun i x hx => hc i x hx ▸ cornerHom_mem (hM i) _
  let F : (H →L[ℂ] H) → (H →L[ℂ] H) := fun x =>
    ∑ i, V i ∘L E i ((V i).adjoint ∘L x ∘L V i) ∘L (V i).adjoint
  have hF : IsExpectation N M F := by
    refine ⟨hNM, fun x hx => sum_mem fun i _ =>
      extend_mem (hN i) ((hE i).map_mem (hmem i x hx)) (hp i), fun x hx y hy => ?_,
      fun r x hx => ?_, fun x hx hx0 => ?_, fun a ha x hx b' hb' => ?_, fun a ha => ?_⟩
    · simp only [F, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        (hE i).map_add (hmem i x hx) (hmem i y hy), ContinuousLinearMap.add_comp,
        ContinuousLinearMap.comp_add]
    · simp only [F, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        (hE i).map_smul r (hmem i x hx), ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul]
    · refine Finset.sum_nonneg fun i _ => ?_
      have h1 : 0 ≤ (V i).adjoint ∘L x ∘L V i :=
        (ContinuousLinearMap.nonneg_iff_isPositive _).2
          (((ContinuousLinearMap.nonneg_iff_isPositive x).1 hx0).adjoint_conj (V i))
      exact (ContinuousLinearMap.nonneg_iff_isPositive _).2
        (((ContinuousLinearMap.nonneg_iff_isPositive _).1
          ((hE i).map_nonneg (hmem i x hx) h1)).conj_adjoint (V i))
    · simp only [F, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i (a * x * b') (mul_mem (mul_mem (hNM ha) hx) (hNM hb')), hc i x hx,
        show cornerHom (hM i) ⟨a * x * b', mul_mem (mul_mem (hNM ha) hx) (hNM hb')⟩ =
          cornerHom (hN i) ⟨a, ha⟩ * cornerHom (hM i) ⟨x, hx⟩ * cornerHom (hN i) ⟨b', hb'⟩ from
          ContinuousLinearMap.ext fun v => rfl,
        (hE i).map_mul_mul (cornerHom_mem (hN i) _) (cornerHom_mem (hM i) _)
          (cornerHom_mem (hN i) _)]
      set y := E i (cornerHom (hM i) ⟨x, hx⟩)
      show V i ∘L (cornerHom (hN i) ⟨a, ha⟩ ∘L y ∘L cornerHom (hN i) ⟨b', hb'⟩) ∘L
          (V i).adjoint = a ∘L (V i ∘L y ∘L (V i).adjoint) ∘L b'
      simp only [ContinuousLinearMap.comp_assoc]
      rw [cornerHom_comp_adjoint (hN i) ⟨b', hb'⟩, ← ContinuousLinearMap.comp_assoc (V i),
        subtypeL_comp_cornerHom (hN i) ⟨a, ha⟩]
      rfl
    · calc F a = ∑ i, a ∘L z i := Finset.sum_congr rfl fun i _ => by
            rw [hc i a (hNM ha), show cornerHom (hM i) ⟨a, hNM ha⟩ = cornerHom (hN i) ⟨a, ha⟩
              from ContinuousLinearMap.ext fun v => rfl, (hE i).map_of_mem (cornerHom_mem (hN i) _),
              ← ContinuousLinearMap.comp_assoc, subtypeL_comp_cornerHom,
              ContinuousLinearMap.comp_assoc, hVV]
        _ = a := by
          rw [← ContinuousLinearMap.comp_finsetSum, hsum]
          exact ContinuousLinearMap.comp_id a
  let c : (Σ i, Fin (k i)) → H →L[ℂ] H := fun p =>
    V p.1 ∘L b p.1 p.2 ∘L (V p.1).adjoint
  have hcM : ∀ p, c p ∈ M := fun p => extend_mem (hM p.1) ((hb p.1).mem p.2) (hp p.1)
  have hterm : ∀ x ∈ M, ∀ p : Σ i, Fin (k i), c p * F (star (c p) * x) =
      V p.1 ∘L (b p.1 p.2 * E p.1 (star (b p.1 p.2) * ((V p.1).adjoint ∘L x ∘L V p.1))) ∘L
        (V p.1).adjoint := by
    rintro x hx ⟨i, l⟩
    have hstar : star (c ⟨i, l⟩) = V i ∘L star (b i l) ∘L (V i).adjoint := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
    have hF' : F (star (c ⟨i, l⟩) * x) =
        V i ∘L E i (star (b i l) * ((V i).adjoint ∘L x ∘L V i)) ∘L (V i).adjoint := by
      refine (Finset.sum_eq_single i (fun j _ hji => ?_) fun hn =>
        absurd (Finset.mem_univ i) hn).trans ?_
      · rw [show (V j).adjoint ∘L (star (c ⟨i, l⟩) * x) ∘L V j = 0 by
          rw [hstar]
          simp only [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
            hVzero i j (Ne.symm hji), ContinuousLinearMap.zero_comp],
          (hE j).map_zero]
        simp
      · rw [show (V i).adjoint ∘L (star (c ⟨i, l⟩) * x) ∘L V i =
            star (b i l) * ((V i).adjoint ∘L x ∘L V i) by
          rw [hstar]
          simp only [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, hVone i]
          rfl]
    rw [hF']
    show (V i ∘L b i l ∘L (V i).adjoint) ∘L (V i ∘L _ ∘L (V i).adjoint) = _
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (V i).adjoint (V i), hVone i]
    rfl
  refine ⟨_, F, c ∘ (Fintype.equivFin (Σ i, Fin (k i))).symm, hF, fun q => hcM _, fun x hx => ?_⟩
  simp only [Function.comp_def]
  rw [Equiv.sum_comp (Fintype.equivFin (Σ i, Fin (k i))).symm
    fun p => c p * F (star (c p) * x), Finset.sum_congr rfl fun p _ => hterm x hx p,
    Fintype.sum_sigma]
  calc _ = ∑ i, x ∘L z i := Finset.sum_congr rfl fun i _ => by
        dsimp only
        rw [← ContinuousLinearMap.comp_finsetSum (V i)]
        erw [← ContinuousLinearMap.finsetSum_comp
          (fun l => b i l * E i (star (b i l) * ((V i).adjoint ∘L x ∘L V i))) (V i).adjoint]
        rw [(hb i).expansion (hmem i x hx), hc i x hx, ← ContinuousLinearMap.comp_assoc,
          subtypeL_comp_cornerHom, ContinuousLinearMap.comp_assoc, hVV]
    _ = x := by
      rw [← ContinuousLinearMap.comp_finsetSum, hsum]
      exact ContinuousLinearMap.comp_id x

end Subfactor
