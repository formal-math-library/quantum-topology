import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.LeastDegree
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcLoops

/-!
# Residues of arcs in the unipotent radical

The sum of the residues of the simple coordinates is additive on the loops in the unipotent radical.
At `t^(-l) n t^l` it gives an additive function of the arc `n`, which vanishes on deep arcs.

## Main definitions

* `HopfAlgebra.BorelTorus.arcResidue`: the function.

## Main results

* `HopfAlgebra.BorelTorus.arcResidue_eq_finsum`: it is a sum of coefficients of the arc.
* `HopfAlgebra.BorelTorus.map_arcResidue`: it is natural.
* `HopfAlgebra.BorelTorus.arcResidue_mul`: it is additive.
* `HopfAlgebra.BorelTorus.arcResidue_eq_zero`: it vanishes on deep arcs.
-/

noncomputable section

universe u

open LanglandsStatement PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [P.radical.IsHopfIdeal k] {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The sum of the residues of simple coordinates at `t^(-l) n t^l`. -/
def arcResidue (a : P.simpleRoots → H ⧸ P.radical) (l : X →+ ℤ)
    (n : Points k (H ⧸ P.radical) (PowerSeries R)) : R :=
  ∑ᶠ α, HahnSeries.coeff (pointHom ((CharacterAction.conjugation P.isNormalised_radical).act
    (loopCharacter R (-l)) (pointsMap k _ (LaurentSeries.ofPowerSeriesAlgHom k R) n)) (a α)) (-1)

/-- The residues are coefficients of the simple coordinates. -/
theorem arcResidue_eq_finsum {f : P.simpleRoots → H ⧸ P.radical}
    (hf : ∀ α, f α ∈ P.radicalGrading α.1) {l : X →+ ℤ} (hl : ∀ α ∈ P.simpleRoots, 0 < l α)
    (g : Points k (H ⧸ P.radical) (PowerSeries R)) :
    arcResidue f l g = ∑ᶠ α, PowerSeries.coeff (l α.1 - 1).toNat (pointHom g (f α)) := by
  refine finsum_congr fun α ↦ ?_
  rw [CharacterAction.pointHom_act_apply, CharacterAction.mem_grading _ |>.1 (hf α),
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [map_zero, zero_mul])]
  have h := HahnSeries.coeff_mul_single_add (r := (1 : R))
    (x := HahnSeries.ofPowerSeries ℤ R (pointHom g (f α))) (a := -1 + l α) (b := -l α)
  rw [mul_one, add_neg_cancel_right, PowerSeries.coeff_coe] at h
  have := hl α.1 α.2
  refine h.trans ((if_neg (by omega)).trans ?_)
  congr 2
  omega

variable [CharZero k] [Algebra.FiniteType k H] {a : P.simpleRoots → H ⧸ P.radical}
  (ha : ∀ α, a α ∈ P.radicalGrading α.1) (l : X →+ ℤ)

/-- Residues are natural. -/
theorem map_arcResidue (f : R →ₐ[k] S) (n : Points k (H ⧸ P.radical) (PowerSeries R)) :
    f (arcResidue a l n) = arcResidue a l (pointsMap k _ (PowerSeries.mapAlgHom f) n) := by
  have := (P.finite_positiveRoots.subset P.simpleRoots_subset).to_subtype
  refine (AddMonoidHom.map_finsum f.toRingHom.toAddMonoidHom (Set.toFinite _)).trans
    (finsum_congr fun α ↦ ?_)
  have h₁ : (LaurentSeries.mapCoeffAlgHom f : LaurentSeries R →* LaurentSeries S).comp
      (loopCharacter R (-l)) = loopCharacter S (-l) := by
    ext x i
    change f (HahnSeries.coeff (HahnSeries.single ((-l) x) 1) i) =
      HahnSeries.coeff (HahnSeries.single ((-l) x) 1) i
    by_cases h : i = (-l) x
    · simp [h]
    · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, map_zero]
  have h₂ : (LaurentSeries.mapCoeffAlgHom f).comp (LaurentSeries.ofPowerSeriesAlgHom k R) =
      (LaurentSeries.ofPowerSeriesAlgHom k S).comp (PowerSeries.mapAlgHom f) := by
    ext x i
    change f (HahnSeries.coeff (HahnSeries.ofPowerSeries ℤ R x) i) =
      HahnSeries.coeff (HahnSeries.ofPowerSeries ℤ S (PowerSeries.map f x)) i
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    exacts [map_zero f, (PowerSeries.coeff_map _ _ _).symm]
  have h₃ := (CharacterAction.conjugation P.isNormalised_radical).map_act
    (LaurentSeries.mapCoeffAlgHom f) (loopCharacter R (-l))
      (pointsMap k _ (LaurentSeries.ofPowerSeriesAlgHom k R) n)
  have h₄ : pointsMap k (H ⧸ P.radical) (LaurentSeries.mapCoeffAlgHom f)
      (pointsMap k _ (LaurentSeries.ofPowerSeriesAlgHom k R) n) =
        pointsMap k _ (LaurentSeries.ofPowerSeriesAlgHom k S)
          (pointsMap k _ (PowerSeries.mapAlgHom f) n) :=
    congrArg (fun φ ↦ pointsMap k (H ⧸ P.radical) φ n) h₂
  rw [h₁, h₄] at h₃
  rw [← h₃]
  rfl

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- The functions of simple roots are additive. -/
theorem pointHom_mul_of_mem_simpleRoots {α : X} (hα : α ∈ P.simpleRoots) {b : H ⧸ P.radical}
    (hb : b ∈ P.radicalGrading α) (g g' : Points k (H ⧸ P.radical) R) :
    pointHom (g * g') b = pointHom g b + pointHom g' b := by
  classical
  obtain ⟨deg, hA, hdeg, hsimple⟩ := P.exists_isPositiveGrading_height hH
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k) P.radicalGrading
  have := G.finite hA
  have hbij := P.bijOn_degree hH hA G
  have hmin (j) : 2 ≤ deg (G.degree j) := by
    have := hdeg _ (hbij.mapsTo (Set.mem_univ j))
    omega
  obtain ⟨i, -, rfl⟩ := hbij.surjOn hα.1
  have hi := (hsimple _ hα.1).2 hα
  obtain ⟨t, rfl⟩ := G.exists_smul_elem_eq hA (fun x y h ↦ hbij.injOn trivial trivial h)
    (by rw [hi]; norm_num) (fun j ↦ hi ▸ hmin j) hb
  simp only [map_smul]
  rw [← smul_add]
  exact congrArg (t • ·) (G.coord_mul_left hA (n := 2)
    ((G.mem_level_iff hA).2 fun j hj ↦ absurd (hmin j) hj.not_ge) g' hi.le)

include hH ha in
/-- **Residues are additive.** -/
theorem arcResidue_mul (n n' : Points k (H ⧸ P.radical) (PowerSeries R)) :
    arcResidue a l (n * n') = arcResidue a l n + arcResidue a l n' := by
  have := (P.finite_positiveRoots.subset P.simpleRoots_subset).to_subtype
  refine Eq.trans (finsum_congr fun α ↦ ?_) (finsum_add_distrib (Set.toFinite _) (Set.toFinite _))
  rw [map_mul, CharacterAction.act_mul, pointHom_mul_of_mem_simpleRoots hH α.2 (ha α),
    HahnSeries.coeff_add]

include ha in
omit [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Residues vanish on deep arcs.** -/
theorem arcResidue_eq_zero {n : Points k (H ⧸ P.radical) (PowerSeries R)}
    (hn : IsDeep P.radicalGrading l n) : arcResidue a l n = 0 := by
  refine (finsum_congr fun α ↦ ?_).trans finsum_zero
  rw [CharacterAction.pointHom_act_apply, CharacterAction.mem_grading _ |>.1 (ha α),
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [map_zero, zero_mul])]
  have h := HahnSeries.coeff_mul_single_add (r := (1 : R))
    (x := HahnSeries.ofPowerSeries ℤ R (pointHom n (a α))) (a := -1 + l α) (b := -l α)
  rw [mul_one, add_neg_cancel_right, PowerSeries.coeff_coe] at h
  refine h.trans ?_
  split_ifs with h₁
  · rfl
  · exact PowerSeries.X_pow_dvd_iff.1 (hn _ _ (ha α)) _ (by omega)

end HopfAlgebra.BorelTorus

end
