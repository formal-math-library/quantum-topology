import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar
import Canon.Lemmas.MainEquivalence.Separated.LoopCells

/-!
# Translations of loops by cocharacters

Let `t^x` be the loop of a cocharacter `x` of a maximal torus of a reductive group `G`. In a
representation with a basis of weight vectors it is a diagonal matrix, so the matrix of an arc shows
whether its conjugate by `t^x` is an arc.

## Main results

* `MainEquivalence.mat_loopTranslation`: the matrix of a translation.
* `MainEquivalence.conj_toLoopGroup_mem_range_iff`: conjugates of arcs that are arcs.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsTheory
open Multiplicative (ofAdd)
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

section Series

variable {R : Type*} [CommRing R]

/-- A Laurent series `t⁻ᵐ f` without polar part. -/
theorem exists_single_mul_iff {f : R⟦X⟧} {m : ℤ} :
    (∃ g : R⟦X⟧, (g : R⸨X⸩) = HahnSeries.single m 1 * (f : R⸨X⸩)) ↔
      PowerSeries.X ^ (-m).toNat ∣ f := by
  have hX (p : ℕ) (h : R⟦X⟧) :
      ((PowerSeries.X ^ p * h : R⟦X⟧) : R⸨X⸩) = HahnSeries.single (p : ℤ) 1 * (h : R⸨X⸩) := by
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow]
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    simpa using ⟨PowerSeries.X ^ m * f, hX m f⟩
  · obtain ⟨p, rfl⟩ := Int.exists_eq_neg_ofNat hm.le
    rw [neg_neg, Int.toNat_natCast]
    refine exists_congr fun g => ⟨fun h => HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_, ?_⟩
    · rw [hX, h, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
      exact (one_mul _).symm
    · rintro rfl
      rw [hX, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul]
      exact (one_mul _).symm

/-- The powers of the variable. -/
theorem coe_variableUnit_zpow (m : ℤ) :
    ((variableUnit R ^ m : R⸨X⸩ˣ) : R⸨X⸩) = HahnSeries.single m 1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    simp [variableUnit, HahnSeries.single_mul_single]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    simp [variableUnit, HahnSeries.single_mul_single, sub_eq_add_neg]

end Series

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} (V : WeightRep P.torus n) (x y : Λ →+ ℤ)
  {R : Type u} [CommRing R] [Algebra k R]

variable (P R) in
/-- The loop `t^x` is a point of the torus. -/
theorem loopTranslation_eq_torusPoint :
    loopTranslation P x R = torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
      (HopfAlgebra.cocharacterPoint x.toIntLinearMap (variableUnit R)) := by
  refine Points.toAlgHom_injective ?_
  rw [loopTranslation, cocharacterUnitPoint, torusPoint, torusPoint, Points.toAlgHom_ofAlgHom,
    Points.toAlgHom_ofAlgHom]
  have h : (AddMonoidAlgebra.lift k R⸨X⸩ ℤ
      ((Units.coeHom R⸨X⸩).comp (zpowersHom R⸨X⸩ˣ (variableUnit R)))).comp
      (AddMonoidAlgebra.mapDomainBialgHom k x : AddMonoidAlgebra k Λ →ₐ[k] LaurentPolynomial k) =
      AddMonoidAlgebra.lift k R⸨X⸩ Λ
        (HopfAlgebra.cocharacterPoint x.toIntLinearMap (variableUnit R)) :=
    algHom_ext_single fun y => by
      simp [HopfAlgebra.cocharacterPoint, -LaurentPolynomial.single_eq_C_mul_T]
  exact congrArg (fun f => f.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) h

/-- The matrix of a translation. -/
theorem mat_loopTranslation : V.mat (loopTranslation P x R) =
    Matrix.diagonal fun i => HahnSeries.single (x (V.χ i)) 1 := by
  rw [loopTranslation_eq_torusPoint, V.mat_torusPoint]
  exact congrArg Matrix.diagonal (funext fun i => coe_variableUnit_zpow _)

/-- Translations add. -/
theorem loopTranslation_add :
    loopTranslation P (x + y) R = loopTranslation P x R * loopTranslation P y R := by
  rw [loopTranslation_eq_torusPoint, loopTranslation_eq_torusPoint, loopTranslation_eq_torusPoint,
    ← torusPoint_mul]
  exact congrArg _ (MonoidHom.ext fun z => by simp [HopfAlgebra.cocharacterPoint, zpow_add])

/-- The inverse of a translation. -/
theorem loopTranslation_neg : loopTranslation P (-x) R = (loopTranslation P x R)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← loopTranslation_add, neg_add_cancel, loopTranslation_eq_torusPoint,
    ← torusPoint_one P.torus]
  exact congrArg _ (MonoidHom.ext fun z => by simp [HopfAlgebra.cocharacterPoint])

omit [IsAlgClosed k] in
/-- Arcs are loops with values in every algebra. -/
theorem toLoopGroup_arcMap {S : Type*} [CommRing S] [Algebra k S] (ψ : R →ₐ[k] S)
    (a : ArcGroup k H R) : ArcGroup.toLoopGroup k H S (ArcGroup.map k H ψ a) =
      LoopGroup.map k H ψ (ArcGroup.toLoopGroup k H R a) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun f => HahnSeries.ext (funext fun m => ?_))
  change (HahnSeries.ofPowerSeries ℤ S _).coeff m = ψ ((HahnSeries.ofPowerSeries ℤ R _).coeff m)
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  exacts [(map_zero ψ).symm, rfl]

/-- Translations have constant coefficients. -/
theorem map_loopTranslation {S : Type u} [CommRing S] [Algebra k S] (ψ : R →ₐ[k] S) :
    LoopGroup.map k H ψ (loopTranslation P x R) = loopTranslation P x S := by
  refine (pointsMap_cocharacterUnitPoint P x _ _).trans (congrArg _ (Units.ext ?_))
  exact (HahnSeries.map_single (ψ : R →+* S).toAddMonoidHom.toZeroHom).trans
    (congrArg _ (map_one ψ))

/-- The matrix of a translated loop. -/
theorem mat_conj_loopTranslation (g : LoopGroup k H R) (i j : Fin n) :
    V.mat ((loopTranslation P x R)⁻¹ * g * loopTranslation P x R) i j =
      HahnSeries.single (x (V.χ j) - x (V.χ i)) 1 * V.mat g i j := by
  rw [V.mat_mul, V.mat_mul, ← loopTranslation_neg, mat_loopTranslation, mat_loopTranslation,
    Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, HahnSeries.single_mul_single, one_mul,
    AddMonoidHom.neg_apply, neg_add_eq_sub]

/-- A loop with an integral matrix is an arc. -/
theorem mem_range_toLoopGroup
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {g : LoopGroup k H R} (hg : ∀ i j, ∃ f : R⟦X⟧, (f : R⸨X⸩) = V.mat g i j) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  refine CellDatum.exists_pointsMap_eq (φ := LaurentSeries.ofPowerSeriesAlgHom k R)
    HahnSeries.ofPowerSeries_injective g fun a => ?_
  have h : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ≤
      (LaurentSeries.ofPowerSeriesAlgHom k R).range.comap g.toAlgHom :=
    Algebra.adjoin_le (by rintro _ ⟨⟨i, j⟩, rfl⟩; exact hg i j)
  exact h (hV ▸ Algebra.mem_top)

/-- Translated arcs without polar part. -/
theorem conj_toLoopGroup_mem_range_iff
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {a : ArcGroup k H R} :
    (loopTranslation P x R)⁻¹ * ArcGroup.toLoopGroup k H R a * loopTranslation P x R ∈
        (ArcGroup.toLoopGroup k H R).range ↔
      ∀ i j, PowerSeries.X ^ (x (V.χ i) - x (V.χ j)).toNat ∣ V.mat a i j := by
  have h (i j : Fin n) : (∃ f : R⟦X⟧, (f : R⸨X⸩) = V.mat ((loopTranslation P x R)⁻¹ *
      ArcGroup.toLoopGroup k H R a * loopTranslation P x R) i j) ↔
        PowerSeries.X ^ (x (V.χ i) - x (V.χ j)).toNat ∣ V.mat a i j := by
    rw [mat_conj_loopTranslation, ← neg_sub (x (V.χ j))]
    exact exists_single_mul_iff
  refine ⟨?_, fun hg => mem_range_toLoopGroup V hV fun i j => (h i j).2 (hg i j)⟩
  rintro ⟨b, hb⟩ i j
  exact (h i j).1 ⟨V.mat b i j, congrArg (fun g => V.mat g i j) hb⟩

end MainEquivalence
