import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.RotationMonodromic

/-!
# Rotation keeps the Schubert cells

Rotation by a rational point of the multiplicative group fixes the point of `t^m` and carries the
translation by a jet to that by the rotated jet. So it keeps every Schubert cell and `IC_m` is
invariant under rotation.

## Main results

* `MatrixRealisation.preimage_rotationAction_schubertCell`.
* `MatrixRealisation.IsIntersectionCohomology.isInvariantAlong_rotationAction`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite Topology

open scoped TensorProduct

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

attribute [local instance] zariskiTopologyPoints

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (ε : LaurentPolynomial k →ₐ[k] k)

/-- The automorphism of the ambient given by a rational point of the rotation group. -/
abbrev rotationTranslation : ρ.latticeAmbient N k ⟶ ρ.latticeAmbient N k :=
  ρ.linearTranslation N (fun j => (ρ.rotationMatrix N j).map ε)
    (ρ.map_rightInverse N (fun j => ρ.rotationMatrix_rightInverse N j) ε)

theorem map_rotationMatrix (j : Fin ρ.count) :
    (ρ.rotationMatrix N j).map ε =
      Matrix.diagonal fun p => ε (LaurentPolynomial.T ((p.down.2 : ℕ) - N : ℤ)) := by
  rw [rotationMatrix, Matrix.diagonal_map (map_zero ε)]

/-- Opposite rotations are inverse. -/
theorem rotationTranslation_comp_invert :
    ρ.rotationTranslation N ε ≫
        ρ.rotationTranslation N (ε.comp LaurentPolynomial.invert.toAlgHom) = 𝟙 _ := by
  refine ρ.linearTranslation_comp_eq_id N _ _ fun j => ?_
  rw [map_rotationMatrix, map_rotationMatrix, Matrix.diagonal_mul_diagonal]
  refine (congrArg Matrix.diagonal (funext fun p => ?_)).trans Matrix.diagonal_one
  change ε (LaurentPolynomial.T _) * ε (LaurentPolynomial.invert (LaurentPolynomial.T _)) = 1
  rw [LaurentPolynomial.invert_T, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, map_one]

/-- The jet rotated by a rational point. -/
theorem exists_rotatedJet (φ : JetAlgebra k H (2 * N) →ₐ[k] k) :
    ∃ φ' : JetAlgebra k H (2 * N) →ₐ[k] k, ∀ a n, φ' (JetAlgebra.coordinate a n) =
      ε (LaurentPolynomial.T (n : ℤ)) * φ (JetAlgebra.coordinate a n) := by
  obtain ⟨φ', hφ'⟩ := JetAlgebra.exists_of_truncated (k := k) (m := 2 * N)
    (fun a => PowerSeries.mk fun n =>
      ε (LaurentPolynomial.T (n : ℤ)) * φ (JetAlgebra.coordinate a n))
    (fun a b n _ => by simp [JetAlgebra.coordinate_add, mul_add])
    (fun c a n _ => by simp [JetAlgebra.coordinate_smul]; ring)
    (fun n hn => by
      rw [PowerSeries.coeff_mk, JetAlgebra.coordinate_one hn, PowerSeries.coeff_one]
      split_ifs with h
      · subst h; simp
      · simp)
    (fun a b n hn => by
      rw [PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk, JetAlgebra.coordinate_mul a b hn, map_sum, Finset.mul_sum,
        map_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain rfl : q.1 + q.2 = n := by simpa using hq
      rw [Nat.cast_add, LaurentPolynomial.T_add, map_mul]
      ring)
  refine ⟨φ', fun a n => ?_⟩
  rcases lt_or_ge n (2 * N) with hn | hn
  · rw [hφ' a n hn, PowerSeries.coeff_mk]
  · rw [JetAlgebra.coordinate_of_le _ hn, map_zero, map_zero, mul_zero]

/-- Rotation carries the translation by a jet to that by the rotated jet. -/
theorem jetTranslation_rotationTranslation {φ φ' : JetAlgebra k H (2 * N) →ₐ[k] k}
    (h : ∀ a n, φ' (JetAlgebra.coordinate a n) =
      ε (LaurentPolynomial.T (n : ℤ)) * φ (JetAlgebra.coordinate a n)) :
    (ρ.jetTranslation N φ).hom ≫ ρ.rotationTranslation N ε =
      ρ.rotationTranslation N ε ≫ (ρ.jetTranslation N φ').hom := by
  have e : ∀ j, ρ.jetValue N φ j * (ρ.rotationMatrix N j).map ε =
      (ρ.rotationMatrix N j).map ε * ρ.jetValue N φ' j := fun j => by
    rw [map_rotationMatrix]
    refine Matrix.ext fun p q => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [jetValue, Matrix.map_apply, jetMatrix, Matrix.of_apply]
    split_ifs with hle
    · rw [h, ← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, Nat.cast_sub hle, mul_comm]
      congr 3
      ring
    · simp
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, Over.comp_left]
  change ρ.ambientMap N (RingHom.id k) _ _ ≫ ρ.ambientMap N (RingHom.id k) _ _ =
    ρ.ambientMap N (RingHom.id k) _ _ ≫ ρ.ambientMap N (RingHom.id k) _ _
  have hr := ρ.map_rightInverse N (fun j => ρ.rotationMatrix_rightInverse N j) ε
  have h1 : ∀ j, ∃ E, ρ.jetValue N φ j * ((ρ.rotationMatrix N j).map ε).map (RingHom.id k) * E =
      1 := fun j => by
    obtain ⟨D, hD⟩ := hr j
    refine ⟨D * ρ.jetValueInverse N φ j, ?_⟩
    rw [RingHom.coe_id, Matrix.map_id, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ D, hD, mul_one,
      ρ.jetValue_mul_inverse]
  have h2 : ∀ j, ∃ E, (ρ.rotationMatrix N j).map ε * (ρ.jetValue N φ' j).map (RingHom.id k) * E =
      1 := fun j => by
    obtain ⟨D, hD⟩ := hr j
    refine ⟨ρ.jetValueInverse N φ' j * D, ?_⟩
    rw [RingHom.coe_id, Matrix.map_id, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (ρ.jetValueInverse
      N φ' j), ρ.jetValue_mul_inverse, mul_one, hD]
  rw [ρ.ambientMap_comp N _ _ _ _ _ _ h1, ρ.ambientMap_comp N _ _ _ _ _ _ h2]
  exact ρ.ambientMap_congr N rfl (funext fun j => by
    rw [RingHom.coe_id, Matrix.map_id, Matrix.map_id, e]) _ _

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The map to Laurent series keeps coefficients. -/
theorem coeff_toLaurentSeriesAlgHom (f : LaurentPolynomial k) (n : ℤ) :
    (LaurentPolynomial.toLaurentSeriesAlgHom k f).coeff n = f.coeff n := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T m a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.toLaurentSeriesAlgHom,
      AddMonoidAlgebra.lift_single, Algebra.smul_def]
    erw [HahnSeries.algebraMap_apply']
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    change (a • (HahnSeries.single m (1 : k) : HahnSeries ℤ k)).coeff n = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | simp only [smul_eq_mul, mul_one, mul_zero]

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A character is scaled as its coefficients are. -/
theorem coeff_rid_comul (f : LaurentPolynomial k) (n : ℤ) :
    (TensorProduct.rid k _ ((ε.toLinearMap).lTensor _ (Coalgebra.comul (R := k) f))).coeff n =
      ε (LaurentPolynomial.T n) * f.coeff n := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg,
      mul_add]
  | single i r =>
    rcases eq_or_ne i n with rfl | h
    · simp [AddMonoidAlgebra.comul_single, -LaurentPolynomial.single_eq_C_mul_T,
        LaurentPolynomial.T, mul_comm]
      rw [show AddMonoidAlgebra.single i r = r • AddMonoidAlgebra.single i (1 : k) by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    · simp [AddMonoidAlgebra.comul_single, -LaurentPolynomial.single_eq_C_mul_T, h]

/-- Rotation keeps the window of `t^m`. -/
theorem window_loopPoint_map_rotation (m : X →+ ℤ) (j : Fin ρ.count) :
    (ρ.window N (P.loopPoint m) j).map ((ρ.rotationMatrix N j).map ε).vecMulLinear ≤
      ρ.window N (P.loopPoint m) j := by
  rw [window, Submodule.map_span_le]
  rintro _ ⟨⟨b, i⟩, rfl⟩
  rw [map_rotationMatrix]
  have key : ∀ (a : Fin (ρ.size j)) (n : ℤ),
      ε (LaurentPolynomial.T n) * (ρ.matrix (P.loopPoint m) j a b).coeff n =
        ∑ c, ε (P.cocharacterHom m (ρ.coeff j c b)) *
          (ρ.matrix (P.loopPoint m) j a c).coeff n := fun a n => by
    simp only [matrix, Matrix.of_apply, HopfAlgebra.BorelTorus.loopPoint_apply,
      coeff_toLaurentSeriesAlgHom]
    rw [← coeff_rid_comul, ← CoalgHomClass.map_comp_comul_apply, (ρ.isComatrix j).1, map_sum,
      map_sum, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [mul_comm]
  have hv : ((Matrix.diagonal fun p : ρ.Slots j N =>
      ε (LaurentPolynomial.T ((p.down.2 : ℕ) - N : ℤ))).vecMulLinear fun p : ρ.Slots j N =>
        (ρ.matrix (P.loopPoint m) j p.down.1 b).coeff ((p.down.2 : ℤ) - N - i)) =
      ∑ c, (ε (LaurentPolynomial.T (i : ℤ)) * ε (P.cocharacterHom m (ρ.coeff j c b))) •
        fun p : ρ.Slots j N =>
          (ρ.matrix (P.loopPoint m) j p.down.1 c).coeff ((p.down.2 : ℤ) - N - i) := by
    funext p
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_diagonal, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [← key, ← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, mul_comm]
    congr 3
    ring
  rw [hv]
  exact sum_mem fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(c, i), rfl⟩)

/-- Rotation fixes the point of `t^m`. -/
theorem rotationTranslation_loopClosedPoint (m : X →+ ℤ) :
    (ρ.rotationTranslation N ε).left (ρ.loopClosedPoint N (P.loopPoint m)) =
      ρ.loopClosedPoint N (P.loopPoint m) := by
  have h : ρ.loopPoint N (P.loopPoint m) ≫ ρ.rotationTranslation N ε =
      ρ.loopPoint N (P.loopPoint m) := by
    refine Over.OverMorphism.ext (ρ.ambient_hom_ext N ?_ fun j => ?_)
    · rw [Over.w, Over.w]
    · rw [Over.comp_left, Category.assoc]
      refine (congrArg ((ρ.loopPoint N (P.loopPoint m)).left ≫ ·)
        (ρ.ambientMap_factor N _ _ _ j)).trans ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (over_pi_lift_left _ j)).trans ?_
      obtain ⟨D, hD⟩ := ρ.map_rightInverse N (fun j => ρ.rotationMatrix_rightInverse N j) ε j
      have hinj : Function.Injective ((ρ.rotationMatrix N j).map ε).vecMulLinear := by
        intro v w hvw
        have := congrArg (fun x => Matrix.vecMul x D) hvw
        simpa [Matrix.vecMul_vecMul, hD] using this
      refine (subspacePoint_latticeFactorMap _ _ _ _ ?_).trans (over_pi_lift_left (fun i =>
        subspacePoint (ρ.window N (P.loopPoint m) i) (ρ.finrank_window_lt N _ i)) j).symm
      exact (Submodule.eq_of_le_of_finrank_eq (ρ.window_loopPoint_map_rotation N ε P m j)
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm).symm
  conv_rhs => rw [loopClosedPoint, ← h]
  rfl

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG

/-- A rotation keeps the closed points of a Schubert cell. -/
theorem rotationTranslation_mem_schubertCell (hm : P.IsDominant m)
    (ε : LaurentPolynomial k →ₐ[k] k) {z : (ρ.latticeAmbient N k).left}
    (hz : z ∈ closedPoints (ρ.latticeAmbient N k).left) (hzm : z ∈ ρ.schubertCell P N m) :
    (ρ.rotationTranslation N ε).left z ∈ ρ.schubertCell P N m := by
  have : Algebra.Smooth k H := hG.1
  have hpts := ρ.schubertCell_inter_closedPoints hG P (N := N) hm
  obtain ⟨hb, φ, rfl⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N P
    (hpts.subset ⟨hzm, hz⟩)
  obtain ⟨φ', hφ'⟩ := exists_rotatedJet N ε φ
  obtain ⟨h, rfl⟩ := ArcGroup.exists_jetPoint_eq φ'
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ρ.jetTranslation_rotationTranslation N ε hφ',
    Over.comp_left, Scheme.Hom.comp_apply, ρ.rotationTranslation_loopClosedPoint N ε P m]
  exact (hpts.superset
    (ρ.jetTranslation_mem_levelPoints P h ⟨_, ⟨hb, 1, by simp⟩, rfl⟩)).1

/-- **Rotation and the projection pull a Schubert cell back to the same set.** -/
theorem preimage_rotationAction_schubertCell (hm : P.IsDominant m) :
    (ρ.rotationAction N).left ⁻¹' ρ.schubertCell P N m =
      (ρ.ambientProjection N (LaurentPolynomial k)).left ⁻¹' ρ.schubertCell P N m := by
  refine preimage_familyAction_schubertCell P ρ (C := fun j => ρ.rotationMatrix N j)
    (hC := fun j => ρ.rotationMatrix_rightInverse N j) fun ε z hz =>
      ⟨fun hzm => ?_, rotationTranslation_mem_schubertCell hG P ρ hm ε hz⟩
  let ε' := ε.comp LaurentPolynomial.invert.toAlgHom
  have hinv : ε'.comp LaurentPolynomial.invert.toAlgHom = ε := AlgHom.ext fun f =>
    congrArg ε (LaurentPolynomial.involutive_invert f)
  have h₁ := ρ.rotationTranslation_comp_invert N ε
  have h₂ := ρ.rotationTranslation_comp_invert N ε'
  rw [hinv] at h₂
  let σ : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k :=
    ⟨ρ.rotationTranslation N ε, ρ.rotationTranslation N ε', h₁, h₂⟩
  have : IsIso σ.hom.left :=
    ⟨σ.inv.left, by rw [← Over.comp_left, σ.hom_inv_id, Over.id_left],
      by rw [← Over.comp_left, σ.inv_hom_id, Over.id_left]⟩
  have hcl : (ρ.rotationTranslation N ε).left z ∈ closedPoints (ρ.latticeAmbient N k).left := by
    rw [mem_closedPoints_iff, ← Set.image_singleton (f := (ρ.rotationTranslation N ε).left)]
    exact σ.hom.left.homeomorph.isClosedMap _ (mem_closedPoints_iff.1 hz)
  have e := rotationTranslation_mem_schubertCell hG P ρ hm ε' hcl hzm
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, h₁] at e

/-- **`IC_m` is invariant under rotation.** -/
theorem IsIntersectionCohomology.isInvariantAlong_rotationAction
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hM : ρ.IsIntersectionCohomology P N m M) :
    IsInvariantAlong (ρ.rotationAction N) (ρ.ambientProjection N (LaurentPolynomial k)) M :=
  IsIntersectionCohomology.isInvariantAlong_familyAction hG P ρ
    (C := fun j => ρ.rotationMatrix N j) (hC := fun j => ρ.rotationMatrix_rightInverse N j)
    (AddMonoidAlgebra.lift k k ℤ 1) (ρ.preimage_rotationAction_schubertCell hG P hm) hm hM

end SatakePackage.LanglandsStatement.MatrixRealisation

end
